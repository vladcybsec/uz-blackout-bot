#!/usr/bin/env python3
"""Сповіщення про відключення світла за графіком ОСР «Укрзалізниця»
(https://energy.uz.gov.ua/outages) у Telegram.

Лише стандартна бібліотека Python 3.7+.

Перший запуск:      python watch.py --setup      (вибір адреси)
Перевірка:          python watch.py --dry-run --no-wait
Звичайний запуск:   python watch.py              (див. run.sh)

Змінні середовища:
  TELEGRAM_BOT_TOKEN, TELEGRAM_CHAT_ID  - обов'язкові (крім --dry-run і --setup)
  WARN_MINUTES       - за скільки хвилин попереджати, типово 10
  PAGE_INTERVAL_MIN  - як часто опитувати сайт, хв (типово 0 = щоразу)
  STATE_FILE, ADDRESS_FILE - шляхи до файлів стану та адреси
  ADDRESS_JSON       - адреса одним рядком JSON (замість файлу, для GitHub)
  QUIET              - 1 = не друкувати текст повідомлень у журнал (публічні логи)
"""
import argparse
import json
import math
import os
import re
import sys
import time
import urllib.parse
import urllib.request
from datetime import date, datetime, timedelta, timezone, tzinfo

HERE = os.path.dirname(os.path.abspath(__file__))
API_BASE = "https://energy.uz.gov.ua"
API_HOST = "energy.uz.gov.ua"
SITE_URL = API_BASE + "/outages"
WARN_MINUTES = int(os.environ.get("WARN_MINUTES") or 10)
PAGE_INTERVAL = timedelta(minutes=float(os.environ.get("PAGE_INTERVAL_MIN") or 0))
STATE_FILE = os.environ.get("STATE_FILE") or os.path.join(HERE, "state.json")
ADDRESS_FILE = os.environ.get("ADDRESS_FILE") or os.path.join(HERE, "address.json")
QUIET = (os.environ.get("QUIET") or "").strip() not in ("", "0")

LOOKAHEAD = timedelta(minutes=10)   # якщо подія ось-ось, чекаємо її всередині запуску
MAX_RUNTIME = timedelta(minutes=14)
ON_GRACE = timedelta(minutes=60)    # скільки ще актуальне "світло увімкнули"
FETCH_FAILS_ALERT = 12              # стільки невдалих спроб поспіль -> попередження
STALE_DAYS = 4                      # графік давно не оновлювався
MAX_RESPONSE_BYTES = 2 * 1024 * 1024
RETRY_PAUSES = (5, 15, 30, 60)      # паузи між повторами, якщо сайт не відповів
MAX_MSG = 3500

MONTHS = ["січня", "лютого", "березня", "квітня", "травня", "червня", "липня",
          "серпня", "вересня", "жовтня", "листопада", "грудня"]
WEEKDAYS = ["monday", "tuesday", "wednesday", "thursday", "friday", "saturday", "sunday"]
SLOT_RE = re.compile(r"^\s*(\d{1,2}):(\d{2})\s*[-–]\s*(\d{1,2}):(\d{2})\s*$")


# ---------- час ----------

class _Kyiv(tzinfo):
    """Europe/Kyiv без бази часових поясів: UTC+2, літом UTC+3
    (з останньої неділі березня до останньої неділі жовтня, перехід о 01:00 UTC)."""

    @staticmethod
    def _last_sunday(year, month):
        d = date(year, month + 1, 1) - timedelta(days=1)
        return d - timedelta(days=(d.weekday() + 1) % 7)

    def _dst_utc(self, year):
        a = datetime.combine(self._last_sunday(year, 3), datetime.min.time()) + timedelta(hours=1)
        b = datetime.combine(self._last_sunday(year, 10), datetime.min.time()) + timedelta(hours=1)
        return a, b

    def utcoffset(self, dt):
        a, b = self._dst_utc(dt.year)
        naive = dt.replace(tzinfo=None)
        summer = a + timedelta(hours=3) <= naive < b + timedelta(hours=3)
        return timedelta(hours=3 if summer else 2)

    def dst(self, dt):
        return self.utcoffset(dt) - timedelta(hours=2)

    def tzname(self, dt):
        return "EEST" if self.dst(dt) else "EET"

    def fromutc(self, dt):
        a, b = self._dst_utc(dt.year)
        naive = dt.replace(tzinfo=None)
        off = timedelta(hours=3) if a <= naive < b else timedelta(hours=2)
        return (naive + off).replace(tzinfo=self)


try:
    from zoneinfo import ZoneInfo
    TZ = ZoneInfo("Europe/Kyiv")
except Exception:  # Python < 3.9 або немає бази часових поясів
    TZ = _Kyiv()


# ---------- допоміжне ----------

def safe(text, limit=80):
    """Текст із сайту ненадійний: короткий рядок без керівних символів."""
    t = "".join(ch if ch.isprintable() else " " for ch in str(text))
    t = " ".join(t.split()).replace("::", ": :")
    return t[:limit] + ("…" if len(t) > limit else "")


def api_get(path, params=None):
    url = API_BASE + path
    if params:
        url += "?" + urllib.parse.urlencode(params)
    req = urllib.request.Request(url, headers={
        "User-Agent": "Mozilla/5.0 (Linux; Android 10) AppleWebKit/537.36 "
                      "(KHTML, like Gecko) Chrome/126.0 Mobile Safari/537.36",
        "Accept": "application/json",
        "Accept-Language": "uk,en;q=0.8",
    })
    last = None
    pauses = RETRY_PAUSES
    for attempt in range(len(pauses) + 1):
        try:
            with urllib.request.urlopen(req, timeout=30) as r:
                final = urllib.parse.urlsplit(r.geturl())
                if final.scheme != "https" or (final.hostname or "").lower() != API_HOST:
                    raise RuntimeError("неочікуване перенаправлення на інший сайт")
                body = r.read(MAX_RESPONSE_BYTES + 1)
                if len(body) > MAX_RESPONSE_BYTES:
                    raise RuntimeError("відповідь завелика")
                return json.loads(body.decode("utf-8"))
        except Exception as e:  # noqa
            last = e
            code = getattr(e, "code", None)
            if code is not None and 400 <= code < 500 and code not in (408, 429):
                break           # помилка запиту, повтор не допоможе
            if attempt < len(pauses):
                print("Сайт не відповів (%s), повтор через %d с" % (safe(e, 60), pauses[attempt]),
                      flush=True)
                time.sleep(pauses[attempt])
    raise last


def fmt_day(iso):
    d = date.fromisoformat(iso)
    return "%d %s" % (d.day, MONTHS[d.month - 1])


def fmt_ivs(ivs):
    return "\n".join("• %s–%s" % (a, b) for a, b in ivs) if ivs else "• відключень немає"


def fmt_dt(dt, now, end=False):
    """Час події; для кінця інтервалу опівночі пишемо 24:00."""
    if end and dt.hour == 0 and dt.minute == 0:
        day, hhmm = (dt - timedelta(days=1)).date(), "24:00"
    else:
        day, hhmm = dt.date(), dt.strftime("%H:%M")
    if day == now.date():
        return "о " + hhmm
    if day == now.date() + timedelta(days=1):
        return "завтра о " + hhmm
    return "%d %s о %s" % (day.day, MONTHS[day.month - 1], hhmm)


def parse_utc(s):
    try:
        return datetime.strptime(str(s)[:19], "%Y-%m-%dT%H:%M:%S") \
            .replace(tzinfo=timezone.utc).astimezone(TZ)
    except ValueError:
        return None


def parse_slot(s):
    m = SLOT_RE.match(str(s))
    if not m:
        raise ValueError("незрозумілий інтервал «%s»" % safe(s, 30))
    h1, m1, h2, m2 = map(int, m.groups())
    a, b = h1 * 60 + m1, h2 * 60 + m2
    if b == 0 and a > 0:
        b = 1440            # "23:30-00:00" = до кінця доби
    if not (0 <= a < b <= 1440) or m1 > 59 or m2 > 59:
        raise ValueError("дивний інтервал «%s»" % safe(s, 30))
    return a, b


def merge_minutes(ivs):
    out = []
    for a, b in sorted(ivs):
        if out and a <= out[-1][1]:
            out[-1][1] = max(out[-1][1], b)
        else:
            out.append([a, b])
    return [["%02d:%02d" % divmod(a, 60), "%02d:%02d" % divmod(b, 60)] for a, b in out]


def merged_intervals(schedule):
    """Інтервали як пари datetime, склеєні через північ (…-24:00 + 00:00-…)."""
    out = []
    for iso in sorted(schedule):
        base = datetime.combine(date.fromisoformat(iso), datetime.min.time(), TZ)
        for a, b in schedule[iso]:
            s = base + timedelta(hours=int(a[:2]), minutes=int(a[3:]))
            e = base + timedelta(hours=int(b[:2]), minutes=int(b[3:]))
            if out and out[-1][1] >= s:
                out[-1][1] = max(out[-1][1], e)
            else:
                out.append([s, e])
    return out


def key(kind, dt):
    return "%s|%s" % (kind, dt.strftime("%Y-%m-%dT%H:%M"))


class Bot:
    def __init__(self, dry):
        self.dry = dry
        self.token = os.environ.get("TELEGRAM_BOT_TOKEN", "")
        self.chat = os.environ.get("TELEGRAM_CHAT_ID", "")
        if not dry and not (self.token and self.chat):
            sys.exit("Потрібні TELEGRAM_BOT_TOKEN і TELEGRAM_CHAT_ID")

    def send(self, text):
        if len(text) > MAX_MSG:
            text = text[:MAX_MSG] + "\n…"
        if QUIET and not self.dry:
            print("Надсилаю повідомлення (%d символів)" % len(text), flush=True)
        else:
            print("--- повідомлення ---\n%s\n" % text, flush=True)
        if self.dry:
            return
        data = urllib.parse.urlencode({
            "chat_id": self.chat, "text": text, "disable_web_page_preview": "true",
        }).encode()
        url = "https://api.telegram.org/bot%s/sendMessage" % self.token
        err = None
        for attempt in range(3):
            try:
                with urllib.request.urlopen(url, data=data, timeout=30) as r:
                    r.read()
                return
            except Exception as e:  # noqa
                err = e
                time.sleep(3)
        # не друкуємо URL: у ньому токен
        raise RuntimeError("Telegram не прийняв повідомлення: %s" % type(err).__name__)


# ---------- адреса ----------

def load_address():
    try:
        raw = (os.environ.get("ADDRESS_JSON") or "").strip()
        if raw:
            a = json.loads(raw)
        else:
            with open(ADDRESS_FILE, encoding="utf-8") as f:
                a = json.load(f)
        for k in ("region_id", "city", "street", "house"):
            if not a.get(k) and a.get(k) != 0:
                raise ValueError(k)
        return a
    except FileNotFoundError:
        sys.exit("Адресу не вибрано. Запустіть: python watch.py --setup")
    except (ValueError, TypeError, AttributeError):
        sys.exit("Адресу записано неправильно. Перевірте ADDRESS_JSON або запустіть --setup")


def addr_text(a):
    return "%s, %s, %s" % (safe(a.get("city"), 40), safe(a.get("street"), 40), safe(a.get("house"), 15))


def _choose(title, items, show=lambda x: x, filterable=True):
    if not items:
        sys.exit("Список «%s» порожній." % title)
    while True:
        pool = items
        if filterable and len(items) > 25:
            q = input("\n%s (%d варіантів). Введіть частину назви: " % (title, len(items))).strip().lower()
            pool = [x for x in items if q in show(x).lower()]
            if not pool:
                print("Нічого не знайдено, спробуйте інакше.")
                continue
            if len(pool) > 40:
                print("Знайдено %d, уточніть пошук." % len(pool))
                continue
        print("\n%s:" % title)
        for i, x in enumerate(pool, 1):
            print("%3d. %s" % (i, safe(show(x), 70)))
        ans = input("Номер (Enter - шукати знову): ").strip()
        if ans.isdigit() and 1 <= int(ans) <= len(pool):
            return pool[int(ans) - 1]


def setup():
    print("Вибір адреси для сповіщень (дані з %s)" % SITE_URL)
    regions = api_get("/api/outages/regions")
    region = _choose("Область", regions, show=lambda r: str(r.get("name")), filterable=False)
    rid = region["id"]
    if region.get("is_emergency"):
        print("Увага: зараз в області екстрені відключення, графіки не діють.")
    cities = api_get("/api/outages/cities", {"region_id": rid})
    city = _choose("Населений пункт", cities)
    streets = api_get("/api/outages/streets", {"region_id": rid, "city": city})
    street = _choose("Вулиця", streets)
    houses = api_get("/api/outages/houses", {"region_id": rid, "city": city, "street": street})
    house = houses[0] if len(houses) == 1 else _choose("Будинок", houses)
    addr = {"region_id": rid, "region": region.get("name"), "city": city,
            "street": street, "house": house}
    res = api_get("/api/outages/search", dict(type="all", **{k: addr[k] for k in
                                                             ("region_id", "city", "street", "house")}))
    numbers = sorted({str(q.get("number")) for q in res.get("queues") or [] if not q.get("rem")})
    print("\nАдреса: %s" % addr_text(addr))
    print("Черга: %s" % (", ".join(numbers) if numbers else "не знайдено (графік за цією адресою не діє)"))
    with open(ADDRESS_FILE, "w", encoding="utf-8") as f:
        json.dump(addr, f, ensure_ascii=False, indent=1)
    try:
        if os.path.exists(STATE_FILE):
            os.remove(STATE_FILE)   # нова адреса - почати з нуля
    except OSError:
        pass
    print("Збережено у %s" % ADDRESS_FILE)


# ---------- розбір відповіді API ----------

def parse_result(res, region_emergency, today):
    """Зводить відповідь /api/outages/search до простого вигляду."""
    if not isinstance(res, dict) or "status" not in res:
        raise ValueError("сайт повернув дані в незнайомому форматі")
    queues = [q for q in (res.get("queues") or []) if isinstance(q, dict) and not q.get("rem")]
    rem_only = bool(res.get("queues")) and not queues
    schedule, updated = {}, None
    for off in (0, 1):
        d = today + timedelta(days=off)
        wd = WEEKDAYS[d.weekday()]
        slots, present = [], False
        for q in queues:
            day = (q.get("schedule") or {}).get(wd)
            if isinstance(day, list):
                present = True
                slots += [parse_slot(s) for s in day]
        if present:
            schedule[d.isoformat()] = merge_minutes(slots)
    for q in queues:
        u = parse_utc(q.get("updated_at"))
        if u and (updated is None or u > updated):
            updated = u
    if region_emergency:
        mode = "region_emergency"
    elif res.get("queue_status") == "queue_emergency" or res.get("status") == "queue_emergency":
        mode = "queue_emergency"
    else:
        mode = "schedule"
    addr_status = res.get("address_status")
    address = None
    if addr_status in ("address_emergency", "address_planned"):
        address = {
            "status": addr_status,
            "start": safe(res.get("outage_start") or "", 30),
            "end": safe(res.get("outage_end") or "", 30),
            "until_restored": bool(res.get("until_restored")),
        }
    return {
        "mode": mode,
        "queues": sorted({safe(q.get("number"), 10) for q in queues}),
        "schedule": schedule,
        "updated": updated.isoformat() if updated else None,
        "address": address,
        "rem_only": rem_only,
    }


def address_msg(a):
    if a["status"] == "address_emergency":
        if a["until_restored"]:
            tail = "Орієнтовний час завершення невідомий — до відновлення."
        elif a["end"]:
            tail = "Орієнтовне завершення робіт: %s." % a["end"]
        else:
            tail = ""
        return ("🚨 Аварійне відключення за вашою адресою.\n" + tail).strip()
    period = " з %s по %s" % (a["start"], a["end"]) if a["start"] or a["end"] else ""
    return "🛠 Планове (ремонтне) відключення за вашою адресою%s." % period


# ---------- основна логіка ----------

def check_site(state, bot, now, fixture):
    last = state.get("last_fetch")
    if PAGE_INTERVAL and last and not fixture:
        try:
            if now - datetime.fromisoformat(last) < PAGE_INTERVAL:
                return
        except ValueError:
            pass
    if PAGE_INTERVAL:
        state["last_fetch"] = now.isoformat()
    addr = fixture["address"] if fixture else load_address()

    try:
        if fixture:
            regions, res = fixture["regions"], fixture["search"]
        else:
            regions = api_get("/api/outages/regions")
            res = api_get("/api/outages/search", {
                "type": "all", "region_id": addr["region_id"], "city": addr["city"],
                "street": addr["street"], "house": addr["house"]})
    except Exception as e:  # noqa
        state["fetch_fails"] = state.get("fetch_fails", 0) + 1
        print("Не вдалося отримати дані з сайту (%d раз поспіль): %s"
              % (state["fetch_fails"], safe(e, 200)))
        if state.get("parsed") is None and not state.get("first_fail_alert"):
            state["first_fail_alert"] = True
            bot.send("⚠️ Поки не вдається отримати графік із сайту (%s). "
                     "Бот пробуватиме далі й напише, щойно вийде.\n%s"
                     % (safe(e, 60), SITE_URL))
        elif state["fetch_fails"] == FETCH_FAILS_ALERT:
            bot.send("⚠️ Сайт з графіками недоступний уже приблизно годину. "
                     "Сповіщення поки йдуть за останнім відомим графіком.\n" + SITE_URL)
        return
    if state.get("fetch_fails", 0) >= FETCH_FAILS_ALERT:
        bot.send("✅ Сайт з графіками знову доступний.")
    state["fetch_fails"] = 0

    region_emergency = any(isinstance(r, dict) and r.get("id") == addr["region_id"]
                           and r.get("is_emergency") for r in (regions or []))
    try:
        cur = parse_result(res, region_emergency, now.date())
    except ValueError as e:
        print("Не вдалося розібрати відповідь: %s" % safe(e, 200))
        if not state.get("parse_alert"):
            state["parse_alert"] = True
            bot.send("⚠️ Не можу прочитати графік: %s.\nСхоже, сайт змінився. "
                     "Перевірте вручну:\n%s" % (e, SITE_URL))
        return
    state["parse_alert"] = False

    today = now.date().isoformat()
    prev = state.get("parsed")
    new_sched = cur["schedule"]

    if prev is None:
        lines = ["👋 Стежу за відключеннями за адресою:\n%s" % addr_text(addr)]
        lines.append("Черга: %s" % (", ".join(cur["queues"]) or "—"))
        if cur["mode"] == "region_emergency":
            lines.append("\n🚨 В області екстрені відключення, графіки зараз не діють.")
        elif cur["mode"] == "queue_emergency":
            lines.append("\n🚨 Графік зараз не діє через екстрене відключення.")
        for d in sorted(new_sched):
            lines.append("\n📅 %s:\n%s" % (fmt_day(d), fmt_ivs(new_sched[d])))
        if not new_sched:
            lines.append("\nГрафіка на сьогодні й завтра для цієї адреси поки немає.")
        if cur["rem_only"]:
            lines.append("\nℹ️ Цю адресу обслуговує інший оператор (РЕМ). "
                         "Перевірте графік на його сайті.")
        if cur["address"]:
            lines.append("\n" + address_msg(cur["address"]))
        bot.send("\n".join(lines))
    else:
        old_sched = {d: v for d, v in (prev.get("schedule") or {}).items() if d >= today}
        if prev.get("mode") != cur["mode"]:
            if cur["mode"] == "region_emergency":
                bot.send("🚨 В області введено екстрені відключення (вказівка «Укренерго»). "
                         "Графіки зараз не діють, сповіщення за графіком призупинено.")
            elif cur["mode"] == "queue_emergency":
                bot.send("🚨 Графік вашої черги зараз не діє через екстрене відключення. "
                         "Сповіщення за графіком призупинено.")
            else:
                parts = ["✅ Екстрені відключення скасовано, знову діє графік."]
                parts += ["📅 %s:\n%s" % (fmt_day(d), fmt_ivs(new_sched[d])) for d in sorted(new_sched)]
                bot.send("\n\n".join(parts))
        if prev.get("queues") != cur["queues"] and cur["queues"]:
            bot.send("ℹ️ Змінилася черга для вашої адреси: %s → %s"
                     % (", ".join(prev.get("queues") or []) or "—", ", ".join(cur["queues"])))
        if prev.get("address") != cur["address"]:
            if cur["address"]:
                bot.send(address_msg(cur["address"]))
            elif (prev.get("address") or {}).get("status") == "address_emergency":
                bot.send("✅ Аварійне відключення за вашою адресою завершено (за даними сайту).")
        for d in sorted(set(old_sched) | set(new_sched)):
            if d not in old_sched:
                bot.send("📅 Графік на %s:\n%s" % (fmt_day(d), fmt_ivs(new_sched[d])))
            elif d not in new_sched:
                bot.send("⚠️ Графік на %s прибрали з сайту. Сповіщення за ним вимкнено, "
                         "перевірте вручну:\n%s" % (fmt_day(d), SITE_URL))
            elif old_sched[d] != new_sched[d]:
                bot.send("⚠️ Графік на %s ЗМІНЕНО\n\nБуло:\n%s\n\nСтало:\n%s"
                         % (fmt_day(d), fmt_ivs(old_sched[d]), fmt_ivs(new_sched[d])))

    # давно не оновлювався? дні тижня тоді можуть бути з минулого тижня
    if cur["updated"]:
        upd = datetime.fromisoformat(cur["updated"])
        if now - upd > timedelta(days=STALE_DAYS) and state.get("stale_alert") != cur["updated"]:
            state["stale_alert"] = cur["updated"]
            bot.send("ℹ️ Графік на сайті не оновлювався з %s. Можливо, він застарів — "
                     "звірте з %s" % (upd.strftime("%d.%m %H:%M"), SITE_URL))

    # вчорашній день лишаємо: його інтервал може закінчуватись о 24:00
    yday = (now.date() - timedelta(days=1)).isoformat()
    keep = {d: v for d, v in (state.get("schedule") or {}).items() if yday <= d < today}
    state["schedule"] = dict(keep, **new_sched)
    state["active"] = cur["mode"] == "schedule"
    state["parsed"] = cur


def pending_events(state, now):
    """Усі ще не надіслані події: (час, тип, інтервал, наступний інтервал)."""
    if not state.get("active", True):
        return []
    sent = set(state.get("sent", []))
    ivs = merged_intervals(state.get("schedule") or {})
    ev = []
    for i, (s, e) in enumerate(ivs):
        nxt = ivs[i + 1] if i + 1 < len(ivs) else None
        if key("warn", s) not in sent and now < s:
            ev.append((s - timedelta(minutes=WARN_MINUTES), "warn", (s, e), nxt))
        if key("off", s) not in sent and now < e:
            ev.append((s, "off", (s, e), nxt))
        if key("on", e) not in sent and now < e + ON_GRACE:
            ev.append((e, "on", (s, e), nxt))
    return sorted(ev, key=lambda x: x[0])


def fire(state, bot, now, kind, iv, nxt):
    s, e = iv
    if kind == "warn":
        left = max(1, math.ceil((s - now).total_seconds() / 60))
        bot.send("⏳ До відключення залишилось %d хв!\nВимкнуть %s, увімкнуть %s."
                 % (left, fmt_dt(s, now), fmt_dt(e, now, end=True)))
        state.setdefault("sent", []).append(key("warn", s))
    elif kind == "off":
        bot.send("🔴 Відключення за графіком з %s.\nСвітло увімкнуть %s."
                 % (s.strftime("%H:%M"), fmt_dt(e, now, end=True)))
        state.setdefault("sent", []).extend([key("off", s), key("warn", s)])
    else:
        tail = ("Наступне відключення %s." % fmt_dt(nxt[0], now)) if nxt \
            else "Наступних відключень у графіку поки немає."
        hhmm = "24:00" if (e.hour, e.minute) == (0, 0) else e.strftime("%H:%M")
        bot.send("🟢 Світло мають увімкнути (%s).\n%s" % (hhmm, tail))
        state.setdefault("sent", []).append(key("on", e))


def main():
    for stream in (sys.stdout, sys.stderr):
        try:
            stream.reconfigure(errors="replace")
        except Exception:  # noqa
            pass
    ap = argparse.ArgumentParser()
    ap.add_argument("--setup", action="store_true", help="вибрати адресу")
    ap.add_argument("--dry-run", action="store_true", help="друкувати замість надсилання")
    ap.add_argument("--no-wait", action="store_true", help="не чекати близьких подій")
    ap.add_argument("--fixture", help="JSON із відповідями API (для перевірки)")
    ap.add_argument("--now", help="підставний час, напр. 2026-12-18T20:21 (для перевірки)")
    a = ap.parse_args()

    if a.setup:
        setup()
        return

    fixture = None
    if a.fixture:
        with open(a.fixture, encoding="utf-8") as f:
            fixture = json.load(f)
    fake = datetime.fromisoformat(a.now).replace(tzinfo=TZ) if a.now else None
    clock = (lambda: fake) if fake else (lambda: datetime.now(TZ))
    started = clock()
    bot = Bot(a.dry_run)

    try:
        with open(STATE_FILE, encoding="utf-8") as f:
            state = json.load(f)
    except (FileNotFoundError, json.JSONDecodeError):
        state = {}

    def save():
        cutoff = (clock() - timedelta(days=2)).strftime("%Y-%m-%dT%H:%M")
        state["sent"] = sorted({k for k in state.get("sent", []) if k.split("|")[1] >= cutoff})
        tmp = STATE_FILE + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(state, f, ensure_ascii=False, indent=1, sort_keys=True)
            f.write("\n")
        os.replace(tmp, STATE_FILE)

    try:
        check_site(state, bot, started, fixture)
        while True:
            now = clock()
            ev = pending_events(state, now)
            due = [x for x in ev if x[0] <= now]
            if due:
                for when, kind, iv, nxt in due:
                    if kind == "warn" and now >= iv[0]:
                        continue    # відключення вже почалося - попередження неактуальне
                    fire(state, bot, now, kind, iv, nxt)
                    save()
                continue
            if a.no_wait or fake or not ev:
                break
            when = ev[0][0]
            if when - now > LOOKAHEAD or when - started > MAX_RUNTIME:
                break
            print("Чекаю до %s…" % when.strftime("%H:%M"), flush=True)
            time.sleep(max(1, (when - now).total_seconds()))
    finally:
        save()


if __name__ == "__main__":
    main()
