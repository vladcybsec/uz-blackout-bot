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
from html.parser import HTMLParser

HERE = os.path.dirname(os.path.abspath(__file__))
API_BASE = "https://energy.uz.gov.ua"
API_HOST = "energy.uz.gov.ua"
SITE_URL = API_BASE + "/outages"
WARN_MINUTES = int(os.environ.get("WARN_MINUTES") or 10)
PAGE_INTERVAL = timedelta(minutes=float(os.environ.get("PAGE_INTERVAL_MIN") or 0))
STATE_FILE = os.environ.get("STATE_FILE") or os.path.join(HERE, "state.json")
ADDRESS_FILE = os.environ.get("ADDRESS_FILE") or os.path.join(HERE, "address.json")
QUIET = (os.environ.get("QUIET") or "").strip() not in ("", "0")
INFOGRAPHIC = (os.environ.get("INFOGRAPHIC") or "1").strip() not in ("", "0")
PREVIEW_DIR = os.environ.get("PREVIEW_DIR")  # для --dry-run: куди зберігати картинки
QUIET_HOURS = (os.environ.get("QUIET_HOURS") or "23:00-07:00").strip()   # "off" - вимкнути
NEWS_CHANNELS = (os.environ.get("NEWS_CHANNELS") or "off").strip()   # напр. "dtek_ua"; типово вимкнено
NEWS_REGION_WORDS = (os.environ.get("NEWS_REGION_WORDS") or "Дніпр").strip()
NEWS_FIXTURE = os.environ.get("NEWS_FIXTURE")       # для перевірки: HTML замість t.me
ANNOUNCE_AT = (os.environ.get("ANNOUNCE_AT") or "20:00").strip()          # "off" - вимкнути
CHARGE_MIN_HOURS = float(os.environ.get("CHARGE_MIN_HOURS") or 4)   # нагадувати перед довшими
CHARGE_LEAD_MIN = int(os.environ.get("CHARGE_LEAD_MIN") or 60)      # за скільки хвилин
WASH_MIN_HOURS = float(os.environ.get("WASH_MIN_HOURS") or 2)       # "довге" вікно зі світлом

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


def _hhmm(text):
    h, m_ = text.split(":")
    return int(h) * 60 + int(m_)


def in_quiet_hours(now):
    if QUIET_HOURS.lower() in ("off", "0", "no", ""):
        return False
    try:
        a, b = (_hhmm(x.strip()) for x in QUIET_HOURS.split("-"))
    except ValueError:
        return False
    t = now.hour * 60 + now.minute
    return (a <= t < b) if a < b else (t >= a or t < b)


def announce_minutes():
    if ANNOUNCE_AT.lower() in ("off", "0", "no", ""):
        return None
    try:
        return _hhmm(ANNOUNCE_AT)
    except ValueError:
        return None


def fmt_td(td):
    return fmt_duration(int(round(td.total_seconds() / 60)))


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


# ---------- інфографіка ----------

WEEKDAYS_UA = ["понеділок", "вівторок", "середа", "четвер", "п'ятниця", "субота", "неділя"]
FONT_DIRS = [HERE, os.path.join(HERE, "fonts"), "/usr/share/fonts/truetype/dejavu",
             "/usr/share/fonts/dejavu", "/data/data/com.termux/files/usr/share/fonts",
             "/system/fonts", "C:\\Windows\\Fonts"]
FONT_FILES = {
    False: ["DejaVuSans.ttf", "NotoSans-Regular.ttf", "LiberationSans-Regular.ttf", "arial.ttf"],
    True: ["DejaVuSans-Bold.ttf", "NotoSans-Bold.ttf", "LiberationSans-Bold.ttf", "arialbd.ttf"],
}
COL_BG, COL_TEXT, COL_MUTED = (255, 255, 255), (31, 41, 51), (107, 114, 128)
COL_OFF, COL_ON = (229, 72, 77), (70, 167, 88)


def _font_path(bold):
    for d in FONT_DIRS:
        for name in FONT_FILES[bold]:
            path = os.path.join(d, name)
            if os.path.isfile(path):
                return path
    return None


def fmt_duration(minutes):
    h, m = divmod(int(minutes), 60)
    if h and m:
        return "%d год %d хв" % (h, m)
    return "%d год" % h if h else "%d хв" % m


def _to_min(t):
    return int(t[:2]) * 60 + int(t[3:])


def _complement(ivs):
    out, cur = [], 0
    for a, b in ivs:
        a, b = _to_min(a), _to_min(b)
        if a > cur:
            out.append((cur, a))
        cur = max(cur, b)
    if cur < 1440:
        out.append((cur, 1440))
    return [["%02d:%02d" % divmod(a, 60), "%02d:%02d" % divmod(b, 60)] for a, b in out]


def day_text(header, ivs):
    """Підпис до графіка доби: інтервали + скільки без світла + довгі вікна зі світлом."""
    lines = [header, fmt_ivs(ivs), ""]
    total = sum(_to_min(b) - _to_min(a) for a, b in ivs)
    lines.append("⏱ Без світла: %s" % (fmt_duration(total) if total else "відключень немає"))
    if ivs:
        long_on = [(a, b) for a, b in _complement(ivs)
                   if _to_min(b) - _to_min(a) >= WASH_MIN_HOURS * 60]
        if long_on:
            lines.append("🧺 Довгі вікна зі світлом: " + ", ".join(
                "%s–%s (%s)" % (a, b, fmt_duration(_to_min(b) - _to_min(a))) for a, b in long_on))
        else:
            lines.append("🧺 Довгих вікон зі світлом (від %s) немає" % fmt_duration(WASH_MIN_HOURS * 60))
    return "\n".join(lines)


def render_day(iso, ivs, queues=None, updated=None):
    """Кругова інфографіка доби (PNG). None, якщо немає Pillow або шрифту."""
    if not INFOGRAPHIC:
        return None
    try:
        from PIL import Image, ImageDraw, ImageFont
    except ImportError:
        return None
    reg, bold = _font_path(False), _font_path(True) or _font_path(False)
    if not reg:
        return None
    import io
    import math as m

    S = 2                                   # малюємо вдвічі більшим і зменшуємо - гладкі краї
    W, H = 1080, 1700                       # висоту обріжемо під вміст
    img = Image.new("RGB", (W * S, H * S), COL_BG)
    dr = ImageDraw.Draw(img)

    def font(size, b=False):
        return ImageFont.truetype(bold if b else reg, int(size * S))

    def text(xy, s, f, fill, anchor="mm"):
        dr.text((xy[0] * S, xy[1] * S), s, font=f, fill=fill, anchor=anchor)

    off_min = [(_to_min(a), _to_min(b)) for a, b in ivs]

    def is_off(t0, t1):
        cover = sum(max(0, min(b, t1) - max(a, t0)) for a, b in off_min)
        return cover * 2 >= (t1 - t0)

    cx, cy, R, r = 540, 610, 420, 262
    text((cx, 62), "ГРАФІК ВІДКЛЮЧЕНЬ СВІТЛА", font(30, True), COL_MUTED)

    # 48 півгодинних секторів, 00:00 угорі, за годинниковою стрілкою
    box = [(cx - R) * S, (cy - R) * S, (cx + R) * S, (cy + R) * S]
    for i in range(48):
        a0 = -90 + i * 7.5
        col = COL_OFF if is_off(i * 30, i * 30 + 30) else COL_ON
        dr.pieslice(box, a0, a0 + 7.5 + 0.3, fill=col)
    for i in range(48):                     # роздільники: години товсті, півгодини тонкі
        ang = m.radians(-90 + i * 7.5)
        w = 5 if i % 2 == 0 else 2
        dr.line([((cx + r * m.cos(ang)) * S, (cy + r * m.sin(ang)) * S),
                 ((cx + (R + 2) * m.cos(ang)) * S, (cy + (R + 2) * m.sin(ang)) * S)],
                fill=COL_BG, width=w * S)
    dr.ellipse([(cx - r) * S, (cy - r) * S, (cx + r) * S, (cy + r) * S], fill=COL_BG)

    # підписи годин зовні кола
    for hgt in range(24):
        ang = m.radians(-90 + hgt * 15)
        lx, ly = cx + (R + 40) * m.cos(ang), cy + (R + 40) * m.sin(ang)
        major = hgt % 6 == 0
        text((lx, ly), str(hgt), font(30 if major else 26, major), COL_TEXT if major else COL_MUTED)

    # центр
    d = date.fromisoformat(iso)
    text((cx, cy - 110), WEEKDAYS_UA[d.weekday()], font(34), COL_MUTED)
    text((cx, cy - 50), "%d %s" % (d.day, MONTHS[d.month - 1]), font(66, True), COL_TEXT)
    if queues:
        text((cx, cy + 25), "черга " + ", ".join(queues), font(42, True), COL_TEXT)
    total_off = sum(b - a for a, b in off_min)
    if total_off:
        text((cx, cy + 92), "без світла " + fmt_duration(total_off), font(34, True), COL_OFF)
    else:
        text((cx, cy + 92), "відключень немає", font(34, True), COL_ON)

    # легенда з інтервалами
    def legend(y, col, title, items):
        dr.rounded_rectangle([90 * S, (y - 16) * S, 122 * S, (y + 16) * S], radius=6 * S, fill=col)
        text((140, y), title, font(32, True), COL_TEXT, anchor="lm")
        f = font(31)
        x0, x, yy = 140, 140 + dr.textlength(title + "  ", font=font(32, True)) / S, y
        for k, it in enumerate(items or ["—"]):
            piece = it + ("," if k < len(items) - 1 else "")
            wpx = dr.textlength(piece + " ", font=f) / S
            if x + wpx > W - 70:
                x, yy = x0, yy + 46
            text((x, yy), piece, f, COL_TEXT, anchor="lm")
            x += wpx
        return yy

    off_txt = ["%s–%s" % (a, b) for a, b in ivs]
    on_txt = ["%s–%s" % (a, b) for a, b in _complement(ivs)]
    y = legend(1135, COL_OFF, "Немає світла:", off_txt)
    y = legend(y + 62, COL_ON, "Світло є:", on_txt)
    H = int(y + 110)

    foot = "energy.uz.gov.ua"
    if updated:
        try:
            u = datetime.fromisoformat(updated)
            foot += "  ·  оновлено %s" % u.strftime("%d.%m о %H:%M")
        except ValueError:
            pass
    text((cx, H - 34), foot, font(24), COL_MUTED)

    img = img.crop((0, 0, W * S, H * S)).resize((W, H), Image.LANCZOS)
    buf = io.BytesIO()
    img.save(buf, "PNG")
    return buf.getvalue()


class Bot:
    def __init__(self, dry):
        self.dry = dry
        self.token = os.environ.get("TELEGRAM_BOT_TOKEN", "")
        self.chat = os.environ.get("TELEGRAM_CHAT_ID", "")
        self.now = lambda: datetime.now(TZ)
        if not dry and not (self.token and self.chat):
            sys.exit("Потрібні TELEGRAM_BOT_TOKEN і TELEGRAM_CHAT_ID")

    def silent(self, loud=False):
        return not loud and in_quiet_hours(self.now())

    def send(self, text, loud=False):
        if len(text) > MAX_MSG:
            text = text[:MAX_MSG] + "\n…"
        mute = self.silent(loud)
        if QUIET and not self.dry:
            print("Надсилаю повідомлення (%d символів)%s" % (len(text), " без звуку" if mute else ""),
                  flush=True)
        else:
            print("--- повідомлення%s ---\n%s\n" % (" (без звуку)" if mute else "", text), flush=True)
        if self.dry:
            return
        data = urllib.parse.urlencode({
            "chat_id": self.chat, "text": text, "disable_web_page_preview": "true",
            "disable_notification": "true" if mute else "false",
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

    def send_photo(self, png, caption, name="schedule"):
        """Картинка з підписом. False - не вдалося (тоді краще надіслати текстом)."""
        caption = caption[:1000]
        mute = self.silent()
        if self.dry or not QUIET:
            print("--- картинка %s (%d КБ)%s з підписом ---\n%s\n"
                  % (name, len(png) // 1024, " без звуку" if mute else "", caption), flush=True)
        else:
            print("Надсилаю картинку (%d КБ)" % (len(png) // 1024), flush=True)
        if self.dry:
            if PREVIEW_DIR:
                os.makedirs(PREVIEW_DIR, exist_ok=True)
                with open(os.path.join(PREVIEW_DIR, name + ".png"), "wb") as f:
                    f.write(png)
            return True
        boundary = "----uzbot%d" % int(time.time() * 1000)
        parts = []
        for k, v in (("chat_id", self.chat), ("caption", caption),
                     ("disable_notification", "true" if mute else "false")):
            parts.append(("--%s\r\nContent-Disposition: form-data; name=\"%s\"\r\n\r\n%s\r\n"
                          % (boundary, k, v)).encode("utf-8"))
        parts.append(("--%s\r\nContent-Disposition: form-data; name=\"photo\"; filename=\"%s.png\"\r\n"
                      "Content-Type: image/png\r\n\r\n" % (boundary, name)).encode("utf-8"))
        parts.append(png)
        parts.append(("\r\n--%s--\r\n" % boundary).encode("utf-8"))
        req = urllib.request.Request(
            "https://api.telegram.org/bot%s/sendPhoto" % self.token, data=b"".join(parts),
            headers={"Content-Type": "multipart/form-data; boundary=%s" % boundary})
        for attempt in range(3):
            try:
                with urllib.request.urlopen(req, timeout=60) as r:
                    r.read()
                return True
            except Exception as e:  # noqa
                print("Не вдалося надіслати картинку: %s" % type(e).__name__, flush=True)
                time.sleep(3)
        return False


def _render_safe(iso, ivs, cur):
    try:
        return render_day(iso, ivs, cur.get("queues"), cur.get("updated"))
    except Exception as e:  # noqa - малюнок не повинен ламати сповіщення
        print("Не вдалося намалювати інфографіку: %s" % safe(e, 120), flush=True)
        return None


def send_day(bot, iso, ivs, caption, cur, state):
    """Графік доби: картинка з підписом, а якщо не вийшло - текстом."""
    png = _render_safe(iso, ivs, cur)
    if png and bot.send_photo(png, caption, name="grafik-" + iso):
        state.setdefault("pic_time", {})[iso] = bot.now().isoformat()
    else:
        bot.send(caption)
    state.setdefault("pic_sent", {})[iso] = ivs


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

def _truthy(v):
    if v is True:
        return True
    if isinstance(v, (int, float)) and not isinstance(v, bool):
        return v == 1
    return isinstance(v, str) and v.strip().lower() in ("1", "true", "yes")


def emergency_flags(res, regions, region_id):
    """(екстрені в області, екстрені в черзі) - з будь-якого місця, де сайт це позначає.
    Сайт уже раз змінював формат: спершу is_emergency у списку областей,
    з грудня 2026 - region_emergency у відповіді пошуку."""
    region = queue = False
    if isinstance(res, dict):
        for k, v in res.items():
            kl = str(k).lower()
            if kl == "address_status":
                continue                                   # аварія за адресою - окремо
            if "emergency" in kl and _truthy(v):
                if "queue" in kl:
                    queue = True
                else:
                    region = True
            if isinstance(v, str) and "emergency" in v.lower() and kl in ("status", "queue_status",
                                                                          "region_status"):
                if "region" in v.lower():
                    region = True
                else:
                    queue = True
        reg = res.get("region")
        if isinstance(reg, dict) and any("emergency" in str(k).lower() and _truthy(v)
                                         for k, v in reg.items()):
            region = True
    for r in regions or []:
        if isinstance(r, dict) and r.get("id") == region_id and any(
                "emergency" in str(k).lower() and _truthy(v) for k, v in r.items()):
            region = True
    return region, queue


def parse_result(res, region_emergency, today, queue_emergency=False):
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
    elif queue_emergency or res.get("queue_status") == "queue_emergency" \
            or res.get("status") == "queue_emergency":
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
        "api_keys": sorted(str(k) for k in res.keys())[:30],   # щоб помітити зміни формату сайту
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

    region_emergency, queue_emergency = emergency_flags(res, regions, addr["region_id"])
    try:
        cur = parse_result(res, region_emergency, now.date(), queue_emergency)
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
        if not new_sched:
            lines.append("\nГрафіка на сьогодні й завтра для цієї адреси поки немає.")
        if cur["rem_only"]:
            lines.append("\nℹ️ Цю адресу обслуговує інший оператор (РЕМ). "
                         "Перевірте графік на його сайті.")
        if cur["address"]:
            lines.append("\n" + address_msg(cur["address"]))
        bot.send("\n".join(lines))
        for d in sorted(new_sched):
            send_day(bot, d, new_sched[d], day_text("📅 %s:" % fmt_day(d), new_sched[d]), cur, state)
    else:
        old_sched = {d: v for d, v in (prev.get("schedule") or {}).items() if d >= today}
        if prev.get("mode") != cur["mode"]:
            if cur["mode"] == "region_emergency":
                bot.send("🚨 В області введено екстрені відключення (вказівка «Укренерго»). "
                         "Графіки зараз не діють, сповіщення за графіком призупинено.", loud=True)
            elif cur["mode"] == "queue_emergency":
                bot.send("🚨 Графік вашої черги зараз не діє через екстрене відключення. "
                         "Сповіщення за графіком призупинено.", loud=True)
            else:
                parts = ["✅ Екстрені відключення скасовано, знову діє графік."]
                parts += ["📅 %s:\n%s" % (fmt_day(d), fmt_ivs(new_sched[d])) for d in sorted(new_sched)]
                bot.send("\n\n".join(parts), loud=True)
        if prev.get("queues") != cur["queues"] and cur["queues"]:
            bot.send("ℹ️ Змінилася черга для вашої адреси: %s → %s"
                     % (", ".join(prev.get("queues") or []) or "—", ", ".join(cur["queues"])))
        if prev.get("address") != cur["address"]:
            if cur["address"]:
                bot.send(address_msg(cur["address"]), loud=cur["address"]["status"] == "address_emergency")
            elif (prev.get("address") or {}).get("status") == "address_emergency":
                bot.send("✅ Аварійне відключення за вашою адресою завершено (за даними сайту).")
        for d in sorted(set(old_sched) | set(new_sched)):
            if d not in old_sched:
                send_day(bot, d, new_sched[d],
                         day_text("📅 Графік на %s:" % fmt_day(d), new_sched[d]), cur, state)
            elif d not in new_sched:
                bot.send("⚠️ Графік на %s прибрали з сайту. Сповіщення за ним вимкнено, "
                         "перевірте вручну:\n%s" % (fmt_day(d), SITE_URL))
            elif old_sched[d] != new_sched[d]:
                send_day(bot, d, new_sched[d], "⚠️ Графік на %s ЗМІНЕНО\n\nБуло:\n%s\n\nСтало:\n%s"
                         % (fmt_day(d), fmt_ivs(old_sched[d]), fmt_ivs(new_sched[d])), cur, state)

    # картинка для кожного дня один раз, зокрема для днів, відомих ще до появи інфографіки
    # (з сьогодні, а якщо вже вечір - із завтра)
    if "pic_since" not in state:
        state["pic_since"] = (now.date() + timedelta(days=1 if now.hour >= 18 else 0)).isoformat()
    pics = state.setdefault("pic_sent", {})
    for d in sorted(new_sched):
        if d < state["pic_since"] or pics.get(d) == new_sched[d]:
            continue
        png = _render_safe(d, new_sched[d], cur)
        if png:
            if not bot.send_photo(png, day_text("📅 Графік на %s:" % fmt_day(d), new_sched[d]),
                                  name="grafik-" + d):
                continue        # Telegram не прийняв - спробуємо наступного запуску
            state.setdefault("pic_time", {})[d] = bot.now().isoformat()
        pics[d] = new_sched[d]
    yday_iso = (now.date() - timedelta(days=1)).isoformat()
    state["pic_sent"] = {d: v for d, v in pics.items() if d >= yday_iso}
    state["pic_time"] = {d: v for d, v in (state.get("pic_time") or {}).items() if d >= yday_iso}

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
        if (e - s >= timedelta(hours=CHARGE_MIN_HOURS) and key("charge", s) not in sent and now < s):
            t = s - timedelta(minutes=CHARGE_LEAD_MIN)
            if i > 0:
                t = max(t, ivs[i - 1][1])      # не раніше, ніж світло з'явиться
            ev.append((t, "charge", (s, e), nxt))
        if key("warn", s) not in sent and now < s:
            ev.append((s - timedelta(minutes=WARN_MINUTES), "warn", (s, e), nxt))
        if key("off", s) not in sent and now < e:
            ev.append((s, "off", (s, e), nxt))
        if key("on", e) not in sent and now < e + ON_GRACE:
            ev.append((e, "on", (s, e), nxt))
    order = {"on": 0, "charge": 1, "warn": 2, "off": 3}
    return sorted(ev, key=lambda x: (x[0], order[x[1]]))


def fire(state, bot, now, kind, iv, nxt):
    s, e = iv
    if kind == "warn":
        left = max(1, math.ceil((s - now).total_seconds() / 60))
        bot.send("⏳ До відключення залишилось %d хв!\nВимкнуть %s, увімкнуть %s."
                 % (left, fmt_dt(s, now), fmt_dt(e, now, end=True)), loud=True)
        state.setdefault("sent", []).append(key("warn", s))
    elif kind == "charge":
        bot.send("🔋 Попереду довге відключення: %s без світла, %s до %s.\n"
                 "Зарядіть телефони, павербанки й ліхтарики."
                 % (fmt_td(e - s), fmt_dt(s, now).replace("о ", "з ", 1),
                    fmt_dt(e, now, end=True).replace("о ", "", 1)))
        state.setdefault("sent", []).append(key("charge", s))
    elif kind == "off":
        bot.send("🔴 Відключення за графіком з %s.\nСвітло увімкнуть %s."
                 % (s.strftime("%H:%M"), fmt_dt(e, now, end=True)))
        state.setdefault("sent", []).extend([key("off", s), key("warn", s)])
    else:
        hhmm = "24:00" if (e.hour, e.minute) == (0, 0) else e.strftime("%H:%M")
        if nxt:
            window = nxt[0] - e
            tail = "Наступне відключення %s." % fmt_dt(nxt[0], now)
            if window >= timedelta(hours=WASH_MIN_HOURS):
                tail += "\n🧺 Світло буде %s — вистачить на прання, бойлер і зарядку." % fmt_td(window)
            else:
                tail += "\n⚡ Світло лише на %s — довге прання краще не запускати." % fmt_td(window)
        else:
            tail = "Наступних відключень у графіку поки немає."
        bot.send("🟢 Світло мають увімкнути (%s).\n%s" % (hhmm, tail))
        state.setdefault("sent", []).append(key("on", e))


# ---------- офіційні новини (публічні Telegram-канали) ----------

NEWS_RE = re.compile(r"екстрен|аварійн\w*\s+відключ|ГАВ\b|графік\w*\s+(?:наразі\s+|зараз\s+)?не\s+"
                     r"(?:діють|працюють|застосов)|поверта\w*[^.]{0,40}графік|графік\w*[^.]{0,30}поверта",
                     re.I)


class _TgPage(HTMLParser):
    """Пости з публічної сторінки t.me/s/<канал>: номер, час, текст."""

    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.posts, self.cur, self.depth, self.text_depth, self.buf = {}, None, 0, None, []

    def handle_starttag(self, tag, attrs):
        a = dict(attrs)
        cls = a.get("class") or ""
        if tag == "div":
            self.depth += 1
            if a.get("data-post") and "tgme_widget_message" in cls:
                try:
                    self.cur = int(a["data-post"].rsplit("/", 1)[1])
                except ValueError:
                    self.cur = None
                if self.cur is not None:
                    self.posts.setdefault(self.cur, {"text": "", "time": None})
            elif self.cur is not None and "tgme_widget_message_text" in cls and self.text_depth is None:
                self.text_depth, self.buf = self.depth, []
        elif tag == "br" and self.text_depth is not None:
            self.buf.append("\n")
        elif tag == "time" and self.cur is not None and a.get("datetime"):
            if not self.posts[self.cur]["time"]:
                self.posts[self.cur]["time"] = a["datetime"]

    def handle_endtag(self, tag):
        if tag == "div":
            if self.text_depth is not None and self.depth == self.text_depth:
                self.posts[self.cur]["text"] = "".join(self.buf).strip()   # останній блок тексту - сам пост
                self.text_depth = None
            self.depth -= 1

    def handle_data(self, data):
        if self.text_depth is not None:
            self.buf.append(data)


def fetch_channel(channel):
    if NEWS_FIXTURE:
        with open(NEWS_FIXTURE, encoding="utf-8") as f:
            html = f.read()
    else:
        req = urllib.request.Request("https://t.me/s/" + urllib.parse.quote(channel), headers={
            "User-Agent": "Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36 Chrome/126.0 Safari/537.36",
            "Accept-Language": "uk,en;q=0.8"})
        with urllib.request.urlopen(req, timeout=30) as r:
            host = (urllib.parse.urlsplit(r.geturl()).hostname or "").lower()
            if host != "t.me":
                raise RuntimeError("неочікуване перенаправлення")
            html = r.read(MAX_RESPONSE_BYTES).decode("utf-8", errors="replace")
    p = _TgPage()
    p.feed(html)
    return p.posts


def news_relevant(text):
    words = [w.strip().lower() for w in NEWS_REGION_WORDS.split(",") if w.strip()]
    low = text.lower()
    return bool(text) and any(w in low for w in words) and bool(NEWS_RE.search(text))


def check_news(state, bot, now):
    """Пересилає з офіційних каналів пости про екстрені відключення у вашому регіоні."""
    if NEWS_CHANNELS.lower() in ("off", "0", "no", ""):
        return
    seen = state.setdefault("news_last", {})
    for channel in [c.strip().lstrip("@") for c in NEWS_CHANNELS.split(",") if c.strip()]:
        if not re.match(r"^[A-Za-z0-9_]{4,64}$", channel):
            continue
        try:
            posts = fetch_channel(channel)
        except Exception as e:  # noqa - новини не повинні ламати основне
            print("Канал %s недоступний: %s" % (channel, safe(e, 80)), flush=True)
            continue
        if not posts:
            continue
        last = seen.get(channel)
        if last is None:
            # перший запуск: не засипаємо старими постами, беремо лише свіжі (за 6 год)
            fresh = []
            for pid, p in posts.items():
                try:
                    t = datetime.fromisoformat(p["time"].replace("Z", "+00:00")) if p["time"] else None
                except ValueError:
                    t = None
                if t and now - t <= timedelta(hours=6):
                    fresh.append(pid)
            new_ids = sorted(fresh)
        else:
            new_ids = sorted(pid for pid in posts if pid > last)
        for pid in new_ids:
            text = posts[pid]["text"]
            if not news_relevant(text):
                continue
            body = "\n".join(safe(line, 400) for line in text.splitlines() if line.strip())
            if len(body) > 900:
                body = body[:900].rsplit(" ", 1)[0] + "…"
            bot.send("📢 Офіційно (t.me/%s):\n\n%s\n\nДжерело: https://t.me/%s/%d\n\n"
                     "ℹ️ Ваш графік — від Укрзалізниці. Під час екстрених відключень він може не діяти, "
                     "зважайте на фактичну ситуацію." % (channel, body, channel, pid), loud=True)
        seen[channel] = max(posts)


def evening_announce(state, bot, now):
    """Щовечора: картинка й підсумок на завтра (якщо його щойно не надсилали)."""
    at = announce_minutes()
    cur = state.get("parsed")
    if at is None or cur is None or not state.get("active", True):
        return
    if now.hour * 60 + now.minute < at:
        return
    tmr = (now.date() + timedelta(days=1)).isoformat()
    if state.get("announced") == tmr:
        return
    sched = (state.get("schedule") or {}).get(tmr)
    if sched is None:
        if now.hour * 60 + now.minute >= at + 60 and state.get("announce_missing") != tmr:
            bot.send("🌙 Графіка на завтра (%s) ще немає. Надішлю, щойно з'явиться." % fmt_day(tmr))
            state["announce_missing"] = tmr
        return
    state["announced"] = tmr
    sent_at = (state.get("pic_time") or {}).get(tmr)
    if not sent_at and (state.get("pic_sent") or {}).get(tmr) == sched:
        return                      # графік на завтра вже надсилали (час не відомий) - не дублюємо
    evening = datetime.combine(now.date(), datetime.min.time(), TZ) + timedelta(minutes=at - 180)
    if sent_at:
        try:
            if datetime.fromisoformat(sent_at) >= evening:
                return              # картинку на завтра надіслали цього вечора - не дублюємо
        except ValueError:
            pass
    d = date.fromisoformat(tmr)
    send_day(bot, tmr, sched, day_text("🌙 Завтра, %s (%s):" % (fmt_day(tmr), WEEKDAYS_UA[d.weekday()]),
                                       sched), cur, state)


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
    bot.now = clock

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
        check_news(state, bot, started)
        evening_announce(state, bot, started)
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
