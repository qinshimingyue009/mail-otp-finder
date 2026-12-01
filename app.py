#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
邮箱验证码查询台 (Mail OTP Finder)
=================================
场景：招聘批量认证。公司固定邮箱收到含候选人姓名的验证码邮件，
      招聘人员输入姓名 → 立刻取出对应的验证码。

特性：
  - 纯标准库，零第三方依赖
  - 只监听 127.0.0.1，不对外暴露
  - 腾讯企业邮 / QQ 邮箱适配（自动发 IMAP ID 命令，规避 Unsafe Login）
  - 姓名匹配 + 验证码抽取（4-8 位数字，按关键词邻近度打分）
  - 未收到时自动轮询等待（前端每 3 秒查一次）
  - 批量查询：一次贴多个姓名，出表格

用法：
  python3 app.py                    # 启动网页版（默认 8765 端口）
  python3 app.py --port 9000        # 指定端口
  python3 app.py --name 张三        # 命令行模式，直接输出验证码
  python3 app.py --selftest         # 跑提取器自检
"""

import argparse
import base64
import email
import hashlib
import hmac
import html as html_mod
import imaplib
import json
import os
import re
import ssl
import sys
import threading
import time
import webbrowser
from datetime import datetime, timedelta, timezone
from email.header import decode_header, make_header
from email.utils import parsedate_to_datetime
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import urlparse

BASE_DIR = os.path.dirname(os.path.abspath(__file__))
CONFIG_PATH = os.environ.get("OTP_CONFIG") or os.path.join(BASE_DIR, "config.json")


def _load_env_file():
    """读取同目录 otp.env（KEY=VALUE，# 开头为注释），不覆盖已有环境变量。
    放在文件里比写在启动命令里安全：不会进 shell 历史，也不会出现在 ps 的进程参数中。"""
    path = os.path.join(BASE_DIR, "otp.env")
    if not os.path.exists(path):
        return
    try:
        with open(path, "r", encoding="utf-8") as f:
            for line in f:
                line = line.strip()
                if not line or line.startswith("#") or "=" not in line:
                    continue
                k, v = line.split("=", 1)
                k = k.strip()
                v = v.strip().strip('"').strip("'")
                if k and k not in os.environ:
                    os.environ[k] = v
    except Exception:
        pass


_load_env_file()

# ---------------------------------------------------------------- 云端模式配置

# 访问口令：留空 = 本机模式（不登录）；部署到公网必须设置
ACCESS_PASS = (os.environ.get("OTP_PASS") or "").strip()
SESSION_HOURS = int(os.environ.get("OTP_SESSION_HOURS") or "12")
COOKIE_NAME = "otp_sess"
# 会话签名密钥，不设则由口令派生（口令不变则已发会话不失效）
ACCESS_SECRET = (os.environ.get("OTP_SECRET") or "").strip() or \
    hashlib.sha256(("otp-finder|" + ACCESS_PASS).encode()).hexdigest()

# 登录失败限流：同一 IP 10 分钟内最多 8 次
LOGIN_MAX_FAIL = 8
LOGIN_WINDOW = 600
_login_fails = {}
_login_lock = threading.Lock()

# ---------------------------------------------------------------- 常量

# IMAP 服务器自动预填
IMAP_GUESS = {
    "exmail.qq.com":       ("imap.exmail.qq.com", 993),
    "qq.com":              ("imap.qq.com", 993),
    "foxmail.com":         ("imap.qq.com", 993),
    "163.com":             ("imap.163.com", 993),
    "126.com":             ("imap.126.com", 993),
    "yeah.net":            ("imap.yeah.net", 993),
    "aliyun.com":          ("imap.aliyun.com", 993),
    "sina.com":            ("imap.sina.com", 993),
    "gmail.com":           ("imap.gmail.com", 993),
    "outlook.com":         ("outlook.office365.com", 993),
    "hotmail.com":         ("outlook.office365.com", 993),
    "icloud.com":          ("imap.mail.me.com", 993),
}

# 验证码关键词（越靠前权重越高）
CODE_KEYWORDS = [
    "验证码", "校验码", "动态码", "确认码", "激活码", "安全码", "验证代码",
    "认证码", "校验口令", "动态密码", "一次性密码", "短信验证码", "邮箱验证码",
    "verification code", "verify code", "security code", "one-time code",
    "one-time password", "login code", "access code", "passcode", "otp", "code",
]

# 低于这个分的候选不自动采用（避免把正文里随便一串数字当验证码）
MIN_SCORE = 35

# 数字前面出现这些词，说明它是编号而不是验证码，直接排除
BAD_PREFIX = [
    "号", "会议", "工位", "座位", "房间", "楼层", "订单", "快递", "运单", "电话",
    "手机", "身份证", "编号", "邮编", "卡号", "金额", "价格", "学号", "工号", "序号",
]

# 数字后面紧跟这些词，同样说明它是编号/房间号
BAD_SUFFIX = ["号", "会议", "室", "楼", "层", "元", "座", "排"]

# 需要先涂白、不能当验证码的数字（等长空格替换，保留位置）
# 顺序要紧：必须先吃掉长数字（身份证 18 位 / 订单号），
# 否则「手机号」规则会从长数字中间切走 10 位，留下一段 6 位残片冒充验证码。
MASK_PATTERNS = [
    r"(?<!\d)\d{15,}(?!\d)",                    # 身份证 / 长订单号 / 物流单号
    r"(?<!\d)\d{4}[\s-]?\d{4}[\s-]?\d{4}[\s-]?\d{4}(?!\d)",  # 卡号（含空格分组）
    r"(?<!\d)1[3-9]\d{9}(?!\d)",                # 手机号
    r"\d{4}[-/年.]\d{1,2}[-/月.]\d{1,2}日?",    # 日期
    r"(?<!\d)\d{1,3}(?:\.\d{1,3}){3}(?!\d)",    # IP
]
MASK_RE = [re.compile(p) for p in MASK_PATTERNS]

# 4-8 位纯数字候选（前后不能再粘着字母数字）
CODE_RE = re.compile(r"(?<![0-9A-Za-z])(\d{4,8})(?![0-9A-Za-z])")

# 分数基准：6 位最可信
LEN_SCORE = {6: 32, 5: 26, 7: 24, 4: 16, 8: 14}


# ---------------------------------------------------------------- 文本处理

def imap_utf7_decode(s):
    """把 IMAP 的 modified UTF-7 文件夹名解码成可读中文"""
    out, i = [], 0
    while i < len(s):
        c = s[i]
        if c != "&":
            out.append(c)
            i += 1
            continue
        j = s.find("-", i)
        if j == -1:
            out.append(s[i:])
            break
        if j == i + 1:
            out.append("&")
            i = j + 1
            continue
        b64 = s[i + 1:j].replace(",", "/")
        b64 += "=" * ((4 - len(b64) % 4) % 4)
        try:
            out.append(base64.b64decode(b64).decode("utf-16-be"))
        except Exception:
            out.append(s[i:j + 1])
        i = j + 1
    return "".join(out)


def imap_quote(name):
    if re.search(r'[\s"(){}%*\\]', name):
        return '"%s"' % name.replace("\\", "\\\\").replace('"', '\\"')
    return name


def norm_space(s):
    return re.sub(r"[\s\u3000\xa0]+", "", s or "").lower()


def strip_html(h):
    h = re.sub(r"(?is)<(script|style)[^>]*>.*?</\1>", " ", h)
    h = re.sub(r"(?s)<[^>]+>", " ", h)
    h = html_mod.unescape(h)
    h = re.sub(r"[ \t\u3000\xa0]+", " ", h)
    return h


def header_str(v):
    if not v:
        return ""
    try:
        return str(make_header(decode_header(v)))
    except Exception:
        return str(v)


def mail_body(msg):
    plain, rich = [], []
    for part in msg.walk():
        if part.get_content_maintype() == "multipart":
            continue
        ctype = part.get_content_type()
        if ctype not in ("text/plain", "text/html"):
            continue
        try:
            payload = part.get_payload(decode=True)
            if payload is None:
                continue
            charset = part.get_content_charset() or "utf-8"
            text = payload.decode(charset, "replace")
        except Exception:
            continue
        (plain if ctype == "text/plain" else rich).append(text)
    if plain:
        return "\n".join(plain)
    return strip_html("\n".join(rich))


def mask_noise(text):
    t = text
    for rx in MASK_RE:
        t = rx.sub(lambda m: " " * len(m.group(0)), t)
    return t


def extract_codes(text, name_pos=-1):
    """从邮件正文里抽验证码，返回按可信度排序的 [{'code','score'}]"""
    if not text:
        return []
    masked = mask_noise(text)
    lower = masked.lower()

    # 所有关键词出现位置
    kw_pos = []
    for kw in CODE_KEYWORDS:
        start = 0
        while True:
            p = lower.find(kw, start)
            if p == -1:
                break
            kw_pos.append(p)
            start = p + len(kw)
            if len(kw_pos) > 200:
                break

    scored = {}
    for m in CODE_RE.finditer(masked):
        code = m.group(1)
        pos = m.start()
        # 负向排除：紧跟在「号 / 会议 / 工位 / 订单 …」后面的数字不是验证码
        prev_txt = masked[max(0, pos - 8):pos]
        if any(b in prev_txt for b in BAD_PREFIX):
            continue
        # 后面紧跟「会议室 / 号 / 楼 / 元」的也不是验证码
        next_txt = masked[pos + len(code): pos + len(code) + 5]
        if any(b in next_txt for b in BAD_SUFFIX):
            continue
        score = LEN_SCORE.get(len(code), 10)

        if kw_pos:
            dist = min(abs(pos - p) for p in kw_pos)
            if dist <= 20:
                score += 40
            elif dist <= 60:
                score += 28
            elif dist <= 150:
                score += 14
            elif dist <= 400:
                score += 4
        else:
            # 全篇没有关键词，退回「靠前 + 6 位」的弱启发
            score -= 10

        if pos < 600:
            score += 5
        # 同一封邮件里可能同时含多个姓名（批量发信），离姓名越近越可能是他的码
        if name_pos >= 0 and pos >= name_pos:
            gap = pos - name_pos
            if gap <= 200:
                score += 15
            elif gap <= 400:
                score += 6

        prev = scored.get(code)
        if prev is None or score > prev:
            scored[code] = score

    out = [{"code": c, "score": s, "kw": bool(kw_pos)} for c, s in scored.items()]
    out.sort(key=lambda x: -x["score"])
    return out


# ---------------------------------------------------------------- 邮件读取

class ConfigError(Exception):
    def __init__(self, msg, tried=None):
        super().__init__(msg)
        self.tried = tried or []


class AuthError(Exception):
    pass


def candidate_hosts(user, manual_host="", port=993):
    """推断 IMAP 服务器。

    关键：自有域名（wf-geo.com 这类）通常只把 MX 指向腾讯企业邮，
    本域并没有 imap.* 子域，填 imap.你的域名 一定握手失败。
    所以自有域名先按腾讯企业邮猜。
    """
    manual_host = (manual_host or "").strip()
    if manual_host:
        return [(manual_host, int(port or 993))]
    domain = (user.split("@")[-1] if "@" in (user or "") else "").lower().strip()
    if not domain:
        return []
    cands = []
    if domain in IMAP_GUESS:
        cands.append(IMAP_GUESS[domain])
        cands.append(("imap." + domain, 993))
    else:
        cands.append(("imap.exmail.qq.com", 993))   # 腾讯企业邮（国内自有域名最常见）
        cands.append(("imap." + domain, 993))
        cands.append(("mail." + domain, 993))
        cands.append((domain, 993))
    seen, out = set(), []
    for h, p in cands:
        if (h, p) not in seen:
            seen.add((h, p))
            out.append((h, p))
    return out


AUTH_HINTS = ("auth", "login", "credential", "password", "denied",
              "无效", "失败", "错误", "invalid", "username")


def is_auth_error(msg):
    low = (msg or "").lower()
    return any(h in low for h in AUTH_HINTS)


def human_err(e):
    """把底层异常翻译成人话"""
    s = (decode_err(e) or "").lower()
    name = type(e).__name__.lower()
    if isinstance(e, ssl.SSLError) or "eof occurred" in s or "wrong version" in s:
        return "这个地址不提供 IMAP 服务"
    if "timed out" in s or "timeout" in name:
        return "连接超时"
    if "refused" in s:
        return "端口未开放"
    if "name or service not known" in s or "nodename" in s or "getaddrinfo" in s:
        return "域名解析不到"
    if "certificate" in s:
        return "证书校验失败"
    return (decode_err(e) or type(e).__name__)[:60]


def probe_connect(user, pwd, manual_host="", port=993):
    """依次试候选服务器，返回 (连接, host, port, 尝试记录)"""
    hosts = candidate_hosts(user, manual_host, port)
    if not hosts:
        raise ConfigError("邮箱地址格式不对")
    tried = []
    for host, p in hosts:
        try:
            try:
                m = imaplib.IMAP4_SSL(host, p, timeout=12)
            except TypeError:
                m = imaplib.IMAP4_SSL(host, p)
        except Exception as e:
            tried.append({"host": host, "port": p, "err": human_err(e)})
            continue
        try:
            m.login(user, pwd)
        except imaplib.IMAP4.error as e:
            msg = decode_err(e)
            try:
                m.shutdown()
            except Exception:
                pass
            if is_auth_error(msg):
                raise AuthError(msg)     # 服务器找对了，是密码问题，别再换地址瞎试
            tried.append({"host": host, "port": p, "err": msg[:80]})
            continue
        except Exception as e:
            tried.append({"host": host, "port": p, "err": human_err(e)})
            continue
        MailReader._send_id(m)           # 腾讯企业邮 / 163 必需，否则后续 SELECT 报错
        return m, host, p, tried

    raise ConfigError("所有候选服务器都连不上", tried)


class MailReader:
    """保持一条 IMAP 长连接，带解析缓存（轮询时几乎零开销）"""

    def __init__(self, cfg):
        self.cfg = cfg or {}
        self.lock = threading.RLock()
        self.cache = {}          # (folder, uid) -> parsed
        self._imap = None
        self._folder_map = {}    # 可读名 -> 原始名

    # -- 连接
    def _connect(self):
        host = (self.cfg.get("host") or "").strip()
        user = (self.cfg.get("user") or "").strip()
        pwd = self.cfg.get("password") or ""
        port = int(self.cfg.get("port") or 993)
        if not (host and user and pwd):
            raise ConfigError("邮箱信息未配置完整")

        try:
            m = imaplib.IMAP4_SSL(host, port, timeout=25)
        except TypeError:
            m = imaplib.IMAP4_SSL(host, port)
        m.login(user, pwd)
        self._send_id(m)
        self._imap = m
        self.cache.clear()
        self._folder_map = {}

    @staticmethod
    def _send_id(m):
        """腾讯企业邮 / 163 必需的 ID 命令，否则 SELECT 报 Unsafe Login"""
        for args in ('("name" "MailOTPFinder" "version" "1.0" "vendor" "local")',):
            try:
                m.xatom("ID", args)
            except Exception:
                pass

    def _ensure(self):
        if self._imap is None:
            self._connect()
            return
        try:
            self._imap.noop()
        except Exception:
            try:
                self._imap.shutdown()
            except Exception:
                pass
            self._imap = None
            self._connect()

    def reset(self):
        with self.lock:
            try:
                if self._imap:
                    self._imap.logout()
            except Exception:
                pass
            self._imap = None
            self.cache.clear()

    # -- 文件夹
    def list_folders(self, refresh=False):
        with self.lock:
            self._ensure()
            if self._folder_map and not refresh:
                return list(self._folder_map.keys())
            try:
                typ, data = self._imap.list()
            except Exception:
                return []
            fmap = {}
            for line in data or []:
                if isinstance(line, bytes):
                    line = line.decode("utf-8", "replace")
                m = re.match(r'\((?P<flags>[^)]*)\)\s+"(?P<delim>[^"]*)"\s+(?P<name>.+)$', line)
                if not m:
                    continue
                raw = m.group("name").strip()
                if raw.startswith('"') and raw.endswith('"'):
                    raw = raw[1:-1]
                readable = imap_utf7_decode(raw)
                fmap[readable] = raw
            self._folder_map = fmap
            return list(fmap.keys())

    def _raw_folder(self, name):
        if not self._folder_map:
            try:
                self.list_folders()
            except Exception:
                pass
        if name in self._folder_map:
            return self._folder_map[name]
        for readable, raw in self._folder_map.items():
            if readable.lower() == name.lower():
                return raw
        return name

    # -- 拉取
    def fetch_recent(self, minutes=30, limit=80):
        with self.lock:
            self._ensure()
            folders = self.cfg.get("folders") or ["INBOX"]
            if isinstance(folders, str):
                folders = [f.strip() for f in folders.split(",") if f.strip()]
            since = (datetime.now() - timedelta(days=2)).strftime("%d-%b-%Y")
            cutoff = datetime.now(timezone.utc) - timedelta(minutes=max(1, minutes))

            mails = []
            for folder in folders:
                try:
                    self._imap.select(imap_quote(self._raw_folder(folder)), readonly=True)
                except Exception:
                    continue
                try:
                    typ, data = self._imap.uid("search", None, "SINCE", since)
                except Exception:
                    continue
                if typ != "OK" or not data or not data[0]:
                    continue
                uids = data[0].split()[-limit:]

                for uid in uids:
                    key = (folder, uid)
                    cached = self.cache.get(key)
                    if cached is not None:
                        mails.append(cached)
                        continue
                    try:
                        typ, d = self._imap.uid(
                            "fetch", uid, "(INTERNALDATE BODY.PEEK[])")
                    except Exception:
                        continue
                    if typ != "OK" or not d or d[0] is None:
                        continue
                    try:
                        meta = d[0][0].decode("utf-8", "replace")
                        raw = d[0][1]
                    except Exception:
                        continue
                    parsed = self._parse(raw, meta, folder)
                    if parsed:
                        self.cache[key] = parsed
                        mails.append(parsed)

            # 只留时间窗口内的，最新在前
            fresh = [m for m in mails if m["date"] is not None and m["date"] >= cutoff]
            fresh.sort(key=lambda m: m["date"], reverse=True)

            # 缓存别无限涨
            if len(self.cache) > 1200:
                self.cache.clear()
            return fresh

    @staticmethod
    def _parse(raw, meta, folder):
        try:
            msg = email.message_from_bytes(raw)
        except Exception:
            return None
        dt = None
        try:
            dt = parsedate_to_datetime(msg.get("Date"))
        except Exception:
            dt = None
        if dt is None:
            m = re.search(r'INTERNALDATE "([^"]+)"', meta or "")
            if m:
                try:
                    dt = parsedate_to_datetime(m.group(1))
                except Exception:
                    dt = None
        if dt is None:
            return None
        if dt.tzinfo is None:
            dt = dt.replace(tzinfo=timezone.utc)
        return {
            "folder": folder,
            "subject": header_str(msg.get("Subject")),
            "sender": header_str(msg.get("From")),
            "date": dt,
            "body": mail_body(msg),
        }


# ---------------------------------------------------------------- 查询逻辑

def find_name_pos(text, name):
    """返回姓名在文本中的位置，-1 表示能匹配但定位不到，-2 表示没有"""
    n = (name or "").strip()
    if not n:
        return -2
    pos = text.find(n)
    if pos >= 0:
        return pos
    if norm_space(n) and norm_space(n) in norm_space(text):
        return -1
    return -2


def query_names(reader, names, minutes=30):
    mails = reader.fetch_recent(minutes=minutes)
    results = []
    for name in names:
        name = (name or "").strip()
        if not name:
            continue
        hits = []
        for m in mails:
            haystack = m["subject"] + "\n" + m["body"]
            pos = find_name_pos(haystack, name)
            if pos == -2:
                continue
            hits.append((m, pos))
        if not hits:
            results.append({
                "name": name, "found": False, "code": None,
                "reason": "近 %d 分钟没有含该姓名的邮件" % minutes,
                "mails": [],
            })
            continue

        best = None          # (code, mail, codes, confidence)
        mail_briefs = []
        for m, pos in hits[:5]:
            codes = extract_codes(m["subject"] + "\n" + m["body"], pos)
            snippet = re.sub(r"\s+", " ", m["body"]).strip()[:160]
            mail_briefs.append({
                "subject": m["subject"],
                "sender": m["sender"],
                "date": m["date"].isoformat(),
                "codes": [c["code"] for c in codes[:3]],
                "snippet": snippet,
            })
            # 第一档：命中了验证码关键词且分数够高 —— 直接采用
            if codes and best is None and codes[0]["kw"] and codes[0]["score"] >= MIN_SCORE:
                best = (codes[0]["code"], m, codes, "high")

        # 第二档：邮件里根本没写"验证码"字样（现实中的模板很常见），
        # 此时只要「只有一封邮件命中姓名 + 其中只有一个候选数字」就采用，但标记为待核对
        if best is None:
            pool = [(hits[i][0], mb["codes"]) for i, mb in enumerate(mail_briefs) if mb["codes"]]
            if len(pool) == 1 and len(pool[0][1]) == 1:
                m = pool[0][0]
                hay = m["subject"] + "\n" + m["body"]
                codes = extract_codes(hay, find_name_pos(hay, name))
                if codes:
                    best = (codes[0]["code"], m, codes, "low")

        if best is None:
            has_low = any(mb["codes"] for mb in mail_briefs)
            reason = ("找到 %d 封含该姓名的邮件，但里面的数字可信度不足，请人工核对下方候选"
                      % len(hits)) if has_low else \
                     ("找到 %d 封含该姓名的邮件，但没识别出验证码" % len(hits))
            results.append({
                "name": name, "found": False, "code": None,
                "reason": reason,
                "mails": mail_briefs,
            })
        else:
            code, m, codes, conf = best
            results.append({
                "name": name, "found": True, "code": code,
                "subject": m["subject"], "sender": m["sender"],
                "date": m["date"].isoformat(),
                "candidates": [c["code"] for c in codes[:5]],
                "mails": mail_briefs,
                "confidence": conf,
                "reason": "",
            })
    return results


# ---------------------------------------------------------------- 配置

def load_config():
    if not os.path.exists(CONFIG_PATH):
        return {}
    try:
        with open(CONFIG_PATH, "r", encoding="utf-8") as f:
            return json.load(f)
    except Exception:
        return {}


def save_config(cfg):
    with open(CONFIG_PATH, "w", encoding="utf-8") as f:
        json.dump(cfg, f, ensure_ascii=False, indent=2)
    try:
        os.chmod(CONFIG_PATH, 0o600)
    except Exception:
        pass


def guess_server(address):
    domain = (address or "").split("@")[-1].lower().strip()
    if domain in IMAP_GUESS:
        return IMAP_GUESS[domain]
    if domain:
        return ("imap." + domain, 993)
    return ("", 993)


# ---------------------------------------------------------------- 访问口令

def _sign(exp):
    return hmac.new(ACCESS_SECRET.encode(), str(exp).encode(), hashlib.sha256).hexdigest()


def make_session():
    exp = int(time.time()) + SESSION_HOURS * 3600
    return "%d.%s" % (exp, _sign(exp))


def check_session(val):
    try:
        exp_s, sig = (val or "").split(".", 1)
        exp = int(exp_s)
    except Exception:
        return False
    if exp < int(time.time()):
        return False
    return hmac.compare_digest(sig, _sign(exp))


LOGIN_PAGE = """<!DOCTYPE html>
<html lang="zh-CN"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>验证码查询台 · 登录</title>
<style>
  *{box-sizing:border-box}
  body{margin:0;min-height:100vh;display:flex;align-items:center;justify-content:center;
    background:#f6f7f9;font-family:-apple-system,BlinkMacSystemFont,"PingFang SC",
    "Helvetica Neue",Arial,sans-serif;color:#111827;padding:20px}
  .box{width:100%;max-width:360px;background:#fff;border-radius:16px;padding:32px 28px;
    box-shadow:0 1px 3px rgba(16,24,40,.06),0 12px 32px -12px rgba(16,24,40,.14)}
  h1{font-size:19px;margin:0 0 6px;letter-spacing:-.3px}
  p{font-size:13px;color:#9ca3af;margin:0 0 22px}
  input{width:100%;padding:13px 14px;border:1px solid #d1d5db;border-radius:10px;
    font-size:15px;font-family:inherit;outline:none}
  input:focus{border-color:#0f766e;box-shadow:0 0 0 3px rgba(15,118,110,.12)}
  button{width:100%;margin-top:14px;padding:13px;border:0;border-radius:10px;
    background:#0f766e;color:#fff;font-size:15px;font-family:inherit;cursor:pointer}
  button:disabled{opacity:.6;cursor:default}
  .err{margin-top:14px;padding:11px 13px;border-radius:9px;background:#fef2f2;
    color:#b91c1c;font-size:13px;border:1px solid #fecaca;display:none}
</style></head>
<body>
<div class="box">
  <h1>验证码查询台</h1>
  <p>请输入访问口令</p>
  <input type="password" id="pwd" placeholder="访问口令" autocomplete="current-password" autofocus>
  <button id="btn" onclick="go()">进入</button>
  <div class="err" id="err"></div>
</div>
<script>
async function go(){
  const pwd = document.getElementById('pwd').value;
  const btn = document.getElementById('btn'), err = document.getElementById('err');
  if (!pwd){ err.textContent = '请输入口令'; err.style.display = 'block'; return; }
  btn.disabled = true; btn.textContent = '验证中…';
  try{
    const r = await fetch('/api/login', {method:'POST',
      headers:{'Content-Type':'application/json'}, body: JSON.stringify({password: pwd})});
    const d = await r.json();
    if (d.ok){ location.href = '/'; return; }
    err.textContent = d.error || '口令不正确'; err.style.display = 'block';
  }catch(e){ err.textContent = '网络错误，请重试'; err.style.display = 'block'; }
  btn.disabled = false; btn.textContent = '进入';
}
document.getElementById('pwd').addEventListener('keydown', e => { if (e.key === 'Enter') go(); });
</script>
</body></html>"""


# ---------------------------------------------------------------- HTTP 服务

class Handler(BaseHTTPRequestHandler):
    server_version = "MailOTPFinder/1.0"
    reader = None
    cfg = None
    require_login = False

    def log_message(self, fmt, *args):
        pass  # 静音，避免刷屏

    # -- 工具
    def _emit_cookies(self):
        for c in getattr(self, "_pending_cookies", []):
            self.send_header("Set-Cookie", c)
        self._pending_cookies = []

    def _json(self, obj, status=200):
        body = json.dumps(obj, ensure_ascii=False).encode("utf-8")
        self.send_response(status)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Cache-Control", "no-store")
        self._emit_cookies()
        self.end_headers()
        self.wfile.write(body)

    def _html(self, text, status=200):
        body = text.encode("utf-8")
        self.send_response(status)
        self.send_header("Content-Type", "text/html; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Cache-Control", "no-store")
        self._emit_cookies()
        self.end_headers()
        self.wfile.write(body)

    def _body_json(self):
        try:
            n = int(self.headers.get("Content-Length") or 0)
            raw = self.rfile.read(n) if n else b"{}"
            return json.loads(raw.decode("utf-8") or "{}")
        except Exception:
            return {}

    # -- 访问控制
    def _cookie(self, name):
        raw = self.headers.get("Cookie") or ""
        for part in raw.split(";"):
            if "=" in part:
                k, v = part.split("=", 1)
                if k.strip() == name:
                    return v.strip()
        return ""

    def _is_https(self):
        proto = (self.headers.get("X-Forwarded-Proto") or "").split(",")[0].strip().lower()
        return proto == "https" or bool(getattr(self.server, "is_https", False))

    def _authed(self):
        if not self.require_login:
            return True
        return check_session(self._cookie(COOKIE_NAME))

    def _set_session(self, value, max_age):
        parts = ["%s=%s" % (COOKIE_NAME, value), "Path=/", "HttpOnly",
                 "SameSite=Lax", "Max-Age=%d" % max_age]
        if self._is_https():
            parts.append("Secure")
        if not hasattr(self, "_pending_cookies"):
            self._pending_cookies = []
        self._pending_cookies.append("; ".join(parts))

    def _client_ip(self):
        fwd = (self.headers.get("X-Forwarded-For") or "").split(",")[0].strip()
        return fwd or self.client_address[0]

    def _login_blocked(self):
        ip = self._client_ip()
        now = time.time()
        with _login_lock:
            rec = _login_fails.get(ip)
            if not rec:
                return LOGIN_MAX_FAIL
            cnt, first = rec
            if now - first > LOGIN_WINDOW:
                _login_fails.pop(ip, None)
                return LOGIN_MAX_FAIL
            return max(0, LOGIN_MAX_FAIL - cnt)

    def _note_fail(self):
        ip = self._client_ip()
        now = time.time()
        with _login_lock:
            cnt, first = _login_fails.get(ip, (0, now))
            if now - first > LOGIN_WINDOW:
                cnt, first = 0, now
            _login_fails[ip] = (cnt + 1, first)

    # -- 路由
    def do_GET(self):
        path = urlparse(self.path).path
        if path == "/favicon.ico":
            self.send_response(204)
            self.end_headers()
            return
        if path == "/login":
            if self._authed():
                self.send_response(302)
                self.send_header("Location", "/")
                self.end_headers()
            else:
                self._html(LOGIN_PAGE)
            return
        if not self._authed():
            if path.startswith("/api/"):
                self._json({"ok": False, "error": "未登录或登录已过期", "needLogin": True}, 401)
            else:
                self._html(LOGIN_PAGE)
            return
        if path in ("/", "/index.html"):
            self._html(PAGE)
        elif path == "/api/status":
            cfg = self.cfg or {}
            self._json({
                "configured": bool(cfg.get("host") and cfg.get("user") and cfg.get("password")),
                "user": cfg.get("user", ""),
                "host": cfg.get("host", ""),
                "port": cfg.get("port", 993),
                "folders": cfg.get("folders", ["INBOX"]),
                "cloud": self.require_login,
            })
        else:
            self._json({"error": "not found"}, 404)

    def do_POST(self):
        path = urlparse(self.path).path

        if path == "/api/login":
            data = self._body_json()
            left = self._login_blocked()
            if left <= 0:
                self._json({"ok": False, "error": "尝试次数过多，请 10 分钟后再试"}, 429)
                return
            pwd = data.get("password") or ""
            if pwd and hmac.compare_digest(pwd, ACCESS_PASS):
                with _login_lock:
                    _login_fails.pop(self._client_ip(), None)
                self._set_session(make_session(), SESSION_HOURS * 3600)
                self._json({"ok": True})
            else:
                self._note_fail()
                self._json({"ok": False, "error": "口令不正确（还可试 %d 次）" % max(0, left - 1)}, 401)
            return

        if path == "/api/logout":
            self._set_session("", 0)
            self._json({"ok": True})
            return

        if not self._authed():
            self._json({"ok": False, "error": "未登录或登录已过期", "needLogin": True}, 401)
            return

        data = self._body_json()

        if path == "/api/config":
            user = (data.get("user") or "").strip()
            manual_host = (data.get("host") or "").strip()
            port = int(data.get("port") or 993)
            pwd = data.get("password") or ""
            folders = data.get("folders") or ["INBOX"]
            if isinstance(folders, str):
                folders = [f.strip() for f in folders.split(",") if f.strip()]
            if not folders:
                folders = ["INBOX"]

            if "@" not in user:
                return self._json({"ok": False,
                                   "error": "邮箱地址填完整，例如 hr@yourcompany.com"}, 400)
            if not pwd:
                return self._json({"ok": False,
                                   "error": "请填客户端专用密码", }, 400)

            try:
                conn, host, real_port, tried = probe_connect(user, pwd, manual_host, port)
            except AuthError as e:
                raw = decode_err(e)
                low = raw.lower()
                if "service is not open" in low:
                    hint = ("这个邮箱账号还没开启 IMAP 服务。登录邮箱网页版 → 设置 → "
                            "客户端设置 → 开启 IMAP/SMTP 后重试")
                elif "frequency" in low:
                    hint = "登录太频繁被服务器临时限制，等 5-10 分钟再试"
                elif "password" in low:
                    hint = ("腾讯企业邮要用「客户端专用密码」：网页版 → 设置 → 客户端设置 → 生成，"
                            "不是网页登录密码")
                else:
                    hint = "请确认用的是客户端专用密码（授权码），不是网页登录密码"
                return self._json({
                    "ok": False,
                    "error": "服务器已连上，但认证被拒绝",
                    "hint": hint,
                    "detail": raw[:160],
                }, 400)
            except ConfigError as e:
                detail = "；".join("%s（%s）" % (t["host"], t["err"]) for t in e.tried) or str(e)
                return self._json({
                    "ok": False,
                    "error": "连不上邮箱服务器",
                    "hint": "腾讯企业邮的服务器是 imap.exmail.qq.com，不是 imap.你的域名",
                    "detail": detail,
                }, 400)
            except Exception as e:
                return self._json({"ok": False, "error": "连接失败",
                                   "detail": decode_err(e)[:100]}, 400)

            folders_available = []
            try:
                typ, dl = conn.list()
                for line in dl or []:
                    if isinstance(line, bytes):
                        line = line.decode("utf-8", "replace")
                    mm = re.match(r'\([^)]*\)\s+"[^"]*"\s+(.+)$', line)
                    if mm:
                        raw = mm.group(1).strip().strip('"')
                        folders_available.append(imap_utf7_decode(raw))
            except Exception:
                pass
            try:
                conn.logout()
            except Exception:
                pass

            cfg = {"host": host, "port": real_port, "user": user,
                   "password": pwd, "folders": folders}
            save_config(cfg)
            self.cfg = cfg
            Handler.cfg = cfg
            Handler.reader = MailReader(cfg)
            return self._json({"ok": True, "host": host, "port": real_port,
                               "folders": folders_available, "tried": tried})

        if path == "/api/query":
            names = data.get("names") or []
            if isinstance(names, str):
                names = [names]
            names = [n for n in (names or []) if str(n).strip()][:50]
            minutes = int(data.get("minutes") or 30)
            minutes = max(1, min(minutes, 60 * 24 * 3))
            if not names:
                return self._json({"ok": False, "error": "至少填一个姓名"}, 400)
            if Handler.reader is None:
                return self._json({"ok": False, "error": "还没配置邮箱"}, 400)
            try:
                results = query_names(Handler.reader, names, minutes)
            except ConfigError as e:
                return self._json({"ok": False, "error": str(e)}, 400)
            except Exception as e:
                Handler.reader.reset()
                return self._json({"ok": False, "error": "读取邮箱失败：%s" % decode_err(e)}, 500)
            return self._json({"ok": True, "results": results,
                               "checked_at": datetime.now().isoformat(timespec="seconds")})

        if path == "/api/folders":
            if Handler.reader is None:
                return self._json({"ok": False, "error": "还没配置邮箱"}, 400)
            try:
                return self._json({"ok": True, "folders": Handler.reader.list_folders(refresh=True)})
            except Exception as e:
                return self._json({"ok": False, "error": decode_err(e)}, 500)

        self._json({"error": "not found"}, 404)


def decode_err(e):
    """imaplib 的异常常常是 b'...' 字符串，剥掉外壳露出人话"""
    s = str(e)
    if s[:2] in ("b'", 'b"'):
        try:
            import ast
            s = ast.literal_eval(s).decode("utf-8", "replace")
        except Exception:
            s = s[2:-1]
    try:
        s = s.encode("latin-1").decode("utf-8")
    except Exception:
        pass
    return s.strip()


# ---------------------------------------------------------------- 前端页面

PAGE = r"""<!DOCTYPE html>
<html lang="zh-CN">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>验证码查询台</title>
<style>
  *{box-sizing:border-box}
  body{margin:0;background:#f5f6f8;color:#111827;
    font-family:-apple-system,BlinkMacSystemFont,"PingFang SC","Microsoft YaHei",sans-serif;
    -webkit-font-smoothing:antialiased}
  .wrap{max-width:760px;margin:0 auto;padding:28px 20px 80px}
  header{display:flex;align-items:center;justify-content:space-between;margin-bottom:20px}
  h1{font-size:20px;margin:0;letter-spacing:-.3px}
  .status{display:flex;align-items:center;gap:8px;font-size:13px;color:#6b7280}
  .dot{width:8px;height:8px;border-radius:50%;background:#d1d5db}
  .dot.on{background:#10b981}
  .dot.off{background:#ef4444}
  .card{background:#fff;border:1px solid #e5e7eb;border-radius:16px;padding:22px;
    box-shadow:0 1px 2px rgba(16,24,40,.04)}
  .card + .card{margin-top:16px}
  label{display:block;font-size:13px;color:#374151;margin-bottom:8px;font-weight:500}
  input[type=text],input[type=password],input[type=number],textarea{
    width:100%;border:1px solid #d1d5db;border-radius:10px;padding:12px 14px;
    font-size:15px;font-family:inherit;color:#111827;background:#fff;outline:none}
  input:focus,textarea:focus{border-color:#2563eb;box-shadow:0 0 0 3px rgba(37,99,235,.12)}
  .row{display:flex;gap:10px}
  .row > *{flex:1}
  button{border:0;border-radius:10px;padding:12px 20px;font-size:15px;font-weight:600;
    cursor:pointer;font-family:inherit;transition:.15s}
  .btn-main{background:#2563eb;color:#fff}
  .btn-main:hover{background:#1d4ed8}
  .btn-main:disabled{background:#93b4f8;cursor:not-allowed}
  .btn-ghost{background:#f3f4f6;color:#374151}
  .btn-ghost:hover{background:#e5e7eb}
  .btn-sm{padding:8px 14px;font-size:13px}
  #codeBox{text-align:center;padding:26px 20px 20px}
  #code{font-family:ui-monospace,SFMono-Regular,Menlo,monospace;font-size:72px;
    font-weight:700;letter-spacing:10px;line-height:1;color:#111827;
    margin:6px 0 4px;user-select:all}
  #code.hit{color:#0f766e}
  .meta{font-size:13px;color:#6b7280;line-height:1.7}
  .banner{padding:14px 16px;border-radius:10px;font-size:14px;margin-top:14px}
  .banner.warn{background:#fff7ed;color:#9a3412;border:1px solid #fed7aa}
  .snip{margin-top:10px;padding:10px 12px;background:#f8fafc;border:1px solid #e5e7eb;
    border-radius:8px;font-size:13px;color:#475569;line-height:1.7;
    word-break:break-all;text-align:left}
  .cand{display:inline-block;padding:3px 10px;margin:2px 4px;background:#eff6ff;color:#1d4ed8;
    border:1px solid #bfdbfe;border-radius:6px;font-family:ui-monospace,Menlo,monospace;
    font-weight:700;cursor:pointer}
  .cand:hover{background:#dbeafe}
  .banner.err{background:#fef2f2;color:#991b1b;border:1px solid #fecaca}
  .banner.ok{background:#ecfdf5;color:#065f46;border:1px solid #a7f3d0}
  .chips{display:flex;flex-wrap:wrap;gap:8px;margin-top:14px}
  .chip{background:#f3f4f6;border-radius:8px;padding:7px 12px;font-size:13px;cursor:pointer;
    border:1px solid #e5e7eb;color:#374151}
  .chip:hover{background:#e5e7eb}
  table{width:100%;border-collapse:collapse;font-size:14px}
  th,td{text-align:left;padding:10px 8px;border-bottom:1px solid #f0f1f3}
  th{font-size:12px;color:#6b7280;font-weight:500}
  td.code{font-family:ui-monospace,Menlo,monospace;font-size:18px;font-weight:700;color:#0f766e}
  .muted{color:#9ca3af;font-size:12px}
  .foot{margin-top:22px;line-height:1.8;text-align:center}
  .foot a{color:#b6bcc6;text-decoration:none;border-bottom:1px dotted #d5d9e0}
  .foot a:hover{color:#6b7280;border-bottom-color:#9ca3af}
  .tabs{display:flex;gap:6px;margin-bottom:14px}
  .tab{padding:8px 16px;border-radius:9px;font-size:14px;cursor:pointer;color:#6b7280;
    background:transparent;font-weight:500}
  .tab.on{background:#fff;color:#111827;border:1px solid #e5e7eb}
  .hidden{display:none !important}
  /* 设置弹窗 */
  .modal{position:fixed;inset:0;z-index:50;display:flex;align-items:center;
    justify-content:center;padding:20px}
  .modal-mask{position:absolute;inset:0;background:rgba(17,24,39,.55)}
  .modal-body{position:relative;background:#fff;border-radius:16px;padding:24px;
    width:100%;max-width:430px;box-shadow:0 24px 60px rgba(16,24,40,.22);
    max-height:88vh;overflow:auto}
  .modal-body h2{font-size:17px;margin:0 0 4px}
  .modal-body .sub{font-size:13px;color:#6b7280;margin:0 0 18px;line-height:1.6}
  .modal-body label{margin-top:14px}
  details{margin-top:16px}
  summary{font-size:13px;color:#6b7280;cursor:pointer;user-select:none;outline:none}
  details .row{margin-top:10px}
  .bar{height:3px;background:#e5e7eb;border-radius:2px;overflow:hidden;margin-top:12px}
  .bar > i{display:block;height:100%;background:#2563eb;width:0;transition:width .3s linear}
  .toast{position:fixed;left:50%;bottom:34px;transform:translateX(-50%) translateY(20px);
    background:#111827;color:#fff;padding:11px 20px;border-radius:10px;font-size:14px;
    opacity:0;transition:.2s;pointer-events:none}
  .toast.show{opacity:1;transform:translateX(-50%) translateY(0)}
</style>
</head>
<body>
<div class="wrap">
  <header>
    <h1>验证码查询台</h1>
  </header>

  <!-- 设置（弹窗，默认不占主界面） -->
  <div class="modal hidden" id="setup">
    <div class="modal-mask" onclick="closeSetup()"></div>
    <div class="modal-body">
      <h2>连接公司邮箱</h2>
      <p class="sub">只填邮箱地址和客户端专用密码，服务器自动识别。</p>

      <label>公司邮箱地址</label>
      <input type="text" id="cfgUser" placeholder="hr@yourcompany.com" autocomplete="off">

      <label>客户端专用密码</label>
      <input type="password" id="cfgPass" placeholder="邮箱后台生成的授权码，不是网页登录密码">

      <details>
        <summary>高级设置（一般不用改）</summary>
        <div class="row">
          <div>
            <label>IMAP 服务器</label>
            <input type="text" id="cfgHost" placeholder="留空自动识别">
          </div>
          <div style="max-width:96px">
            <label>端口</label>
            <input type="number" id="cfgPort" value="993">
          </div>
        </div>
        <label>查询文件夹（逗号分隔）</label>
        <input type="text" id="cfgFolders" value="INBOX">
      </details>

      <div class="row" style="margin-top:18px">
        <button class="btn-main" id="btnSave" onclick="saveCfg()">连接</button>
        <button class="btn-ghost" style="flex:0 0 96px" onclick="closeSetup()">取消</button>
      </div>
      <div id="setupMsg"></div>
    </div>
  </div>

  <!-- 单个查询 -->
  <div class="card">
    <div id="paneSingle">
      <label>候选人姓名</label>
      <div class="row">
        <input type="text" id="nameInput" placeholder="输入姓名，回车即查" autocomplete="off">
        <div style="flex:0 0 120px">
          <select id="minutes" style="width:100%;border:1px solid #d1d5db;border-radius:10px;
            padding:12px 10px;font-size:15px;font-family:inherit;background:#fff;outline:none">
            <option value="10">近10分钟</option>
            <option value="30" selected>近30分钟</option>
            <option value="120">近2小时</option>
            <option value="1440">近24小时</option>
          </select>
        </div>
      </div>
      <button class="btn-main" id="btnQuery" style="width:100%;margin-top:12px" onclick="doQuery()">查询验证码</button>

      <div id="result" class="hidden" style="margin-top:18px;border-top:1px solid #f0f1f3;padding-top:6px">
        <div id="codeBox">
          <div class="muted" id="resName"></div>
          <div id="code">------</div>
          <div class="meta" id="resMeta"></div>
        </div>
        <div id="resBanner"></div>
        <div class="bar hidden" id="waitBar"><i></i></div>
      </div>

      <div class="chips" id="history"></div>
    </div>
  </div>

  <div class="muted foot">
    <span id="footNote">只在 127.0.0.1 本地运行</span> · 邮件只读，不会标记已读 ·
    <a href="javascript:void(0)" onclick="openSetup()">邮箱设置</a>
    <span id="logoutWrap"> · <a href="javascript:void(0)" id="logoutLink" class="hidden"
      onclick="logout()">退出登录</a></span>
  </div>
</div>
<div class="toast" id="toast"></div>

<script>
let polling = null, pollLeft = 0, lastQuery = null, cfgReady = false;

const $ = id => document.getElementById(id);

function toast(msg){
  const t = $('toast'); t.textContent = msg; t.classList.add('show');
  clearTimeout(t._tm); t._tm = setTimeout(()=>t.classList.remove('show'), 1600);
}

async function api(path, body){
  const opt = body ? {method:'POST', headers:{'Content-Type':'application/json'},
    body:JSON.stringify(body)} : {};
  const r = await fetch(path, opt);
  if (r.status === 401){ location.href = '/login'; return {ok:false}; }
  return await r.json();
}

function setDot(state, text){
  /* 顶栏状态条已移除，连接状态由 loadStatus 直接控制是否弹出设置 */
}

async function loadStatus(){
  const s = await api('/api/status');
  cfgReady = s.configured;
  if (s.cloud){
    const a = $('logoutLink');
    if (a){ a.classList.remove('hidden'); a.textContent = '退出登录'; }
    const n = $('footNote');
    if (n) n.textContent = '云端运行 · 访问需口令';
  }
  if (s.configured){
    setDot('on', s.user);
    $('cfgUser').value = s.user; $('cfgHost').value = s.host;
    $('cfgPort').value = s.port; $('cfgFolders').value = (s.folders||['INBOX']).join(',');
    closeSetup();
  } else {
    setDot('off', '未配置');
    openSetup();
  }
}

async function logout(){
  await fetch('/api/logout', {method:'POST'});
  location.href = '/login';
}

function openSetup(){ $('setup').classList.remove('hidden'); if (!cfgReady) $('cfgUser').focus(); }
function closeSetup(){ $('setup').classList.add('hidden'); }
document.addEventListener('keydown', e => { if (e.key === 'Escape') closeSetup(); });

async function saveCfg(){
  $('setupMsg').innerHTML = '';
  const user = $('cfgUser').value.trim();
  const pwd = $('cfgPass').value;

  if (!user.includes('@')){
    $('setupMsg').innerHTML = '<div class="banner err">邮箱地址填完整，例如 hr@yourcompany.com</div>';
    $('cfgUser').focus(); return;
  }
  if (!pwd){
    $('setupMsg').innerHTML = '<div class="banner err">请填客户端专用密码</div>';
    $('cfgPass').focus(); return;
  }

  const btn = $('btnSave'); btn.disabled = true; btn.textContent = '连接中…';
  const r = await api('/api/config', {
    user: user,
    password: pwd,
    host: $('cfgHost').value.trim(),
    port: parseInt($('cfgPort').value || '993'),
    folders: $('cfgFolders').value
  });
  btn.disabled = false; btn.textContent = '连接';

  if (r.ok){
    cfgReady = true;
    setDot('on', user);
    $('cfgHost').value = r.host || '';
    if (r.port) $('cfgPort').value = r.port;
    closeSetup();
    toast('已连接 ' + (r.host || ''));
  } else {
    let html = '<div class="banner err">' + escapeHtml(r.error || '连接失败') + '</div>';
    if (r.hint) html += '<div class="muted" style="margin-top:8px;line-height:1.7">'
      + escapeHtml(r.hint) + '</div>';
    if (r.detail) html += '<div class="muted" style="margin-top:6px;line-height:1.7">'
      + '详细：' + escapeHtml(r.detail) + '</div>';
    $('setupMsg').innerHTML = html;
    setDot('off', '连接失败');
  }
}

function stopPoll(){
  if (polling){ clearInterval(polling); polling = null; }
  $('waitBar').classList.add('hidden');
}

function renderResult(name, r){
  $('result').classList.remove('hidden');
  $('resName').textContent = name;
  if (r.found){
    $('code').textContent = r.code;
    $('code').classList.add('hit');
    const d = new Date(r.date);
    const low = r.confidence === 'low';
    const snip = (r.mails && r.mails[0] && r.mails[0].snippet) ? r.mails[0].snippet : '';
    $('resMeta').innerHTML = '来自：' + escapeHtml(r.sender || '') + '<br>'
      + '主题：' + escapeHtml(r.subject || '') + '<br>'
      + '时间：' + d.toLocaleString('zh-CN')
      + (snip ? '<div class="snip">原文：' + escapeHtml(snip) + '</div>' : '');
    $('resBanner').innerHTML = low
      ? '<div class="banner warn" style="cursor:pointer;text-align:center" '
        + 'onclick="copyCode()">这封邮件没写“验证码”字样，是正文里唯一一组数字，请核对原文后再用</div>'
      : '<div class="banner ok" style="cursor:pointer;text-align:center" '
        + 'onclick="copyCode()">点击验证码或此处复制</div>';
  } else {
    $('code').textContent = '------';
    $('code').classList.remove('hit');
    let extra = '';
    if (r.mails && r.mails.length){
      extra = '<br><br>含该姓名的邮件：<br>' + r.mails.map(m =>
        '· ' + escapeHtml(m.subject||'(无主题)') + '　候选 ' +
        ((m.codes||[]).map(c =>
          '<span class="cand" onclick="copyText(this.textContent)">' + c + '</span>').join(' ')
         || '无')
        + (m.snippet ? '<div class="snip">原文：' + escapeHtml(m.snippet) + '</div>' : '')
      ).join('<br>');
    }
    $('resMeta').innerHTML = escapeHtml(r.reason || '没有找到') + extra;
    $('resBanner').innerHTML = '';
  }
}

function escapeHtml(s){
  return String(s).replace(/[&<>"']/g, c => ({'&':'&amp;','<':'&lt;','>':'&gt;',
    '"':'&quot;',"'":'&#39;'}[c]));
}

async function copyCode(){
  const code = $('code').textContent.trim();
  if (!/^\d+$/.test(code)) return;
  try { await navigator.clipboard.writeText(code); toast('已复制 ' + code); }
  catch(e){ toast('复制失败，请手动选中'); }
}

async function copyText(t){
  const code = String(t).trim();
  if (!code) return;
  try { await navigator.clipboard.writeText(code); toast('已复制 ' + code); }
  catch(e){ toast('复制失败，请手动选中'); }
}

async function doQuery(silent){
  const name = $('nameInput').value.trim();
  if (!name){ $('nameInput').focus(); return; }
  if (!cfgReady){ openSetup(); return; }
  if (!silent) stopPoll();

  const btn = $('btnQuery');
  btn.disabled = true; btn.textContent = '查询中…';
  const minutes = parseInt($('minutes').value || '30');

  let r;
  try {
    r = await api('/api/query', {names:[name], minutes});
  } catch(e){
    btn.disabled = false; btn.textContent = '查询验证码';
    toast('请求失败'); return;
  }
  btn.disabled = false; btn.textContent = '查询验证码';

  if (!r.ok){ toast(r.error || '查询失败'); return; }
  const item = r.results[0];
  renderResult(name, item);

  if (item.found){
    stopPoll();
    pushHistory(name, item.code);
  } else if (!silent && !polling){
    // 没找到 → 自动监听 90 秒
    lastQuery = {name, minutes};
    pollLeft = 90;
    $('waitBar').classList.remove('hidden');
    $('resBanner').innerHTML = '<div class="banner warn">还没收到验证码，正在监听… '
      + '<span id="left">90</span> 秒（收到会自动显示）</div>';
    polling = setInterval(async () => {
      pollLeft -= 3;
      const left = $('left'); if (left) left.textContent = Math.max(pollLeft, 0);
      const pct = Math.max(0, Math.min(100, (90 - pollLeft) / 90 * 100));
      $('waitBar').firstElementChild.style.width = pct + '%';
      if (pollLeft <= 0){
        stopPoll();
        $('resBanner').innerHTML = '<div class="banner warn">监听结束，仍未收到。可稍后重新查询。</div>';
        return;
      }
      try {
        const rr = await api('/api/query', {names:[lastQuery.name], minutes:lastQuery.minutes});
        if (rr.ok && rr.results[0].found){
          stopPoll();
          renderResult(lastQuery.name, rr.results[0]);
          pushHistory(lastQuery.name, rr.results[0].code);
        }
      } catch(e){}
    }, 3000);
  }
}

$('nameInput').addEventListener('keydown', e => { if (e.key === 'Enter') doQuery(); });
$('code').addEventListener('click', copyCode);

function pushHistory(name, code){
  let h = JSON.parse(localStorage.getItem('otp_history') || '[]');
  h = h.filter(x => x.name !== name);
  h.unshift({name, code, t: Date.now()});
  h = h.slice(0, 12);
  localStorage.setItem('otp_history', JSON.stringify(h));
  renderHistory();
}

function renderHistory(){
  const h = JSON.parse(localStorage.getItem('otp_history') || '[]');
  $('history').innerHTML = h.map(x =>
    '<span class="chip" onclick="useHist(\'' + x.name.replace(/'/g, '') + '\')">'
    + escapeHtml(x.name) + ' · ' + x.code + '</span>').join('');
}

function useHist(name){
  $('nameInput').value = name;
  doQuery();
}

loadStatus().then(renderHistory);
</script>
</body>
</html>
"""


# ---------------------------------------------------------------- 命令行 / 自检

def run_cli(name, minutes):
    cfg = load_config()
    if not cfg:
        print("还没配置邮箱，先运行网页版完成设置：python3 app.py")
        return 1
    reader = MailReader(cfg)
    try:
        results = query_names(reader, [name], minutes)
    finally:
        reader.reset()
    r = results[0]
    if r["found"]:
        print(r["code"])
        print("  %s | %s" % (r["subject"], r["date"]), file=sys.stderr)
        return 0
    print("未找到：%s" % r["reason"], file=sys.stderr)
    for m in r.get("mails", []):
        print("  · %s → %s" % (m["subject"], "/".join(m["codes"]) or "无码"), file=sys.stderr)
    return 2


def selftest():
    cases = [
        ("尊敬的用户：\n员工：张三（身份证 370702199001011234）\n本次邮箱验证码：4821，10分钟内有效。\n2026-12-01", "4821"),
        ("您好 李四 女士，您的验证码为 829301，请勿泄露。客服电话 400-123-4567", "829301"),
        ("【实名认证】王五，验证码 3729 ，有效期 5 分钟。订单号 202612011234567890", "3729"),
        ("Your verification code is 55217. It expires in 10 minutes.", "55217"),
        ("会议通知：2026-12-05 14:00 三楼会议室，请准时参加。", None),
        ("您的订单 20261201888 已发货，快递单号 78912345678901", None),
    ]
    ok = True
    for text, expect in cases:
        codes = extract_codes(text)
        got = codes[0]["code"] if codes else None
        flag = "PASS" if got == expect else "FAIL"
        if got != expect:
            ok = False
        print("[%s] 期望 %-8s 实际 %-8s | %s" % (flag, expect, got, text.replace("\n", " ")[:46]))
        if codes and len(codes) > 1:
            print("        其它候选：%s" % ", ".join(c["code"] for c in codes[1:4]))
    # 姓名定位
    t = "张三 的验证码是 6612"
    p = find_name_pos(t, "张三")
    print("[%s] 姓名定位 pos=%d" % ("PASS" if p == 0 else "FAIL", p))
    print("\n结果：%s" % ("全部通过" if ok else "有失败项"))
    return 0 if ok else 1


def main():
    ap = argparse.ArgumentParser(description="邮箱验证码查询台")
    ap.add_argument("--port", type=int, default=int(os.environ.get("OTP_PORT") or 8765))
    ap.add_argument("--host", default=os.environ.get("OTP_HOST") or "127.0.0.1",
                    help="监听地址：本机 127.0.0.1；云端 0.0.0.0")
    ap.add_argument("--name", help="命令行模式：直接查询该姓名的验证码")
    ap.add_argument("--minutes", type=int, default=30, help="查询最近多少分钟（默认 30）")
    ap.add_argument("--no-browser", action="store_true", help="不自动打开浏览器")
    ap.add_argument("--selftest", action="store_true", help="运行提取器自检")
    args = ap.parse_args()

    if args.selftest:
        sys.exit(selftest())
    if args.name:
        sys.exit(run_cli(args.name, args.minutes))

    local_only = args.host in ("127.0.0.1", "localhost", "::1")
    Handler.require_login = bool(ACCESS_PASS) and not local_only

    # 安全闸：对外监听却没设口令，直接拒绝启动
    if not local_only and not ACCESS_PASS:
        print("!" * 52)
        print("  拒绝启动：监听 %s（对外）但没有设置访问口令。" % args.host)
        print("  这个页面能查出公司邮箱里的验证码，绝不能无口令对外。")
        print("  请设置环境变量 OTP_PASS 后重新启动，例如：")
        print("      OTP_PASS='你的口令' python3 app.py --host 0.0.0.0 --port 8765")
        print("!" * 52)
        sys.exit(1)

    cfg = load_config()
    Handler.cfg = cfg
    if cfg:
        Handler.reader = MailReader(cfg)
    else:
        print("提示：邮箱还没配置，打开网页后会自动弹出设置窗。")

    port = args.port
    httpd = None
    for i in range(20):
        try:
            httpd = ThreadingHTTPServer((args.host, port + i), Handler)
            port = port + i
            break
        except OSError:
            continue
    if httpd is None:
        print("端口都被占用，用 --port 换一个")
        sys.exit(1)

    shown = "127.0.0.1" if local_only else args.host
    url = "http://%s:%d/" % (shown, port)
    print("=" * 52)
    print("  验证码查询台已启动")
    print("  监听：%s:%d" % (args.host, port))
    if Handler.require_login:
        print("  访问口令：已启用（未登录会跳到登录页）")
    else:
        print("  访问口令：未启用（仅本机模式）")
    print("  %s" % url)
    print("  关闭：Ctrl+C")
    print("=" * 52)
    if not args.no_browser and local_only:
        threading.Timer(0.8, lambda: webbrowser.open(url)).start()
    try:
        httpd.serve_forever()
    except KeyboardInterrupt:
        print("\n已停止")


if __name__ == "__main__":
    main()
