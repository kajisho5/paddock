#!/usr/bin/env python3
# -*- coding: utf-8 -*-
r"""
PADDOCK SCOUT  v1.13.0  —  SEVENTHWELL

NAS上の「演者フォルダ」を読み取り専用で監視して、変化があったらデスクトップ通知する。
通知をクリックすると、そのフォルダの中身をアプリ内で表示する（Explorer / Finder でも開ける）。
PowerPoint は 動画 / ハイパーリンク / COI / 自動送り / クリック無効 を自動で解析する。
「会場ボード」表示では、全会場を横に並べて受付状況を一覧できる。
受付PC用の PADDOCK SADDLE（NASへ書き込む）、会場の発表PC用の PADDOCK GATE（発表PCへコピーする）は、
このファイルを部品として読み込む別アプリ。このファイル単体（PADDOCK SCOUT）はどこにも書き込まない。

  ・Python 3.7 以上 / 標準ライブラリのみ（追加インストール不要）
  ・NAS上で行うのは「フォルダ一覧・サイズ・更新日時の取得」と「PowerPoint解析のための読み取り」だけ。
    ファイルを作る・書く・消す・名前を変える処理は一切ない。
  ・設定 / ログ / 解析結果は、このファイルの横の sw_nas_watch_data\ に保存（NAS側には置かない）

起動:
  python sw_nas_watch.py
  python sw_nas_watch.py --root "\\192.168.0.10\share\学会名" --depth 3
  python sw_nas_watch.py --port 8790 --no-browser
"""

import argparse
import base64
import errno
import fnmatch
import hashlib
import json
import os
import posixpath
import queue
import re
import secrets
import shutil
import socket
import struct
import subprocess
import sys
import threading
import time
import unicodedata
import webbrowser
import xml.etree.ElementTree as ET
import lzma
import zipfile
import zlib
from collections import deque
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import parse_qs, unquote, urlparse
from urllib.request import Request, urlopen
from urllib.error import HTTPError

APP_NAME = "PADDOCK SCOUT"
VERSION = "1.18.0"
DEFAULT_PORT = 8790
IS_WIN = sys.platform.startswith("win")
IS_MAC = sys.platform == "darwin"

DIR = "D"                 # スナップショット上のフォルダ印
MAX_GROUP_WAIT = 180.0    # 書き込みが続いていても、この秒数で途中経過を確定させる
RECENT_KEEP = 6 * 3600    # フォルダ表示で「最近の変更」印を残す時間
EVENT_KEEP = 3000
ANA_VERSION = 5   # 解析内容を変えたら上げる（保存済みの解析結果を作り直す）  3: 動画の形式チェック  4: リンク動画の解析失敗を修正  5: 全体点検の修正（音声リンク・H.264プロファイル等）
SYNC_ANALYSIS_BUDGET = 12.0  # 通知に解析結果を載せるため、確定直後に待つ最大秒数

DEFAULT_IGNORE = [
    "Thumbs.db", "desktop.ini", ".DS_Store", "._*", "~$*", "~*.tmp", "*.tmp", ".~lock.*#",
    ".TemporaryItems", ".Trashes", ".Spotlight-V100", ".fseventsd", ".apdisk",
    ".AppleDouble", ".AppleDB", ".AppleDesktop", "Network Trash Folder",
    "@eaDir", "#recycle", "#snapshot", "@Recycle", ".@__thumb", "@Recently-Snapshot",
    "$RECYCLE.BIN", "System Volume Information",
    "*.sb-*", ".smbdelete*",
]
# 現場で演者フォルダに入れる「目印」の画像（例: 00_受付済.jpg / 13_変更有.jpg / 17_会場取得.jpg / 18_発表終了.jpg）。
# ファイル名にこの文字を含む画像・テキストは、データではなく目印として扱う（全角半角・大文字小文字・空白や _ - は区別しない）。
# role: recv=受付済 / got=会場取得済 / done=発表終了 / drop=演題取り下げ / direct=会場直（データは会場で受け取る）
#       warn=注意として目立たせる / info=表示だけ
MARK_ROLES = ("recv", "got", "done", "drop", "direct", "warn", "op", "info")   # op=会場のオペが対応すること（発表者ツール・演台上げなど）
DEFAULT_MARKS = [
    {"w": "受付済", "role": "recv"}, {"w": "受付完了", "role": "recv"},
    {"w": "動画有", "role": "op"}, {"w": "音声有", "role": "op"}, {"w": "動画のみ音声不要", "role": "info"},
    {"w": "PC持込", "role": "op"}, {"w": "Win持込", "role": "op"}, {"w": "Mac持込", "role": "op"}, {"w": "持込", "role": "op"},
    {"w": "Backup", "role": "info"},
    {"w": "持込リモプレ", "role": "op"}, {"w": "リモプレ", "role": "op"}, {"w": "COIあり", "role": "info"}, {"w": "OP卓PC 発表者ツール", "role": "op"}, {"w": "発表者ツール", "role": "op"},
    {"w": "ミラーリング", "role": "op"}, {"w": "Mac PPT", "role": "op"}, {"w": "Mac Keynote", "role": "op"},
    {"w": "演台上げ", "role": "op"}, {"w": "演台持上", "role": "op"},
    # よく使われる目印画像の名前（PowerPoint のバージョン・持込・リモート・オペ対応など）
    {"w": "Win 365", "role": "op"}, {"w": "Win 2007", "role": "op"}, {"w": "Win 2010", "role": "op"}, {"w": "Win 2013", "role": "op"},
    {"w": "Win 2016", "role": "op"}, {"w": "Win 2019", "role": "op"}, {"w": "Win 2021", "role": "op"}, {"w": "Mac 365", "role": "op"},
    {"w": "PC持込 Win", "role": "op"}, {"w": "PC持込 Mac", "role": "op"}, {"w": "ビデオ持込", "role": "op"}, {"w": "メディア持込", "role": "op"},
    {"w": "Zoom使用", "role": "op"}, {"w": "リモート登壇", "role": "op"}, {"w": "アダプター貸出", "role": "op"}, {"w": "変換アダプター貸出", "role": "op"},
    {"w": "オペ操作", "role": "op"}, {"w": "オペレーター", "role": "op"}, {"w": "記念品お渡し", "role": "info"}, {"w": "記念品お渡し済", "role": "info"},
    {"w": "データ修正", "role": "warn"}, {"w": "データなし", "role": "info"}, {"w": "読んでください", "role": "warn"}, {"w": "連絡", "role": "warn"},
    {"w": "変更有", "role": "warn"}, {"w": "演者変更", "role": "warn"},
    {"w": "演題取り下げ", "role": "drop"}, {"w": "取り下げ", "role": "drop"}, {"w": "取下げ", "role": "drop"},
    {"w": "会場直", "role": "direct"}, {"w": "会場直撃", "role": "direct"}, {"w": "事前預り", "role": "recv"},
    {"w": "会場取得", "role": "got"}, {"w": "取得済", "role": "got"}, {"w": "会場確認済", "role": "got"}, {"w": "受取済", "role": "got"},
    {"w": "受け取り済", "role": "got"}, {"w": "DL済", "role": "got"}, {"w": "ダウンロード済", "role": "got"},
    {"w": "発表終了", "role": "done"}, {"w": "発表済", "role": "done"},
]
MARKS_V = 5                       # 目印の既定を増やしたら上げる（保存済みの設定にも新しい既定を足す）
MARKS_ADDED = {2: ["PC持込", "持込"], 3: ["演台上げ"], 4: ["Mac持込", "Win持込", "リモプレ", "COIあり"],
               5: ["演台持上", "Win 365", "Win 2007", "Win 2010", "Win 2013", "Win 2016", "Win 2019", "Win 2021", "Mac 365",
                   "PC持込 Win", "PC持込 Mac", "ビデオ持込", "メディア持込", "Zoom使用", "リモート登壇", "アダプター貸出", "変換アダプター貸出",
                   "オペ操作", "オペレーター", "記念品お渡し", "記念品お渡し済", "データ修正", "データなし", "読んでください", "連絡",
                   "会場直撃", "事前預り", "会場確認済"]}
# 既定の役割を変えたもの：前のバージョンのまま（＝利用者が変えていない）なら新しい役割にする
MARKS_ROLE_CHANGED = {3: (("PC持込", "Win持込", "Mac持込", "持込", "持込リモプレ", "OP卓PC 発表者ツール", "発表者ツール",
                           "ミラーリング", "Mac PPT", "Mac Keynote"), "info", "op"),
                      4: (("動画有", "音声有"), "info", "op")}   # 動画・音声は会場のオペが音や映像を出すので「オペが対応」に
MARK_STATUS_ROLES = ("recv", "got", "done", "drop", "direct")   # 演者の状態を決める目印
MARK_CHIP_ROLES = ("direct", "warn", "op", "info")              # 演者の行にチップで出す目印
MARK_MAX = 20 * 1024 * 1024
PRES_OPEN_EXT = (".pptx", ".ppsx", ".pptm", ".ppsm", ".ppt", ".pps", ".key", ".pdf")   # 開く対象の発表ファイル
META_DIRS = ("system-info",)       # 受付システムが演者フォルダに入れる付帯情報のフォルダ（中身は発表データに数えない）
# 設定に関係なく常に無視するもの：PADDOCK SADDLE（受付アプリ）がNASへ書き込む途中の一時ファイル
BUILTIN_IGNORE = [".swnr_*.part"]
DEFAULT_COI = ["COI", "利益相反", "ディスクロージャー", "Disclosure", "Conflict of Interest"]
NOTIFY_KINDS = ["incoming", "folder_new", "add", "mod", "rename", "del",
                "folder_rename", "folder_del", "offline", "online", "copied", "copy_err"]
SYS_KINDS = {"copied", "copy_err"}      # アプリ側の動作の知らせ（未確認数には数えない）
OP_OLD_DIR = "_差し替え前"              # コピー先で上書きした前のバージョンの退避先（コピー先フォルダの中）
TMP_PREFIX = ".swnw_"                   # コピー途中の一時ファイル（コピー先にだけ作る）
COPY_CHUNK = 1 << 20
MAX_DESTS = 4
DEFAULT_CFG = {
    "roots": [],
    "poll_sec": 2.0,
    "settle_sec": 6.0,
    "ignore": DEFAULT_IGNORE,
    "notify": {k: True for k in NOTIFY_KINDS},
    "ui": {"sound": True, "click": "app", "sticky": False, "os_open": False},
    "report_while_stopped": True,
    "analyze": True,
    "coi_keywords": DEFAULT_COI,
    "marks": DEFAULT_MARKS,
    "max_depth": 12,
    "max_entries": 200000,
    # 会場オペレーターモード：自分の会場だけを監視し、受信が完了した演者フォルダをコピー先へコピーする
    "op": {"enabled": False, "root": "", "venue": "", "dests": [], "max_mbps": 0, "days": [], "day": "", "day_dir": True, "dsub": ""},
}

CATS = [
    ("PPT", {"ppt", "pptx", "pptm", "pps", "ppsx", "ppsm", "pot", "potx", "potm"}),
    ("KEY", {"key"}),
    ("PDF", {"pdf"}),
    ("動画", {"mp4", "mov", "m4v", "avi", "wmv", "mkv", "mpg", "mpeg", "mts", "m2ts",
             "webm", "flv", "mxf", "3gp", "asf"}),
    ("音声", {"wav", "mp3", "m4a", "aac", "aif", "aiff", "flac", "wma", "ogg"}),
    ("画像", {"jpg", "jpeg", "png", "gif", "bmp", "tif", "tiff", "heic", "webp", "psd"}),
    ("Word", {"doc", "docx"}),
    ("Excel", {"xls", "xlsx", "xlsm", "csv"}),
    ("圧縮", {"zip", "rar", "7z", "lzh", "tar", "gz"}),
]
VIDEO_EXTS = CATS[3][1]
PPT_CAT_EXTS = CATS[0][1]                     # 差し替えの判断に使う（パワーポイントが変わったときだけ）
MARK_EXTS = set(CATS[5][1]) | {"txt", ""}     # 目印として扱うファイル（画像・テキスト・拡張子なし）
AUDIO_EXTS = CATS[4][1]
PPTX_EXTS = {"pptx", "pptm", "ppsx", "ppsm", "potx", "potm"}


def ext_of(name):
    return name.rsplit(".", 1)[-1].lower() if "." in name else ""


def file_cat(name):
    ext = ext_of(name)
    for label, exts in CATS:
        if ext in exts:
            return label
    return "他"


def ana_kind(rel):
    e = ext_of(rel)
    if e in PPTX_EXTS:
        return "pptx"
    if e == "key":
        return "key"
    if e in ("ppt", "pps", "pot"):
        return "ppt"
    return None


def _err(e):
    if isinstance(e, OSError):
        msg = e.strerror or str(e)
        if getattr(e, "winerror", None):
            msg = "%s (WinError %s)" % (msg, e.winerror)
        return msg
    return str(e)


class NasSlow(OSError):
    """決めた時間のうちに NAS（ネットワーク上の場所）から返事が来なかった"""
    def __init__(self):
        super().__init__(errno.ETIMEDOUT, "NASの応答がありません")


class SlowIO:
    """NAS が応えないときでも、画面への返事を止めないための道具。
    NAS へのアクセスを別のスレッドで行い、決めた時間だけ待つ。間に合わなければ NasSlow を投げる（処理は裏で続く）。
    同じ鍵の処理がまだ終わっていなければ、新しく始めずにその終わりを待つ（応えない NAS へのアクセスをためない）"""
    MAX = 24          # 同時に待たせる数の上限（これより多いときは、始めずにすぐ NasSlow）

    def __init__(self):
        self.lock = threading.Lock()
        self.jobs = {}

    def call(self, key, fn, wait):
        with self.lock:
            j = self.jobs.get(key)
            if j is None:
                if len(self.jobs) >= self.MAX:
                    raise NasSlow()
                j = self.jobs[key] = {"ev": threading.Event(), "res": None, "err": None, "late": False}
                threading.Thread(target=self._run, args=(key, j, fn), daemon=True, name="slowio").start()
        if not j["ev"].wait(min(wait, 0.2) if j["late"] else wait):   # 前に待って間に合わなかったものは、長く待ち直さない
            j["late"] = True
            raise NasSlow()
        if j["err"] is not None:
            raise j["err"]
        return j["res"]

    def _run(self, key, j, fn):
        try:
            j["res"] = fn()
        except Exception as e:
            j["err"] = e
        finally:
            with self.lock:
                self.jobs.pop(key, None)
            j["ev"].set()


SLOW = SlowIO()


def norm_key(path):
    return os.path.normcase(os.path.normpath(os.path.abspath(path) if not path.startswith(("\\\\", "//")) else path))


def is_under(child, parent):
    c, p = norm_key(child), norm_key(parent)
    if c == p:
        return True
    return c.startswith(p.rstrip("\\/") + os.sep)


def base(rel):
    return rel.rsplit("/", 1)[-1]


def parent_of(rel):
    return rel.rsplit("/", 1)[0] if "/" in rel else ""


def group_of(rel, sig, depth):
    """rel がどの「演者フォルダ」に属するか。浅い階層のファイル等は '' に入れる。"""
    n = rel.count("/") + 1
    if n > depth:
        return "/".join(rel.split("/", depth)[:depth])
    if n == depth and sig == DIR:
        return rel
    return ""


def unit_of(rel, sig, depth):
    """受信待ち・コピー待ちのまとまり。演者フォルダはフォルダごと、
    セッションフォルダに直接置かれた発表ファイル（演者フォルダなし）は1ファイルずつ。"""
    g = group_of(rel, sig, depth)
    if g == "" and sig != DIR and rel.count("/") + 1 == depth:
        return rel
    return g


def compile_ignore(patterns):
    pats = [p.strip().lower() for p in patterns if p and p.strip()]
    if not pats:
        return None
    return re.compile("|".join("(?:%s)" % fnmatch.translate(p) for p in pats))


def is_ignored(ignore_re, rel):
    """rel のどこかの階層が無視パターンに当たるか（scan_tree と同じ判定）。"""
    return ignore_re is not None and any(ignore_re.match(x.lower()) for x in rel.split("/"))


class ScanTooLarge(Exception):
    pass


def scan_tree(root, ignore_re, max_depth, max_entries, only=None, beat=None):
    """読み取り専用スキャン。os.scandir と stat だけを使う（ファイルは開かない）。
    戻り値: (entries, warnings, failed_dirs)   entries: rel -> DIR | (size, mtime_ns)
    only を指定すると、そのフォルダ（「DAY1/第1会場」のような相対パスも可）とその途中のフォルダだけを見る（会場オペレーターモード）。
    beat を渡すと、フォルダを1つ見るたびに呼ぶ（NAS が応えなくなったことに気づくため）。
    ルート自体が読めない場合は OSError をそのまま送出する。"""
    out = {}
    warns = []
    failed = []
    only_segs = only.split("/") if only else None
    stack = [("", root, 0)]
    while stack:
        rel, apath, lvl = stack.pop()
        if beat:
            beat()
        try:
            it = os.scandir(long_path(apath))     # 深いフォルダ（260文字超）も読めるように
        except OSError as e:
            if not rel:
                raise
            failed.append(rel)
            warns.append("%s: %s" % (rel, _err(e)))
            continue
        try:
            with it:
                for de in it:
                    name = de.name
                    if only_segs is not None:
                        lv = rel.count("/") + 1 if rel else 0
                        if lv < len(only_segs) and name != only_segs[lv]:
                            continue
                    if ignore_re is not None and ignore_re.match(name.lower()):
                        continue
                    r = name if not rel else rel + "/" + name
                    try:
                        if de.is_dir(follow_symlinks=False):
                            out[r] = DIR
                            if lvl + 1 < max_depth:
                                stack.append((r, de.path, lvl + 1))
                        elif de.is_file(follow_symlinks=False):
                            st = de.stat(follow_symlinks=False)
                            out[r] = (st.st_size, st.st_mtime_ns)
                    except OSError as e:
                        warns.append("%s: %s" % (r, _err(e)))
                    if len(out) > max_entries:
                        raise ScanTooLarge("ファイル数が上限(%d)を超えました。監視フォルダを絞ってください" % max_entries)
        except OSError as e:
            if not rel:
                raise
            failed.append(rel)
            warns.append("%s: %s" % (rel, _err(e)))
    return out, warns, failed


# ---------------------------------------------------------------- PowerPoint 解析（読み取り専用）
NS_P = "http://schemas.openxmlformats.org/presentationml/2006/main"
NS_A = "http://schemas.openxmlformats.org/drawingml/2006/main"
NS_R = "http://schemas.openxmlformats.org/officeDocument/2006/relationships"
NS_PR = "http://schemas.openxmlformats.org/package/2006/relationships"
NS_P14 = "http://schemas.microsoft.com/office/powerpoint/2010/main"
T_P, T_A_P, T_A_T = "{%s}p" % NS_A, "{%s}p" % NS_A, "{%s}t" % NS_A
OLE_MAGIC = b"\xd0\xcf\x11\xe0\xa1\xb1\x1a\xe1"


def open_ro(path):
    """読み取り専用で開く。
    Windowsでは「他の人の読み取り・上書き・削除・名前変更をすべて許可する」共有モードでしか開かない。
    （この開き方ができない環境では、普通の開き方には切り替えず、解析そのものをやめる）"""
    if not IS_WIN:
        return open(path, "rb")
    try:
        import ctypes
        import msvcrt
        from ctypes import wintypes
        k32 = ctypes.WinDLL("kernel32", use_last_error=True)
        fn = k32.CreateFileW
        fn.argtypes = [wintypes.LPCWSTR, wintypes.DWORD, wintypes.DWORD, ctypes.c_void_p,
                       wintypes.DWORD, wintypes.DWORD, wintypes.HANDLE]
        fn.restype = wintypes.HANDLE
        k32.CloseHandle.argtypes = [wintypes.HANDLE]
    except Exception as e:
        raise UnsafeOpen("安全な開き方を使えないため解析しません（%s）" % e)
    # GENERIC_READ / FILE_SHARE_READ|WRITE|DELETE / OPEN_EXISTING / FILE_FLAG_SEQUENTIAL_SCAN
    h = fn(path, 0x80000000, 0x7, None, 3, 0x08000000, None)
    if h is None or h == ctypes.c_void_p(-1).value:
        raise ctypes.WinError(ctypes.get_last_error())
    try:
        fd = msvcrt.open_osfhandle(h, os.O_RDONLY | getattr(os, "O_BINARY", 0))
    except Exception as e:
        k32.CloseHandle(h)
        raise UnsafeOpen("安全な開き方を使えないため解析しません（%s）" % e)
    return os.fdopen(fd, "rb")


class UnsafeOpen(Exception):
    pass


def in_use_by_office(path):
    """PowerPointで開かれている間は「~$ファイル名」の鍵ファイルがある。あれば触らない（stat のみで確認）。"""
    d, n = os.path.split(path)
    for c in {"~$" + n, "~$" + n[2:] if len(n) > 2 else "", ".~lock." + n + "#"}:   # PowerPoint / LibreOffice
        if not c:
            continue
        try:
            os.stat(long_path(os.path.join(d, c)))
            return True
        except (FileNotFoundError, NotADirectoryError):
            continue
        except (OSError, ValueError):
            return True   # 確認できないとき（ネットワークの一時的な不調など）も触らない側に倒す
    return False


_MK_SEP = re.compile(r"[\s_\-\u2010-\u2015\u2212\u30fb.,\u3001\u3002()\[\]\u3010\u3011\u300c-\u300f\u3014\u3015"
                     r"\u2605\u2606\u25c6\u25c7\u25ce\u25cf\u25cb\u25a0\u25a1\u203b\u266a\u25b2\u25b3\u25bc\u25bd\u3007\u2713\u2714\u2611\u2b50\ufe0f!?#*+=~^:;'\"]+")   # ★☆◆◇◎●○■□※♪▲△▼▽〇 などの飾りも無視


_MK_CODE = r"(?:\d{4}[-_.]?\d{1,2}[-_.]?\d{1,2}|[A-Za-z]{1,3}\d{1,4}(?:[-‐]\d{1,4})?|\d{1,4}[-‐]\d{1,4}|No\.?\d{1,4})"   # 日付（2026-10-23）・演題番号（A01・S1-01・No.1）
_MK_NUM = re.compile(r"^\s*(?:(?:[(\[（【]" + _MK_CODE + r"[)\]）】][\s_\-.・]*|" + _MK_CODE + r"[\s_\-.・]+|\d{1,4}[\s_.・]+(?=\d)))*"
                     r"[(\[（【]?\d{0,4}[)\]）】]?[\s_\-.・]*")      # 先頭の番号（00_ / 17- / (3) / A01_ / S1-01_ / 2026-10-23_ など。くり返しも）
_MK_TAIL = re.compile(r"^(?:み|済|済み|有|使用)?(?:の?コピー|copy|\d)*$")            # 後ろに付いてよいもの（受付済み・「- コピー (2)」など）


# セッションのフォルダに直接置かれた、番号付きのメモ（03_はPC持ち込み.txt など）：発表ファイルの無い演者の枠として並べる
_NOTE_SLOT = re.compile(r"^\s*\d{1,3}[\s_\-.・]+.*\.txt$", re.I)


def mark_stem(name):
    """目印の照合に使う名前：拡張子と先頭の番号を除き、mark_norm でそろえたもの。"""
    stem = name.rsplit(".", 1)[0] if "." in name else name
    while "." in stem and ext_of(stem) in CATS[5][1]:      # 「16_取得済.jpg.jpg」（拡張子を隠した表示で名前に .jpg を付けた）も同じに
        stem = stem.rsplit(".", 1)[0]
    return mark_norm(_MK_NUM.sub("", unicodedata.normalize("NFKC", stem), count=1))


META_DIRS_N = None   # mark_norm を定義した後で作る


def mark_match(marks, name):
    """目印の文字で「始まる」ものだけを目印にする。後ろに別の言葉が続くもの（受付済の資料.png・Backup_図1.png など）は
    データとして扱う（データの画像を目印と取り違えて数えない・消さないため）。
    英字だけの目印（Backup など）は、データの画像の名前にも使われやすいので、名前全体がその言葉のときだけ（番号の付け足しも不可）。"""
    st = mark_stem(name)
    st0 = None
    for k, role, label, i in marks:          # 長いキーワードから順に
        if k.isascii() and k.isalpha():
            if st0 is None:
                stem = name.rsplit(".", 1)[0] if "." in name else name
                st0 = mark_norm(re.sub(r"^\s*[(\[（【]?\d{1,4}[)\]）】]?[\s_\-.・]*", "", unicodedata.normalize("NFKC", stem), count=1))
            if st0 == k:
                return role, label, i
            continue
        if st.startswith(k) and _MK_TAIL.match(st[len(k):]):
            return role, label, i
    return None


_MK_OKURI = (("持ち込み", "持込"), ("持込み", "持込"), ("持ち込", "持込"), ("受け付け", "受付"), ("受付け", "受付"),
             ("受け付", "受付"), ("受け取り", "受取"), ("受取り", "受取"), ("受け取", "受取"), ("取り下げ", "取下げ"),
             ("有り", "有"), ("あり", "有"), ("アリ", "有"), ("無し", "なし"),
             ("持ち上げ", "持上"), ("持上げ", "持上"), ("預かり", "預り"))   # 演台持ち上げ／演台持上、事前預かり／事前預り   # 音声あり／音声有、動画アリ／動画有 も同じ


def mark_norm(s):
    """目印の照合用：全角半角・大文字小文字をそろえ、空白・_・-・括弧（【】など）を取り除く。
    送り仮名の違い（持ち込み／持込、受け取り／受取、取り下げ／取下げ など）も同じとみなす。"""
    t = unicodedata.normalize("NFKC", str(s)).lower()
    t = "".join(c for c in t if unicodedata.category(c) != "Cf")    # 見えない文字（ゼロ幅スペースなど）は無視
    t = _MK_SEP.sub("", t)
    for a, b in _MK_OKURI:
        t = t.replace(a, b)
    return t


META_DIRS_N = {mark_norm(x) for x in META_DIRS}


def compile_marks(cfg):
    out = []
    for i, m in enumerate(cfg.get("marks") or []):
        k = mark_norm(m.get("w", ""))
        if k:
            out.append((k, m.get("role") if m.get("role") in MARK_ROLES else "info", str(m.get("w")).strip(), i))
    out.sort(key=lambda x: -len(x[0]))   # 長いキーワードを優先（「OP卓PC 発表者ツール」と「発表者ツール」など）
    return out


def migrate_marks(raw):
    """v1.10 の「受付済」「会場取得済」の設定（mark_recv / mark_got）を、目印の一覧へ移す。"""
    out = [dict(m) for m in DEFAULT_MARKS]
    have = {mark_norm(m["w"]) for m in out}
    for key, role in (("mark_recv", "recv"), ("mark_got", "got")):
        v = raw.get(key)
        if isinstance(v, list):
            for w in v:
                k = mark_norm(w)
                if k and k not in have:
                    have.add(k)
                    out.append({"w": str(w).strip()[:40], "role": role})
    return out


COI_MATCH_REV = "3"   # 照合のしかたを変えたら上げる（解析結果を作り直す）


def coi_signature(words):
    return hashlib.sha1(("r" + COI_MATCH_REV + "\n" + "\n".join(words)).encode("utf-8")).hexdigest()[:12]


def compile_coi(words):
    asc, ja = [], []
    for w in words:
        w = unicodedata.normalize("NFKC", str(w)).strip()
        if not w:
            continue
        if re.fullmatch(r"[\x20-\x7e]+", w):
            if re.fullmatch(r"[A-Za-z]{2,6}", w):
                # COI などの短い略語：続けて書いたもの（COI・CoI）か、大文字の間に空白・点があるもの（「ＣＯ　Ｉ」「C.O.I」）。
                # ハイフン（「Co-I」＝共同研究者）や、段落・改行をまたぐもの（「…CO」＋改行＋「I度」）は COI としない
                spaced = "[ \t\u3000.・]*".join(re.escape(c.upper()) for c in w)
                pat = "(?:" + re.escape(w) + "|(?-i:" + spaced + "))"
            else:
                # 「Conflicts of Interest」「Conflict-of-Interest」「Conflict of<改行>Interest」も拾う（複数形・ハイフン・改行）
                ws = re.split(r"[\s\-]+", w)
                sep = r"[\s\-\u2010-\u2015_・]*" if len(ws) > 1 else ""
                pat = sep.join(re.escape(x) + ("s?" if len(ws) > 1 and x[-1:].isalpha() else "") for x in ws)
            if w[0].isalnum():
                pat = r"(?<![A-Za-z])" + pat
            if len(w) <= 4 and w[-1].isalnum():   # COI など短い略語は語の一部に一致させない（「COIs」は可）
                pat += r"s?(?![A-Za-z])"
            asc.append(pat)
        else:
            ja.append(re.escape(re.sub(r"\s+", "", w)))
    return (re.compile("|".join(asc), re.I) if asc else None,
            re.compile("|".join(ja), re.I) if ja else None)


def slide_texts(root):
    """スライドの文字：段落ごと（改行 a:br は空白）＋図形・表のセルごとに段落をつないだもの
    （「Conflict of」「Interest」や「利益」「相反」が別の行・段落に分かれていても見つけるため）"""
    br = "{%s}br" % NS_A
    out = []
    for body in list(root.iter("{%s}txBody" % NS_P)) + list(root.iter("{%s}txBody" % NS_A)):
        paras = []
        for p in body.iter(T_A_P):
            paras.append("".join(("\n" if el.tag == br else (el.text or "")) for el in p.iter() if el.tag in (T_A_T, br)))
        paras = [x for x in paras if x.strip()]
        out += paras
        if len(paras) > 1:
            out.append("\n".join(paras))
    return out


def _coi_find(coi, texts):
    a, j = coi
    for raw in texts:
        t = unicodedata.normalize("NFKC", raw or "")
        m = a.search(t) if a else None
        if not m and j:
            m = j.search(re.sub(r"\s+", "", t))
        if m:   # 判定は全角/半角をそろえて行い、表示はスライドの原文のまま
            return m.group(0), re.sub(r"\s+", " ", raw or "").strip()[:70]
    return None


def _resolve(base_dir, target):
    if target.startswith("/"):
        return target.lstrip("/")
    return posixpath.normpath(posixpath.join(base_dir, target))


def _link_status(tgt, pptx_dir):
    """リンク動画の参照先。NAS上の相対パスだけ存在確認（stat）する。(状態, 表示用, 見つかったファイルのパス or None) を返す。"""
    t = tgt.strip()
    low = t.lower()
    if re.match(r"^(https?|rtsp|rtmp|mms)://", low):
        return "online", t, None
    if low.startswith("file:"):
        t = unquote(t[5:])
        if t.startswith("///") or (t.startswith("/") and not t.startswith("//")):
            t = "/" + t.lstrip("/")          # ローカルのパス（file:///C:/… や file:///Users/…）
            if re.match(r"^/[A-Za-z]:", t):
                t = t[1:]
        # file://サーバー/共有/… はネットワーク上の場所（UNC）のまま
    else:
        t = unquote(t)
    if re.match(r"^[A-Za-z]:[\\/]", t):
        return "abs", t.replace("/", "\\"), None
    if t.startswith(("\\\\", "//")):
        return "unc", t.replace("/", "\\"), None
    if t.startswith("/"):
        return "abs", t, None
    rel = t.replace("\\", "/")
    p = os.path.normpath(os.path.join(pptx_dir, *[x for x in rel.split("/") if x]))
    try:
        ok = os.path.isfile(p)
    except OSError:
        ok = False
    return ("here" if ok else "missing"), t, (p if ok else None)


# ---------------------------------------------------------------- 動画の形式（コーデック）判定
# 動画ファイルの「箱の見出し」と、形式情報（moov）だけを読む。映像データ本体は読まない。
# 判定の根拠：PowerPoint(Windows)の推奨は H.264 + AAC の MP4。Windows標準の H.264 デコーダは
# Baseline / Main / High（8bit・4:2:0）・レベル5.1まで。HEVC は別途「HEVC拡張」が必要。ProRes は非対応。
PROBE_MOOV_MAX = 48 * 1024 * 1024     # moov（形式情報）の上限
PROBE_SEQ_MAX = 64 * 1024 * 1024      # 圧縮されたZIPメンバーを前から読むときの上限
PROBE_TOTAL_MAX = 320 * 1024 * 1024   # 1つのPowerPointで、動画の形式確認のために読む量の合計の上限
VIDEO_LIST_MAX = 2000                 # 1つのPowerPointで記録する動画・音声の数の上限（本数に制限はかけない前提の安全弁）
PRORES = {"apcn", "apch", "apcs", "apco", "ap4h", "ap4x", "aprn", "aprh"}
H264_OK = {66: "Baseline", 77: "Main", 100: "High"}
H264_NG = {110: "High 10（10bit）", 122: "High 4:2:2", 244: "High 4:4:4", 44: "CAVLC 4:4:4"}


class _ProbeStop(Exception):
    pass


class _Meter:
    """1つのPowerPointの中の動画すべてで共有する、読み取り量の残り。"""
    def __init__(self, left):
        self.left = left

    def take(self, n):
        self.left -= n
        if self.left < 0:
            raise _ProbeStop("動画が多く、読み取り量の上限に達したため省略しました。試写で確認を")


class _DirectReader:
    """ファイル（またはZIP内の無圧縮メンバー）を、必要な位置だけシークして読む。"""
    def __init__(self, f, base, size, meter=None):
        self.f, self.base, self.size, self.used, self.meter = f, base, size, 0, meter

    def read_at(self, off, n):
        if off >= self.size:
            return b""
        n = min(n, self.size - off)
        self.used += n
        if self.used > PROBE_MOOV_MAX + (1 << 20):
            raise _ProbeStop("読み取り量の上限")
        if self.meter:
            self.meter.take(n)
        self.f.seek(self.base + off)
        return self.f.read(n)


class _SeqReader:
    """ZIP内の圧縮メンバー：前から順に読むしかないので、上限までで打ち切る（直前に読んだ分だけ手元に残す）。"""
    def __init__(self, fp, size, meter=None):
        self.fp, self.size, self.meter = fp, size, meter
        self.buf, self.boff = b"", 0        # 手元にある範囲 [boff, boff+len(buf))

    def _read(self, n):
        b = self.fp.read(n)
        if self.meter and b:
            self.meter.take(len(b))
        return b

    def read_at(self, off, n):
        if off < self.boff:
            raise _ProbeStop("後戻りできません")
        if off + n > PROBE_SEQ_MAX:
            raise _ProbeStop("形式情報がファイルの後ろにあり、確認できません")
        end = self.boff + len(self.buf)
        if off >= end:
            skip = off - end
            while skip > 0:
                b = self._read(min(skip, 1 << 20))
                if not b:
                    return b""
                skip -= len(b)
            self.buf, self.boff = b"", off
        else:
            self.buf, self.boff = self.buf[off - self.boff:], off
        while len(self.buf) < n:
            b = self._read(n - len(self.buf))
            if not b:
                break
            self.buf += b
        return self.buf[:n]


def _boxes(buf, start, end):
    """メモリ上のMP4ボックスを列挙（type, payload_start, box_end）。"""
    off = start
    while off + 8 <= end:
        size, typ = struct.unpack(">I4s", buf[off:off + 8])
        hdr = 8
        if size == 1:
            if off + 16 > end:
                return
            size = struct.unpack(">Q", buf[off + 8:off + 16])[0]
            hdr = 16
        elif size == 0:
            size = end - off
        if size < hdr or off + size > end:
            return
        yield typ.decode("latin-1"), off + hdr, off + size
        off += size


def _child(buf, start, end, name):
    for t, a, b in _boxes(buf, start, end):
        if t == name:
            return a, b
    return None


def _video_entry(buf, a, b, fmt):
    """VisualSampleEntry（a=中身の先頭, b=終わり）から、形式名と判定を返す。"""
    out = {"vc": fmt}
    if a + 78 <= b:
        w, h = struct.unpack(">HH", buf[a + 24:a + 28])
        out["w"], out["h"] = w, h
    kids = (a + 78, b)
    if fmt in ("avc1", "avc3"):
        c = _child(buf, kids[0], kids[1], "avcC")
        prof = lvl = None
        if c and c[1] - c[0] >= 4:
            prof, lvl = buf[c[0] + 1], buf[c[0] + 3]
        out["name"] = "H.264" + (" %s" % (H264_OK.get(prof) or H264_NG.get(prof) or ("Extended" if prof == 88 else "profile %s" % prof))
                                 if prof else "")
        if lvl:
            out["name"] += " L%d.%d" % (lvl // 10, lvl % 10)
        if prof in H264_NG:
            out["v"], out["why"] = "bad", "Windows標準のH.264再生は8bit・4:2:0（High以下）まで。この形式は再生できない可能性が高い"
        elif prof and prof not in H264_OK:
            out["v"], out["why"] = "warn", "一般的でないH.264のプロファイル（%s）。会場PCで試写を" % (
                "Extended" if prof == 88 else prof)
        elif lvl and lvl > 51:
            out["v"], out["why"] = "warn", "Windows標準のH.264再生の対応はレベル5.1まで。試写で確認を"
    elif fmt in ("hvc1", "hev1", "dvh1", "dvhe"):
        out["name"] = "HEVC（H.265）" + (" Dolby Vision" if fmt.startswith("dvh") else "")
        out["v"], out["why"] = "bad", "Windowsは「HEVC拡張」が入っていないと再生できない（iPhone撮影の動画に多い）"
    elif fmt in PRORES:
        out["name"] = "Apple ProRes"
        out["v"], out["why"] = "bad", "Windowsでは再生できない（Macで書き出した動画に多い）"
    elif fmt == "av01":
        out["name"] = "AV1"
        out["v"], out["why"] = "warn", "Windowsに「AV1拡張」がないと再生できない場合がある"
    elif fmt in ("vp08", "vp09"):
        out["name"] = "VP8" if fmt == "vp08" else "VP9"
        out["v"], out["why"] = "warn", "MP4/MOV内のVPx。会場PCで試写を"
    elif fmt == "mp4v":
        out["name"] = "MPEG-4 Part 2"
    elif fmt in ("jpeg", "mjpa", "mjpb"):
        out["name"] = "Motion JPEG"
    elif fmt in ("h263", "s263"):
        out["name"] = "H.263"
    elif fmt in ("AVdn", "AVdh"):
        out["name"] = "Avid DNxHD/HR"
        out["v"], out["why"] = "bad", "Windows標準では再生できない"
    else:
        out["name"] = fmt.strip() or "不明"
        out["v"], out["why"] = "warn", "一般的でない形式（%s）。会場PCで試写を" % fmt.strip()
    if out.get("w") and out.get("h") and (out["w"] > 4096 or out["h"] > 2304) and not out.get("v"):
        out["v"], out["why"] = "warn", "解像度が大きい（%d×%d）。会場PCで試写を" % (out["w"], out["h"])
    return out


def _audio_entry(buf, a, b, fmt):
    if fmt == "mp4a":
        name = "AAC"
        c = _child(buf, a + 28, b, "esds")
        if c:
            body = buf[c[0] + 4:c[1]]
            i = body.find(b"\x04")
            while 0 <= i < len(body) - 2:
                j = i + 1
                while j < len(body) and body[j] & 0x80 and j - i < 4:
                    j += 1
                if j + 1 < len(body):
                    oti = body[j + 1]
                    if oti in (0x69, 0x6B):
                        name = "MP3"
                    break
                i = body.find(b"\x04", i + 1)
        return {"name": name}
    if fmt in ("lpcm", "sowt", "twos", "in24", "in32", "fl32", "fl64", "raw ", "ulaw", "alaw"):
        return {"name": "PCM"}
    if fmt == "alac":
        return {"name": "ALAC"}
    if fmt == ".mp3":
        return {"name": "MP3"}
    if fmt in ("ac-3", "ec-3"):
        return {"name": "Dolby Digital" + (" Plus" if fmt == "ec-3" else ""), "v": "warn",
                "why": "音声がDolby形式。音が出ない場合があるので試写を"}
    return {"name": fmt.strip() or "不明", "v": "warn", "why": "一般的でない音声形式（%s）。試写を" % fmt.strip()}


def _parse_moov(buf):
    vids, auds = [], []
    mv = _child(buf, 0, len(buf), "moov")
    if not mv:
        return vids, auds
    for t, a, b in _boxes(buf, mv[0], mv[1]):
        if t != "trak":
            continue
        md = _child(buf, a, b, "mdia")
        if not md:
            continue
        hd = _child(buf, md[0], md[1], "hdlr")
        handler = buf[hd[0] + 8:hd[0] + 12].decode("latin-1") if hd and hd[1] - hd[0] >= 12 else ""
        mi = _child(buf, md[0], md[1], "minf")
        st = mi and _child(buf, mi[0], mi[1], "stbl")
        sd = st and _child(buf, st[0], st[1], "stsd")
        if not sd or sd[1] - sd[0] < 16:
            continue
        e0 = sd[0] + 8
        esize, efmt = struct.unpack(">I4s", buf[e0:e0 + 8])
        efmt = efmt.decode("latin-1")
        ea, eb = e0 + 8, min(e0 + esize, sd[1])
        if handler == "vide":
            vids.append(_video_entry(buf, ea, eb, efmt))
        elif handler == "soun":
            auds.append(_audio_entry(buf, ea, eb, efmt))
    return vids, auds


def probe_video(reader, name):
    """動画の形式を判定して {container, video, audio, v(ok/warn/bad), why} を返す。"""
    head = reader.read_at(0, 16)
    if len(head) < 12:
        return {"container": "不明", "v": "warn", "why": "ファイルが短すぎます"}
    if head[:4] == b"RIFF" and head[8:12] == b"AVI ":
        return {"container": "AVI", "v": "warn", "why": "旧形式（AVI）。PowerPoint 2505以降は対応が限定的で、再生時に変換が入る。試写を"}
    if head[:16] == bytes.fromhex("3026b2758e66cf11a6d900aa0062ce6c"):
        return {"container": "WMV/ASF", "v": "warn", "why": "旧形式（WMV）。PowerPoint 2505以降は対応が限定的で、再生時に変換が入る。試写を"}
    if head[:4] in (b"\x00\x00\x01\xba", b"\x00\x00\x01\xb3"):
        return {"container": "MPEG-1/2", "v": "warn", "why": "旧形式（MPEG-2）。PowerPoint 2505以降は対応が限定的。試写を"}
    if head[:4] == b"\x1a\x45\xdf\xa3":
        return {"container": "WebM/MKV", "v": "warn", "why": "WebM/MKV。音声がVorbisなどだと拡張が必要。試写を"}
    typ = head[4:8]
    if typ not in (b"ftyp", b"moov", b"mdat", b"wide", b"free", b"skip", b"pnot", b"uuid"):
        return {"container": "不明", "v": "warn", "why": "動画の形式を判別できません。試写を"}
    container = "MOV" if (typ == b"ftyp" and head[8:12] == b"qt  ") or typ in (b"wide", b"pnot", b"mdat") \
        else ("MP4" if typ == b"ftyp" else "MP4/MOV")
    off, n = 0, 0
    while n < 10000:
        n += 1
        h = reader.read_at(off, 16)
        if len(h) < 8:
            break
        size, t = struct.unpack(">I4s", h[:8])
        if size == 1 and len(h) >= 16:
            size = struct.unpack(">Q", h[8:16])[0]
        elif size == 0:
            size = reader.size - off
        if size < 8:
            break
        if t == b"moov":
            if size > PROBE_MOOV_MAX:
                raise _ProbeStop("形式情報が大きすぎます")
            vids, auds = _parse_moov(reader.read_at(off, size))
            if not vids:
                return {"container": container, "v": "warn", "why": "映像トラックが見つかりません"}
            v = vids[0]
            out = {"container": container, "video": v["name"], "audio": auds[0]["name"] if auds else "なし"}
            if v.get("w"):
                out["res"] = "%d×%d" % (v["w"], v["h"])
            worst = [x for x in [v] + auds if x.get("v") == "bad"] or [x for x in [v] + auds if x.get("v") == "warn"]
            if worst:
                out["v"], out["why"] = worst[0]["v"], worst[0]["why"]
            else:
                out["v"] = "ok"
            return out
        off += size
    return {"container": container, "v": "warn", "why": "形式情報（moov）が見つかりません。試写を"}


def probe_zip_member(f, z, name, meter=None):
    info = z.getinfo(name)
    if info.flag_bits & 0x1:
        return {"container": "不明", "v": "warn", "why": "暗号化されています"}
    if info.compress_type == zipfile.ZIP_STORED:
        f.seek(info.header_offset)
        lh = f.read(30)
        if len(lh) < 30 or lh[:4] != b"PK\x03\x04":
            raise _ProbeStop("ZIPの構造が読めません")
        nlen, elen = struct.unpack("<HH", lh[26:30])
        return probe_video(_DirectReader(f, info.header_offset + 30 + nlen + elen, info.file_size, meter), name)
    with z.open(name) as fp:
        return probe_video(_SeqReader(fp, info.file_size, meter), name)


def probe_file(path, meter=None):
    """リンク動画（同じフォルダにある実ファイル）の形式。開き方は解析と同じ安全な読み取り専用。"""
    f = open_ro(path)
    try:
        st0 = os.fstat(f.fileno())
        r = probe_video(_DirectReader(f, 0, st0.st_size, meter), path)
        st1 = os.fstat(f.fileno())
        if (st0.st_size, st0.st_mtime_ns) != (st1.st_size, st1.st_mtime_ns):
            raise _ProbeStop("読み取り中に変更されました")
        return r
    finally:
        f.close()


def analyze_pptx(path, coi):
    def fail(msg, retry=False):
        return {"v": ANA_VERSION, "ok": False, "error": msg, "retry": retry}
    try:
        f = open_ro(path)
    except UnsafeOpen as e:
        return fail(str(e))
    except OSError as e:
        busy = getattr(e, "winerror", None) in (32, 33) or e.errno in (errno.EBUSY, errno.EAGAIN)
        return fail("開けません: " + _err(e), retry=busy or isinstance(e, (TimeoutError, ConnectionError)))
    try:
        st0 = os.fstat(f.fileno())
        try:
            z = zipfile.ZipFile(f)
        except zipfile.BadZipFile:
            f.seek(0)
            if f.read(8) == OLE_MAGIC:
                return fail("パスワード付き（暗号化）か、拡張子だけ変えた旧形式(.ppt)のため解析できません")
            return fail("PowerPointとして読めません（破損・コピー途中の可能性）", retry=True)
        with z:
            if len(z.infolist()) > 100000:
                return fail("ファイル内の部品が多すぎるため解析できません")
            res = _parse_pptx(z, path, coi, f)
        st1 = os.fstat(f.fileno())
        if (st0.st_size, st0.st_mtime_ns) != (st1.st_size, st1.st_mtime_ns):
            return fail("読み取り中にファイルが変更されました", retry=True)
        return res
    except (KeyError, ET.ParseError, ValueError, zipfile.BadZipFile, EOFError, RuntimeError,
            NotImplementedError, IndexError, zlib.error, lzma.LZMAError) as e:
        return fail("解析できません（ファイルが壊れている可能性）: %s" % e)
    except OSError as e:
        return fail("読み取りエラー: " + _err(e), retry=True)
    except Exception as e:      # 想定外でも「解析中」のまま止まらないように、結果として返す
        return fail("解析できません: %s: %s" % (type(e).__name__, e))
    finally:
        f.close()


def _parse_pptx(z, path, coi, f=None):
    names = set(z.namelist())
    budget = [200 * 1024 * 1024]

    def rd(name):
        info = z.getinfo(name)
        if info.file_size > 16 * 1024 * 1024:
            raise ValueError("XMLが大きすぎます: " + name)
        budget[0] -= info.file_size
        if budget[0] < 0:
            raise ValueError("XMLの合計が大きすぎます")
        return z.read(name)

    def rels_of(part):
        d, b = posixpath.split(part)
        rp = posixpath.join(d, "_rels", b + ".rels")
        if rp not in names:
            return []
        root = ET.fromstring(rd(rp))
        return [(r.get("Id"), r.get("Type") or "", r.get("Target") or "", r.get("TargetMode") or "")
                for r in root.iter("{%s}Relationship" % NS_PR)]

    pres_part = "ppt/presentation.xml"
    if pres_part not in names:
        for _i, typ, tgt, _m in rels_of(""):
            if typ.endswith("/officeDocument"):
                pres_part = _resolve("", tgt)
    pres = ET.fromstring(rd(pres_part))
    if pres.tag.startswith("{http://purl.oclc.org/ooxml/"):
        return {"v": ANA_VERSION, "ok": False,
                "error": "「Strict Open XML」形式のため解析できません（通常の .pptx で保存し直すと解析できます）"}
    pdir = posixpath.dirname(pres_part)
    prel = {}
    props_part = posixpath.join(pdir, "presProps.xml")
    for rid, typ, tgt, mode in rels_of(pres_part):
        prel[rid] = (typ, tgt, mode)
        if typ.endswith("/presProps"):
            props_part = _resolve(pdir, tgt)
    order = []
    lst = pres.find("{%s}sldIdLst" % NS_P)
    if lst is not None:
        for s in lst.findall("{%s}sldId" % NS_P):
            rid = s.get("{%s}id" % NS_R)
            if rid in prel:
                order.append(_resolve(pdir, prel[rid][1]))

    use_timings, loop, kiosk = True, False, False
    if props_part in names:
        sp = ET.fromstring(rd(props_part)).find("{%s}showPr" % NS_P)
        if sp is not None:
            use_timings = sp.get("useTimings", "1") not in ("0", "false")
            loop = sp.get("loop", "0") in ("1", "true")
            kiosk = sp.find("{%s}kiosk" % NS_P) is not None

    hidden, auto, noclick, coi_hits = [], [], [], []
    media, links, other = {}, {}, {}
    pptx_dir = os.path.dirname(path)
    for n, part in enumerate(order[:2000], 1):
        if part not in names:
            continue
        root = ET.fromstring(rd(part))
        if root.get("show") in ("0", "false"):
            hidden.append(n)
        tr = root.find(".//{%s}transition" % NS_P)
        if tr is not None:
            tm = tr.get("advTm")
            if tm:
                try:
                    auto.append([n, round(int(tm) / 1000.0, 1)])
                except ValueError:
                    pass
            if tr.get("advClick") in ("0", "false"):
                noclick.append(n)
        texts = slide_texts(root)
        sdir = posixpath.dirname(part)
        srels = rels_of(part)
        internal = {rid for rid, _t, _g, mode in srels if mode.lower() != "external"}
        # 動画・音声を埋め込んである図形では、a:videoFile などの「リンク」側は使われない
        # （PowerPoint 2010以降は p14:media の埋め込みを再生する）。そのリンクは外部動画として扱わない。
        unused_link = set()
        for pic in root.iter("{%s}pic" % NS_P):
            if any(el.get("{%s}embed" % NS_R) in internal for el in pic.iter("{%s}media" % NS_P14)):
                for tag in ("videoFile", "audioFile", "quickTimeFile", "wavAudioFile"):
                    for el in pic.iter("{%s}%s" % (NS_A, tag)):
                        unused_link.add(el.get("{%s}link" % NS_R))
        for rid, typ, tgt, mode in srels:
            t = typ.rsplit("/", 1)[-1]
            ext = mode.lower() == "external"
            if ext and tgt.strip().upper() in ("", "NULL"):
                continue   # 参照先が「NULL」のダミー（変換・編集ツールが残すことがある）。実体がないので無視
            if ext and rid in unused_link:
                continue
            if t in ("video", "media", "audio"):
                key = (tgt if ext else _resolve(sdir, tgt), ext)
                m = media.get(key)
                if m is None:
                    fname = unquote(tgt.replace("\\", "/")).rstrip("/").rsplit("/", 1)[-1]
                    av = t if t in ("video", "audio") else ("audio" if ext_of(fname) in AUDIO_EXTS else "video")
                    m = {"s": [], "name": fname, "av": av}
                    if ext:
                        st, disp, lp = _link_status(tgt, pptx_dir)
                        m.update(kind="online" if st == "online" else "link", st=st, target=disp)
                        if lp:
                            m["_lp"] = lp
                    else:
                        m.update(kind="embed", size=z.getinfo(key[0]).file_size if key[0] in names else None, _part=key[0])
                    media[key] = m
                elif t in ("video", "audio"):
                    m["av"] = t
                if n not in m["s"]:
                    m["s"].append(n)
            elif t == "hyperlink" and ext:
                e = links.setdefault(tgt, {"url": tgt, "s": []})
                if n not in e["s"]:
                    e["s"].append(n)
            elif ext:
                e = other.setdefault(tgt, {"type": t, "target": tgt, "s": []})
                if n not in e["s"]:
                    e["s"].append(n)
            elif t == "diagramData":   # SmartArt の文字
                dp = _resolve(sdir, tgt)
                if dp in names:
                    sa = ["".join(x.text or "" for x in p.iter(T_A_T)) for p in ET.fromstring(rd(dp)).iter(T_A_P)]
                    texts += sa + ["\n".join(x for x in sa if x.strip())]
        hit = _coi_find(coi, texts)
        if hit:
            coi_hits.append({"s": n, "kw": hit[0], "text": hit[1]})

    vids = [m for m in media.values() if m["av"] == "video"]
    auds = [m for m in media.values() if m["av"] == "audio"]
    # 動画の形式（会場PCで再生できるか）。見出しと形式情報だけを読む。失敗しても解析全体は止めない
    # 動画が何本あっても全部確認する。読む量の合計には上限があり、超えた分は「省略」と明示する。
    # 安く確認できるもの（無圧縮で埋め込まれた動画・リンク動画＝見出しと形式情報だけ読めばよい）を先に、
    # 圧縮されて埋め込まれた動画（前から順に読むしかない）を後にする
    def cost(m):
        if m["kind"] == "embed" and m.get("_part"):
            key = _resolve("", m["_part"])
            if key in names and z.getinfo(key).compress_type != zipfile.ZIP_STORED:
                return 1
        return 0
    meter = _Meter(PROBE_TOTAL_MAX)
    for m in sorted(vids[:VIDEO_LIST_MAX], key=cost):
        lp = m.pop("_lp", None)
        try:
            if m["kind"] == "embed" and f is not None:
                key = _resolve("", m.get("_part", "")) if m.get("_part") else None
                if key and key in names:
                    m["fmt"] = probe_zip_member(f, z, key, meter)
            elif lp and ext_of(lp) in VIDEO_EXTS:
                m["fmt"] = probe_file(lp, meter)
        except Exception as e:      # 1本の動画の確認に失敗しても、ほかの動画と解析全体は続ける
            m["fmt"] = {"container": "不明", "v": "unk", "why": "形式を確認できません（%s）" % (str(e) or type(e).__name__)}
    for m in list(media.values()):
        m.pop("_lp", None)
        m.pop("_part", None)
    return {"v": ANA_VERSION, "ok": True, "slides": len(order), "hidden": hidden[:1000],
            "video": vids[:VIDEO_LIST_MAX], "audio": auds[:VIDEO_LIST_MAX], "n_video": len(vids), "n_audio": len(auds),
            "links": list(links.values())[:80],
            "other": list(other.values())[:40], "coi": coi_hits[:10], "auto": auto[:2000],
            "noclick": noclick[:2000], "use_timings": use_timings, "loop": loop, "kiosk": kiosk,
            "n_links": len(links), "n_other": len(other)}


def ana_sum(r):
    if not r.get("ok"):
        return {"err": r.get("error") or "解析できません"}
    v = r["video"]
    return {"slides": r["slides"], "video": r.get("n_video", len(v)),
            "vlink": sum(1 for x in v if x["kind"] != "embed"),
            "vbad": sum(1 for x in v if x.get("st") in ("missing", "abs")),
            "vfbad": sum(1 for x in v if (x.get("fmt") or {}).get("v") == "bad"),
            "vfwarn": sum(1 for x in v if (x.get("fmt") or {}).get("v") == "warn"),
            "abad": sum(1 for x in (r.get("audio") or []) if x.get("kind") != "embed" and x.get("st") in ("missing", "abs")),
            "links": r.get("n_links", len(r["links"])), "other": r.get("n_other", len(r["other"])),
            "coi": bool(r["coi"]),
            "auto": len(r["auto"]) if r["use_timings"] else 0,
            "auto_off": len(r["auto"]) if not r["use_timings"] else 0,
            "noclick": len(r["noclick"]), "kiosk": bool(r["kiosk"])}


def ana_text(s):
    if s.get("err"):
        return "解析不可（%s）" % s["err"]
    parts = [
        "動画なし" if not s["video"] else "動画あり(%d%s)" % (s["video"], "・外部%d" % s["vlink"] if s["vlink"] else "")
        + ("・再生できない形式%d" % s["vfbad"] if s.get("vfbad") else "") + ("・形式要確認%d" % s["vfwarn"] if s.get("vfwarn") else "")
        + ("・音声リンク切れ%d" % s["abad"] if s.get("abad") else ""),
        "リンクなし" if not s["links"] else "リンクあり(%d)" % s["links"],
        "COIあり" if s["coi"] else "COIなし",
        "自動送りなし" if not s["auto"] else "自動送りあり(%d枚)" % s["auto"],
        "クリック無効あり(自動プレゼン)" if s["kiosk"] else ("クリック無効あり(%d枚)" % s["noclick"] if s["noclick"] else "クリック無効なし"),
    ]
    return " / ".join(parts)


def ana_warn(s):
    return bool(s.get("err") or s.get("vlink") or not s.get("coi") or s.get("noclick") or s.get("kiosk")
                or s.get("vfbad") or s.get("vfwarn") or s.get("abad"))


# ---------------------------------------------------------------- local storage
def json_bytes(obj):
    """JSONをUTF-8のバイト列に。ファイル名に不正な文字（Mac/Linuxの壊れた名前など）があっても落ちないように。"""
    try:
        return json.dumps(obj, ensure_ascii=False, separators=(",", ":")).encode("utf-8")
    except UnicodeEncodeError:
        return json.dumps(obj, ensure_ascii=True, separators=(",", ":")).encode("ascii")


class LocalStore:
    """設定・ログ・スナップショットはすべてローカルのデータフォルダへ。NAS配下には絶対に書かない。"""

    # 無くなると現場で困るもの：ディスクに書き終わるのを待ち、控え（.bak）も残す。
    # 保存の途中で電源が落ちると中身が空・途中までになることがあるため、壊れていたら控えから戻す
    KEEP = {"config.json", "open_settings.json", "pair.json", "remote.json", "present.json", "got_marks.json"}

    def __init__(self, data_dir):
        self.dir = data_dir
        self.roots = []
        self.lock = threading.Lock()
        self.restored = []      # 控えから戻したファイルの名前（起動したときに知らせる）

    def path(self, name):
        return os.path.join(self.dir, name)

    def guard(self, target):
        for r in self.roots:
            if is_under(target, r):
                raise RuntimeError("監視フォルダ配下への書き込みは禁止: %s" % target)

    def write_json(self, name, obj):
        p = self.path(name)
        self.guard(p)
        b = json_bytes(obj)
        with self.lock:
            self._put(p, b, name in self.KEEP)
            if name in self.KEEP:
                self._put(p + ".bak", b, True)

    @staticmethod
    def _put(p, b, sync):
        tmp = p + ".tmp"
        with open(tmp, "wb") as f:
            f.write(b)
            if sync:
                f.flush()
                os.fsync(f.fileno())
        for i in range(6):
            try:
                os.replace(tmp, p)
                return
            except PermissionError:      # Windows：ウイルス対策ソフトなどが一瞬つかんでいる
                if i == 5:
                    raise
                time.sleep(0.05 * (i + 1))

    def read_json(self, name, default=None):
        p = self.path(name)
        try:
            with open(p, "r", encoding="utf-8") as f:
                return json.load(f)
        except FileNotFoundError:
            return default               # まだ無い（はじめて・消した）：控えからは戻さない
        except (OSError, ValueError):
            if name not in self.KEEP:
                return default
        try:
            with open(p + ".bak", "r", encoding="utf-8") as f:
                v = json.load(f)
        except (OSError, ValueError):
            return default
        try:                             # 壊れていたものは、あとで調べられるように残す
            os.replace(p, self.path("%s.broken-%s" % (name, time.strftime("%Y%m%d-%H%M%S"))))
        except OSError:
            pass
        self.restored.append(name)
        print("保存したファイル %s が壊れていたため、控えから戻しました（電源断などで書きかけになった可能性）" % name, flush=True)
        return v

    def append_line(self, name, obj):
        p = self.path(name)
        self.guard(p)
        with self.lock:
            with open(p, "ab") as f:
                f.write(json_bytes(obj) + b"\n")


def is_remote_path(p):
    """ネットワーク上の場所（UNC・ネットワークドライブ）か。アプリの保存先をNAS上に作らないための確認。"""
    ap = os.path.abspath(p)
    if ap.startswith(("\\\\", "//")):
        return True
    if IS_WIN:
        try:
            import ctypes
            return ctypes.windll.kernel32.GetDriveTypeW(ap[:3]) == 4       # DRIVE_REMOTE
        except Exception:
            return False
    return False


OP_DEST_NAME = "講演資料"


def desktop_dir():
    """このPCのユーザーのデスクトップ（場所を移していても実際の場所）。"""
    if IS_WIN:
        try:
            import ctypes
            buf = ctypes.create_unicode_buffer(520)
            if ctypes.windll.shell32.SHGetFolderPathW(None, 0x10, None, 0, buf) == 0 and buf.value:   # CSIDL_DESKTOPDIRECTORY
                return buf.value
        except Exception:
            pass
    return os.path.join(os.path.expanduser("~"), "Desktop")


def default_op_dest():
    """発表PCのコピー先の初期値：デスクトップ\講演資料（無ければコピーのときに自動で作る）。"""
    return os.path.join(desktop_dir(), OP_DEST_NAME)


def data_dir_candidates(home_env, folder, hidden):
    """保存先の候補：exe の横（ネットワーク上なら使わない）→ ローカルのアプリ用フォルダ → ホーム。"""
    home = os.environ.get(home_env, "")
    here = home if home and os.path.isdir(home) else os.path.dirname(os.path.abspath(__file__))
    cands = []
    if not is_remote_path(here):
        cands.append(os.path.join(here, folder))
    la = os.environ.get("LOCALAPPDATA", "")
    if la and not is_remote_path(la):
        cands.append(os.path.join(la, "SEVENTHWELL", folder))
    cands.append(os.path.join(os.path.expanduser("~"), hidden))
    return cands


def carry_over_renamed(data_dir, home_env, folder, old_top):
    """アプリ名の変更（SW_NAS_* → PADDOCK_*）で展開先のフォルダ名が変わったとき、
    同じ場所にある前の名前のフォルダから設定・記録を引き継ぐ（初回だけ。前のフォルダは読むだけで変更しない）。
    戻り値: 引き継ぎ元のフォルダ or None"""
    if os.path.exists(os.path.join(data_dir, "config.json")):
        return None
    home = os.environ.get(home_env, "")
    if not home or not os.path.isdir(home):
        return None
    par = os.path.dirname(os.path.abspath(home))
    cands = []
    for base in (par, os.path.dirname(par)):
        if not base or is_remote_path(base):
            continue
        try:
            names = sorted(e.name for e in os.scandir(base) if e.is_dir() and e.name.upper().startswith(old_top))
        except OSError:
            continue
        for n in names[:20]:
            cands += [os.path.join(base, n, folder), os.path.join(base, n, old_top, folder)]
    found = []
    me = os.path.normcase(os.path.abspath(data_dir))
    for d in cands:
        try:
            if os.path.normcase(os.path.abspath(d)) != me:
                found.append((os.stat(os.path.join(d, "config.json")).st_mtime, d))
        except OSError:
            pass
    if not found:
        return None
    src = max(found)[1]
    for e in os.scandir(src):
        try:
            if e.is_file() and not e.name.startswith(".probe"):
                shutil.copy2(e.path, os.path.join(data_dir, e.name))
            elif e.is_dir():
                shutil.copytree(e.path, os.path.join(data_dir, e.name), dirs_exist_ok=True)
        except OSError:
            pass
    return src


def pick_data_dir():
    # PADDOCK_SCOUT.exe から起動したときは exe の横に保存する（ランチャーが場所を渡す）。
    # exe をNAS上に置いて起動した場合は、NASに書かないようローカルのアプリ用フォルダへ保存する
    cands = data_dir_candidates("SW_NAS_WATCH_HOME", "sw_nas_watch_data", ".sw_nas_watch")
    for d in cands:
        try:
            os.makedirs(d, exist_ok=True)
            probe = os.path.join(d, ".probe")
            with open(probe, "w") as f:
                f.write("ok")
            os.remove(probe)
            return d
        except OSError:
            continue
    raise SystemExit("データ保存先を作れません")


# ---------------------------------------------------------------- config
def startup_config(store, data_dir, raw):
    """起動時の設定の読み込み。問題があっても全部を初期化せず、問題のある監視フォルダだけ外す。
    元の設定ファイルは config.bad-日時.json として残す。戻り値: (cfg, 知らせる文 or None)"""
    try:
        return validate_cfg(raw or {}, data_dir), None
    except ValueError as e:
        first_err = str(e)
    bad = "config.bad-%s.json" % time.strftime("%Y%m%d-%H%M%S")
    try:
        store.write_json(bad, raw)
    except Exception:
        bad = ""
    raw = raw if isinstance(raw, dict) else {}
    keep, dropped = [], []
    for r in raw.get("roots") or []:
        try:
            validate_cfg(dict(raw, roots=[r], op={}), data_dir)
            keep.append(r)
        except (ValueError, TypeError, AttributeError):
            dropped.append(str(r.get("path") if isinstance(r, dict) else r))
    cfg = None
    for cand in (dict(raw, roots=keep), dict(raw, roots=keep, op={})):
        try:
            cfg = validate_cfg(cand, data_dir)
            break
        except (ValueError, TypeError, AttributeError):
            continue
    if cfg is None:
        cfg = validate_cfg({}, data_dir)
    msg = "設定ファイルに問題がありました（%s）。" % first_err
    if dropped:
        msg += "次の監視フォルダを外して起動します: %s。" % "、".join(dropped)
    if bad:
        msg += "元の設定は %s に残しています。" % bad
    return cfg, msg


def validate_cfg(raw, data_dir, old=None):
    old = old or DEFAULT_CFG
    cfg = json.loads(json.dumps(DEFAULT_CFG))
    if not isinstance(raw, dict):
        raise ValueError("設定の形式が不正です")
    roots = []
    seen_paths = set()
    raw_roots = raw.get("roots", old.get("roots", []))
    if raw_roots is None:
        raw_roots = []
    if not isinstance(raw_roots, list):
        raise ValueError("監視フォルダの設定の形式が不正です")
    for r in raw_roots:
        if not isinstance(r, dict):
            continue
        p = str(r.get("path", "")).strip().strip('"')
        if not p:
            continue
        if len(p) > 1024:
            raise ValueError("パスが長すぎます")
        k = norm_key(p)
        if k in seen_paths:
            raise ValueError("同じフォルダが2回登録されています: %s" % p)
        seen_paths.add(k)
        if is_under(data_dir, p):
            raise ValueError("このアプリの保存先を含むフォルダは監視できません: %s" % p)
        try:
            depth = int(r.get("depth", 3))
        except (TypeError, ValueError):
            depth = 3
        rid = str(r.get("id") or "")
        if not re.fullmatch(r"r[0-9a-f]{8}", rid) or any(x["id"] == rid for x in roots):
            rid = "r" + secrets.token_hex(4)      # 同じIDが2つあると、監視が二重に動いて止められなくなる
        roots.append({
            "id": rid,
            "path": p,
            "label": str(r.get("label") or "").strip()[:60],
            "depth": max(1, min(6, depth)),
            "enabled": bool(r.get("enabled", True)),
        })
    cfg["roots"] = roots

    def num(key, lo, hi):
        v = raw.get(key, old.get(key, DEFAULT_CFG[key]))
        try:
            v = float(v)
        except (TypeError, ValueError):
            v = DEFAULT_CFG[key]
        return max(lo, min(hi, v))

    cfg["poll_sec"] = num("poll_sec", 1, 60)
    cfg["settle_sec"] = num("settle_sec", 0, 300)
    cfg["max_depth"] = int(num("max_depth", 1, 40))
    cfg["max_entries"] = int(num("max_entries", 1000, 2000000))

    def strlist(key, limit):
        v = raw.get(key, old.get(key, DEFAULT_CFG[key]))
        if isinstance(v, str):
            v = v.splitlines()
        if not isinstance(v, (list, tuple)):
            v = DEFAULT_CFG[key]
        return [str(x).strip() for x in v if str(x).strip()][:limit]

    cfg["ignore"] = strlist("ignore", 300)
    cfg["coi_keywords"] = strlist("coi_keywords", 60)
    mv = raw.get("marks")
    if mv is None:
        mv = migrate_marks(raw) if ("mark_recv" in raw or "mark_got" in raw) else old.get("marks", DEFAULT_MARKS)
    marks, seen_mk = [], set()
    for x in (mv if isinstance(mv, list) else DEFAULT_MARKS):
        if isinstance(x, str):
            x = {"w": x}
        if not isinstance(x, dict):
            continue
        w = str(x.get("w", "")).strip()[:40]
        k = mark_norm(w)
        if not k or k in seen_mk:
            continue
        seen_mk.add(k)
        marks.append({"w": w, "role": x.get("role") if x.get("role") in MARK_ROLES else "info"})
    try:
        mver = int(raw.get("marks_v", old.get("marks_v", 1 if (raw.get("marks") or old.get("marks")) else MARKS_V)))
    except (TypeError, ValueError):
        mver = 1
    for v in range(mver + 1, MARKS_V + 1):    # 前のバージョンで保存した設定にも、新しく増やした既定の目印を足す
        rc = MARKS_ROLE_CHANGED.get(v)
        if rc:
            ws = {mark_norm(w) for w in rc[0]}
            for m in marks:
                if mark_norm(m["w"]) in ws and m["role"] == rc[1]:
                    m["role"] = rc[2]
        for w in MARKS_ADDED.get(v, []):
            if mark_norm(w) not in seen_mk:
                seen_mk.add(mark_norm(w))
                marks.append({"w": w, "role": next((m["role"] for m in DEFAULT_MARKS if m["w"] == w), "info")})
    cfg["marks"] = marks[:100]
    cfg["marks_v"] = MARKS_V
    nt = raw.get("notify", old.get("notify", {}))
    nt = nt if isinstance(nt, dict) else {}
    cfg["notify"] = {k: bool(nt.get(k, True)) for k in NOTIFY_KINDS}
    ui = raw.get("ui", old.get("ui", {}))
    ui = ui if isinstance(ui, dict) else {}
    cfg["ui"] = {
        "sound": bool(ui.get("sound", True)),
        "click": ui.get("click") if ui.get("click") in ("app", "both") else "app",
        "sticky": bool(ui.get("sticky", False)),
        "os_open": bool(ui.get("os_open", False)),
    }
    if not cfg["ui"]["os_open"]:
        cfg["ui"]["click"] = "app"
    cfg["report_while_stopped"] = bool(raw.get("report_while_stopped", old.get("report_while_stopped", True)))
    cfg["analyze"] = bool(raw.get("analyze", old.get("analyze", True)))
    cfg["op"] = validate_op(raw.get("op", old.get("op", {})), roots, data_dir)
    return cfg


def unc_server(p):
    """\\\\server\\share\\… → server（小文字）。\\\\?\\UNC\\server\\… も同じ。ローカル（C:\\・\\\\?\\C:\\）は ""。"""
    x = str(p or "").replace("/", "\\")
    if x.lower().startswith("\\\\?\\unc\\"):
        x = "\\\\" + x[8:]
    elif x.startswith("\\\\?\\") or x.startswith("\\\\.\\"):
        return ""
    if not x.startswith("\\\\"):
        return ""
    return x[2:].split("\\")[0].lower()


def same_unc_host(a, b):
    ha = unc_server(a)
    return bool(ha) and ha == unc_server(b)


def validate_op(op, roots, data_dir):
    """会場オペレーターモードの設定。コピー先はNAS（監視フォルダ）の外だけ。"""
    op = op if isinstance(op, dict) else {}
    out = {"enabled": bool(op.get("enabled", False)), "root": "", "venue": "", "dests": [], "max_mbps": 0,
           "days": [], "day": "", "day_dir": bool(op.get("day_dir", True)), "dsub": ""}
    rid = str(op.get("root") or "")
    if any(r["id"] == rid for r in roots):
        out["root"] = rid
    elif len(roots) == 1:
        out["root"] = roots[0]["id"]          # 監視フォルダが1つだけなら、それを使う（保存前の新しいフォルダでも）
    venue = check_venue(op.get("venue"))
    # 日ごとに分かれている学会（学会 → DAY1 → 会場 …）：日ごとに「この日はこのフォルダ」を指定し、いまの日を選ぶ
    raw_days = op.get("days") or []
    if not isinstance(raw_days, list):
        raise ValueError("日ごとの設定の形式が不正です")
    names = set()
    for x in raw_days[:MAX_DAYS]:
        if not isinstance(x, dict):
            continue
        lab = str(x.get("label") or "").strip()[:40]
        v = check_venue(x.get("venue"))
        if not lab and not v:
            continue
        lab = lab or v.split("/")[0]
        if "/" not in v:
            raise ValueError("日ごとの会場：「%s」の会場を選んでください" % lab)
        if lab in names:
            raise ValueError("日の名前が重なっています: %s" % lab)
        names.add(lab)
        out["days"].append({"label": lab, "venue": v})
    if out["days"]:
        want = str(op.get("day") or "")
        if want and not any(x["label"] == want for x in out["days"]):
            raise ValueError("「いまの日」（%s）が日ごとの会場にありません" % want)
        cur = next((x for x in out["days"] if x["label"] == want), out["days"][0])
        out["day"] = cur["label"]
        venue = cur["venue"]
        if out["day_dir"]:
            out["dsub"] = safe_dirname(cur["label"])
    out["venue"] = venue
    try:
        out["max_mbps"] = max(0, min(1000, int(float(op.get("max_mbps") or 0))))
    except (TypeError, ValueError):
        out["max_mbps"] = 0
    raw_d = op.get("dests") or []
    if not isinstance(raw_d, list):
        raise ValueError("コピー先の設定の形式が不正です")
    seen = []
    for i, d in enumerate(raw_d):
        if not isinstance(d, dict):
            continue
        p = str(d.get("path", "")).strip().strip('"')
        if not p:
            continue
        if len(p) > 1024:
            raise ValueError("コピー先のパスが長すぎます")
        if len(out["dests"]) >= MAX_DESTS:
            raise ValueError("コピー先は%dか所までです" % MAX_DESTS)
        for r in roots:
            if overlaps_within(p, r["path"]):     # ネットワークドライブ（Z:）など別の書き方で同じNASを指していないかも確かめる
                raise ValueError("コピー先にNAS（監視フォルダ）の中や、監視フォルダを含む場所は指定できません: %s" % p)
            if same_unc_host(p, r["path"]):   # 同じNASの別の共有（\\NAS\backup など）にも書かない
                raise ValueError("コピー先に NAS（監視している学会フォルダと同じサーバー）は指定できません。このアプリは NAS に書き込みません: %s" % p)
        if overlaps_within(p, data_dir):
            raise ValueError("コピー先にこのアプリの保存先は指定できません: %s" % p)
        for q in seen:
            if is_under(p, q) or is_under(q, p):
                raise ValueError("コピー先が重なっています: %s / %s" % (q, p))
        seen.append(p)
        did = str(d.get("id") or "")
        if not re.fullmatch(r"d[0-9a-f]{8}", did):
            did = "d" + secrets.token_hex(4)
        out["dests"].append({"id": did, "path": p, "enabled": bool(d.get("enabled", True)),
                             "label": str(d.get("label") or "").strip()[:30] or ("コピー先%d" % (len(out["dests"]) + 1))})
    if out["enabled"]:
        if not out["root"]:
            raise ValueError("会場オペレーターモード: 監視フォルダを選んでください")
        if not any(d["enabled"] for d in out["dests"]):
            raise ValueError("会場オペレーターモード: コピー先を1つ以上設定してください")
    return out


MAX_DAYS = 10


def check_venue(v):
    """会場フォルダ（監視フォルダからの相対。日ごとに分かれているときは「DAY1/第1会場」のように2段まで）"""
    v = str(v or "").strip().replace("\\", "/").strip("/")
    if not v:
        return ""
    segs = v.split("/")
    if len(v) > 400 or len(segs) > 3 or any(not x.strip() or x in (".", "..") or ":" in x for x in segs):
        raise ValueError("会場フォルダ名が不正です: %s" % v)
    return "/".join(segs)


def safe_dirname(name):
    """コピー先に作る日のフォルダ名（Windowsで使えない文字は「_」に）"""
    t = re.sub(r'[\\/:*?"<>|\x00-\x1f]', "_", name).strip().rstrip(".")
    return t[:60] or "DAY"


def op_sub(op, rel):
    """NAS上の rel（監視フォルダからの相対）→ コピー先での相対パス（会場フォルダまでを除き、日のフォルダを前に付ける）"""
    prefix = (op["venue"] + "/") if op["venue"] else ""
    if prefix and not rel.startswith(prefix):
        sub = ""
    else:
        sub = rel[len(prefix):]
    ds = op.get("dsub") or ""
    return (ds + "/" + sub) if ds and sub else (ds or sub)


def unc_host(p):
    m = re.match(r"^[\\/]{2}([^\\/]+)", p or "")
    return m.group(1).lower() if m else ""


_DINGNUM = {}
for _base, _n0, _cnt in ((0x2776, 1, 10), (0x2780, 1, 10), (0x278A, 1, 10), (0x24EB, 11, 10), (0x24F5, 1, 10), (0x24FF, 0, 1)):
    for _i in range(_cnt):
        _DINGNUM[chr(_base + _i)] = str(_n0 + _i)


def nat_key(name):
    """画面と同じ並び（①〜⑳・全角数字などを数字に読み替え、数字は数値として比べる）。"""
    t = unicodedata.normalize("NFKC", str(name))
    t = "".join(_DINGNUM.get(c, c) for c in t).lower()
    return [(0, int(x), "") if x.isdigit() else (1, 0, x) for x in re.split(r"(\d+)", t) if x], str(name)


def default_label(path):
    p = path.rstrip("\\/")
    return re.split(r"[\\/]", p)[-1] or p


# ---------------------------------------------------------------- analyzer (background)
class Analyzer(threading.Thread):
    """PowerPoint解析。結果はローカルにキャッシュ（ファイルのサイズ+更新日時が同じなら読み直さない）。"""

    def __init__(self, mgr):
        super().__init__(daemon=True, name="analyzer")
        self.mgr = mgr
        self.lock = threading.Lock()
        self.cv = threading.Condition()
        self.q = deque()
        self.qset = set()
        self.cache = {}
        self.by_sig = {}
        self.dirty = False
        self.last_save = 0.0
        self.stop_ev = threading.Event()
        self.busy = {}          # PowerPointで開かれているため後回しにしているファイル
        self.last_cost = 0.0
        self.last_retry = time.time()
        self.cs = coi_signature(mgr.cfg["coi_keywords"])
        d = mgr.store.read_json("analysis.json") or {}
        if d.get("cs") == self.cs and d.get("v") == ANA_VERSION:
            for k, e in (d.get("entries") or {}).items():
                self.cache[k] = e
                self._index(k, e)

    def _index(self, k, e):
        self.by_sig[(k.split("|", 1)[0], e["sig"][0], e["sig"][1])] = k

    @staticmethod
    def key(w, rel):
        return w.ana_name + "|" + rel

    def get(self, w, rel, sig):
        e = self.cache.get(self.key(w, rel))
        if e and e["sig"][0] == sig[0] and e["sig"][1] == sig[1]:
            return e["res"]
        return None

    def _put(self, k, sig, res, cs=None):
        if cs is not None and cs != self.cs:
            return                  # 解析中にCOIの文字が変わった：古い設定での結果は使わない
        e = {"sig": [sig[0], sig[1]], "res": res, "at": time.time()}
        self.cache[k] = e
        if res.get("ok"):
            self._index(k, e)
        self.dirty = True

    @staticmethod
    def _has_links(res):
        return any(m.get("kind") != "embed" for m in (res.get("video") or []) + (res.get("audio") or []))

    def lookup(self, w, rel, sig):
        with self.lock:
            r = self.get(w, rel, sig)
            if r is not None:
                return r
            alt = self.by_sig.get((w.ana_name, sig[0], sig[1]))   # 名前変更・移動しただけなら再利用
            e = self.cache.get(alt) if alt else None
            if e and e["sig"][0] == sig[0] and e["sig"][1] == sig[1] and e["res"].get("ok"):
                r = e["res"]
                # リンク動画の有無はフォルダによって変わるので、別のフォルダへ移ったときは解析し直す
                if self._has_links(r) and parent_of(alt.split("|", 1)[1]) != parent_of(rel):
                    return None
                self._put(self.key(w, rel), sig, r)
                return r
        return None

    def recheck_links(self, w, group):
        """演者フォルダに変化があったとき、リンク動画・音声を含むPowerPointを解析し直す
        （PowerPointの後から動画が届いた・動画を差し替えた、などを反映するため）。"""
        pre = group + "/" if group else ""
        with self.lock:
            todo = []
            for k, e in list(self.cache.items()):
                kw, _, rel = k.partition("|")
                if kw == w.ana_name and rel.startswith(pre) and e["res"].get("ok") and self._has_links(e["res"]):
                    del self.cache[k]
                    todo.append(rel)
                    self.dirty = True
        com = w.committed or {}
        for rel in todo:
            sig = com.get(rel)
            if sig and sig != DIR:
                self.enqueue(w, rel, sig)

    def analyze_file(self, w, rel, sig, attempt=0):
        r = self.lookup(w, rel, sig)
        if r is not None:
            return r
        path = os.path.join(w.path, *rel.split("/"))
        k = self.key(w, rel)
        if in_use_by_office(path):
            self.busy[k] = time.time()
            self.enqueue(w, rel, sig, delay=60, attempt=attempt)
            return None
        self.busy.pop(k, None)
        t0 = time.monotonic()
        cs = self.cs
        res = analyze_pptx(path, self.mgr.coi)
        self.last_cost = time.monotonic() - t0
        if res.get("retry") and attempt < 3:
            self.enqueue(w, rel, sig, delay=5 * (attempt + 1), attempt=attempt + 1)
            return None
        transient = not res.get("ok") and (res.get("retry") or str(res.get("error", "")).startswith(("開けません", "読み取りエラー")))
        res.pop("retry", None)
        if transient:
            res["transient"] = True     # ネットワークの一時的な不調など：保存せず、あとで解析し直す
        res["sum"] = ana_sum(res)
        with self.lock:
            self._put(self.key(w, rel), sig, res, cs)
        return res

    def is_busy(self, w, rel):
        return self.key(w, rel) in self.busy

    def enqueue(self, w, rel, sig, delay=0.0, attempt=0):
        k = self.key(w, rel)
        with self.cv:
            if k in self.qset:
                # すでに待ち行列にある：新しいバージョンなら差し替える（古いバージョンのまま捨てられて解析されないのを防ぐ）
                for i, it in enumerate(self.q):
                    if it[0] is w and it[1] == rel and it[2] != tuple(sig):
                        self.q[i] = (w, rel, tuple(sig), it[3], it[4])
                        break
                return
            self.qset.add(k)
            self.q.append((w, rel, tuple(sig), time.time() + delay, attempt))
            self.cv.notify()

    def enqueue_all(self, w):
        com = w.committed or {}
        for rel, sig in list(com.items()):
            if sig == DIR or ana_kind(rel) != "pptx":
                continue
            r = self.get(w, rel, sig)
            if r is None or r.get("transient"):
                self.enqueue(w, rel, sig)

    def reset(self, cs):
        with self.lock:
            self.cache.clear()
            self.by_sig.clear()
            self.cs = cs
            self.dirty = True
        for w in list(self.mgr.watchers.values()):
            self.enqueue_all(w)

    def run(self):
        while not self.stop_ev.is_set():
            item = None
            with self.cv:
                if not self.q:
                    self.cv.wait(2.0)
                if self.q:
                    item = self.q.popleft()
            if item:
                w, rel, sig, not_before, attempt = item
                if not_before > time.time():
                    with self.cv:
                        self.q.append(item)
                    self.stop_ev.wait(0.3)
                    continue
                with self.cv:
                    self.qset.discard(self.key(w, rel))
                now_sig = (w.committed or {}).get(rel)
                if now_sig and now_sig != DIR and now_sig != sig and ana_kind(rel) == "pptx" and not w.stop_ev.is_set():
                    sig = tuple(now_sig)    # 待っている間に新しいバージョンになった：新しいバージョンを解析する
                if self.mgr.cfg["analyze"] and not w.stop_ev.is_set() and (w.committed or {}).get(rel) == sig:
                    try:
                        if self.analyze_file(w, rel, sig, attempt) is not None:
                            w.ver += 1
                            self.mgr.poke()
                    except Exception as e:
                        self.mgr.log("analyze error %s: %r" % (rel, e))
                    self.stop_ev.wait(max(0.3, self.last_cost * 3))   # NASを使う時間は最大でも1/4
                    self.last_cost = 0.0
            if self.dirty and time.time() - self.last_save > 10:
                self.save()
            if time.time() - self.last_retry > 300:
                self.last_retry = time.time()
                for w in list(self.mgr.watchers.values()):   # 一時的に読めなかったものを解析し直す
                    if w.online:
                        self.enqueue_all(w)
        self.save()

    def save(self):
        with self.lock:
            items = [(k, e) for k, e in self.cache.items() if not e["res"].get("transient")][-20000:]
            data = {"v": ANA_VERSION, "cs": self.cs, "entries": dict(items)}
            self.dirty = False
        try:
            self.mgr.store.write_json("analysis.json", data)
        except Exception as e:
            self.mgr.log("analysis save failed: %s" % e)
        self.last_save = time.time()


# ---------------------------------------------------------------- watcher
class Watcher(threading.Thread):
    def __init__(self, mgr, rc):
        super().__init__(daemon=True, name="watch-" + rc["id"])
        self.mgr = mgr
        self.id = rc["id"]
        self.path = rc["path"]
        self.label = rc["label"] or default_label(rc["path"])
        self.depth = rc["depth"]
        self.scope = mgr.op_scope(rc["id"])   # 会場オペレーターモードでは、その会場フォルダだけを見る
        self.stop_ev = threading.Event()
        self.lock = threading.Lock()
        self.committed = None
        self.current = {}
        self.pending = {}          # rel -> [sig, last_change, first_seen]
        self.notified_pending = set()
        self.recent = {}           # rel -> (op, ts)
        self.groups = []
        self.sdirs = []
        self.mk_gen = mgr.mk_gen
        self.online = None
        self.error = ""
        self.warns = []
        self.last_scan = 0.0
        self.scan_ms = 0
        self.scanning = False
        self.ver = 0
        self.rebaseline = False
        self.reignore = None       # 無視パターンを変えたとき：変更前のパターン（基準を作り直さずに差し替える）
        self.absorb = set()        # 最初の基準作りで読めなかったフォルダ。読めるようになったら通知せずに基準へ入れる
        self.fail_count = 0
        self.dirty = False
        self.last_save = 0.0
        self.born = time.monotonic()
        self.scan_at = 0.0         # 一覧の取得が最後に進んだ時刻（NAS が応えないことに気づくため）
        self.ana_name = self._snap_of("")      # 解析の結果の見出し（会場・日を変えても同じ）
        # 前回の一覧は会場・日ごとに分けて残す（別の日を見ているあいだに変わったものも、戻したときに気づけるように）
        self.snap_name = self._snap_of(self.scope or "")
        self.saved = self._load_snapshot(self.snap_name)
        if self.saved is None and self.scope:
            self.saved = self._load_snapshot(self.ana_name)     # 会場・日ごとに分ける前のバージョンが残したもの
        if self.saved:
            self._show_saved()     # はじめの確認が終わるまで（NAS が応えないあいだも）、前回の一覧を出しておく

    def _snap_of(self, scope):
        k = norm_key(self.path) + ("\n#scope=" + scope if scope else "")
        return "snap_%s.json" % hashlib.sha1(k.encode("utf-8")).hexdigest()[:16]

    def root_title(self):
        return "%s（%s）" % (self.label, "直下" if self.depth == 1 else "演者フォルダより上")

    # ---- snapshot (local)
    def _ignore_sig(self):
        key = "\n".join(sorted(self.mgr.cfg["ignore"])) + "\n#scope=" + (self.scope or "")
        return hashlib.sha1(key.encode("utf-8")).hexdigest()

    def _load_snapshot(self, name):
        d = self.mgr.store.read_json(name)
        if not d or d.get("ignore_sig") != self._ignore_sig():
            return None
        snap = {}
        for row in d.get("entries", []):
            if len(row) == 2 and row[1] == DIR:
                snap[row[0]] = DIR
            elif len(row) == 3:
                snap[row[0]] = (int(row[1]), int(row[2]))
        return snap

    def save_snapshot(self):
        if self.committed is None:
            return
        with self.lock:
            rows = [[k, DIR] if v == DIR else [k, v[0], v[1]] for k, v in self.committed.items()]
        try:
            self.mgr.store.write_json(self.snap_name, {
                "path": self.path, "ignore_sig": self._ignore_sig(), "saved": time.time(), "entries": rows})
            self.dirty = False
            self.last_save = time.time()
        except Exception as e:
            self.mgr.log("snapshot save failed: %s" % e)

    # ---- loop
    def stop_now(self):
        self.stop_ev.set()

    def run(self):
        while not self.stop_ev.is_set():
            t0 = time.monotonic()
            try:
                self.step()
            except Exception as e:
                self.mgr.log("watcher %s error: %r" % (self.id, e))
            took = time.monotonic() - t0
            wait = max(0.3, self.mgr.cfg["poll_sec"] - took, took * 2)
            self.stop_ev.wait(wait)
        if self.dirty:
            self.save_snapshot()

    def _pend_sig(self):
        return frozenset((k, v[0]) for k, v in self.pending.items())

    def step(self):
        cfg = self.mgr.cfg
        now = time.time()
        t0 = time.monotonic()
        self.scanning = True
        cur, err, warns, failed = None, None, [], []
        try:
            self._beat()
            cur, warns, failed = scan_tree(self.path, self.mgr.ignore_re, cfg["max_depth"], cfg["max_entries"],
                                           only=self.scope, beat=self._beat)
            ref = self.committed if self.committed is not None else self.saved
            if self.scope is not None and cur.get(self.scope) != DIR:
                err = "会場フォルダ「%s」が見つかりません" % self.scope
                cur = None
            elif not cur and ref and len(ref) >= 3 and not self.rebaseline:
                err = "フォルダが空に見えます（NAS未接続・未マウントの可能性）"
                cur = None
        except ScanTooLarge as e:
            err = str(e)
        except OSError as e:
            err = _err(e)
        finally:
            self.scanning = False
        self.scan_ms = int((time.monotonic() - t0) * 1000)
        self.last_scan = now
        if self.stop_ev.is_set():
            return
        if err:
            self.fail_count += 1
            if self.fail_count >= 2 or self.online is None:
                self._set_offline(err)
            return
        self.fail_count = 0
        self._set_online()

        # 一時的に読めなかったフォルダは、前の状態のままとみなす（消えた・新しく入ったと誤って知らせない）
        ref = self.committed if self.committed is not None else self.saved
        if failed and ref is not None:
            pre = tuple(f + "/" for f in failed)
            for k in [k for k in cur if k.startswith(pre)]:
                del cur[k]
            for k, v in ref.items():
                if k.startswith(pre):
                    cur[k] = v
        elif failed and ref is None:
            self.absorb.update(failed)          # 最初の基準：読めなかったところは、読めたときに基準へ入れる

        flag = False
        first = self.committed is None
        if first:
            if self.saved is not None and cfg["report_while_stopped"] and not self.rebaseline:
                self.committed = dict(self.saved)
                flag = True
            else:
                self.committed = dict(cur)
                self.dirty = True
            self.saved = None
        if self.rebaseline:
            with self.lock:
                self.committed = dict(cur)
                self.pending.clear()
                self.recent.clear()
                self.notified_pending = set()
            self.rebaseline = False
            self.dirty = True
            flag = False
            first = True
            self.absorb = set(failed)
        if self.absorb:
            ok = [a for a in self.absorb if a not in failed]
            if ok:
                pre = tuple(a + "/" for a in ok)
                with self.lock:
                    for k, v in cur.items():
                        if (k in ok or k.startswith(pre)) and k not in self.committed:
                            self.committed[k] = v
                self.absorb.difference_update(ok)
                self.dirty = True
        if self.reignore is not None:
            # 無視パターンの変更：新しく無視するものは基準から外し、無視しなくなったものは今の状態を基準に入れる。
            # 受信中のもの（pending）はそのまま続ける
            old_re, self.reignore = self.reignore[0], None
            new_re = self.mgr.ignore_re
            with self.lock:
                com = self.committed
                for k in [k for k in com if is_ignored(new_re, k)]:
                    del com[k]
                    self.pending.pop(k, None)
                for k, v in cur.items():
                    if k not in com and is_ignored(old_re, k):
                        com[k] = v
            self.dirty = True

        before = self._pend_sig()
        # 停止中に起きた変化は、次の確認（数秒後）で変わっていなければすぐ確定して「停止中の変化」として知らせる。
        # いま書き込み中かもしれないもの（更新日時が新しい・次の確認で変わった）は、普段どおり落ち着くのを待つ
        changes, quick_groups = self._process(cur, now, cfg["settle_sec"], quick=flag)
        events = self._make_events(changes, now, False, quick_groups) if changes else []
        incoming = self._incoming() if not flag else []
        mk_gen = self.mgr.mk_gen
        with self.lock:
            self.current = cur
            self.warns = warns[:100]
            self.groups = self._summarize(cur)
            self.sdirs = self._sessions(cur)
        if events or before != self._pend_sig() or mk_gen != self.mk_gen:
            self.mk_gen = mk_gen
            self.ver += 1
        if events or first or before != self._pend_sig():
            self.mgr.copier.kick()
        for inc in incoming:
            self.mgr.transient("incoming", inc)
        if events and cfg["analyze"]:
            for ev in events:   # 動画などが届いた・消えた → リンク動画のあるPowerPointの結果を作り直す
                g = ev.get("group")
                if g is not None and any(ana_kind(it.get("to") or it.get("path") or "") != "pptx" for it in ev.get("items", [])):
                    self.mgr.analyzer.recheck_links(self, g)
            self._attach_analysis(events)
        for ev in events:
            self.mgr.emit(ev)
        if first and cfg["analyze"]:
            self.mgr.analyzer.enqueue_all(self)
        if events:
            self.dirty = True
        if self.dirty and time.time() - self.last_save > 3:
            self.save_snapshot()
        self.mgr.poke()

    def _beat(self):
        self.scan_at = time.monotonic()

    def stall(self):
        """NAS から返事が来ないまま何秒たったか（10秒までは 0。大きな学会の一覧の取得に時間がかかっているだけのときも 0）"""
        n = time.monotonic() - self.scan_at if self.scanning and self.scan_at else 0
        return int(n) if n >= 10 else 0

    def _show_saved(self):
        """前回の一覧を出しておく（コピー先にある分は開けるように。NAS を確かめるまで、コピーはしない）"""
        try:
            cur = dict(self.saved)
            groups, sdirs = self._summarize(cur), self._sessions(cur)
            with self.lock:
                self.current, self.groups, self.sdirs = cur, groups, sdirs
            self.ver += 1
        except Exception as e:
            self.mgr.log("offline list failed: %r" % (e,))

    def _set_offline(self, err):
        was = self.online
        self.online = False
        if err != self.error:
            self.ver += 1
        self.error = err
        if was is not False:
            self.ver += 1
            self.mgr.emit({"kind": "offline", "kinds": ["offline"], "root": self.id, "root_label": self.label,
                           "group": None, "where": "", "title": self.label, "summary": "接続できません",
                           "detail": err, "items": [], "n_items": 0, "while_stopped": False})
        self.mgr.poke()

    def _set_online(self):
        was = self.online
        self.online = True
        self.error = ""
        if was is not True:
            self.ver += 1
        if was is False:
            if self.mgr.cfg["analyze"] and self.committed is not None:
                self.mgr.analyzer.enqueue_all(self)     # 接続が切れていた間に失敗した解析をやり直す
            self.mgr.emit({"kind": "online", "kinds": ["online"], "root": self.id, "root_label": self.label,
                           "group": None, "where": "", "title": self.label, "summary": "接続が復帰しました",
                           "detail": self.path, "items": [], "n_items": 0, "while_stopped": False})

    # ---- diff / settle
    QUICK_SETTLE = 1.0

    def _process(self, cur, now, settle, quick=False):
        com = self.committed
        changed = set(k for k, v in cur.items() if com.get(k) != v)
        changed.update(k for k in com if k not in cur)
        with self.lock:
            for k in list(self.pending):
                if k not in changed:
                    del self.pending[k]
            for k in changed:
                sig = cur.get(k)
                p = self.pending.get(k)
                if p is None:
                    # 起動直後に見つかった「停止中の変化」：更新日時が古いものは次の確認で変わらなければすぐ確定する
                    q = bool(quick) and (sig is None or sig == DIR or now - sig[1] / 1e9 >= settle + 2)
                    self.pending[k] = [sig, now, now, q]
                elif p[0] != sig:
                    p[0] = sig
                    p[1] = now
                    if len(p) > 3:
                        p[3] = False          # まだ変わり続けている＝書き込み中
            if not self.pending:
                return {}, set()
            groups = {}
            for k, (sig, _t, _f, *_q) in self.pending.items():
                g = unit_of(k, sig if sig is not None else com.get(k), self.depth)
                groups.setdefault(g, []).append(k)
            ready = {}
            def need(k):
                p = self.pending[k]
                return self.QUICK_SETTLE if len(p) > 3 and p[3] else settle
            for g, keys in groups.items():
                quiet = all(now - self.pending[k][1] >= need(k) for k in keys)
                if quiet:
                    ready[g] = keys
                elif now - min(self.pending[k][2] for k in keys) >= MAX_GROUP_WAIT:
                    rk = [k for k in keys if now - self.pending[k][1] >= need(k)]
                    if rk:
                        ready[g] = rk
            changes = {}
            quick_groups = set()
            notq = set()
            for u, keys in ready.items():
                for k in keys:
                    p = self.pending.pop(k)
                    new = p[0]
                    old = com.get(k)
                    g = group_of(k, new if new is not None else old, self.depth)
                    changes.setdefault(g, []).append((k, old, new))
                    if not (len(p) > 3 and p[3]):
                        notq.add(g)
                    if new is None:
                        com.pop(k, None)
                    else:
                        com[k] = new
            quick_groups = set(changes) - notq
        return changes, quick_groups

    def _incoming(self):
        """コピーが始まった（まだ確定していない）フォルダを、確定を待たずに知らせる。"""
        com = self.committed
        groups = {}
        mo = self.mgr.marker_of
        with self.lock:
            for k, (sig, _t, _f, *_q) in self.pending.items():
                old = com.get(k)
                if mo(k, sig if sig is not None else old):
                    continue      # 目印画像（受付済・動画有 など）の出し入れは「受信中」にしない
                g = group_of(k, sig if sig is not None else old, self.depth)
                groups.setdefault(g, []).append((k, old, sig))
        new = [g for g in groups if g not in self.notified_pending]
        self.notified_pending = set(groups)
        out = []
        for g in new:
            items = groups[g]
            adds = [k for k, o, n in items if o is None and n not in (None, DIR)]
            mods = [k for k, o, n in items if o not in (None, DIR) and n not in (None, DIR)]
            dels = [k for k, o, n in items if n is None and o not in (None, DIR)]
            new_folder = bool(g) and any(k == g and o is None and n == DIR for k, o, n in items)
            if adds or mods:
                summary = "受信中 %d件（NASへの書き込み完了を待っています）" % (len(adds) + len(mods))
            elif dels:
                summary = "削除を確認中 %d件" % len(dels)
            else:
                summary = "フォルダの変化を確認中"
            if new_folder:
                summary = "新しい演者フォルダ・" + summary
            names = [base(k) for k in sorted(adds + mods + dels)]
            detail = "、".join(names[:3]) + (" ほか%d件" % (len(names) - 3) if len(names) > 3 else "")
            out.append({"root": self.id, "root_label": self.label, "group": g,
                        "where": parent_of(g) if g else "", "title": base(g) if g else self.root_title(),
                        "summary": summary, "detail": detail})
        return out

    def _attach_analysis(self, events):
        """確定したPowerPointをその場で解析し、通知に結果を載せる（時間がかかる分は後回し）。"""
        an = self.mgr.analyzer
        limit = time.monotonic() + SYNC_ANALYSIS_BUDGET
        for ev in events:
            g = ev.get("group") or ""
            prefix = g + "/" if g else ""
            out = []
            for it in ev.get("items", []):
                if it["op"] not in ("add", "mod", "rename"):
                    continue
                sub = it["to"] if it["op"] == "rename" else it["path"]
                rel = prefix + sub
                kind = ana_kind(rel)
                if kind == "key":
                    out.append({"file": sub, "na": "Keynoteは解析対象外"})
                    continue
                if kind == "ppt":
                    out.append({"file": sub, "na": "旧形式(.ppt)は解析対象外"})
                    continue
                if kind != "pptx":
                    continue
                sig = self.committed.get(rel)
                if not sig or sig == DIR:
                    continue
                res = None
                if time.monotonic() < limit:
                    try:
                        res = an.analyze_file(self, rel, sig)
                    except Exception as e:
                        self.mgr.log("analyze error %s: %r" % (rel, e))
                else:
                    an.enqueue(self, rel, sig)
                if res:
                    s = res["sum"]
                    out.append({"file": sub, "text": ana_text(s), "warn": ana_warn(s), "sum": s})
                elif an.is_busy(self, rel):
                    out.append({"file": sub, "na": "PowerPointで開かれているため解析は後で行います"})
                else:
                    out.append({"file": sub, "pending": True})
            if out:
                ev["ana"] = out[:10]

    def _content_sig(self, g, ch, old_side):
        out = []
        for rel, old, new in ch:
            if rel == g:
                continue
            s = old if old_side else new
            if s is None:
                return None
            out.append((rel[len(g) + 1:], s if s == DIR else tuple(s)))
        return tuple(sorted(out, key=lambda x: x[0]))

    def _make_events(self, changes, now, flag, stopped_groups=()):
        evs = []
        dels, news = {}, {}
        for g, ch in changes.items():
            if not g:
                continue
            for rel, old, new in ch:
                if rel == g and old == DIR and new is None:
                    dels[g] = self._content_sig(g, ch, True)
                elif rel == g and old is None and new == DIR:
                    news[g] = self._content_sig(g, ch, False)
        used = set()
        for dg, dsig in dels.items():
            if dsig is None:
                continue
            # 中身が同じフォルダが複数あるときは、同じ名前（移動）→ 同じ親（名前変更）の順に組み合わせる
            cands = sorted(news.items(), key=lambda x: (base(x[0]) != base(dg), parent_of(x[0]) != parent_of(dg), x[0]))
            for ng, nsig in cands:
                if ng in used or nsig is None or dsig != nsig:
                    continue
                if not dsig and parent_of(dg) != parent_of(ng):
                    continue
                used.add(ng)
                nfiles = sum(1 for x in nsig if x[1] != DIR)
                frm = base(dg) if parent_of(dg) == parent_of(ng) else dg
                evs.append(self._ev("folder_rename", ["folder_rename"], ng, base(ng),
                                    "フォルダ名変更", "%s → %s" % (frm, base(ng)) + (" (%dファイル)" % nfiles if nfiles else ""),
                                    [{"op": "folder_rename", "path": dg, "to": ng}], flag or (dg in stopped_groups and ng in stopped_groups),
                                    {"from_group": dg}))
                for rel in list(self.recent):
                    if rel == dg or rel.startswith(dg + "/"):
                        op, ts = self.recent.pop(rel)
                        self.recent[ng + rel[len(dg):]] = (op, ts)
                changes.pop(dg, None)
                changes.pop(ng, None)
                break
        for g, ch in changes.items():
            ev = self._group_event(g, ch, now, flag or g in stopped_groups)
            if ev:
                evs.append(ev)
        cut = now - RECENT_KEEP
        for rel in [r for r, (_o, ts) in self.recent.items() if ts < cut]:
            del self.recent[rel]
        return evs

    def _group_event(self, g, ch, now, flag):
        adds, mods, dels, dadd, ddel = [], [], [], [], []
        new_folder = del_folder = False
        for rel, old, new in ch:
            if g and rel == g:
                if old is None and new == DIR:
                    new_folder = True
                elif old == DIR and new is None:
                    del_folder = True
                continue
            sub = rel[len(g) + 1:] if g else rel
            if old == DIR and new == DIR:
                continue
            if old == DIR:
                ddel.append(sub)
                old = None
            if new == DIR:
                dadd.append(sub)
                new = None
            if old is None and new is None:
                continue
            if old is None:
                adds.append([sub, new])
            elif new is None:
                dels.append([sub, old])
            else:
                mods.append([sub, old, new])
        renames = []
        if dels and adds:
            remaining = list(adds)
            for d in list(dels):
                cand = [a for a in remaining if tuple(a[1]) == tuple(d[1])]
                if not cand:
                    continue
                same = [a for a in cand if parent_of(a[0]) == parent_of(d[0])]
                a = (same or cand)[0]
                renames.append([d[0], a[0], a[1]])
                remaining.remove(a)
                dels.remove(d)
            adds = remaining

        kinds = []
        if new_folder:
            kinds.append("folder_new")
        if del_folder:
            kinds.append("folder_del")
        if adds or (dadd and not new_folder):
            kinds.append("add")
        if mods:
            kinds.append("mod")
        if renames:
            kinds.append("rename")
        if (dels or ddel) and not del_folder:
            kinds.append("del")
        if not kinds:
            return None

        prefix = (g + "/") if g else ""
        for sub, _s in adds:
            self.recent[prefix + sub] = ("add", now)
        for sub, _o, _n in mods:
            self.recent[prefix + sub] = ("mod", now)
        for _f, t, _s in renames:
            self.recent[prefix + t] = ("ren", now)
        for sub, _s in dels:
            self.recent.pop(prefix + sub, None)

        items = []
        items += [{"op": "dir_add", "path": s} for s in sorted(dadd)]
        items += [{"op": "add", "path": s, "size": sig[0]} for s, sig in sorted(adds)]
        items += [{"op": "mod", "path": s, "size": n[0], "old_size": o[0]} for s, o, n in sorted(mods)]
        items += [{"op": "rename", "path": f, "to": t, "size": sig[0]} for f, t, sig in sorted(renames)]
        items += [{"op": "del", "path": s, "size": sig[0]} for s, sig in sorted(dels)]
        items += [{"op": "dir_del", "path": s} for s in sorted(ddel)]

        mo = self.mgr.marker_of
        mk_add = [m for m in (mo(prefix + sub, sig) for sub, sig in adds) if m]
        parts = []
        if mk_add:
            rs = {m[0] for m in mk_add}
            for r, txt in (("drop", "演題取り下げ"), ("done", "発表終了"), ("got", "会場取得済"), ("recv", "受付済（目印）"), ("direct", "会場直")):
                if r in rs:
                    parts.append(txt)
            lab = sorted({(m[2], m[1]) for m in mk_add if m[0] in ("warn", "op", "info")})
            if lab:
                parts.append("目印 " + "・".join(x[1] for x in lab[:4]) + (" ほか%d" % (len(lab) - 4) if len(lab) > 4 else ""))
        if new_folder:
            parts.append("新しい演者フォルダ")
        if del_folder:
            parts.append("フォルダ削除")
        if adds:
            parts.append("追加 %d" % len(adds))
        if dadd and not new_folder:
            parts.append("フォルダ追加 %d" % len(dadd))
        if mods:
            parts.append("更新 %d" % len(mods))
        if renames:
            parts.append("名前変更 %d" % len(renames))
        if dels and not del_folder:
            parts.append("削除 %d" % len(dels))
        if ddel and not del_folder:
            parts.append("フォルダ削除 %d" % len(ddel))
        show = (lambda x: x) if not g else base   # 上位フォルダの変化はパスごと見せる
        if del_folder:
            detail = ("%dファイルを含む" % len(dels)) if dels else ""
        else:
            names = [show(x[0]) for x in sorted(adds)] + [show(x[0]) for x in sorted(mods)] + \
                    ["%s→%s" % (base(f), base(t)) for f, t, _s in renames] + [show(x[0]) for x in sorted(dels)]
            if not names:
                names = [show(x) for x in sorted(dadd + ddel)]
            detail = "、".join(names[:3]) + (" ほか%d件" % (len(names) - 3) if len(names) > 3 else "")
        title = base(g) if g else self.root_title()
        extra = None
        if g and (adds or mods or renames or dels):
            # 受付・差し替えの判定用：この変化の前後の「データ」の数（目印は除く）と、パワーポイントの数
            pre = g + "/"
            now_data = [k for k, v in self.committed.items() if v != DIR and k.startswith(pre) and not mo(k, v)]
            isd = lambda sub, sig: not mo(prefix + sub, sig)
            isp = lambda sub: ext_of(base(sub)) in PPT_CAT_EXTS
            fa = len(now_data)
            fb = fa - sum(1 for sub, sig in adds if isd(sub, sig)) + sum(1 for sub, sig in dels if isd(sub, sig))
            pa = sum(1 for k in now_data if isp(k))
            pb = pa - sum(1 for sub, _s in adds if isp(sub)) + sum(1 for sub, _s in dels if isp(sub)) \
                - sum(1 for f, t, _s in renames if isp(t) and not isp(f)) + sum(1 for f, t, _s in renames if isp(f) and not isp(t))
            # 差し替え＝新しいパワーポイントが入った・中身が変わったときだけ（名前変更・移動・削除は数えない）
            pchg = any(isp(x[0]) for x in adds) or any(isp(x[0]) for x in mods)
            extra = {"fchg": True, "fa": fa, "fb": fb, "pchg": bool(pchg), "pa": pa, "pb": pb}
        return self._ev(kinds[0], kinds, g, title, " / ".join(parts), detail, items, flag, extra)

    def _ev(self, kind, kinds, g, title, summary, detail, items, flag, extra=None):
        ev = {"kind": kind, "kinds": kinds, "root": self.id, "root_label": self.label, "group": g,
              "where": parent_of(g) if g else "", "title": title, "summary": summary, "detail": detail,
              "items": items[:300], "n_items": len(items), "while_stopped": bool(flag)}
        if extra:
            ev.update(extra)
        return ev

    # ---- views
    def _sessions(self, cur):
        """セッションのフォルダ（演者フォルダの1つ上）と、そこに直接置かれたファイル。
        演者フォルダがまだ無いセッションも一覧に出せるように、またセッション直下の発表ファイルも開けるように。"""
        if self.depth < 2:
            return []
        out = {}
        for k, sig in cur.items():
            n = k.count("/") + 1
            if n == self.depth - 1 and sig == DIR:
                out.setdefault(k, [])
            elif n == self.depth and sig != DIR:
                parent = k.rsplit("/", 1)[0]
                if self.mgr.marker_of(k, sig) or (file_cat(k) == "他" and not _NOTE_SLOT.match(k.rsplit("/", 1)[1])):
                    continue
                out.setdefault(parent, []).append([k.rsplit("/", 1)[1], sig[0], sig[1] / 1e9])
        pend = {}
        for k in self.pending:     # NASへ受信中のセッション直下のファイル（開けるのは受信が終わってから）
            if k.count("/") + 1 == self.depth and k.rsplit("/", 1)[0] in out:
                pend.setdefault(k.rsplit("/", 1)[0], []).append(k.rsplit("/", 1)[1])
        return [dict({"key": k, "loose": sorted(v)}, **({"pend": sorted(pend[k])} if k in pend else {}))
                for k, v in sorted(out.items())]

    def _summarize(self, cur):
        g = {}

        def new_sum(key):
            return {"key": key, "files": 0, "dirs": 0, "size": 0, "mtime": 0, "pending": 0, "cats": {}, "px": []}

        for k, sig in cur.items():
            key = group_of(k, sig, self.depth)
            s = g.get(key)
            if s is None:
                s = g[key] = new_sum(key)
            if k == key:
                continue
            if sig == DIR:
                s["dirs"] += 1
            else:
                mk = self.mgr.marker_of(k, sig)
                if mk:   # 目印（受付済・会場取得・動画有 など）はデータとして数えない
                    if mk[0] in MARK_STATUS_ROLES:
                        s["mk_" + mk[0]] = 1
                    if mk[0] in MARK_CHIP_ROLES:
                        s.setdefault("fl", {})[mk[1]] = (mk[2], mk[0])
                    continue
                s["files"] += 1
                s["size"] += sig[0]
                if sig[1] > s["mtime"]:
                    s["mtime"] = sig[1]
                c = file_cat(k)
                s["cats"][c] = s["cats"].get(c, 0) + 1
                if ana_kind(k):
                    s["px"].append((k, sig))
        for k, (sig, _t, _f, *_q) in self.pending.items():
            s0 = sig if sig is not None else (self.committed or {}).get(k)
            if self.mgr.marker_of(k, s0):
                continue          # 目印画像の出し入れでは「コピー中」にしない
            key = group_of(k, s0, self.depth)
            if key in g:
                s = g[key]
                s["pending"] += 1
                if sig is not None and sig != DIR:
                    s["pbytes"] = s.get("pbytes", 0) + sig[0]   # 受信中のファイルの今のサイズ（進み具合の表示用）
                s["pstart"] = min(s.get("pstart", _f), _f)
        out = []
        for key, s in g.items():
            if key == "" and s["files"] == 0 and s["pending"] == 0:
                continue
            s["mtime"] = s["mtime"] / 1e9 if s["mtime"] else 0
            if "fl" in s:
                s["fl"] = [[lb, r] for lb, (_i, r) in sorted(s["fl"].items(), key=lambda x: x[1][0])]
            out.append(s)
        return out

    def status(self):
        return {"online": self.online, "error": self.error, "last_scan": self.last_scan, "stall": self.stall(),
                "scan_ms": self.scan_ms, "scanning": self.scanning, "count": len(self.current),
                "pending": len(self.pending), "warns": self.warns[:20], "n_warns": len(self.warns)}

    def folder(self, group, analyzer, analyze_on):
        with self.lock:
            cur = self.current
            pend = dict(self.pending)
            recent = dict(self.recent)
        prefix = group + "/" if group else ""
        items = []
        for k, sig in cur.items():
            if group:
                if not k.startswith(prefix):
                    continue
                rel = k[len(prefix):]
            else:
                if group_of(k, sig, self.depth) != "":
                    continue
                rel = k
            it = {"p": rel, "d": sig == DIR}
            if sig != DIR:
                mk = self.mgr.marker_of(k, sig)
                if mk:
                    it["mk"], it["ml"] = mk[0], mk[1]
                it["s"] = sig[0]
                it["m"] = sig[1] / 1e9
                it["c"] = file_cat(rel)
                kind = ana_kind(rel)
                if kind and analyze_on:
                    if kind == "key":
                        it["a"] = {"na": "Keynoteは解析対象外"}
                    elif kind == "ppt":
                        it["a"] = {"na": "旧形式(.ppt)は解析対象外"}
                    elif k in pend:
                        it["a"] = {"pending": True, "copying": True}
                    else:
                        res = analyzer.get(self, k, sig)
                        it["a"] = res if res is not None else {"pending": True, "inuse": analyzer.is_busy(self, k)}
            if k in pend:
                it["st"] = "pending"
            elif k in recent:
                it["st"], it["ct"] = recent[k]
            items.append(it)
            if len(items) >= 5000:
                break
        return items


# ---------------------------------------------------------------- 会場オペレーターモード（コピー）
CP_ORDER = ["err", "off", "busy", "copying", "todo", "wait", "srcbusy", "old", "edited", "ok"]
CP_PROBLEM = {"err", "off", "busy", "srcbusy", "edited"}


def long_path(p):
    """Windowsで260文字を超えるパスでも読み書きできるようにする（コピー処理だけで使う）。"""
    if not IS_WIN or len(p) < 240 or p.startswith("\\\\?\\"):
        return p
    p = os.path.normpath(p)        # 「/」区切りのままだと \\?\ 付きのパスとして無効になる
    if p.startswith("\\\\"):
        return "\\\\?\\UNC\\" + p[2:]
    return "\\\\?\\" + os.path.abspath(p)


def _bg_io_priority():
    """コピー用スレッドを「バックグラウンド優先度」にする（Windows）。PC上の再生・操作を邪魔しにくくする。"""
    if not IS_WIN:
        return
    try:
        import ctypes
        from ctypes import wintypes
        k32 = ctypes.WinDLL("kernel32")
        k32.GetCurrentThread.restype = wintypes.HANDLE
        k32.SetThreadPriority.argtypes = [wintypes.HANDLE, ctypes.c_int]
        k32.SetThreadPriority(k32.GetCurrentThread(), 0x00010000)   # THREAD_MODE_BACKGROUND_BEGIN
    except Exception:
        pass


def _hide(path):
    """コピー途中の一時ファイルを隠しファイルにする（Windows。オペレーターの目に触れないように）。"""
    if not IS_WIN:
        return
    try:
        import ctypes
        ctypes.WinDLL("kernel32").SetFileAttributesW(long_path(path), 0x2)   # FILE_ATTRIBUTE_HIDDEN
    except Exception:
        pass


def _unhide(path):
    """隠し属性を外す。Windowsでは名前を変えても属性はそのまま残るので、隠しにした一時ファイルを
    本来の名前に置き換える直前と直後に必ず呼ぶ（呼ばないと、置いたファイルが隠しファイルになってしまう）。"""
    if not IS_WIN:
        return
    try:
        import ctypes
        from ctypes import wintypes
        k32 = ctypes.WinDLL("kernel32", use_last_error=True)
        k32.GetFileAttributesW.argtypes = [wintypes.LPCWSTR]
        k32.GetFileAttributesW.restype = wintypes.DWORD
        k32.SetFileAttributesW.argtypes = [wintypes.LPCWSTR, wintypes.DWORD]
        k32.SetFileAttributesW.restype = wintypes.BOOL
        p = long_path(path)
        a = k32.GetFileAttributesW(p)
        if a != 0xFFFFFFFF and a & 0x2:
            k32.SetFileAttributesW(p, (a & ~0x2) or 0x80)   # 0x80 = FILE_ATTRIBUTE_NORMAL
    except Exception:
        pass


def _canon(p):
    try:
        return os.path.realpath(p)
    except (OSError, ValueError):
        return p


def overlaps(a, b):
    """a と b が同じ場所か、どちらかがもう一方の中にあるか。書き方の違い（ネットワークドライブ Z: と \\\\NAS\\share、
    シンボリックリンクなど）も、実在する部分を stat して確かめる（読むだけ・書き込みはしない）。"""
    if is_under(a, b) or is_under(b, a):
        return True
    ca, cb = _canon(a), _canon(b)
    if is_under(ca, cb) or is_under(cb, ca):
        return True

    def anc_hits(child, parent):
        try:
            sp = os.stat(parent)
        except OSError:
            return False
        x = child
        for _ in range(64):
            try:
                sx = os.stat(x)
                if sx.st_ino and sp.st_ino and os.path.samestat(sx, sp):
                    return True
            except OSError:
                pass
            nx = os.path.dirname(x.rstrip("\\/"))
            if not nx or nx == x:
                break
            x = nx
        return False
    return anc_hits(a, b) or anc_hits(b, a)


def overlaps_within(a, b, wait=4.0):
    """overlaps を wait 秒だけ待つ。NAS が応えず確かめられないときは None。
    NAS が落ちていても GATE を起動・日の切り替えができるように。書き込む前には、コピー係がもう一度確かめる（_dest_online）"""
    if is_under(a, b) or is_under(b, a):
        return True
    try:
        return SLOW.call(("overlaps", a, b), lambda: overlaps(a, b), wait)
    except NasSlow:
        return None


def dest_locked(path):
    """（Windows）コピー先のファイルを他のアプリ（動画プレーヤー・PDFビューアなど）が開いていて、置き換えられない状態か。
    「削除」の権限で開けるかを試して、すぐ閉じるだけ（読み書きはしない）。NASのファイルには使わない。"""
    if not IS_WIN:
        return False
    try:
        import ctypes
        from ctypes import wintypes
        k32 = ctypes.WinDLL("kernel32", use_last_error=True)
        fn = k32.CreateFileW
        fn.argtypes = [wintypes.LPCWSTR, wintypes.DWORD, wintypes.DWORD, ctypes.c_void_p,
                       wintypes.DWORD, wintypes.DWORD, wintypes.HANDLE]
        fn.restype = wintypes.HANDLE
        k32.CloseHandle.argtypes = [wintypes.HANDLE]
        h = fn(long_path(path), 0x00010000, 0x7, None, 3, 0x80, None)   # DELETE / 共有すべて許可 / OPEN_EXISTING
        if h is None or h == ctypes.c_void_p(-1).value:
            return ctypes.get_last_error() in (32, 33)                  # 共有違反＝ほかのアプリが開いている
        k32.CloseHandle(h)
        return False
    except Exception:
        return False


class Copier(threading.Thread):
    """会場オペレーターモード：受信が完了した演者フォルダを、コピー先（メインPC・バックアップPCなど）へコピーする。
    ・NASは読むだけ。Windowsでは他の人の読み取り・上書き・削除・名前変更を妨げない開き方で読む。NASには何も書かない。
    ・受信中（確定していない）の演者フォルダはコピーしない。NAS上で開かれているファイルにも触れない。
    ・コピー先へは一時ファイルに書いてから置き換える（書きかけのファイルが見えない）。内容はハッシュで照合する。
    ・コピー先で開かれているファイル（発表中など）は上書きしない。閉じられてから差し替える。
    ・上書きする前のバージョンはコピー先の「_差し替え前」へ退避する。コピー先のファイルを消すことはない。
    ・コピー先で誰かが編集したファイルは、NAS側が更新されない限り上書きしない。"""

    def __init__(self, mgr):
        super().__init__(daemon=True, name="copier")
        self.mgr = mgr
        self.stop_ev = threading.Event()
        self.wake = threading.Event()
        self.lock = threading.Lock()
        self.ver = 0
        self.gen = 0
        self.dest = {}          # did -> {"online": bool|None, "error": str}
        self.fst = {}           # did -> {rel: [state, msg]}
        self.gagg = {}          # did -> {group: state}
        self.pagg = {}          # did -> {group: 発表ファイルのうち いちばん良い状態}
        self.man = {}           # did -> {rel: [src_size, src_mtime_ns, dst_size, dst_mtime_ns, copied_at]}
        self.mnames = {}
        self.man_dirty = set()
        self.cleaned = set()
        self.active = None
        self.queue_n = 0
        self.last_sig = None
        self.last_full = 0.0
        self.last_save = 0.0
        self.last_prog = 0.0
        self.touched = {}       # group -> set(rel)  今回コピーを試みたファイル（完了の知らせ用）
        self.alias_cache = {}   # コピー先がNASの別名でないかの確認結果
        self.backoff = {}       # (did, rel) -> [NAS側の大きさ・更新日時, 次に試す時刻, 待ち秒数]  失敗したコピーをすぐ繰り返さない
        self.reported = {}      # group -> 最後に知らせた内容（同じ内容を何度も知らせない）
        self.local_at = {}      # did -> NAS を確かめられないあいだに、コピー先だけを見て状態を出した時刻
        self.soon = False       # NAS の最初の返事を待っている（すぐ見直す）
        self.depth = 3

    # ---- control
    def kick(self):
        self.wake.set()

    def reconfigure(self):
        self.gen += 1
        self.last_sig = None
        self.wake.set()

    def stop_now(self):
        self.stop_ev.set()
        self.wake.set()

    def _bump(self):
        self.ver += 1
        self.mgr.poke()

    def run(self):
        _bg_io_priority()
        while not self.stop_ev.is_set():
            self.wake.wait(1.0 if self.soon else 5.0)
            self.wake.clear()
            if self.stop_ev.is_set():
                break
            try:
                self.cycle()
            except Exception as e:
                self.mgr.log("copier error: %r" % e)
            if self.man_dirty and time.time() - self.last_save > 5:
                self.save()
        self.save()

    # ---- manifest (local)
    def _mname(self, op, d):
        rpath = next((r["path"] for r in self.mgr.cfg["roots"] if r["id"] == op["root"]), "")
        key = "%s|%s|%s" % (norm_key(d["path"]), norm_key(rpath) if rpath else "", op["venue"])
        return "copy_%s.json" % hashlib.sha1(key.encode("utf-8")).hexdigest()[:16]

    def _sync_dests(self, op, dests):
        want = {d["id"]: d for d in dests}
        with self.lock:
            for did in [x for x in self.mnames if x not in want]:
                if did in self.man_dirty:
                    self._save_one(did)
                for dct in (self.man, self.mnames, self.fst, self.gagg, self.pagg, self.dest):
                    dct.pop(did, None)
                self.man_dirty.discard(did)
            for did, d in want.items():
                name = self._mname(op, d)
                if self.mnames.get(did) != name:
                    if did in self.man_dirty:
                        self._save_one(did)
                    data = self.mgr.store.read_json(name) or {}
                    ent = data.get("entries") if isinstance(data.get("entries"), dict) else {}
                    self.man[did] = {k: v for k, v in ent.items() if isinstance(v, list) and len(v) == 5}
                    self.mnames[did] = name
                    self.fst[did] = {}
                    self.gagg[did] = {}
                    self.pagg[did] = {}
                    self.dest[did] = {"online": None, "error": ""}
                    self.local_at.pop(did, None)
                    self.man_dirty.discard(did)

    def _save_one(self, did):
        try:
            self.mgr.store.write_json(self.mnames[did], {"saved": time.time(), "entries": self.man.get(did, {})})
        except Exception as e:
            self.mgr.log("copy manifest save failed: %s" % e)

    def save(self):
        with self.lock:
            for did in list(self.man_dirty):
                if did in self.mnames:
                    self._save_one(did)
            self.man_dirty.clear()
        self.last_save = time.time()

    # ---- helpers
    def _dpath(self, root, prefix, rel):
        sub = rel[len(prefix):]
        ds = getattr(self, "dsub", "")
        if ds:
            sub = ds + "/" + sub if sub else ds
        return os.path.join(root, *sub.split("/"))

    def _dest_is_nas(self, dpath, roots):
        key = (dpath, tuple(roots))
        v = self.alias_cache.get(key)
        if v is None or time.time() - v[1] > 300:
            v = (any(overlaps(dpath, r) for r in roots), time.time())
            self.alias_cache[key] = v
        return v[0]

    def _set(self, did, rel, state, msg=""):
        with self.lock:
            self.fst.setdefault(did, {})[rel] = [state, msg]

    def _dest_online(self, d):
        did, p = d["id"], d["path"]
        err = ""
        roots = [r["path"] for r in self.mgr.cfg.get("roots") or []]
        try:
            if self._dest_is_nas(p, roots) or any(same_unc_host(p, r) for r in roots):   # NAS（監視フォルダと同じサーバー）には、フォルダも作らない
                raise OSError("コピー先が NAS（監視フォルダ）の中を指しています。コピーしません")
            os.makedirs(long_path(p), exist_ok=True)
            if not os.path.isdir(long_path(p)):
                err = "フォルダではありません"
        except OSError as e:
            err = _err(e)
        st = self.dest.setdefault(did, {"online": None, "error": ""})
        was = st["online"]
        st["online"], st["error"] = (not err), err
        if err and was is not False:
            self.mgr.emit({"kind": "copy_err", "kinds": ["copy_err"], "root": self.mgr.cfg["op"]["root"],
                           "root_label": d["label"], "group": None, "where": "", "title": d["label"],
                           "summary": "コピー先に接続できません（つながったら自動でコピーします）",
                           "detail": "%s: %s" % (p, err), "items": [], "n_items": 0, "while_stopped": False, "sys": True})
        elif not err and was is False:
            self.mgr.log("COPY  %s に再接続しました: %s" % (d["label"], p))
        if not err and did not in self.cleaned:
            self.cleaned.add(did)
            self._clean_tmp(p)
        return not err

    def _clean_tmp(self, root):
        """前回の異常終了（コピー中にウィンドウを閉じた等）で残った一時ファイル（.swnw_xxxx.part）だけを片付ける。
        コピー先の中だけ。書き込み中なら更新日時が新しいので、2分以上前のものに限る。"""
        pat = re.compile(r"^%s[0-9a-f]{12}\.part$" % re.escape(TMP_PREFIX))
        cut = time.time() - 120
        n = 0
        for dp, dns, fns in os.walk(long_path(root)):
            dns[:] = [x for x in dns if x != OP_OLD_DIR]
            for fn in fns:
                if pat.match(fn):
                    fp = os.path.join(dp, fn)
                    try:
                        if os.stat(fp).st_mtime < cut:
                            os.remove(fp)
                    except OSError:
                        pass
            n += 1
            if n > 20000:
                break

    def _need(self, did, root, prefix, rel, sig):
        dp = self._dpath(root, prefix, rel)
        m = self.man.get(did, {}).get(rel)
        try:
            st = os.stat(long_path(dp))
        except FileNotFoundError:
            st = None
        except OSError as e:
            return ["err", _err(e)]
        if st is not None and not os.path.isfile(long_path(dp)):
            return ["err", "コピー先に同じ名前のフォルダがあります"]
        tol = 2_000_000_000
        if m and m[0] == sig[0] and m[1] == sig[1]:
            if st is None:
                return ["todo", "コピー先にないため、もう一度コピーします"]
            if st.st_size == m[2] and abs(st.st_mtime_ns - m[3]) <= tol:
                return ["ok", ""]
            return ["edited", "コピー先で変更されています（NAS側が更新されない限り上書きしません）"]
        if st is not None and st.st_size == sig[0] and abs(st.st_mtime_ns - sig[1]) <= tol:
            with self.lock:   # 同じファイルが既にある（手作業でコピー済みなど）→ そのまま使う
                self.man.setdefault(did, {})[rel] = [sig[0], sig[1], st.st_size, st.st_mtime_ns, time.time()]
                self.man_dirty.add(did)
            return ["ok", ""]
        return ["todo", ""]

    def _aggregate(self, files):
        agg, pagg = {}, {}
        with self.lock:
            for did, fs in self.fst.items():
                a, pa = {}, {}
                for rel, fsig in files.items():
                    if self.mgr.marker_of(rel, fsig):   # 目印・付帯情報のコピーの状態は、演者の状態に入れない
                        continue
                    s = (fs.get(rel) or ["todo"])[0]
                    g = group_of(rel, (0, 0), self.depth)
                    cur = a.get(g)
                    if cur is None or CP_ORDER.index(s) < CP_ORDER.index(cur):
                        a[g] = s
                    if rel.lower().endswith(PRES_OPEN_EXT):   # 発表ファイルだけの状態（大きな動画のコピー中でもスライドは開けるように）
                        if s not in ("ok", "edited", "old", "off") and rel in (self.man.get(did) or {}):
                            s = "old"   # 新しいバージョンはまだだが、前にコピーしたバージョンがこのPCにある → 開ける
                        cur = pa.get(g)
                        if cur is None or CP_ORDER.index(s) > CP_ORDER.index(cur):   # どれか1つでも開ければ開ける
                            pa[g] = s
                agg[did] = a
                pagg[did] = pa
            self.gagg = agg
            self.pagg = pagg

    # ---- main cycle
    def cycle(self):
        op = self.mgr.cfg["op"]
        gen = self.gen
        if not op["enabled"]:
            if self.fst or self.dest:
                with self.lock:
                    self.fst, self.gagg, self.pagg, self.dest = {}, {}, {}, {}
                    self.man, self.mnames = {}, {}
                self.active = None
                self._bump()
            return
        dests = [d for d in op["dests"] if d["enabled"]]
        self._sync_dests(op, dests)
        w = self.mgr.watchers.get(op["root"])
        if not w:
            return
        self.depth = w.depth
        prefix = (op["venue"] + "/") if op["venue"] else ""
        self.dsub = op.get("dsub") or ""
        if w.committed is None or w.online is not True:
            self.soon = w.online is None and time.monotonic() - w.born < 2     # 起動した直後：NAS の返事を少しだけ待つ
            if not self.soon:
                self._local_only(w, prefix, dests)
            return
        self.soon = False
        self.local_at = {}
        with w.lock:
            com = dict(w.committed)
            pend = list(w.pending.items())
        mko = self.mgr.marker_of
        # 目印・付帯情報（受付済.jpg・system-info など）の出し入れでは「受信中」にしない（受付が目印を置いても、開けなくならないように）
        pend_groups = set(unit_of(k, s if s is not None else com.get(k), w.depth) for k, (s, _t, _f, *_q) in pend
                          if not mko(k, s if s is not None else com.get(k)))
        files, dirs = {}, []
        for rel, sig in com.items():
            if prefix and not rel.startswith(prefix):
                continue
            if sig == DIR:
                dirs.append(rel)
            else:
                files[rel] = sig
        with self.lock:
            outstanding = any(st[0] != "ok" and st[0] != "edited" for fs in self.fst.values() for st in fs.values()) \
                or any(not x.get("online") for x in self.dest.values())
        sig_now = (gen, hash(frozenset(files.items())), frozenset(pend_groups),
                   tuple((d["id"], d["path"]) for d in dests))
        if sig_now == self.last_sig and not outstanding and time.time() - self.last_full < 60:
            return
        self.last_sig = sig_now
        self.last_full = time.time()

        work = {}
        for d in dests:
            did = d["id"]
            if not self._dest_online(d):
                with self.lock:
                    self.fst[did] = {rel: ["off", self.dest[did]["error"]] for rel in files}
                continue
            for rel in dirs:   # 演者フォルダなどのフォルダ構成もコピー先に作る（受信中のものは除く）
                if rel[len(prefix):] and group_of(rel, DIR, w.depth) not in pend_groups:
                    try:
                        os.makedirs(long_path(self._dpath(d["path"], prefix, rel)), exist_ok=True)
                    except OSError:
                        pass
            new = {}
            for rel, sig in files.items():
                if unit_of(rel, sig, w.depth) in pend_groups:
                    # 受信中の演者：もうコピー済みのファイルはそのまま開けるように（会場が開けなくならないように）。
                    # 差し替え中のファイルも、コピー先に前のバージョンがあれば「前のバージョン」として開ける。コピーは受信が終わってから
                    st = self._need(did, d["path"], prefix, rel, sig)
                    if st[0] in ("ok", "edited"):
                        new[rel] = st
                    elif rel in (self.man.get(did) or {}) and os.path.isfile(long_path(self._dpath(d["path"], prefix, rel))):
                        new[rel] = ["old", "NASで新しいバージョンを受信中です（いまは前のバージョン。受信が終わったら差し替えます）"]
                    else:
                        new[rel] = ["wait", "NASへの受信が終わるのを待っています"]
                    continue
                st = self._need(did, d["path"], prefix, rel, sig)
                if st[0] == "todo":
                    bo = self.backoff.get((did, rel))
                    if bo and bo[0] == sig and time.time() < bo[1]:
                        # 直前に失敗した（コピー先で使用中など）。NASからの読み直しを繰り返さないよう、少し待ってから
                        prev = (self.fst.get(did) or {}).get(rel)
                        st = prev if prev and prev[0] in ("busy", "err") else ["busy", "少し待ってから、もう一度コピーします"]
                    else:
                        work.setdefault(rel, []).append(did)
                new[rel] = st
            with self.lock:
                self.fst[did] = new
        self._aggregate(files)
        self._bump()
        for key in [k for k, v in self.backoff.items() if files.get(k[1]) != v[0]]:
            del self.backoff[key]

        gnew = {}
        for rel, sig in files.items():
            g = group_of(rel, sig, w.depth)
            gnew[g] = max(gnew.get(g, 0), sig[1])
        order = sorted(work, key=lambda r: (-gnew[group_of(r, files[r], w.depth)], files[r][0], r))
        self.queue_n = len(order)
        for rel in order:
            if self.stop_ev.is_set() or self.gen != gen or not self.mgr.cfg["op"]["enabled"]:
                break
            with w.lock:
                cur = (w.committed or {}).get(rel)
                g = unit_of(rel, files[rel], w.depth)
                busy_g = any(unit_of(k, s if s is not None else w.committed.get(k), w.depth) == g
                             and not self.mgr.marker_of(k, s if s is not None else w.committed.get(k))   # 目印の出し入れは待たない
                             for k, (s, _t, _f, *_q) in w.pending.items())
            if cur != files[rel] or busy_g:
                for did in work[rel]:
                    self._set(did, rel, "wait", "NASへの受信が終わるのを待っています")
                self.queue_n -= 1
                continue
            try:
                self._copy(w, op, prefix, rel, files[rel], [d for d in dests if d["id"] in work[rel]], gen)
            except Exception as e:   # 1つのファイルの失敗で、ほかのファイルのコピーを止めない
                self.active = None
                for did in work[rel]:
                    self._set(did, rel, "err", "コピーに失敗しました（あとで再試行）: " + _err(e))
            now = time.time()
            for did in work[rel]:
                st0 = ((self.fst.get(did) or {}).get(rel) or ["todo"])[0]
                key = (did, rel)
                if st0 in ("busy", "err"):
                    bo = self.backoff.get(key)
                    delay = min(300, bo[2] * 2) if bo and bo[0] == files[rel] else 30
                    self.backoff[key] = [files[rel], now + delay, delay]
                else:
                    self.backoff.pop(key, None)
            self.queue_n -= 1
            self._aggregate(files)
            self._bump()
        self.queue_n = 0
        self._aggregate(files)
        self._report(w, op, prefix, files, dests)
        self._bump()

    def _local_only(self, w, prefix, dests):
        """NAS をまだ確かめられない（起動した・日を切り替えたときに NAS が落ちている、応えない など）：
        前回の一覧をもとに、コピー先だけを見て状態を出す（NAS には触らない・コピーもしない）。
        このPCにもうあるスライドを、画面のボタンから開けるようにするため"""
        todo = [d for d in dests if (not self.fst.get(d["id"]) or d["id"] in self.local_at)
                and time.time() - self.local_at.get(d["id"], 0) >= 20
                and not unc_server(d["path"]) and not (IS_WIN and is_remote_path(d["path"]))]     # このPCの中のコピー先だけ
        if not todo or not w.current:
            return
        with w.lock:
            files = {k: v for k, v in w.current.items() if v != DIR and k.startswith(prefix)}
        for d in todo:
            did = d["id"]
            self.local_at[did] = time.time()
            if not os.path.isdir(long_path(d["path"])):
                continue
            new = {}
            for rel, sig in files.items():
                st = self._need(did, d["path"], prefix, rel, sig)
                if st[0] in ("ok", "edited"):
                    new[rel] = st
                elif os.path.isfile(long_path(self._dpath(d["path"], prefix, rel))):
                    new[rel] = ["old", "NASを確かめられないため、このPCにある分を開きます"]
                else:
                    new[rel] = ["wait", "NASにつながったらコピーします"]
            with self.lock:
                self.fst[did] = new
        self._aggregate(files)
        self._bump()

    # ---- copy one file to one or more destinations (NASからは1回だけ読む)
    def _copy(self, w, op, prefix, rel, sig, dlist, gen):
        src = os.path.join(w.path, *rel.split("/"))
        g = group_of(rel, sig, w.depth)
        if in_use_by_office(src):
            for d in dlist:
                self._set(d["id"], rel, "srcbusy", "NAS上で開かれているため、閉じられてからコピーします")
            return
        self.touched.setdefault(g, set()).add(rel)
        roots = [r["path"] for r in self.mgr.cfg["roots"]]
        targets = []
        vol_need = {}
        for d in dlist:
            did = d["id"]
            dp = self._dpath(d["path"], prefix, rel)
            if any(is_under(dp, r) for r in roots) or self._dest_is_nas(d["path"], roots):
                self._set(did, rel, "err", "NAS（監視フォルダ）の中には書き込みません")
                continue
            if in_use_by_office(dp):
                self._set(did, rel, "busy", "コピー先で開かれているため、閉じられてから差し替えます")
                continue
            if dest_locked(dp):      # 動画プレーヤー・PDFビューアなどで開かれている（NASを読む前に確かめる）
                self._set(did, rel, "busy", "コピー先でほかのアプリが開いているため、閉じられてから差し替えます")
                continue
            try:
                ddir = os.path.dirname(dp)
                os.makedirs(long_path(ddir), exist_ok=True)
                try:
                    old_size = os.stat(long_path(dp)).st_size     # 前のバージョンを「_差し替え前」に残す分も要る
                except OSError:
                    old_size = 0
                try:
                    vol = os.stat(long_path(ddir)).st_dev
                except OSError:
                    vol = ddir
                vol_need[vol] = vol_need.get(vol, 0) + sig[0] + old_size
                free = shutil.disk_usage(long_path(ddir)).free
                need = vol_need[vol] + 64 * 1024 * 1024
                if free < need:
                    vol_need[vol] -= sig[0] + old_size
                    raise OSError(errno.ENOSPC, "空き容量が足りません（必要 %.1fGB / 空き %.1fGB）"
                                  % (need / 1e9, free / 1e9))
                tmp = os.path.join(ddir, TMP_PREFIX + secrets.token_hex(6) + ".part")
                f = open(long_path(tmp), "xb")
                _hide(tmp)
            except OSError as e:
                self._set(did, rel, "err", "コピー先に書き込めません: " + _err(e))
                continue
            targets.append({"d": d, "dp": dp, "tmp": tmp, "f": f, "err": None})
            self._set(did, rel, "copying", "")
        if not targets:
            return
        self.active = {"rel": rel, "dests": [t["d"]["id"] for t in targets], "done": 0, "total": sig[0]}
        self._bump()
        h = hashlib.sha256()
        n = 0
        abort = None
        limit = op["max_mbps"] * 1024 * 1024
        t0 = time.monotonic()
        try:
            try:
                fsrc = open_ro(long_path(src))
            except (OSError, UnsafeOpen) as e:
                abort = ["todo", "NAS上のファイルを読めません（あとで再試行）: " + _err(e)]
            else:
                with fsrc:
                    while True:
                        if self.stop_ev.is_set() or self.gen != gen:
                            abort = ["todo", "中断しました（あとで再開します）"]
                            break
                        try:
                            b = fsrc.read(COPY_CHUNK)
                        except OSError as e:   # NAS が途中で切れた・読めなくなった：このファイルだけあとで再試行
                            abort = ["err", "NAS上のファイルを読めませんでした（あとで再試行）: " + _err(e)]
                            break
                        if not b:
                            break
                        h.update(b)
                        n += len(b)
                        for t in targets:
                            if t["err"] is None:
                                try:
                                    t["f"].write(b)
                                except OSError as e:
                                    t["err"] = _err(e)
                        if all(t["err"] for t in targets):
                            break
                        self.active["done"] = n
                        now = time.monotonic()
                        if now - self.last_prog > 1.0:
                            self.last_prog = now
                            self._bump()
                        if limit:
                            ahead = n / limit - (now - t0)
                            if ahead > 0:
                                self.stop_ev.wait(min(ahead, 5))
            if abort is None and not all(t["err"] for t in targets):
                try:
                    st = os.stat(long_path(src))
                    now_sig = (st.st_size, st.st_mtime_ns)
                except OSError:
                    now_sig = None
                if now_sig != (sig[0], sig[1]) or n != sig[0]:
                    abort = ["wait", "コピー中にNAS側のファイルが変わったため、受信完了後にやり直します"]
            digest = h.digest()
            for t in targets:
                did = t["d"]["id"]
                try:
                    if t["err"] is None:
                        t["f"].flush()
                        os.fsync(t["f"].fileno())
                except OSError as e:
                    t["err"] = _err(e)
                try:
                    t["f"].close()
                except OSError as e:
                    t["err"] = t["err"] or _err(e)
                if abort:
                    self._set(did, rel, abort[0], abort[1])
                    continue
                if t["err"]:
                    self._set(did, rel, "err", "コピー先に書き込めません: " + t["err"])
                    continue
                try:
                    if self._hash(t["tmp"]) != digest:
                        self._set(did, rel, "err", "書き込んだ内容が元のファイルと一致しません（コピー先の障害の可能性）")
                        continue
                except OSError as e:
                    self._set(did, rel, "err", "書き込んだファイルを確認できません: " + _err(e))
                    continue
                if in_use_by_office(t["dp"]):
                    self._set(did, rel, "busy", "コピー先で開かれているため、閉じられてから差し替えます")
                    continue
                try:
                    self._replace(t, prefix, rel, sig)
                except PermissionError as e:
                    self._set(did, rel, "busy", "コピー先で使用中のため、あとで差し替えます（%s）" % _err(e))
                except OSError as e:
                    self._set(did, rel, "err", "コピー先に置けません: " + _err(e))
        finally:
            for t in targets:
                try:
                    t["f"].close()
                except OSError:
                    pass
                try:
                    if os.path.exists(long_path(t["tmp"])):
                        os.remove(long_path(t["tmp"]))
                except OSError:
                    pass
            self.active = None

    @staticmethod
    def _hash(path):
        h = hashlib.sha256()
        with open(long_path(path), "rb") as f:
            while True:
                b = f.read(COPY_CHUNK)
                if not b:
                    break
                h.update(b)
        return h.digest()

    @staticmethod
    def _plain_copy(src, dst):
        """コピー先の中での複製（前のバージョンの退避用）。OSの特殊なコピー機能は使わず、読んで書くだけ。"""
        st = os.stat(long_path(src))
        # 途中で止まっても（アプリの終了・電源断）壊れた前のバージョンが残らないよう、隠しの一時ファイルに書いてから名前を付ける
        tmp = os.path.join(os.path.dirname(dst), ".swnw_bk_%s.part" % secrets.token_hex(4))
        try:
            with open(long_path(src), "rb") as fi, open(long_path(tmp), "xb") as fo:
                while True:
                    b = fi.read(COPY_CHUNK)
                    if not b:
                        break
                    fo.write(b)
            os.utime(long_path(tmp), ns=(st.st_atime_ns, st.st_mtime_ns))
            if os.path.exists(long_path(dst)):
                raise FileExistsError(errno.EEXIST, "already exists", dst)
            os.rename(long_path(tmp), long_path(dst))
        except OSError:
            try:
                os.remove(long_path(tmp))
            except OSError:
                pass
            raise

    def _replace(self, t, prefix, rel, sig):
        d, dp = t["d"], t["dp"]
        did = d["id"]
        backup = None
        if os.path.exists(long_path(dp)) and not self.mgr.marker_of(rel, sig):   # 目印の画像は、前のものを残さない
            # 置き換える直前まで元のファイルはそのまま。前のバージョンは「_差し替え前」に複製してから差し替える
            backup = os.path.join(d["path"], OP_OLD_DIR, time.strftime("%Y%m%d-%H%M%S"),
                                  *os.path.relpath(dp, d["path"]).replace("\\", "/").split("/"))
            if os.path.exists(long_path(backup)):
                base_, ext_ = os.path.splitext(backup)
                backup = "%s_%s%s" % (base_, secrets.token_hex(2), ext_)
            os.makedirs(long_path(os.path.dirname(backup)), exist_ok=True)
            self._plain_copy(dp, backup)
        try:
            _unhide(t["tmp"])
            os.replace(long_path(t["tmp"]), long_path(dp))
            _unhide(dp)
        except OSError:
            if backup:
                try:
                    os.remove(long_path(backup))
                except OSError:
                    pass
                # 置き換えられなかったときは、作った「_差し替え前\日時\…」の空フォルダも片付ける
                stop = os.path.normcase(os.path.join(d["path"], OP_OLD_DIR))
                x = os.path.dirname(backup)
                while os.path.normcase(x) != stop and len(x) > len(stop):
                    try:
                        os.rmdir(long_path(x))
                    except OSError:
                        break
                    x = os.path.dirname(x)
            raise
        try:
            os.utime(long_path(dp), ns=(time.time_ns(), sig[1]))   # 更新日時はNAS上の元ファイルに合わせる
        except OSError:
            pass
        st = os.stat(long_path(dp))
        with self.lock:
            self.man.setdefault(did, {})[rel] = [sig[0], sig[1], st.st_size, st.st_mtime_ns, time.time()]
            self.man_dirty.add(did)
            self.fst.setdefault(did, {})[rel] = ["ok", "差し替え（前のバージョンは %s に退避）" % OP_OLD_DIR if backup else ""]
        self.mgr.log("COPY  %s → %s%s" % (rel, d["label"], "（前のバージョンを退避）" if backup else ""))

    # ---- 知らせ（演者フォルダごとに1回）
    def _report(self, w, op, prefix, files, dests):
        labels = {d["id"]: d["label"] for d in dests}
        for g in list(self.touched):
            rels = [r for r in self.touched[g] if r in files]
            if not rels:
                self.touched.pop(g, None)
                continue
            with self.lock:
                states = {did: [self.fst.get(did, {}).get(r, ["todo", ""]) for r in rels] for did in labels}
            if any(s[0] in ("todo", "copying") for ss in states.values() for s in ss):
                continue   # まだ途中（次の周回で知らせる）
            self.touched.pop(g, None)
            okd = [did for did, ss in states.items() if all(s[0] == "ok" for s in ss)]
            bad = []
            for did, ss in states.items():
                probs = [s for s in ss if s[0] != "ok"]
                if probs:
                    bad.append("%s: %s" % (labels[did], probs[0][1] or probs[0][0]))
            if not bad and all(self.mgr.marker_of(r, files[r]) for r in rels):
                continue      # 目印の画像だけ：コピーはするが、変更ログには出さない（差し替えの行が埋もれないように）
            names = sorted(base(r) for r in rels)
            detail = "、".join(names[:3]) + (" ほか%d件" % (len(names) - 3) if len(names) > 3 else "")
            if not bad:
                kind, summary = "copied", "コピー完了 → %s（%dファイル）" % ("・".join(labels[x] for x in okd), len(rels))
            else:
                kind = "copy_err"
                summary = ("%sにコピー済み / " % "・".join(labels[x] for x in okd) if okd else "") + " / ".join(bad)
            if self.reported.get(g) == summary:
                continue
            self.reported[g] = summary
            items = [{"op": "copy", "path": r[len(g) + 1:] if g else r[len(prefix):], "size": files[r][0]} for r in sorted(rels)]
            self.mgr.emit({"kind": kind, "kinds": [kind], "root": w.id, "root_label": w.label, "group": g,
                           "where": parent_of(g) if g else "", "title": base(g) if g else w.root_title(),
                           "summary": summary, "detail": detail, "items": items[:300], "n_items": len(items),
                           "while_stopped": False, "sys": True})

    # ---- API views
    def summary(self):
        op = self.mgr.cfg["op"]
        if not op["enabled"]:
            return {"enabled": False}
        out = []
        with self.lock:
            for d in op["dests"]:
                did = d["id"]
                fs = self.fst.get(did, {})
                cnt = {}
                for st in fs.values():
                    cnt[st[0]] = cnt.get(st[0], 0) + 1
                ds = self.dest.get(did, {})
                out.append({"id": did, "label": d["label"], "path": d["path"], "enabled": d["enabled"],
                            "online": ds.get("online"), "error": ds.get("error", ""), "count": cnt, "total": len(fs)})
        a0 = self.active
        act = dict(a0) if a0 else None
        return {"enabled": True, "root": op["root"], "venue": op["venue"], "dests": out,
                "day": op.get("day", ""), "days": [x["label"] for x in op.get("days") or []],
                "queue": self.queue_n, "active": act, "max_mbps": op["max_mbps"]}

    def group_states(self, group):
        with self.lock:
            return {did: a.get(group) for did, a in self.gagg.items() if a.get(group)}

    def pres_states(self, group):
        with self.lock:
            return {did: a.get(group) for did, a in self.pagg.items() if a.get(group)}

    def file_states(self, rels):
        with self.lock:
            return {rel: {did: fs[rel] for did, fs in self.fst.items() if rel in fs} for rel in rels}

    def copied_now(self, items):
        """items（[(rel, (size, mtime_ns)), ...]）が、使っているコピー先すべてに「いまの NAS のデータのまま」コピー済みか。
        コピーの状態の集計（gagg）は NAS の変化より少し遅れることがあるので、コピーしたときの元の大きさ・更新日時と比べる。"""
        dids = [d["id"] for d in self.mgr.cfg["op"]["dests"] if d["enabled"]]
        if not items or not dids:
            return False
        with self.lock:
            for did in dids:
                fs, man = self.fst.get(did, {}), self.man.get(did, {})
                for rel, sig in items:
                    st, m = fs.get(rel), man.get(rel)
                    if not st or st[0] != "ok" or not m or m[0] != sig[0] or m[1] != sig[1]:
                        return False
        return True


# ---------------------------------------------------------------- manager
class NullCopier:
    """コピーをしないアプリ（PADDOCK SCOUT・PADDOCK SADDLE）用の空のコピー係。
    コピー（会場PCへの書き込み）は PADDOCK GATE だけが行う。"""
    ver = 0
    active = None

    def __init__(self, mgr=None):
        pass

    def start(self):
        pass

    def stop_now(self):
        pass

    def join(self, timeout=None):
        pass

    def kick(self):
        pass

    def reconfigure(self):
        pass

    def summary(self):
        return {"enabled": False}

    def group_states(self, group):
        return {}

    def file_states(self, rels):
        return {}

    def copied_now(self, items):
        return False


MEMO_MAX = 32 * 1024     # メモ（.txt）として表示する大きさの上限（これより後ろは省略）
MEMO_FILES = 5


def decode_text(b):
    """テキストファイルの文字コードを推定して読む（UTF-8 / BOM付き / UTF-16 / Shift_JIS（Windowsのメモ帳の古い既定））"""
    if b.startswith(b"\xef\xbb\xbf"):
        return b[3:].decode("utf-8", "replace")
    if b.startswith((b"\xff\xfe", b"\xfe\xff")):
        return b.decode("utf-16", "replace")
    for enc in ("utf-8", "cp932"):
        try:
            return b.decode(enc)
        except UnicodeDecodeError:
            continue
    return b.decode("utf-8", "replace")


def read_memo(path, size):
    """演者フォルダの .txt をメモとして読む（NASは読むだけ。他の人の書き込み・削除を妨げない開き方）"""
    with open_ro(long_path(path)) as f:
        b = f.read(MEMO_MAX + 4)
    trunc = size > MEMO_MAX or len(b) > MEMO_MAX
    if trunc:
        b = b[:MEMO_MAX]
        if b[:2] in (b"\xff\xfe", b"\xfe\xff"):
            b = b[:len(b) // 2 * 2]
    t = decode_text(b)
    if trunc and not b.startswith((b"\xff\xfe", b"\xfe\xff")):
        t = t.rstrip("\ufffd")
    return t.replace("\r\n", "\n").replace("\r", "\n").replace("\x00", ""), trunc


class Manager:
    COPIER_CLASS = None      # PADDOCK GATE だけが Copier を使う（WATCH・RECEPTION はコピーしない）
    def __init__(self, store, cfg):
        self.store = store
        self.cfg = cfg
        self.ignore_re = compile_ignore(list(cfg["ignore"]) + BUILTIN_IGNORE)
        self.coi = compile_coi(cfg["coi_keywords"])
        self.marks = compile_marks(cfg)
        self.cfg_lock = threading.Lock()
        self._mk_cache = {}
        self.mk_gen = 0          # 目印の設定を変えたら増やす（演者の状態を作り直して画面へ知らせる）
        self.watchers = {}
        self.cond = threading.Condition()
        self.events = deque(maxlen=EVENT_KEEP)
        self.trans = deque(maxlen=300)
        self.tseq = 0
        self.ver = 0
        self.boot = secrets.token_hex(6)
        st = store.read_json("state.json", {}) or {}
        self.seen = {k: int(v) for k, v in (st.get("seen") or {}).items()}
        self.seen_lock = threading.Lock()
        self.seen_floor = int(st.get("seen_floor", 0))
        # 演者フォルダごとの受付時刻と、受付後の変更（差し替え）回数。"root|group" -> {"recv","n","last","sum"}
        tr = store.read_json("track.json", {}) or {}
        self.track = {k: v for k, v in tr.items() if isinstance(v, dict)} if isinstance(tr, dict) else {}
        self.next_id = 1
        self._load_events()
        store.roots = [r["path"] for r in cfg["roots"]]
        self.logq = queue.Queue(maxsize=2000)
        threading.Thread(target=self._log_loop, daemon=True, name="log").start()
        self.analyzer = Analyzer(self)
        if self.COPIER_CLASS is None:
            # このアプリはコピーしない：オペレーター設定が残っていても使わない（会場PCへは何も書かない）
            self.op_moved = bool(cfg.get("op", {}).get("enabled"))
            cfg["op"] = dict(cfg.get("op") or {}, enabled=False)
        else:
            self.op_moved = False
        self.copier = (self.COPIER_CLASS or NullCopier)(self)

    def log(self, msg):
        # 監視スレッドはここで待たない（コンソールが止まっても監視は止めない）
        try:
            self.logq.put_nowait("[%s] %s" % (time.strftime("%H:%M:%S"), msg))
        except Exception:
            pass

    def _log_loop(self):
        while True:
            line = self.logq.get()
            try:
                print(line, flush=True)
            except Exception:
                pass

    def _load_events(self):
        p = self.store.path("events.jsonl")
        try:
            with open(p, "r", encoding="utf-8") as f:
                lines = f.readlines()
        except OSError:
            return
        for ln in lines[-EVENT_KEEP:]:
            try:
                ev = json.loads(ln)
                self.events.append(ev)
                self.next_id = max(self.next_id, int(ev["id"]) + 1)
            except (ValueError, KeyError, TypeError):
                continue
        if len(lines) > EVENT_KEEP * 2:
            try:
                self.store.guard(p)
                with open(p + ".tmp", "w", encoding="utf-8") as f:
                    f.writelines(lines[-EVENT_KEEP:])
                os.replace(p + ".tmp", p)
            except OSError:
                pass

    def start(self):
        self.analyzer.start()
        self.copier.start()
        for rc in self.watch_roots(self.cfg):
            self._start_watcher(rc)

    def watch_roots(self, cfg):
        """監視する（NASを見に行く）フォルダ。PADDOCK GATE は自分の会場の監視フォルダだけ（OpManager で差し替え）"""
        return [r for r in cfg["roots"] if r["enabled"]]

    def _start_watcher(self, rc):
        w = Watcher(self, rc)
        self.watchers[rc["id"]] = w
        w.start()
        self.copier.kick()

    def stop(self):
        for w in list(self.watchers.values()):
            w.stop_now()
        self.analyzer.stop_ev.set()
        self.copier.stop_now()
        for w in list(self.watchers.values()):
            w.join(timeout=3)
            if w.dirty:
                w.save_snapshot()
        self.analyzer.join(timeout=3)
        self.copier.join(timeout=5)

    def marker_of(self, rel, sig):
        """目印ファイル（00_受付済.jpg など）なら (role, 表示名, 設定での順番) を返す。ファイル名だけで判断し、中身は読まない。
        受付システムが入れる付帯情報のフォルダ（system-info など）の中は、目印として読めなくても「データ」には数えない（role="meta"）。"""
        if sig is None or sig == DIR:
            return None
        lr = rel.lower()
        meta = "/" in rel and "info" in lr and any(mark_norm(x) in META_DIRS_N for x in rel.split("/")[:-1])
        if sig[0] > MARK_MAX:
            return ("meta", "付帯情報", 10 ** 6) if meta else None
        name = base(rel)
        if meta:
            return mark_match(self.marks, name) or ("meta", "付帯情報", 10 ** 6)
        if ext_of(name) not in MARK_EXTS:
            return None
        cache = self._mk_cache
        r = cache.get(name, False)
        if r is False:
            r = mark_match(self.marks, name)
            if len(cache) > 50000:
                cache.clear()
            cache[name] = r
        return r

    def poke(self):
        with self.cond:
            self.cond.notify_all()

    def op_scope(self, rid):
        op = self.cfg.get("op") or {}
        if op.get("enabled") and op.get("root") == rid and op.get("venue"):
            return op["venue"]
        return None

    def total_ver(self):
        return self.ver + self.copier.ver + sum(w.ver for w in list(self.watchers.values()))

    def _track(self, ev):
        """受付（初めてファイルが入った）と、その後の変更（差し替え）を数える。cond を持った状態で呼ぶ。"""
        g = ev.get("group")
        if not g or ev.get("sys"):
            return False
        key = "%s|%s" % (ev.get("root"), g)
        kinds = ev.get("kinds") or [ev.get("kind")]
        if ev.get("kind") == "folder_rename" and ev.get("from_group"):
            old = self.track.pop("%s|%s" % (ev.get("root"), ev["from_group"]), None)
            if old is not None:
                self.track[key] = old
                return True
            return False
        if "folder_del" in kinds:
            return self.track.pop(key, None) is not None
        if not ev.get("fchg"):
            return False
        rec = self.track.get(key)
        changed = False
        if ev.get("fb", 0) == 0 and ev.get("fa", 0) > 0 and not (rec and rec.get("recv")):
            rec = rec or {"recv": None, "n": 0}     # はじめてデータが入った＝受付
            rec["recv"] = ev["ts"]
            ev["recv"] = True
            changed = True
        if ev.get("pchg") and ev.get("pb", 0) > 0:
            rec = rec or {"recv": None, "n": 0}     # パワーポイントがあった所でパワーポイントが変わった＝差し替え
            rec["n"] = int(rec.get("n", 0)) + 1
            rec["last"] = ev["ts"]
            rec["sum"] = ev.get("summary", "")[:80]
            ev["repl"] = rec["n"]
            changed = True
        if changed:
            self.track[key] = rec
        return changed

    def emit(self, ev):
        with self.cond:
            ev["id"] = self.next_id
            self.next_id += 1
            ev["ts"] = time.time()
            if self._track(ev):
                try:
                    self.store.write_json("track.json", self.track)
                except Exception as e:
                    self.log("track save failed: %s" % e)
            self.events.append(ev)
            self.cond.notify_all()
        try:
            self.store.append_line("events.jsonl", ev)
        except Exception as e:
            self.log("event log write failed: %s" % e)
        g = "" if ev.get("group") is None else ev["group"]
        self.log("%s  %s / %s  %s %s%s" % (ev["kind"].upper(), ev.get("root_label", ""), g, ev.get("summary", ""),
                                           ev.get("detail", ""), "  [差し替え %d回目]" % ev["repl"] if ev.get("repl") else ""))
        for a in ev.get("ana") or []:
            self.log("      %s: %s" % (a["file"], a.get("text") or a.get("na") or "解析待ち"))
        return ev["id"]

    def transient(self, kind, payload):
        with self.cond:
            self.tseq += 1
            payload.update(kind=kind, tid=self.tseq, ts=time.time())
            self.trans.append(payload)
            self.cond.notify_all()

    def wait_events(self, after, tafter, timeout):
        with self.cond:
            if not any(e["id"] > after for e in self.events) and not any(t["tid"] > tafter for t in self.trans):
                self.cond.wait(timeout)
            return ([e for e in self.events if e["id"] > after],
                    [t for t in self.trans if t["tid"] > tafter])

    def _save_state(self):
        try:
            self.store.write_json("state.json", {"seen": dict(self.seen), "seen_floor": self.seen_floor})
        except Exception as e:
            self.log("state save failed: %s" % e)

    def mark_seen(self, root, group):
        with self.seen_lock:
            last = self.next_id - 1
            if root is None:
                self.seen_floor = last
                self.seen = {}
            else:
                self.seen["%s|%s" % (root, group)] = last
            self.ver += 1
            self._save_state()
        self.poke()

    def is_unread(self, ev):
        if ev.get("group") is None or ev.get("sys"):
            return False
        key = "%s|%s" % (ev.get("root"), ev.get("group"))
        return ev["id"] > max(self.seen_floor, self.seen.get(key, 0))

    def apply_config(self, new):
        with self.cfg_lock:          # 保存の2度押しなどで同時に走らないように
            self._apply_config(new)

    def _apply_config(self, new):
        if self.COPIER_CLASS is None:
            new["op"] = dict(new.get("op") or {}, enabled=False)
        old = self.cfg
        ignore_changed = old["ignore"] != new["ignore"]
        coi_changed = old["coi_keywords"] != new["coi_keywords"]
        analyze_on = new["analyze"] and not old["analyze"]
        op_changed = old.get("op") != new.get("op") or [r["path"] for r in old["roots"]] != [r["path"] for r in new["roots"]]
        old_ignore_re = self.ignore_re
        old_roots = self.store.roots
        self.store.roots = [r["path"] for r in new["roots"]]
        try:
            self.store.write_json("config.json", new)     # 先に保存（保存できなければ何も変えない）
        except Exception:
            self.store.roots = old_roots
            raise
        self.cfg = new
        self.ignore_re = compile_ignore(list(new["ignore"]) + BUILTIN_IGNORE)
        self.coi = compile_coi(new["coi_keywords"])
        if old.get("marks") != new.get("marks"):
            self.marks = compile_marks(new)
            self._mk_cache = {}
            self.mk_gen += 1
        want = {r["id"]: r for r in self.watch_roots(new)}
        for rid, w in list(self.watchers.items()):
            r = want.get(rid)
            if r is None or norm_key(r["path"]) != norm_key(w.path) or r["depth"] != w.depth \
                    or self.op_scope(rid) != w.scope:
                w.stop_now()
                self.ver += w.ver + 1     # 状態の番号（total_ver）が下がらないように（下がると画面が新しい状態を「古い」と思って捨てる）
                del self.watchers[rid]
                if w.dirty:
                    w.save_snapshot()
            else:
                w.label = r["label"] or default_label(r["path"])
                if ignore_changed:
                    w.reignore = (old_ignore_re,)
        for rid, r in want.items():
            if rid not in self.watchers:
                self._start_watcher(r)
        if coi_changed:
            self.analyzer.reset(coi_signature(new["coi_keywords"]))
        elif analyze_on:
            for w in list(self.watchers.values()):
                self.analyzer.enqueue_all(w)
        if op_changed:
            self.copier.reconfigure()
        self.ver += 1
        self.poke()

    # ---- API views
    def status_payload(self):
        roots = []
        for rc in self.cfg["roots"]:
            w = self.watchers.get(rc["id"])
            d = {"id": rc["id"]}
            if w:
                d.update(w.status())
            else:
                d.update({"online": None, "error": "停止中" if not rc["enabled"] else "", "count": 0, "pending": 0})
            d.pop("warns", None)
            roots.append(d)
        return {"ver": self.total_ver(), "boot": self.boot, "now": time.time(), "roots": roots}

    def group_ana(self, w, px):
        a = {"n": 0, "done": 0, "video": 0, "vwarn": 0, "vfbad": 0, "vfwarn": 0, "abad": 0, "links": 0, "coi": 0, "auto": 0,
             "noclick": 0, "err": 0, "na": 0}
        for rel, sig in px:
            if ana_kind(rel) != "pptx":
                a["na"] += 1
                continue
            a["n"] += 1
            res = self.analyzer.get(w, rel, sig)
            if res is None:
                continue
            a["done"] += 1
            s = res.get("sum") or {}
            if s.get("err"):
                a["err"] += 1
                continue
            a["video"] += s["video"]
            a["vwarn"] += s["vlink"]
            a["vfbad"] += s.get("vfbad", 0)
            a["vfwarn"] += s.get("vfwarn", 0)
            a["abad"] += s.get("abad", 0)
            a["links"] += s["links"]
            a["coi"] += 1 if s["coi"] else 0
            a["auto"] += s["auto"]
            a["noclick"] += s["noclick"] + (1 if s["kiosk"] else 0)
        return a

    def state_payload(self, local):
        with self.cond:          # 一覧と「最後の通知番号」を同時に取る（その間に起きた通知を取りこぼさない）
            evs = list(self.events)
            last_id = self.next_id - 1
        unread = {}
        for e in evs:
            if self.is_unread(e):
                k = "%s|%s" % (e["root"], e["group"])
                unread[k] = unread.get(k, 0) + 1
        last_by = {}
        for e in evs:
            if e.get("group") is not None and not e.get("sys"):
                last_by["%s|%s" % (e["root"], e["group"])] = e
        roots = []
        analyze_on = self.cfg["analyze"]
        op_on = self.cfg["op"]["enabled"]
        for rc in self.cfg["roots"]:
            w = self.watchers.get(rc["id"])
            d = {"id": rc["id"], "label": rc["label"] or default_label(rc["path"]), "path": rc["path"],
                 "depth": rc["depth"], "enabled": rc["enabled"]}
            if w:
                d.update(w.status())
                with w.lock:
                    groups = [dict(x) for x in w.groups]
                    sdirs = [dict(x, loose=[list(f) for f in x["loose"]]) for x in w.sdirs]
                if op_on and rc["id"] == self.cfg["op"]["root"]:   # セッション直下のファイルのコピーの状態
                    rels = [x["key"] + "/" + f[0] for x in sdirs for f in x["loose"]]
                    fs = self.copier.file_states(rels) if rels else {}
                    for x in sdirs:
                        for f in x["loose"]:
                            st = fs.get(x["key"] + "/" + f[0])
                            if st:
                                f.append({did: v[0] for did, v in st.items()})
                d["sdirs"] = sdirs
                for gsum in groups:
                    px = gsum.pop("px", [])
                    if analyze_on and px:
                        gsum["ana"] = self.group_ana(w, px)
                    k = "%s|%s" % (rc["id"], gsum["key"])
                    gsum["unread"] = unread.get(k, 0)
                    if op_on and rc["id"] == self.cfg["op"]["root"]:
                        cp = self.copier.group_states(gsum["key"])
                        if cp:
                            gsum["cp"] = cp
                        cpp = self.copier.pres_states(gsum["key"])
                        if cpp:
                            gsum["cpp"] = cpp
                    le = last_by.get(k)
                    if le:
                        gsum["last_ts"] = le["ts"]
                        gsum["last_kind"] = le["kind"]
                    tr = self.track.get(k)
                    if tr:
                        if tr.get("recv"):
                            gsum["recv_ts"] = tr["recv"]
                        if tr.get("n"):
                            gsum["repl"], gsum["repl_ts"], gsum["repl_sum"] = tr["n"], tr.get("last"), tr.get("sum", "")
                d["groups"] = groups
            else:
                d.update({"online": None, "error": "", "groups": [], "count": 0, "pending": 0, "warns": []})
            roots.append(d)
        out_evs = []
        for e in evs[-300:]:
            x = dict(e)
            x["items"] = e.get("items", [])[:12]
            x["u"] = self.is_unread(e)
            out_evs.append(x)
        return {"app": APP_NAME, "version": VERSION, "boot": self.boot, "now": time.time(),
                "last_event_id": last_id, "ver": self.total_ver(), "roots": roots,
                "events": out_evs, "ui": self.cfg["ui"], "notify": self.cfg["notify"], "local": local,
                "analyze": analyze_on, "os": "win" if IS_WIN else ("mac" if IS_MAC else "other"),
                "unread_total": sum(unread.values()), "op": self.copier.summary(), "op_moved": self.op_moved}

    def folder_payload(self, rid, group, memo=True):
        """memo=False：NAS にあるメモ（.txt）の中身を読まない（スライドを開くときなど、NAS に触らずに済ませたいとき）"""
        w = self.watchers.get(rid)
        if not w:
            raise KeyError("監視フォルダが見つかりません")
        # セッションのフォルダに直接置かれたファイル1つを、演者1人として見せるとき（PADDOCK GATE）：
        # そのファイルだけを、親（セッションのフォルダ）の中の1件として返す
        with w.lock:
            fsig = (w.current or {}).get(group) if group else None
        if fsig is not None and fsig != DIR and "/" in group:
            parent, name = group.rsplit("/", 1)
            items = [it for it in w.folder(parent, self.analyzer, self.cfg["analyze"]) if it["p"] == name]
            full = os.path.join(w.path, *parent.split("/"))
            out = {"root": rid, "group": group, "label": w.label, "path": full, "items": items, "events": [],
                   "exists": True, "now": time.time(), "track": None, "memo": [], "file": name}
            op = self.cfg["op"]
            if op["enabled"] and op["root"] == rid:
                st = self.copier.file_states([group]).get(group) or {}
                for it in items:
                    if st:
                        it["cp"] = st
                sub = op_sub(op, parent)
                out["op"] = {"dests": [{"id": d["id"], "label": d["label"], "enabled": d["enabled"],
                                        "state": (st.get(d["id"]) or [None])[0],
                                        "path": os.path.join(d["path"], *sub.split("/")) if sub else d["path"]}
                                       for d in op["dests"]]}
            return out
        items = w.folder(group, self.analyzer, self.cfg["analyze"])
        evs = [dict(e) for e in list(self.events) if e.get("root") == rid and e.get("group") == group][-20:]
        evs.reverse()
        for e in evs:
            e["u"] = self.is_unread(e)
        full = os.path.join(w.path, *group.split("/")) if group else w.path
        out = {"root": rid, "group": group, "label": w.label, "path": full, "items": items,
               "events": evs, "exists": group == "" or group in w.current, "now": time.time(),
               "track": self.track.get("%s|%s" % (rid, group))}
        out["memo"] = self.folder_memos(full, items) if memo else []
        op = self.cfg["op"]
        if op["enabled"] and op["root"] == rid:
            pre = group + "/" if group else ""
            fs = self.copier.file_states([pre + it["p"] for it in items if not it["d"]])
            for it in items:
                if not it["d"]:
                    st = fs.get(pre + it["p"])
                    if st:
                        it["cp"] = st
            gs = self.copier.group_states(group)
            dl = []
            for d in op["dests"]:
                sub = op_sub(op, group)
                dl.append({"id": d["id"], "label": d["label"], "enabled": d["enabled"], "state": gs.get(d["id"]),
                           "path": os.path.join(d["path"], *sub.split("/")) if sub else d["path"]})
            out["op"] = {"dests": dl}
        return out

    def folder_memos(self, full, items):
        """演者フォルダの中の .txt（演者・受付からのメモ）。受信中のものは読まない。内容は大きさ・更新日時が変わるまでキャッシュする。
        NAS が応えないときは待たずに「読み込み中」と返し、読めたら画面へ知らせる"""
        cache = self.__dict__.setdefault("_memo_cache", {})
        wait = 1.5          # この返事の中で NAS を待つ時間の合計
        out = []
        # 目印の名前の .txt（読んでください.txt・連絡.txt など）も、中身があればメモとして出す
        txt = [it for it in items if not it["d"] and it["p"].lower().endswith(".txt") and (not it.get("mk") or (it.get("s") or 0) > 0)
               and it.get("mk") != "meta"]
        txt.sort(key=lambda it: (it["p"].count("/"), nat_key(it["p"])))
        for it in txt[:MEMO_FILES]:
            m = {"p": it["p"], "s": it.get("s", 0), "m": it.get("m", 0)}
            if it.get("st") == "pending":
                m["pending"] = True
                out.append(m)
                continue
            path = os.path.join(full, *it["p"].split("/"))
            key = (path, it.get("s"), it.get("m"))
            hit = cache.get(path)
            if hit and hit[0] == key:
                m.update(hit[1])
            else:
                t0 = time.monotonic()
                try:
                    m.update(SLOW.call(("memo",) + key, lambda path=path, key=key: self._load_memo(cache, path, key), wait))
                except NasSlow:
                    m["slow"] = True
                except (OSError, UnsafeOpen) as e:      # 読めなかったとき（一時的なネットワークの不調など）は、次に読み直す
                    m["error"] = _err(e) if isinstance(e, OSError) else str(e)
                wait = max(0.05, wait - (time.monotonic() - t0))
            out.append(m)
        if len(txt) > MEMO_FILES:
            out.append({"more": len(txt) - MEMO_FILES})
        return out

    def _load_memo(self, cache, path, key):
        t0 = time.monotonic()
        t, tr = read_memo(path, key[1] or 0)
        r = {"text": t, "trunc": tr}
        if len(cache) > 300:
            cache.clear()
        cache[path] = (key, r)
        if time.monotonic() - t0 > 1:      # 遅れて読めた：「読み込み中」と出している画面を描き直す
            self.ver += 1
            self.poke()
        return r

    def list_venues(self, rid, path=None):
        """会場オペレーター用の設定：監視フォルダ直下のフォルダ名（一覧の取得のみ）。保存前のパスでも見られる。"""
        if path:
            target = str(path).strip().strip('"')
        else:
            rc = next((r for r in self.cfg["roots"] if r["id"] == rid), None)
            if not rc:
                raise KeyError("監視フォルダが見つかりません")
            target = rc["path"]

        def scan():
            out = []
            with os.scandir(long_path(target)) as it:
                for de in it:
                    if self.ignore_re is not None and self.ignore_re.match(de.name.lower()):
                        continue
                    try:
                        if de.is_dir(follow_symlinks=False):
                            out.append(de.name)
                    except OSError:
                        continue
            return out
        try:
            out = SLOW.call(("venues", target), scan, 12)
        except OSError as e:
            raise KeyError("フォルダを開けません: %s" % _err(e))
        return sorted(out, key=nat_key)[:500]

    def resolve(self, rid, rel):
        w = self.watchers.get(rid)
        if not w:
            raise KeyError("監視フォルダが見つかりません")
        parts = [p for p in (rel or "").split("/") if p]
        for p in parts:
            if p in (".", "..") or "\\" in p or ":" in p:
                raise ValueError("不正なパス")
        return os.path.join(w.path, *parts) if parts else w.path


# ---------------------------------------------------------------- OS helpers
def reveal(path):
    """Explorer / Finder で表示する（このアプリ自体は何も書き込まない）。"""
    isdir = os.path.isdir(path)
    if IS_WIN:
        if isdir:
            os.startfile(path)  # noqa
        else:
            subprocess.Popen('explorer /select,"%s"' % path)
    elif IS_MAC:
        subprocess.Popen(["open", path] if isdir else ["open", "-R", path])
    else:
        subprocess.Popen(["xdg-open", path if isdir else os.path.dirname(path)])


_WIN_FG_PS = ("Add-Type -AssemblyName System.Windows.Forms;"
              "Add-Type -Namespace SW -Name U -MemberDefinition '"
              "[DllImport(\"user32.dll\")] public static extern IntPtr GetForegroundWindow();"
              "[DllImport(\"user32.dll\")] public static extern uint GetWindowThreadProcessId(IntPtr h, IntPtr p);"
              "[DllImport(\"kernel32.dll\")] public static extern uint GetCurrentThreadId();"
              "[DllImport(\"user32.dll\")] public static extern bool AttachThreadInput(uint a, uint b, bool f);"
              "[DllImport(\"user32.dll\")] public static extern bool SetForegroundWindow(IntPtr h);"
              "[DllImport(\"user32.dll\")] public static extern bool BringWindowToTop(IntPtr h);"
              "[DllImport(\"user32.dll\")] public static extern void keybd_event(byte k, byte s, uint f, UIntPtr e);';"
              "$f=New-Object System.Windows.Forms.Form -Property @{TopMost=$true;ShowInTaskbar=$false;"
              "FormBorderStyle='None';StartPosition='CenterScreen';Width=1;Height=1;Opacity=0};"
              "$f.Show();"
              "try{$fg=[SW.U]::GetForegroundWindow();$a=[SW.U]::GetWindowThreadProcessId($fg,[IntPtr]::Zero);"
              "$b=[SW.U]::GetCurrentThreadId();$j=($a -ne 0 -and $a -ne $b);"
              "if($j){[void][SW.U]::AttachThreadInput($b,$a,$true)};"
              "[SW.U]::keybd_event(0x12,0,0,[UIntPtr]::Zero);[SW.U]::keybd_event(0x12,0,2,[UIntPtr]::Zero);"
              "[void][SW.U]::SetForegroundWindow($f.Handle);[void][SW.U]::BringWindowToTop($f.Handle);$f.Activate();"
              "if($j){[void][SW.U]::AttachThreadInput($b,$a,$false)}}catch{};")


def pick_folder(dest=False):
    title = "コピー先のフォルダを選択" if dest else "監視するフォルダを選択"
    if IS_MAC:
        r = subprocess.run(["osascript", "-e", 'POSIX path of (choose folder with prompt "%s")' % title],
                           capture_output=True, text=True)
        return r.stdout.strip() or None
    if IS_WIN:
        # Windows標準のフォルダ選択。監視フォルダ選択では「新しいフォルダー」ボタンを出さない＝NASに何も作らせない
        # ダイアログがブラウザの裏に出ないように：見えない小さな最前面ウィンドウを作り、
        # 前面にあるウィンドウ（ブラウザ）の入力に一時的につないでから前面に出し、それを親にしてダイアログを開く
        ps = (_WIN_FG_PS +
              "$d=New-Object System.Windows.Forms.FolderBrowserDialog;"
              "$d.Description='%s（ネットワーク上のフォルダも選べます）';"
              "$d.ShowNewFolderButton=$%s;" % (title, "true" if dest else "false") +
              "[Console]::OutputEncoding=[System.Text.Encoding]::UTF8;"
              "$r=$d.ShowDialog($f);$f.Close();"
              "if($r -eq [System.Windows.Forms.DialogResult]::OK){[Console]::Out.Write($d.SelectedPath)}")
        try:
            r = subprocess.run(["powershell", "-NoProfile", "-STA", "-Command", ps], capture_output=True,
                               text=True, encoding="utf-8", errors="replace", creationflags=0x08000000)
            if r.returncode == 0:
                return r.stdout.lstrip("\ufeff").strip() or None
        except OSError:
            pass
        try:
            import tkinter as tk
            from tkinter import filedialog
        except ImportError:
            raise RuntimeError("フォルダ選択ダイアログを開けませんでした。パスを直接入力してください")
        root = tk.Tk()
        root.withdraw()
        root.attributes("-topmost", True)
        root.lift()
        root.focus_force()
        p = filedialog.askdirectory(parent=root, title=title, mustexist=True)
        root.destroy()
        return os.path.normpath(p) if p else None
    if shutil.which("zenity"):
        r = subprocess.run(["zenity", "--file-selection", "--directory"], capture_output=True, text=True)
        return r.stdout.strip() or None
    raise RuntimeError("この環境ではフォルダ選択ダイアログを使えません。パスを直接入力してください")


def pick_file(kind="image"):
    """画像ファイルを1つ選ぶ（会場取得の目印画像など）。読むだけで、選んだファイルにもフォルダにも何も書かない。"""
    title = "目印にする画像を選択"
    exts = sorted(CATS[5][1])
    if IS_MAC:
        r = subprocess.run(["osascript", "-e", 'POSIX path of (choose file with prompt "%s" of type {"public.image"})' % title],
                           capture_output=True, text=True)
        return r.stdout.strip() or None
    if IS_WIN:
        flt = "画像|" + ";".join("*." + e for e in exts) + "|すべてのファイル|*.*"
        ps = (_WIN_FG_PS +
              "$d=New-Object System.Windows.Forms.OpenFileDialog;"
              "$d.Title='%s';$d.Filter='%s';$d.Multiselect=$false;$d.CheckFileExists=$true;" % (title, flt) +
              "[Console]::OutputEncoding=[System.Text.Encoding]::UTF8;"
              "$r=$d.ShowDialog($f);$f.Close();"
              "if($r -eq [System.Windows.Forms.DialogResult]::OK){[Console]::Out.Write($d.FileName)}")
        try:
            r = subprocess.run(["powershell", "-NoProfile", "-STA", "-Command", ps], capture_output=True,
                               text=True, encoding="utf-8", errors="replace", creationflags=0x08000000)
            if r.returncode == 0:
                return r.stdout.lstrip("\ufeff").strip() or None
        except OSError:
            pass
        try:
            import tkinter as tk
            from tkinter import filedialog
        except ImportError:
            raise RuntimeError("ファイル選択ダイアログを開けませんでした。ファイルの場所を直接入力してください")
        root = tk.Tk()
        root.withdraw()
        root.attributes("-topmost", True)
        root.lift()
        root.focus_force()
        p = filedialog.askopenfilename(parent=root, title=title,
                                       filetypes=[("画像", " ".join("*." + e for e in exts)), ("すべて", "*.*")])
        root.destroy()
        return os.path.normpath(p) if p else None
    if shutil.which("zenity"):
        r = subprocess.run(["zenity", "--file-selection", "--title=" + title], capture_output=True, text=True)
        return r.stdout.strip() or None
    raise RuntimeError("この環境ではファイル選択ダイアログを使えません。ファイルの場所を直接入力してください")


def find_browser():
    cands = []
    if IS_WIN:
        for env in ("PROGRAMFILES", "PROGRAMFILES(X86)", "LOCALAPPDATA"):
            b = os.environ.get(env)
            if b:
                cands.append(os.path.join(b, "Google", "Chrome", "Application", "chrome.exe"))
        for env in ("PROGRAMFILES(X86)", "PROGRAMFILES"):
            b = os.environ.get(env)
            if b:
                cands.append(os.path.join(b, "Microsoft", "Edge", "Application", "msedge.exe"))
    elif IS_MAC:
        for d in ("/Applications", os.path.expanduser("~/Applications")):
            cands.append(os.path.join(d, "Google Chrome.app", "Contents", "MacOS", "Google Chrome"))
            cands.append(os.path.join(d, "Microsoft Edge.app", "Contents", "MacOS", "Microsoft Edge"))
    else:
        for n in ("google-chrome", "chromium", "chromium-browser", "microsoft-edge"):
            p = shutil.which(n)
            if p:
                cands.append(p)
    for c in cands:
        if c and os.path.isfile(c):
            return c
    return None


def open_ui(url, data_dir, mode):
    if mode == "none":
        return
    exe = find_browser() if mode == "app" else None
    if exe:
        prof = os.path.join(data_dir, "browser_profile")
        args = [exe, "--app=" + url, "--user-data-dir=" + prof, "--no-first-run", "--no-default-browser-check",
                "--autoplay-policy=no-user-gesture-required", "--window-size=1400,900"]
        try:
            subprocess.Popen(args, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            return
        except OSError:
            pass
    webbrowser.open(url)


# ---------------------------------------------------------------- HTTP
class Handler(BaseHTTPRequestHandler):
    server_version = "SWNasWatch/" + VERSION

    def log_message(self, fmt, *args):
        pass

    @property
    def M(self):
        return self.server.mgr

    def is_local(self):
        return self.client_address[0] in ("127.0.0.1", "::1", "::ffff:127.0.0.1")

    def host_ok(self):
        h = (self.headers.get("Host") or "").lower()
        if h in self.server.allowed_hosts:
            return True
        return self.server.lan and not self.is_local()

    def send_json(self, obj, code=200):
        body = json_bytes(obj)
        self.send_response(code)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Cache-Control", "no-store")
        self.send_header("X-Content-Type-Options", "nosniff")
        self.end_headers()
        self.wfile.write(body)

    def deny(self, code, msg):
        self.send_json({"error": msg}, code)

    def do_GET(self):
        if not self.host_ok():
            return self.deny(403, "host not allowed")
        u = urlparse(self.path)
        q = parse_qs(u.query)
        try:
            if u.path in ("/", "/index.html"):
                body = (getattr(self.server, "page", None) or HTML).replace("__TOKEN__", self.server.token).replace("__VERSION__", VERSION).replace(
                    "__APPKIND__", getattr(self.server, "appkind", "watch")).encode("utf-8")
                self.send_response(200)
                self.send_header("Content-Type", "text/html; charset=utf-8")
                self.send_header("Content-Length", str(len(body)))
                self.send_header("Cache-Control", "no-store")
                self.send_header("X-Content-Type-Options", "nosniff")
                self.send_header("Referrer-Policy", "no-referrer")
                self.send_header("Content-Security-Policy",
                                 "default-src 'self'; script-src 'self' 'unsafe-inline'; style-src 'self' 'unsafe-inline'; "
                                 "img-src 'self' data:; connect-src 'self' http://ipc.localhost ipc:; frame-ancestors 'none'; base-uri 'none'")   # ipc：ウィンドウ（exe）とのやりとり
                self.end_headers()
                self.wfile.write(body)
            elif u.path == "/api/ping":
                self.send_json(ping_info(self.server, APP_NAME, VERSION))
            elif u.path == "/api/state":
                self.send_json(self.M.state_payload(self.is_local()))
            elif u.path == "/api/folder":
                rid = (q.get("root") or [""])[0]
                group = (q.get("group") or [""])[0]
                self.send_json(self.M.folder_payload(rid, group))
            elif u.path == "/api/config":
                self.send_json({"config": self.M.cfg, "defaults": {"ignore": DEFAULT_IGNORE, "coi": DEFAULT_COI,
                                                                   "marks": DEFAULT_MARKS,
                                                                   "op_dest": default_op_dest() if self.is_local() else ""},
                                "data_dir": self.M.store.dir if self.is_local() else ""})
            elif u.path == "/api/venues":
                path = (q.get("path") or [""])[0] if self.is_local() else ""
                self.send_json({"venues": self.M.list_venues((q.get("root") or [""])[0], path)})
            elif u.path == "/api/stream":
                self.stream(q)
            elif u.path == "/api/update":
                if not self.is_local():
                    return self.deny(403, "この操作はアプリを動かしているPCからのみ可能です")
                self.send_json(self.server.upd.get())
            else:
                self.deny(404, "not found")
        except KeyError as e:
            self.deny(404, str(e).strip("'\""))
        except OSError:
            pass  # ブラウザ側が切断（SSE含む）
        except Exception as e:
            try:
                self.deny(500, "%s: %s" % (type(e).__name__, e))
            except OSError:
                pass

    def stream(self, q):
        try:
            last = int(self.headers.get("Last-Event-ID") or (q.get("since") or ["0"])[0])
        except ValueError:
            last = 0
        self.send_response(200)
        self.send_header("Content-Type", "text/event-stream; charset=utf-8")
        self.send_header("Cache-Control", "no-store")
        self.send_header("X-Accel-Buffering", "no")
        self.end_headers()
        M = self.M
        tlast = M.tseq
        srv = self.server
        lk = getattr(srv, "clients_lock", None) or threading.Lock()
        with lk:
            srv.clients = getattr(srv, "clients", 0) + 1
            srv.ever_client = True
            srv.last_client = time.time()
        try:
            self._stream(M, last, tlast)
        finally:
            with lk:
                srv.clients -= 1
                srv.last_client = time.time()

    def _stream(self, M, last, tlast):
        self.wfile.write(b"retry: 2000\n\n")
        last_status = None
        last_beat = 0.0
        while not self.server.stopping:
            evs, trs = M.wait_events(last, tlast, 2.0)
            out = []
            for t in trs:
                tlast = t["tid"]
                out.append("event: incoming\ndata: %s\n\n" % json_bytes(t).decode("utf-8"))
            for ev in evs:
                last = ev["id"]
                x = dict(ev)
                x["u"] = M.is_unread(ev)
                out.append("id: %d\nevent: ev\ndata: %s\n\n" % (ev["id"], json_bytes(x).decode("utf-8")))
            st = M.status_payload()
            sig = (st["ver"], tuple((r["id"], r.get("online"), r.get("scanning"), int(r.get("last_scan") or 0)) for r in st["roots"]))
            now = time.time()
            if sig != last_status or now - last_beat > 10:
                out.append("event: status\ndata: %s\n\n" % json_bytes(st).decode("utf-8"))
                last_status = sig
                last_beat = now
            if out:
                self.wfile.write("".join(out).encode("utf-8"))
                self.wfile.flush()
        try:   # 終了するとき：画面に知らせる（タスクバーの［終了］・新しいバージョンの起動でも、画面に「終了しました」を出す）
            self.wfile.write(b"event: bye\ndata: {}\n\n")
            self.wfile.flush()
        except OSError:
            pass

    def do_POST(self):
        if not self.is_local() or (self.headers.get("Host") or "").lower() not in self.server.allowed_hosts:
            return self.deny(403, "この操作はアプリを動かしているPCからのみ可能です")
        if urlparse(self.path).path == "/api/shell/quit":   # ウィンドウ（exe）から：タスクバーのアイコンの［終了］など。鍵はこのPCのファイルにだけある
            key = SHELL_KEY[0]
            if not key or not secrets.compare_digest((self.headers.get("X-SW-Shell") or "").encode("utf-8", "replace"), key.encode("ascii")):
                return self.deny(403, "shell")
            block = getattr(self.server, "quit_block", None)
            msg = block() if block else ""
            if msg:
                return self.deny(409, msg)
            self.send_json({"ok": True})
            request_quit(self.server, "ウィンドウ・タスクバーのアイコンから終了します")
            return
        if urlparse(self.path).path == "/api/handover":   # 別のバージョンを起動したとき：このバージョンを終わらせる（専用ヘッダーが要るので、ほかのサイトからは送れない）
            v = (self.headers.get("X-SW-Handover") or "").strip()
            mine = getattr(self.server, "version", VERSION)
            if not v or v == mine:
                return self.deny(400, "same version")
            if ver_tuple(v) and ver_tuple(mine) and ver_tuple(v) < ver_tuple(mine):   # 古いバージョンには譲らない（古いショートカットを押しても、新しいバージョンを止めない）
                return self.deny(409, "新しいバージョン（v%s）が動いています。古いバージョン（v%s）は使えません" % (mine, v))
            block = getattr(self.server, "quit_block", None)
            msg = block() if block else ""
            if msg:
                return self.deny(409, msg)
            self.send_json({"ok": True})
            request_quit(self.server, "新しいバージョン（v%s）が起動されたため、このバージョン（v%s）を終了します" % (v, mine))
            return
        if self.headers.get("X-SW-Token") != self.server.token:
            return self.deny(403, "token")
        try:
            n = int(self.headers.get("Content-Length") or 0)
            if n > 1_000_000:
                return self.deny(413, "too large")
            body = json.loads(self.rfile.read(n).decode("utf-8") or "{}") if n else {}
        except (ValueError, UnicodeDecodeError):
            return self.deny(400, "bad json")
        path = urlparse(self.path).path
        M = self.M
        try:
            if path == "/api/quit":
                block = getattr(self.server, "quit_block", None)
                msg = block() if block else ""
                if msg:
                    return self.deny(409, msg)
                self.send_json({"ok": True})
                request_quit(self.server, "画面の［終了］で終了します")
                return
            if path == "/api/update":
                return self.send_json(self.server.upd.set(body))
            if path == "/api/update/apply":   # ［終了して入れ替える］：コピー・書き込みの途中などで終了できないときは断る
                block = getattr(self.server, "quit_block", None)
                msg = block() if block else ""
                if msg:
                    return self.deny(409, msg)
                v = self.server.upd.apply()
                self.send_json({"ok": True, "version": v})
                request_quit(self.server, "アップデートのため終了します（v%s に入れ替えて起動し直します）" % v)
                return
            if path == "/api/seen":
                if body.get("all"):
                    M.mark_seen(None, None)
                else:
                    M.mark_seen(str(body.get("root")), str(body.get("group") or ""))
                self.send_json({"ok": True})
            elif path == "/api/open":
                if not M.cfg["ui"].get("os_open"):
                    return self.deny(403, "「Explorer / Finder で開く」は設定でオフになっています")
                p = M.resolve(str(body.get("root")), str(body.get("rel") or ""))
                if not SLOW.call(("exists", p), lambda: os.path.exists(p), 6):
                    return self.deny(404, "見つかりません（削除・移動された可能性）: %s" % p)
                reveal(p)
                self.send_json({"ok": True, "path": p})
            elif path == "/api/pick":
                p = pick_file() if body.get("file") == "image" else pick_folder(dest=bool(body.get("dest")))
                self.send_json({"ok": True, "path": p})
            elif path == "/api/rebaseline":
                w = M.watchers.get(str(body.get("root")))
                if not w:
                    return self.deny(404, "監視フォルダが見つかりません")
                w.rebaseline = True
                self.send_json({"ok": True})
            elif path == "/api/opday":
                # 会場オペレーター：日ごとに分かれている学会で「いまの日」を切り替える（その日の会場フォルダを監視・コピー）
                with M.cfg_lock:
                    raw = json.loads(json.dumps(M.cfg))
                op = raw.get("op") or {}
                day = str(body.get("day") or "")
                if not op.get("enabled") or day not in [x["label"] for x in op.get("days") or []]:
                    return self.deny(400, "その日は設定されていません")
                op["day"] = day
                cfg = validate_cfg(raw, M.store.dir, M.cfg)
                M.apply_config(cfg)
                self.send_json({"ok": True, "day": cfg["op"]["day"], "venue": cfg["op"]["venue"]})
            elif path == "/api/config":
                cfg = validate_cfg(body, M.store.dir, M.cfg)
                warns = []
                def seen(path):
                    try:
                        return SLOW.call(("isdir", path), lambda: os.path.isdir(path), 5)
                    except NasSlow:
                        return False
                for r in cfg["roots"]:
                    if r["enabled"] and not seen(r["path"]):
                        warns.append("いま開けません（NAS未接続・パス違いの可能性）: %s" % r["path"])
                op = cfg["op"]
                if op["enabled"]:
                    hosts = {unc_host(r["path"]) for r in cfg["roots"]} - {""}
                    for d in op["dests"]:
                        if d["enabled"] and unc_host(d["path"]) in hosts:
                            warns.append("コピー先「%s」がNASと同じサーバーです。NASに書き込むことになるため、通常はPCのフォルダを指定してください" % d["label"])
                M.apply_config(cfg)
                self.send_json({"ok": True, "warnings": warns, "config": cfg})
            else:
                self.deny(404, "not found")
        except (ValueError, KeyError, RuntimeError) as e:
            self.deny(400, str(e).strip("'\""))
        except NasSlow as e:
            self.deny(503, _err(e))
        except Exception as e:
            self.deny(500, "%s: %s" % (type(e).__name__, e))


# ---------------------------------------------------------------- 自動アップデート（Windows の exe から起動したとき）
UPD_REPO = "kajisho5/paddock"
UPD_MAX = 400 * 1024 * 1024
UPD_RATE = 4 * 1024 * 1024      # 取ってくる速さの上限（会場のネットワーク・NAS からのコピーの邪魔をしないように）


class Updater:
    """GitHub の Releases に新しいバージョンがあれば、裏で取ってきて確かめ、置いておく（runtime_update）。
    入れ替えは、次に exe を起動したとき（または［終了して入れ替える］を押したとき）に、ウィンドウ（exe）が行う。
    使っている最中に勝手に止めたり入れ替えたりはしない。NAS には何もしない。設定・記録のフォルダには触れない。
    用意したあとも確かめ続ける（さらに新しいものが出たら取り直す。取り下げられたら捨てる）。
    入れ替えたあと起動できなかったバージョン（前のバージョンに戻したもの）は、自動では入れ直さない。
    pycs：配布するものに入っているはずのエンジンのファイル"""
    NAME = "update.json"
    EVERY = 6 * 3600

    def __init__(self, mgr, app, version, home_env, pycs):
        self.mgr, self.app, self.ver, self.pycs = mgr, app, version, pycs
        self.name = app.replace(" ", "_")                 # PADDOCK_SCOUT
        self.tag = app.split()[-1].lower() + "-v"         # scout-v
        self.asset = self.name + "_v%s_Windows.zip"
        self.lock = threading.Lock()
        d = mgr.store.read_json(self.NAME, None)
        d = d if isinstance(d, dict) else {}
        self.auto = bool(d.get("auto", True))
        self.home = os.environ.get(home_env, "") if os.environ.get("SW_NAS_SHELL_KEYFILE") else ""
        self.why = ""             # 使えないときの理由
        if not (IS_WIN and self.home and os.path.isfile(os.path.join(self.home, self.name + ".exe"))):
            self.why = "この起動のしかたでは使えません（Windows で %s.exe から起動したときに使えます）" % self.name
        elif is_remote_path(self.home):
            self.why = "%s をNAS（ネットワーク上の場所）に置いて起動しているため、使えません（NAS には書き込みません）" % self.name
        self.able = not self.why
        self.state = "idle"       # idle / checking / downloading / ready / latest / error / off
        self.msg = ""
        self.latest = ""
        self.ready = ""
        self.notes = ""
        self.pct = 0
        self.checked = 0.0
        self.kick = threading.Event()
        self.skip = self._read_skip()
        r = self._read_ready()
        if r:
            self.ready, self.state = r, "ready"
        try:   # exe が入れ替えられなかったとき
            with open(os.path.join(self.home, "runtime", "update_failed.txt"), encoding="utf-8") as f:
                self.state, self.msg = "error", "前回、新しいバージョンに入れ替えられませんでした（%s）" % f.read(300).strip()
        except (OSError, TypeError):
            pass
        if self.able:
            threading.Thread(target=self._loop, daemon=True, name="update").start()

    def dir(self):
        return os.path.join(self.home, "runtime_update")

    def _read_skip(self):
        """入れ替えたが起動できず、前のバージョンに戻したバージョン"""
        try:
            with open(os.path.join(self.home, "runtime", "update_skip.json"), encoding="utf-8") as f:
                return str(json.load(f).get("version") or "")
        except (OSError, ValueError, AttributeError):
            return ""

    def _read_ready(self):
        if not self.home:
            return ""
        try:
            with open(os.path.join(self.home, "runtime_update", "ready.json"), encoding="utf-8") as f:
                v = str(json.load(f).get("version") or "")
            return v if ver_tuple(v) > ver_tuple(self.ver) else ""
        except (OSError, ValueError, AttributeError):
            return ""

    def get(self):
        return {"able": self.able, "why": self.why, "auto": self.auto, "state": self.state, "msg": self.msg, "cur": self.ver,
                "latest": self.latest, "ready": self.ready, "notes": self.notes[:4000], "pct": self.pct, "checked": self.checked}

    def set(self, body):
        if "auto" in body:
            self.auto = bool(body.get("auto"))
            self.mgr.store.write_json(self.NAME, {"auto": self.auto})
        if body.get("check"):
            if not self.able:
                raise ValueError(self.why)
            self.kick.set()
        return self.get()

    def _loop(self):
        time.sleep(90)                     # 起動直後（設定・NAS の読み込み）は避ける
        while True:
            manual = self.kick.is_set()
            self.kick.clear()
            if self.auto or manual:
                try:
                    self._run(manual)
                except Exception as e:     # 失敗しても、アプリの動きには関係させない
                    if self.ready:         # もう用意できているものは、そのまま使える
                        self.state, self.msg = "ready", ""
                    else:
                        self.state, self.msg = "error", "アップデートを確かめられませんでした（%s）" % _err(e) if isinstance(e, OSError) else str(e)
                    self.mgr.log("update: %r" % (e,))
            self.kick.wait(self.EVERY)

    def _get(self, url, timeout=20):
        return urlopen(Request(url, headers={"User-Agent": "%s/%s" % (self.name, self.ver), "Accept": "application/vnd.github+json"}), timeout=timeout)

    def _drop(self):
        """用意したものを捨てる"""
        with self.lock:
            self.ready = ""
            shutil.rmtree(self.dir(), ignore_errors=True)

    def _run(self, manual):
        self.state, self.msg, self.pct = "checking", "", 0
        with self._get("https://api.github.com/repos/%s/releases?per_page=100" % UPD_REPO) as r:
            rel = json.loads(r.read(4 * 1024 * 1024).decode("utf-8"))
        self.checked = time.time()
        best = None
        for x in rel if isinstance(rel, list) else []:
            tag = str(x.get("tag_name") or "")
            if x.get("draft") or x.get("prerelease") or not re.fullmatch(re.escape(self.tag) + r"\d+\.\d+\.\d+", tag):
                continue
            v = tag[len(self.tag):]
            if best is None or ver_tuple(v) > ver_tuple(best[0]):
                best = (v, x)
        if self.ready and (not best or ver_tuple(best[0]) < ver_tuple(self.ready)):
            self.mgr.log("update: 用意した v%s が取り下げられていたため、捨てました" % self.ready)
            self._drop()
        if not best or ver_tuple(best[0]) <= ver_tuple(self.ver):
            self.state, self.latest = "latest", self.ver if not best else best[0]
            return
        v, x = best
        self.latest, self.notes = v, str(x.get("body") or "")
        if v == self.ready:
            self.state, self.pct = "ready", 100
            return
        if v == self.skip and not manual:
            raise ValueError("v%s は、このPCで起動できなかったため、自動では入れません（［今すぐ確かめる］を押すと取り直します）" % v)
        asset = next((a for a in x.get("assets") or [] if a.get("name") == self.asset % v), None)
        if not asset:
            raise ValueError("v%s の配布ファイルが見つかりません" % v)
        size = int(asset.get("size") or 0)
        if not 0 < size <= UPD_MAX:
            raise ValueError("v%s の配布ファイルの大きさがおかしいため取りませんでした" % v)
        want = str(asset.get("digest") or "")
        want = want[7:].lower() if want.startswith("sha256:") else ""
        url = str(asset.get("browser_download_url") or "")
        if not url.startswith("https://github.com/%s/releases/download/" % UPD_REPO):
            raise ValueError("配布ファイルの場所がおかしいため取りませんでした")
        d = self.dir() + "_new"          # 別の場所に用意し、そろってから入れ替える（もう用意できているものを、途中で壊さない）
        shutil.rmtree(d, ignore_errors=True)
        os.makedirs(d, exist_ok=True)
        part = os.path.join(d, "download.part")
        self.state = "downloading"
        h = hashlib.sha256()
        got = 0
        t0 = time.time()
        with self._get(url, timeout=60) as r, open(part, "wb") as f:
            while True:
                b = r.read(256 * 1024)
                if not b:
                    break
                got += len(b)
                if got > UPD_MAX:
                    raise ValueError("配布ファイルが大きすぎます")
                f.write(b)
                h.update(b)
                self.pct = min(99, got * 100 // size)
                lag = got / UPD_RATE - (time.time() - t0)
                if lag > 0:
                    time.sleep(lag)
        if got != size or (want and h.hexdigest() != want):
            raise ValueError("取ってきた配布ファイルが壊れています（もう一度確かめます）")
        self._stage(part, v, d)
        os.remove(part)
        with open(os.path.join(d, "ready.json"), "w", encoding="utf-8") as f:
            json.dump({"version": v, "sha256": h.hexdigest(), "at": time.time()}, f)
        with self.lock:                  # ［終了して入れ替える］と重ならないように
            shutil.rmtree(self.dir(), ignore_errors=True)
            os.rename(d, self.dir())
            self.ready, self.state, self.pct = v, "ready", 100
        self.mgr.log("update: v%s を用意しました（次の起動で入れ替え）" % v)

    def _stage(self, zpath, v, d):
        """zip を d の files に展開する（中身を確かめる。zip の外へは書かない）"""
        dst, top = os.path.join(d, "files"), self.name + "/"
        with zipfile.ZipFile(zpath) as z:
            bad = z.testzip()
            if bad:
                raise ValueError("配布ファイルが壊れています: %s" % bad)
            names = z.namelist()
            need = {top + self.name + ".exe"} | {top + "runtime/app/" + p for p in self.pycs}
            if not need <= set(names):
                raise ValueError("配布ファイルの中身が足りません")
            for it in z.infolist():
                n = it.filename
                if not n.startswith(top) or n.endswith("/"):
                    continue
                rel = n[len(top):]
                parts = rel.split("/")
                if not rel or any(p in ("", ".", "..") or ":" in p or "\\" in p for p in parts):
                    raise ValueError("配布ファイルに不正な名前があります: %s" % n)
                out = os.path.join(dst, *parts)
                os.makedirs(os.path.dirname(out), exist_ok=True)
                with z.open(it) as src, open(out, "wb") as f:
                    shutil.copyfileobj(src, f, 1024 * 1024)

    def apply(self):
        """［終了して入れ替える］：しるしを置く。このあと終了すると、ウィンドウ（exe）が入れ替えて起動し直す"""
        if not self.ready or not self._read_ready():
            raise ValueError("入れ替える新しいバージョンがまだ用意できていません")
        with self.lock, open(os.path.join(self.dir(), "relaunch"), "w", encoding="utf-8") as f:
            f.write(self.ver)
        return self.ready


# ---------------------------------------------------------------- 起動・終了（コンソールを出さない起動のとき）
# 起動用の exe はコンソール（黒い画面）を出さずに動かす（SW_NAS_AUTOQUIT=1）。そのときは
#  ・画面のウィンドウを閉じて、しばらく（20秒）どの画面ともつながっていなければ終了する
#  ・画面の［終了］でも終了できる
AUTOQUIT = os.environ.get("SW_NAS_AUTOQUIT") == "1"
STOP_HINT = ("画面のウィンドウを閉じると止まります（画面の［終了］でも止められます）" if AUTOQUIT
             else "このウィンドウを閉じると止まります（Ctrl+C で終了）")


def _open_quiet(fn):
    try:
        fn()
        return True
    except Exception:
        return False


def handover(url, version):
    """裏で動いている別のバージョンに終わってもらう。(ok, 理由)"""
    req = Request(url + "api/handover", data=b"{}", method="POST",
                  headers={"Content-Type": "application/json", "X-SW-Handover": version})
    try:
        with urlopen(req, timeout=5) as r:
            return bool(json.loads(r.read().decode("utf-8")).get("ok")), ""
    except HTTPError as e:
        try:
            msg = json.loads(e.read().decode("utf-8")).get("error") or str(e)
        except Exception:
            msg = str(e)
        if e.code == 404 or (e.code == 403 and msg == "token"):   # 引き継ぎに対応していない古いバージョン
            return False, "old"
        return False, msg
    except Exception as e:
        return False, str(e)


def claim_port(host, port, url, app_name, open_fn=None, version=None):
    """ポートが使えるか。同じアプリが動いていれば画面を開いて False（このまま終わる）。
    裏で動いているのが別のバージョン（更新した直後など）なら、そちらに終わってもらってから、このバージョンで起動する。
    終了したばかりで後片付け中（ポートはまだ使用中・応答なし）のときは、空くまで少し待つ"""
    asked = False
    for i in range(40):
        if port_free(host, port):
            return True
        try:
            with urlopen(url + "api/ping", timeout=2) as r:
                j = json.loads(r.read().decode("utf-8"))
            if j.get("app") == app_name:
                old = str(j.get("version") or "")
                if version and old and old != version and not asked:
                    ok, why = handover(url, version)
                    if ok:
                        print("裏で動いていた %s v%s を終了して、v%s で起動します" % (app_name, old, version), flush=True)
                        asked = True
                        time.sleep(1)
                        continue
                    opened = bool(open_fn) and _open_quiet(open_fn)
                    if why == "old":
                        raise SystemExit("%s の別のバージョン（v%s）が裏で動いています。\n%s［終了］（電源のボタン）で終了してから、もう一度起動してください。"
                                         % (app_name, old, "開いた画面の" if opened else "その画面を開き、"))
                    raise SystemExit("%s の別のバージョン（v%s）が動いているため、v%s を起動できませんでした。\n%s" % (app_name, old, version, why))
                if asked:   # 終わるのを待っている
                    time.sleep(1)
                    continue
                print("%s はすでに起動しています。画面を開きます: %s" % (app_name, url))
                if open_fn:
                    open_fn()
                return False
        except SystemExit:
            raise
        except Exception:
            pass
        time.sleep(1)
    raise SystemExit("ポート %d が使用中です。ほかのアプリが使っている可能性があります（--port で別の番号を指定できます）" % port)


def use_legacy(flag):
    global LEGACY_UI
    if flag:
        LEGACY_UI = True


# ---------------------------------------------------------------- タスクバー右下（通知領域）のアイコン（Windows）
class Tray:
    """動いている間、タスクバー右下にアイコンを出す。クリックで画面を開く、右クリックで［画面を開く］［終了］。
    Windows 以外・失敗したときは何もしない（アプリの動作には関係しない）"""
    WM_TRAY = 0x8000 + 1      # WM_APP + 1
    ID_OPEN, ID_QUIT = 1, 2

    def __init__(self, srv, app_name, version, exe_name, open_fn, quit_confirm=None, status_fn=None):
        self.srv, self.app, self.ver, self.exe = srv, app_name, version, exe_name
        self.open_fn, self.quit_confirm, self.status_fn = open_fn, quit_confirm, status_fn
        self.hwnd = None
        self.ok = False
        self._quit = threading.Event()
        self._post = None
        self.mac = False
        self._last_open = 0.0

    def start(self):
        if os.environ.get("SW_NAS_TRAY", "1") == "0":
            return self
        if IS_MAC:   # Mac はメインスレッドで動かす（serve() から _mac_loop を呼ぶ）
            self.mac = True
            return self
        if not IS_WIN:
            return self
        threading.Thread(target=self._run, daemon=True, name="tray").start()
        return self

    def stop(self):
        self._quit.set()
        try:
            if self.hwnd and self._post:
                self._post(self.hwnd, 0x0010, 0, 0)   # WM_CLOSE
                for _ in range(20):
                    if not self.hwnd:
                        break
                    time.sleep(0.05)
        except Exception:
            pass

    def _icon_path(self):
        c = []
        if os.path.basename(sys.executable).lower().endswith("_core.exe"):   # アプリ名のついた Python 本体（アイコン入り）
            c.append(os.path.abspath(sys.executable))
        for k in ("SW_NAS_WATCH_HOME", "SW_NAS_RECEPTION_HOME", "SW_NAS_OPERATOR_HOME"):
            if os.environ.get(k):
                c.append(os.path.join(os.environ[k], self.exe))
        c.append(os.path.join(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(sys.executable)))), self.exe))
        for x in c:
            if os.path.isfile(x):
                return x
        return None

    def _tip(self):
        t = "%s v%s" % (self.app, self.ver)
        try:
            st = self.status_fn() if self.status_fn else ""
        except Exception:
            st = ""
        t += "\n" + (st or "動作中（ウィンドウを閉じても動いています）")
        return t.encode("utf-16-le")[:254].decode("utf-16-le", "ignore")   # 127文字まで（絵文字などは2文字分）

    def _run(self):
        try:
            self._loop()
        except Exception as e:
            print("タスクバーのアイコンを出せませんでした: %s" % e, flush=True)
        finally:
            self.hwnd = None

    def _loop(self):
        import ctypes
        from ctypes import wintypes as W
        u32 = ctypes.WinDLL("user32", use_last_error=True)
        sh = ctypes.WinDLL("shell32", use_last_error=True)
        k32 = ctypes.WinDLL("kernel32", use_last_error=True)
        LRESULT = ctypes.c_ssize_t
        WNDPROC = ctypes.WINFUNCTYPE(LRESULT, W.HWND, W.UINT, W.WPARAM, W.LPARAM)

        class WNDCLASSEXW(ctypes.Structure):
            _fields_ = [("cbSize", W.UINT), ("style", W.UINT), ("lpfnWndProc", WNDPROC), ("cbClsExtra", ctypes.c_int),
                        ("cbWndExtra", ctypes.c_int), ("hInstance", W.HINSTANCE), ("hIcon", W.HICON), ("hCursor", W.HANDLE),
                        ("hbrBackground", W.HBRUSH), ("lpszMenuName", W.LPCWSTR), ("lpszClassName", W.LPCWSTR), ("hIconSm", W.HICON)]

        class GUID(ctypes.Structure):
            _fields_ = [("a", W.DWORD), ("b", W.WORD), ("c", W.WORD), ("d", ctypes.c_ubyte * 8)]

        class NOTIFYICONDATAW(ctypes.Structure):
            _fields_ = [("cbSize", W.DWORD), ("hWnd", W.HWND), ("uID", W.UINT), ("uFlags", W.UINT), ("uCallbackMessage", W.UINT),
                        ("hIcon", W.HICON), ("szTip", ctypes.c_wchar * 128), ("dwState", W.DWORD), ("dwStateMask", W.DWORD),
                        ("szInfo", ctypes.c_wchar * 256), ("uVersion", W.UINT), ("szInfoTitle", ctypes.c_wchar * 64),
                        ("dwInfoFlags", W.DWORD), ("guidItem", GUID), ("hBalloonIcon", W.HICON)]

        class POINT(ctypes.Structure):
            _fields_ = [("x", W.LONG), ("y", W.LONG)]

        class MSG(ctypes.Structure):
            _fields_ = [("hwnd", W.HWND), ("message", W.UINT), ("wParam", W.WPARAM), ("lParam", W.LPARAM),
                        ("time", W.DWORD), ("pt", POINT)]

        u32.DefWindowProcW.argtypes = [W.HWND, W.UINT, W.WPARAM, W.LPARAM]
        u32.DefWindowProcW.restype = LRESULT
        u32.RegisterClassExW.argtypes = [ctypes.POINTER(WNDCLASSEXW)]
        u32.RegisterClassExW.restype = W.ATOM
        u32.CreateWindowExW.argtypes = [W.DWORD, W.LPCWSTR, W.LPCWSTR, W.DWORD, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
                                        W.HWND, W.HMENU, W.HINSTANCE, W.LPVOID]
        u32.CreateWindowExW.restype = W.HWND
        u32.GetMessageW.argtypes = [ctypes.POINTER(MSG), W.HWND, W.UINT, W.UINT]
        u32.TranslateMessage.argtypes = [ctypes.POINTER(MSG)]
        u32.DispatchMessageW.argtypes = [ctypes.POINTER(MSG)]
        u32.DispatchMessageW.restype = LRESULT
        u32.CreatePopupMenu.restype = W.HMENU
        u32.AppendMenuW.argtypes = [W.HMENU, W.UINT, ctypes.c_size_t, W.LPCWSTR]
        u32.TrackPopupMenu.argtypes = [W.HMENU, W.UINT, ctypes.c_int, ctypes.c_int, ctypes.c_int, W.HWND, W.LPVOID]
        u32.DestroyMenu.argtypes = [W.HMENU]
        u32.SetForegroundWindow.argtypes = [W.HWND]
        u32.PostMessageW.argtypes = [W.HWND, W.UINT, W.WPARAM, W.LPARAM]
        u32.GetCursorPos.argtypes = [ctypes.POINTER(POINT)]
        u32.DestroyWindow.argtypes = [W.HWND]
        u32.SetTimer.argtypes = [W.HWND, ctypes.c_size_t, W.UINT, W.LPVOID]
        u32.KillTimer.argtypes = [W.HWND, ctypes.c_size_t]
        u32.MessageBoxW.argtypes = [W.HWND, W.LPCWSTR, W.LPCWSTR, W.UINT]
        u32.LoadIconW.argtypes = [W.HINSTANCE, W.LPVOID]
        u32.LoadIconW.restype = W.HICON
        u32.DestroyIcon.argtypes = [W.HICON]
        u32.RegisterWindowMessageW.argtypes = [W.LPCWSTR]
        u32.RegisterWindowMessageW.restype = W.UINT
        sh.Shell_NotifyIconW.argtypes = [W.DWORD, ctypes.POINTER(NOTIFYICONDATAW)]
        sh.Shell_NotifyIconW.restype = W.BOOL
        sh.ExtractIconExW.argtypes = [W.LPCWSTR, ctypes.c_int, ctypes.POINTER(W.HICON), ctypes.POINTER(W.HICON), W.UINT]
        k32.GetModuleHandleW.argtypes = [W.LPCWSTR]
        k32.GetModuleHandleW.restype = W.HMODULE

        NIM_ADD, NIM_MODIFY, NIM_DELETE = 0, 1, 2
        NIF_MESSAGE, NIF_ICON, NIF_TIP = 1, 2, 4
        WM_CLOSE, WM_DESTROY, WM_TIMER, WM_NULL = 0x0010, 0x0002, 0x0113, 0
        WM_LBUTTONUP, WM_LBUTTONDBLCLK, WM_RBUTTONUP, WM_CONTEXTMENU = 0x0202, 0x0203, 0x0205, 0x007B
        MF_STRING, MF_GRAYED, MF_SEPARATOR = 0, 1, 0x800
        TPM_RIGHTBUTTON, TPM_RETURNCMD, TPM_NONOTIFY, TPM_BOTTOMALIGN = 2, 0x100, 0x80, 0x20
        MB_YESNO, MB_ICONQUESTION, MB_ICONINFORMATION, MB_TOPMOST, MB_SETFOREGROUND, IDYES = 4, 0x20, 0x40, 0x40000, 0x10000, 6

        hinst = k32.GetModuleHandleW(None)
        big, small = W.HICON(), W.HICON()
        ip = self._icon_path()
        own = False
        if ip and sh.ExtractIconExW(ip, 0, ctypes.byref(big), ctypes.byref(small), 1) and (small.value or big.value):
            hicon = big.value or small.value   # 表示の拡大（125%など）では大きい方を縮めたほうがきれい
            if big.value and small.value:
                u32.DestroyIcon(small.value)
            own = True
        else:
            hicon = u32.LoadIconW(None, ctypes.c_void_p(32512))   # IDI_APPLICATION
        taskbar_created = u32.RegisterWindowMessageW("TaskbarCreated")
        nid = NOTIFYICONDATAW()
        nid.cbSize = ctypes.sizeof(NOTIFYICONDATAW)
        nid.uID = 1
        nid.uFlags = NIF_MESSAGE | NIF_ICON | NIF_TIP
        nid.uCallbackMessage = self.WM_TRAY
        nid.hIcon = hicon
        last_tip = [""]
        added = [False]
        busy = [False]

        def set_tip(add=False):
            t = self._tip()
            if not add and added[0] and t == last_tip[0]:
                return
            nid.szTip = t
            ok = sh.Shell_NotifyIconW(NIM_MODIFY if (added[0] and not add) else NIM_ADD, ctypes.byref(nid))
            if not ok and added[0] and not add:   # アイコンが消えていたら出し直す
                ok = sh.Shell_NotifyIconW(NIM_ADD, ctypes.byref(nid))
            if ok:   # 失敗したら次のタイマーでもう一度（起動直後でエクスプローラーが忙しいときなど）
                added[0] = True
                last_tip[0] = t

        def bg(f):
            threading.Thread(target=f, daemon=True).start()

        WNDENUMPROC = ctypes.WINFUNCTYPE(W.BOOL, W.HWND, W.LPARAM)
        u32.EnumWindows.argtypes = [WNDENUMPROC, W.LPARAM]
        u32.GetClassNameW.argtypes = [W.HWND, W.LPWSTR, ctypes.c_int]
        u32.GetWindowTextW.argtypes = [W.HWND, W.LPWSTR, ctypes.c_int]
        u32.IsWindowVisible.argtypes = [W.HWND]
        u32.IsIconic.argtypes = [W.HWND]
        u32.ShowWindow.argtypes = [W.HWND, ctypes.c_int]
        last_open = [0.0]

        def show():
            """開いている画面があれば前に出す。なければ開く（続けてクリックしても何枚も開かない）"""
            found = []
            if getattr(self.srv, "clients", 0) > 0:
                def cb(h, _):
                    try:
                        if not u32.IsWindowVisible(h):
                            return True
                        b = ctypes.create_unicode_buffer(64)
                        u32.GetClassNameW(h, b, 64)
                        if not b.value.startswith("Chrome_WidgetWin"):
                            return True
                        t = ctypes.create_unicode_buffer(256)
                        u32.GetWindowTextW(h, t, 256)
                        if self.app in t.value:
                            found.append(h)
                            return False
                    except Exception:
                        pass
                    return True
                u32.EnumWindows(WNDENUMPROC(cb), 0)
            if found:
                h = found[0]
                if u32.IsIconic(h):
                    u32.ShowWindow(h, 9)   # SW_RESTORE
                u32.SetForegroundWindow(h)
                return
            if time.time() - last_open[0] < 4:
                return
            last_open[0] = time.time()
            bg(self.open_fn)

        def do_quit(hwnd):
            block = getattr(self.srv, "quit_block", None)
            msg = ""
            try:
                msg = block() if block else ""
            except Exception:
                msg = ""
            busy[0] = True   # 確認を出している間に、もう1つ確認を重ねない
            try:
                if msg:
                    u32.MessageBoxW(hwnd, msg, self.app, MB_ICONINFORMATION | MB_TOPMOST | MB_SETFOREGROUND)
                    return
                if self.quit_confirm and u32.MessageBoxW(hwnd, self.quit_confirm, self.app, MB_YESNO | MB_ICONQUESTION | MB_TOPMOST | MB_SETFOREGROUND) != IDYES:
                    return
            finally:
                busy[0] = False
            request_quit(self.srv, "タスクバーのアイコンの［終了］で終了します")

        def menu(hwnd):
            if busy[0]:
                return
            m = u32.CreatePopupMenu()
            u32.AppendMenuW(m, MF_STRING | MF_GRAYED, 0, "%s v%s（動作中）" % (self.app, self.ver))
            u32.AppendMenuW(m, MF_SEPARATOR, 0, None)
            u32.AppendMenuW(m, MF_STRING, self.ID_OPEN, "画面を開く")
            u32.AppendMenuW(m, MF_STRING, self.ID_QUIT, "終了")
            pt = POINT()
            u32.GetCursorPos(ctypes.byref(pt))
            u32.SetForegroundWindow(hwnd)   # これがないとメニューの外をクリックしても閉じない
            cmd = u32.TrackPopupMenu(m, TPM_RIGHTBUTTON | TPM_RETURNCMD | TPM_NONOTIFY | TPM_BOTTOMALIGN, pt.x, pt.y, 0, hwnd, None)
            u32.PostMessageW(hwnd, WM_NULL, 0, 0)
            u32.DestroyMenu(m)
            if cmd == self.ID_OPEN:
                show()
            elif cmd == self.ID_QUIT:
                do_quit(hwnd)

        def proc(hwnd, msg, wp, lp):
            try:
                if msg == self.WM_TRAY:
                    ev = lp & 0xFFFF
                    if ev in (WM_LBUTTONUP, WM_LBUTTONDBLCLK):
                        if ev == WM_LBUTTONUP:
                            show()
                    elif ev in (WM_RBUTTONUP, WM_CONTEXTMENU):
                        menu(hwnd)
                    return 0
                if msg == WM_TIMER:
                    set_tip()
                    if self.srv.stopping:
                        u32.PostMessageW(hwnd, WM_CLOSE, 0, 0)
                    return 0
                if taskbar_created and msg == taskbar_created:   # エクスプローラーが再起動したら出し直す
                    added[0] = False
                    set_tip(True)
                    return 0
                if msg == 0x0016 and wp:   # WM_ENDSESSION：Windows のシャットダウン・サインアウト。後片付けしてから終わる
                    request_quit(self.srv, "Windows の終了のため終了します")
                    for _ in range(40):
                        if getattr(self.srv, "closed", False):
                            break
                        time.sleep(0.05)
                    return 0
                if msg == WM_CLOSE:
                    u32.KillTimer(hwnd, 1)
                    sh.Shell_NotifyIconW(NIM_DELETE, ctypes.byref(nid))
                    u32.DestroyWindow(hwnd)
                    return 0
                if msg == WM_DESTROY:
                    u32.PostQuitMessage(0)
                    return 0
            except Exception as e:
                print("tray: %s" % e, flush=True)
            return u32.DefWindowProcW(hwnd, msg, wp, lp)

        self._proc = WNDPROC(proc)   # 参照を持っておく（消えると落ちる）
        cls = "PADDOCK_TRAY_%d" % os.getpid()
        wc = WNDCLASSEXW()
        wc.cbSize = ctypes.sizeof(WNDCLASSEXW)
        wc.lpfnWndProc = self._proc
        wc.hInstance = hinst
        wc.lpszClassName = cls
        if not u32.RegisterClassExW(ctypes.byref(wc)):
            raise ctypes.WinError(ctypes.get_last_error())
        hwnd = u32.CreateWindowExW(0, cls, self.app, 0, 0, 0, 0, 0, None, None, hinst, None)
        if not hwnd:
            raise ctypes.WinError(ctypes.get_last_error())
        nid.hWnd = hwnd
        self._post = u32.PostMessageW
        self.hwnd = hwnd
        if self._quit.is_set() or getattr(self.srv, "stopping", False):   # 出す前に終了が始まっていたら出さない
            u32.DestroyWindow(hwnd)
        else:
            set_tip(True)
            self.ok = True
        u32.SetTimer(hwnd, 1, 3000, None)
        m = MSG()
        while u32.GetMessageW(ctypes.byref(m), None, 0, 0) > 0:
            u32.TranslateMessage(ctypes.byref(m))
            u32.DispatchMessageW(ctypes.byref(m))
        if own:
            u32.DestroyIcon(hicon)


    # ---------------------------------------------------------------- Mac：メニューバーのアイコン
    def _show_mac(self):
        if time.time() - self._last_open < 4:   # 続けて押しても何枚も開かない
            return
        self._last_open = time.time()
        threading.Thread(target=self.open_fn, daemon=True).start()

    def _mac_loop(self, done):
        """メニューバーにアイコンを出し、done() が真になるまでイベントを回す（メインスレッドで呼ぶ）"""
        import ctypes
        from ctypes import c_void_p, c_char_p, c_double, c_long, c_ulong, c_bool
        objc = ctypes.CDLL("/usr/lib/libobjc.A.dylib")
        ctypes.CDLL("/System/Library/Frameworks/Foundation.framework/Foundation")
        appkit = ctypes.CDLL("/System/Library/Frameworks/AppKit.framework/AppKit")
        objc.objc_getClass.restype = c_void_p
        objc.objc_getClass.argtypes = [c_char_p]
        objc.sel_registerName.restype = c_void_p
        objc.sel_registerName.argtypes = [c_char_p]
        objc.objc_allocateClassPair.restype = c_void_p
        objc.objc_allocateClassPair.argtypes = [c_void_p, c_char_p, ctypes.c_size_t]
        objc.objc_registerClassPair.argtypes = [c_void_p]
        objc.class_addMethod.restype = c_bool
        objc.class_addMethod.argtypes = [c_void_p, c_void_p, c_void_p, c_char_p]
        fns = {}

        def send(restype, obj, sel, *args):
            """objc_msgSend を、引数の型どおりの関数として呼ぶ（arm64 では型を合わせないと壊れる）"""
            types = tuple(a[0] for a in args)
            key = (restype, types)
            f = fns.get(key)
            if f is None:
                f = fns[key] = ctypes.CFUNCTYPE(restype, c_void_p, c_void_p, *types)(("objc_msgSend", objc))
            return f(obj, objc.sel_registerName(sel.encode()), *[a[1] for a in args])

        C = lambda n: objc.objc_getClass(n.encode())   # noqa: E731
        idt = lambda v: (c_void_p, v)                  # noqa: E731

        def nsstr(t):
            return send(c_void_p, C("NSString"), "stringWithUTF8String:", (c_char_p, t.encode("utf-8")))

        def tip():
            return self._tip()

        pool0 = send(c_void_p, send(c_void_p, C("NSAutoreleasePool"), "alloc"), "init")
        app = send(c_void_p, C("NSApplication"), "sharedApplication")
        send(c_bool, app, "setActivationPolicy:", (c_long, 1))   # メニューバーだけ（Dock に出さない）
        # メニューの項目を押したときに呼ばれるもの
        IMP = ctypes.CFUNCTYPE(None, c_void_p, c_void_p, c_void_p)
        quit_req = [False]

        def on_open(_s, _c, _x):
            try:
                self._show_mac()
            except Exception as e:
                print("tray: %s" % e, flush=True)

        def on_quit(_s, _c, _x):
            quit_req[0] = True

        IMP2 = ctypes.CFUNCTYPE(None, c_void_p, c_void_p, c_void_p, c_void_p)

        def on_reopen(_s, _c, _e, _r):   # Finder・Dock からもう一度開かれたとき：画面を開く
            on_open(None, None, None)

        self._imps = [IMP(on_open), IMP(on_quit), IMP2(on_reopen)]
        cname = ("PaddockTrayTarget%d" % os.getpid()).encode()
        cls = objc.objc_allocateClassPair(C("NSObject"), cname, 0)
        objc.class_addMethod(cls, objc.sel_registerName(b"openUI:"), ctypes.cast(self._imps[0], c_void_p), b"v@:@")
        objc.class_addMethod(cls, objc.sel_registerName(b"quitApp:"), ctypes.cast(self._imps[1], c_void_p), b"v@:@")
        objc.class_addMethod(cls, objc.sel_registerName(b"handleReopen:withReplyEvent:"), ctypes.cast(self._imps[2], c_void_p), b"v@:@@")
        objc.objc_registerClassPair(cls)
        target = send(c_void_p, send(c_void_p, cls, "alloc"), "init")

        bar = send(c_void_p, C("NSStatusBar"), "systemStatusBar")
        item = send(c_void_p, bar, "statusItemWithLength:", (c_double, -1.0))   # NSVariableStatusItemLength
        send(c_void_p, item, "retain")
        button = send(c_void_p, item, "button")
        icon = os.environ.get("SW_NAS_MENUBAR_ICON", "")
        img = None
        if icon and os.path.isfile(icon):
            img = send(c_void_p, send(c_void_p, C("NSImage"), "alloc"), "initWithContentsOfFile:", idt(nsstr(icon)))
        if img:
            class NSSize(ctypes.Structure):
                _fields_ = [("w", c_double), ("h", c_double)]
            send(None, img, "setSize:", (NSSize, NSSize(18.0, 18.0)))
            send(None, img, "setTemplate:", (c_bool, True))   # ライト・ダークで色が自動で変わる
            send(None, button, "setImage:", idt(img))
        else:
            send(None, button, "setTitle:", idt(nsstr(self.app.split()[-1])))
        last_tip = [tip()]
        send(None, button, "setToolTip:", idt(nsstr(last_tip[0])))

        menu = send(c_void_p, send(c_void_p, C("NSMenu"), "alloc"), "initWithTitle:", idt(nsstr("")))
        send(None, menu, "setAutoenablesItems:", (c_bool, False))

        def add(title, sel=None):
            mi = send(c_void_p, send(c_void_p, C("NSMenuItem"), "alloc"), "initWithTitle:action:keyEquivalent:",
                      idt(nsstr(title)), (c_void_p, objc.sel_registerName(sel.encode()) if sel else None), idt(nsstr("")))
            if sel:
                send(None, mi, "setTarget:", idt(target))
            else:
                send(None, mi, "setEnabled:", (c_bool, False))
            send(None, menu, "addItem:", idt(mi))
        add("%s v%s（動作中）" % (self.app, self.ver))
        send(None, menu, "addItem:", idt(send(c_void_p, C("NSMenuItem"), "separatorItem")))
        add("画面を開く", "openUI:")
        add("終了", "quitApp:")
        send(None, item, "setMenu:", idt(menu))
        send(None, app, "finishLaunching")
        aem = send(c_void_p, C("NSAppleEventManager"), "sharedAppleEventManager")   # finishLaunching のあとに（上書きされないように）
        send(None, aem, "setEventHandler:andSelector:forEventClass:andEventID:", idt(target),
             (c_void_p, objc.sel_registerName(b"handleReopen:withReplyEvent:")),
             (ctypes.c_uint32, 0x61657674), (ctypes.c_uint32, 0x72617070))   # kCoreEventClass, kAEReopenApplication
        self.ok = True
        print("メニューバーにアイコンを出しました", flush=True)

        def confirm(text, two):
            alert = send(c_void_p, send(c_void_p, C("NSAlert"), "alloc"), "init")
            lines = text.split("\n", 1)
            send(None, alert, "setMessageText:", idt(nsstr(lines[0])))
            if len(lines) > 1:
                send(None, alert, "setInformativeText:", idt(nsstr(lines[1])))
            send(c_void_p, alert, "addButtonWithTitle:", idt(nsstr("終了" if two else "OK")))
            if two:
                send(c_void_p, alert, "addButtonWithTitle:", idt(nsstr("キャンセル")))
            send(None, app, "activateIgnoringOtherApps:", (c_bool, True))
            r = send(c_long, alert, "runModal")
            return r == 1000   # NSAlertFirstButtonReturn

        mode = c_void_p.in_dll(appkit, "NSDefaultRunLoopMode").value
        NSDate = C("NSDate")
        n = 0
        try:
            while not done():
                pool = send(c_void_p, send(c_void_p, C("NSAutoreleasePool"), "alloc"), "init")
                try:
                    until = send(c_void_p, NSDate, "dateWithTimeIntervalSinceNow:", (c_double, 0.3))
                    ev = send(c_void_p, app, "nextEventMatchingMask:untilDate:inMode:dequeue:",
                              (c_ulong, 0xFFFFFFFFFFFFFFFF), idt(until), idt(mode), (c_bool, True))
                    if ev:
                        send(None, app, "sendEvent:", idt(ev))
                    if quit_req[0]:
                        quit_req[0] = False
                        block = getattr(self.srv, "quit_block", None)
                        msg = ""
                        try:
                            msg = block() if block else ""
                        except Exception:
                            msg = ""
                        if msg:
                            confirm(msg, False)
                        elif not self.quit_confirm or confirm(self.quit_confirm, True):
                            request_quit(self.srv, "メニューバーのアイコンの［終了］で終了します")
                    n += 1
                    if n % 10 == 0:
                        t = tip()
                        if t != last_tip[0]:
                            last_tip[0] = t
                            send(None, button, "setToolTip:", idt(nsstr(t)))
                finally:
                    send(None, pool, "drain")
        finally:
            try:
                send(None, bar, "removeStatusItem:", idt(item))
                send(None, pool0, "drain")
            except Exception:
                pass


def ping_info(srv, app, version):
    """/api/ping の返事。ウィンドウ（exe）が、動いているか・タスクバーのアイコンに出す状態・つながっている画面の数を見る"""
    try:
        tip = srv.status_fn() if getattr(srv, "status_fn", None) else ""
    except Exception:
        tip = ""
    return {"app": app, "version": version, "ppid": os.getppid(), "tip": tip, "clients": getattr(srv, "clients", 0)}


SHELL_KEY = [""]


def write_shell_key():
    """ウィンドウ（exe）から終了を頼むための鍵を作り、決められたファイル（SW_NAS_SHELL_KEYFILE）に書く"""
    path = os.environ.get("SW_NAS_SHELL_KEYFILE", "")
    if not path:
        return
    SHELL_KEY[0] = secrets.token_urlsafe(24)
    try:
        tmp = path + ".tmp"
        with open(tmp, "w", encoding="ascii") as f:
            f.write(SHELL_KEY[0])
        os.replace(tmp, path)
    except OSError as e:
        print("終了用の鍵を書けませんでした: %s" % e, flush=True)
        SHELL_KEY[0] = ""


def remove_shell_key():
    """きちんと終わるしるし：鍵のファイルを消す（ウィンドウは、鍵が残ったまま止まったら「異常終了」とみなして起動し直す）。
    終わると決めた時点（request_quit）で消す。消すのは自分が書いた鍵だけ（入れ替わった新しいエンジンの鍵は消さない）"""
    path = os.environ.get("SW_NAS_SHELL_KEYFILE", "")
    if not path or not SHELL_KEY[0]:
        return
    try:
        with open(path, encoding="ascii") as f:
            if f.read().strip() != SHELL_KEY[0]:
                return
        os.remove(path)
    except (OSError, ValueError):
        pass


def ver_tuple(v):
    try:
        return tuple(int(x) for x in str(v).split("."))
    except ValueError:
        return ()


def request_quit(srv, why=""):
    if getattr(srv, "stopping", False):
        return
    srv.stopping = True
    if why:
        print(why, flush=True)
    remove_shell_key()

    def stop():
        if getattr(srv, "clients", 0) > 0:   # 開いている画面に「終了しました」を届けてから止める
            time.sleep(2.3)
        srv.shutdown()
    threading.Thread(target=stop, daemon=True).start()



def serve(srv, tray=None):
    """サーバーを動かす。Mac でメニューバーのアイコンを出すときは、サーバーを別スレッドにしてメインスレッドでアイコンを動かす"""
    if IS_MAC and tray is not None and getattr(tray, "mac", False):
        t = threading.Thread(target=srv.serve_forever, kwargs={"poll_interval": 0.5}, daemon=True, name="http")
        t.start()
        try:
            import signal
            signal.signal(signal.SIGINT, lambda *_: request_quit(srv, "終了します…"))
            signal.signal(signal.SIGTERM, lambda *_: request_quit(srv, "終了します…"))
        except (ValueError, OSError):
            pass
        try:
            tray._mac_loop(lambda: not t.is_alive())
        except Exception as e:
            print("メニューバーのアイコンを出せませんでした: %s" % e, flush=True)
        while t.is_alive():
            t.join(0.5)
        return
    srv.serve_forever(poll_interval=0.5)


def start_autoquit(srv, idle=20.0, grace=90.0, enabled=True):
    """enabled=False：画面を閉じても止めない（OPERATOR はコピーを、RECEPTION は書き込みを裏で続けるため）。
    一度も画面がつながっていないとき（ブラウザが開けなかったなど）は止めない（もう一度起動すると画面が開く）"""
    srv.clients = 0
    srv.ever_client = False
    srv.clients_lock = threading.Lock()
    srv.last_client = time.time()
    if not AUTOQUIT or not enabled:
        return
    try:   # テスト用に短くできる
        idle = float(os.environ.get("SW_NAS_AUTOQUIT_IDLE") or idle)
        grace = float(os.environ.get("SW_NAS_AUTOQUIT_GRACE") or grace)
    except ValueError:
        pass
    t0 = time.time()

    def loop():
        while not srv.stopping:
            time.sleep(2)
            now = time.time()
            if srv.ever_client and srv.clients <= 0 and now - t0 > grace and now - srv.last_client > idle:
                request_quit(srv, "画面が閉じられたため終了します")
                return
    threading.Thread(target=loop, daemon=True, name="autoquit").start()


class Server(ThreadingHTTPServer):
    daemon_threads = True
    request_queue_size = 64   # 既定の5だと同時接続が多いと取りこぼす
    allow_reuse_address = not IS_WIN   # WindowsのSO_REUSEADDRは二重起動を許してしまうため使わない


def port_free(host, port):
    s = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
    try:
        if not IS_WIN:
            s.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        s.bind((host, port))
        return True
    except OSError:
        return False
    finally:
        s.close()


def disable_quick_edit():
    """Windowsのコンソールで誤って文字を選択すると処理が止まる「簡易編集モード」を、このウィンドウだけ無効にする。"""
    if not IS_WIN:
        return
    try:
        import ctypes
        from ctypes import wintypes
        k32 = ctypes.WinDLL("kernel32", use_last_error=True)
        h = k32.GetStdHandle(-10)
        mode = wintypes.DWORD()
        if k32.GetConsoleMode(h, ctypes.byref(mode)):
            k32.SetConsoleMode(h, (mode.value & ~0x0040) | 0x0080)
    except Exception:
        pass


def main():
    for _s in (sys.stdout, sys.stderr):   # 出力先がファイル/パイプでも表示できない文字で落ちないように
        try:
            _s.reconfigure(errors="replace")
        except Exception:
            pass
    ap = argparse.ArgumentParser(description="%s — NAS演者フォルダの読み取り専用監視" % APP_NAME)
    ap.add_argument("--root", action="append", default=[], help="監視フォルダを追加（複数可）")
    ap.add_argument("--label", default="", help="--root の表示名")
    ap.add_argument("--depth", type=int, default=3, help="演者フォルダの階層（学会/会場/セッション/演者 なら 3）")
    ap.add_argument("--port", type=int, default=DEFAULT_PORT)
    ap.add_argument("--no-browser", action="store_true", help="画面を自動で開かない")
    ap.add_argument("--browser", choices=["app", "default"], default="app", help="app=専用ウィンドウ / default=既定のブラウザ")
    ap.add_argument("--lan", action="store_true", help="同じLANの他端末から閲覧のみ許可（操作はこのPCのみ）")
    ap.add_argument("--data-dir", default="", help="設定・ログの保存先（既定: このファイルの横）")
    ap.add_argument("--legacy-ui", action="store_true", help="旧画面（v1.13 まで）で表示する")
    a = ap.parse_args()
    use_legacy(a.legacy_ui)
    disable_quick_edit()

    data_dir = a.data_dir or pick_data_dir()
    os.makedirs(data_dir, exist_ok=True)
    moved = None if a.data_dir else carry_over_renamed(data_dir, "SW_NAS_WATCH_HOME", "sw_nas_watch_data", "SW_NAS_WATCH")
    if moved:
        print("前の名前（SW NAS WATCH）のフォルダから設定を引き継ぎました: %s" % moved)
    store = LocalStore(data_dir)
    raw = store.read_json("config.json", None)
    cfg, cfg_msg = startup_config(store, data_dir, raw)
    if cfg_msg:
        print(cfg_msg)
    for p in a.root:
        if not any(norm_key(r["path"]) == norm_key(p) for r in cfg["roots"]):
            cfg["roots"].append({"path": p, "label": a.label, "depth": a.depth, "enabled": True})
    try:
        cfg = validate_cfg(cfg, data_dir)
    except ValueError as e:
        raise SystemExit(str(e))
    if cfg["op"].get("enabled"):
        print("※ 会場オペレーターモード（発表PCへのコピー）は PADDOCK GATE に分かれました。このアプリではコピーしません。")

    host = "0.0.0.0" if a.lan else "127.0.0.1"
    url = "http://127.0.0.1:%d/" % a.port
    if not claim_port(host, a.port, url, APP_NAME, None if a.no_browser else (lambda: open_ui(url, data_dir, a.browser)), VERSION):
        return
    store.roots = [r["path"] for r in cfg["roots"]]
    store.write_json("config.json", cfg)      # 2つ目の起動（すでに起動中）では設定ファイルに触れない
    write_shell_key()

    mgr = Manager(store, cfg)
    srv = Server((host, a.port), Handler)
    srv.mgr = mgr
    srv.token = secrets.token_urlsafe(24)
    srv.version = VERSION
    srv.lan = a.lan
    srv.stopping = False
    srv.allowed_hosts = {"127.0.0.1:%d" % a.port, "localhost:%d" % a.port, "[::1]:%d" % a.port}
    srv.page = page_html()
    mgr.start()
    start_autoquit(srv, enabled=not a.no_browser)   # 画面を自動で開かないときは、閉じたかどうか分からないので自動で止めない
    srv.status_fn = lambda: "監視中 %d か所" % sum(1 for r in mgr.cfg["roots"] if r["enabled"])
    srv.upd = Updater(mgr, APP_NAME, VERSION, "SW_NAS_WATCH_HOME", ("sw_nas_watch.pyc",))
    tray = Tray(srv, APP_NAME, VERSION, "PADDOCK_SCOUT.exe", lambda: open_ui(url, data_dir, a.browser if a.browser != "none" else "app"),
                status_fn=srv.status_fn).start()

    print("=" * 64)
    print(" %s v%s   (読み取り専用モニター)" % (APP_NAME, VERSION))
    print(" 画面: %s" % url)
    print(" 保存先: %s" % data_dir)
    for r in cfg["roots"]:
        print(" 監視: [%s] %s  (階層%d)%s" % (r["label"] or default_label(r["path"]), r["path"], r["depth"],
                                          "" if r["enabled"] else "  ※停止中"))
    if not cfg["roots"]:
        print(" 監視フォルダ未設定 → 画面の［設定］から追加してください")
    print(" " + (STOP_HINT if not a.no_browser else "Ctrl+C で終了（画面の［終了］でも止められます）"))
    print("=" * 64, flush=True)

    if not a.no_browser:
        threading.Timer(0.6, open_ui, args=(url, data_dir, a.browser)).start()
    try:
        serve(srv, tray)
    except KeyboardInterrupt:
        print("\n終了します…")
    finally:
        srv.stopping = True
        tray.stop()
        mgr.stop()
        srv.server_close()
        srv.closed = True


# ---------------------------------------------------------------- UI
# 画面（React でビルドした1つのHTMLを圧縮して埋め込む。dev/embed_ui.py が書き込む）。
# 旧画面（下の HTML）は --legacy-ui（または環境変数 SW_NAS_LEGACY_UI=1）で使える
LEGACY_UI = os.environ.get("SW_NAS_LEGACY_UI") == "1"
UI_PACK = (
    "eNrcvXtX29iyL/r//hTGN5djLYSDgbxsFHbCo5tOIOlAmk5YXLawZVtBlhxJBtPg/dnvr2q+ZUPSa68zxr1njARPzfezZlXNemwt"
    "9bJueTuOasNylLz+jy36qSVhOgjq38I6RURhDz+jqAxr3WGYF1EZ1Cdlf/VlXUWn4SgK6tdxdDPO8rJe62ZpGaXIdhP3ymHQi67j"
    "brTKH36cxmUcJqtFN0yioEV1lHGZRK8/vtnd/bDzbuup+PyPraKbx+Py9U2c9rKb5vHpxdsPH06CuzK7itJ2/eLi5MO7vaOLi7p/"
    "hRwU8ebjx3cHR7sUdRkWEUX9sffp+OAD5Zp1tp7KGv+jVpOV12jkQX2U9SZJhH7nWVFkeTyI09eN/iTtlnGWNrw7jKcoa2mAqZqM"
    "MLBmN4/CMtpLIvpq1JM4vap7zTxK3sdF2Yn7jXR5OW0WkzHNR2GHG7KxMTJnYa/ueXlUTvK008/yhmgnqWX9mm7q+yTKb4+jJOqW"
    "Wf4mSRr/i1o7Q/GgUtX5/0JljcTrpNFN7XBShtT7D5dFlF9HiA9e35k2Ymoj8dDTuMlzEAT17jBOejSAumcyZpQxboa9XtQ7ynpR"
    "4WXNMhwc0YqjzPuDo3f15eWMxk7fbo+Wl/NG5s28ZiZ60VCj8u90Y+2lNb+YXJZ5FCE48zpq3mslxiKnPg7uZh0xUbWkGWN3DfK4"
    "vF1eRvf1V2CleH6CLvWjPI/yj1kSd0VeNyqo5qFSvAc+8B6gAU2KaBWr3UOnsWuL+nbctD6Depx2k0kvqrfnSoZplt6Ossl8mWwU"
    "l/V2JbLAjK6KvVf345meBVrRO6xT0ozGaq9QOFha66jJoZnq9KOyO0S2Icbkx95s5jW8znWY1y57wV005d3XvpvN/Jxm039Tif2d"
    "pvjpP/7xH7V/1P4TkxGlRVT7FIXdkmJyCjTHOZaXu9UcxWnzW4EkSt3Jxrfo+bCsNbpebT/sRpdZduXXDtJusxamvVpcFrWw34+T"
    "GMemaMpiJ8O4qBXZJO9GABm9qIZP2XKvNkl7UV4rh1Ht8OBERdf62YSqSymBqnh/sLN3dLxXQ9WRjK7lWVbWenHOJ+aW9m9pNUQb"
    "jTrwlKZmNw+Ob0eXWdKkHV8Xo4zEsa57/tvhgmSasjBB6qdFqf08HMjSh4vSizKPu+UFzkmELJ8XNpBnNJwc6X88kH4d9zj93aJ0"
    "hr5T6sHpwh5m+U2Y9y6wTZDl94WdnBRjmm6k/7oofRSNMqR9WZSWhH/dUs+6Ki0uozzESpiD/cuwEXl38jgTGEknSXJ/T3AIixUt"
    "4YRcfsPq1bcpod2Ignfd5eXo7F33/P4+Oqv/53+qOuvnviqFE6caqG9HbSrpzWiNP2Kjx8UhNk4Z9doWVBcdWGrN/CgFlJ1E+xk2"
    "yOdxD3vUzqfTP0XjBHv7uHwow3FUzifO/Pe94AMPqBkWRTxI/d0eHTY9HydFI/JTv/TuaKPS+o6LIPL5Qy5mkIpPLFoR7PbEx4S7"
    "mgfl/f3H3uyES5YZTUgzLvjo7mSjcZbSVYz2nAyF7Gqgu4ouMKCZX4blZStOTzJWZIlXziuHeXZT28tz2gWq4kaz2fTatTK8inD2"
    "05qoi05jQck1LE0cXiZILLOaGEkty2thTU/LzTDuDmtilR6voln3OvaMNCvr0aBEn+ZYd6/uVSakbxbfmhO5JJV6rY2iqq5b5alu"
    "PYoPPdoEH3qmqcBu12S8Cf8du4B2/FEY3IRWe4QPfOh1jsImXxj5hAAjsnTe9xpHoW93x6NccfFxkkeVDYTrhuo+7QZv8jy8RSb+"
    "9Q/05jZzOQyLDzfpR4wgystb/zgM7roTXLNpyedy5p/gAFxFt3T3Yyz0c3FRRIkKMaQmbMDMzn5PzQ71IvcTusNi3n9+xj+Mdskd"
    "SfAop/sgpblaCoLrLO7V1oADIC9FeX7aRAfslDio11c4FoneQa8JBDVppH7uLS8vnfQqg2pQdCM5y8+DFH/ETRsGYT5gBKdoJlE6"
    "KIer69StEDCu5QFDIKQH0xCUnSjBbYak1lboMV5G5eXcNkLP7wVrnd5W2OmtrHjds965qfmst7J+3rEq685QT4Tj2OxF/XCSlNTH"
    "wsxBGLgpfuhxv62x83fI4xDn7e7JE3Hm27s5g9h25NOCxbxemc+7s534F9lNGuXtY2wtscAzg7l8HwqY8mCNjHlytSlXG9HKyKoj"
    "cQBUA1FTBKzqd0LrFrFuAQ20AJ54N9DMqMYx6N3c1PEn30Q09WlwVw/q7XqwVvfxg8B6XaGc9Sf1FeobQ//G07Ogff504GsgUepe"
    "pGfl+UzcOr93g6f/fLrydGC28G5sz8cPu8zbkz620cs69YC2ZjttltkxkIh00Nh47pmhdBNxQHycDTEk4IWyiQ42N+GyQKn6cRr1"
    "6vf3HAEsLYnCtE5bORInh/dxFiy1aN+qu9nL6Pjzli1uYkIzY2DmILHqBfek3uaPdDK6BFrS5tyXQAeuOhwvh9eWZc1qiEqAhXH5"
    "2tshF53Rfs4krou+RDjsCSL8KMip1/XterO+gtnM/DWvnfunXaC/2w2Qm3VfXkkYTxmYJfu969efLD+teyt1/PExVQlPFQroVezp"
    "henNPK+d6IqwzxI+6wE2dOKXK42lhJbi/j4jwgchdIpjtuv1Nq0Uf3gPtL4SeQR8xpMCtSHIE50FAITW6Nr5CrYgjQy5FXQIARLC"
    "rUhClk4IyHAXB9FZeN4RwCOnSYlxvDvZSoBBxjzILvbDTIGbbsDIl8KaujbWxA1FQVcAPmSiBpewdaJmisun4XnNHu6CjhcHcfM6"
    "TCaRb9pEZ/xqqxrI8WaTu0BiC2kgNzHakZiDuEZw0+dRLQUKjyYAnkJECDqkxhCv1mAaoF2rrzSYzjqTaIEofo75kxHYbcMaVqKo"
    "3dVX5B1Fn2iy+S2L00bdr9GizOrtFD9es3bQr91mk9oIZ6IktAQAjYgQ8D2yhAhwOmc0axLy+jVQh4SYhAS1AWqLErwSQkbU3jXH"
    "812u7i9xrvhYKRSY1y8Pzs6x09dUYT7QOe1Re5vGBtiIdSr92E8w+zPPtwDbbwzYqKnmBSFLkwJTtdpSsA6xeVTgQuikAZBU7EcQ"
    "TmnDBmlOyTXg3W5FBDF0TMvXFQalN/P/1XrW3Xo8383s5F2z8qberDLUlp5blUldgR2x/3Q8Q+tPURVDmQDBKPMwLWIaiIy8GAZ3"
    "Ai0SeXfjYhwCpOGC+hT5dspbit7J0n48aE8SJ+mDvDEt5OYvwhEdLBrZGYEmkpjOgmQfRUz7GjK8djnBVixoU3IT2Huz35s7CjO4"
    "G4Xj9rvcx8HeC7vDto3r01bkTWnRKmkzHI+TW4HTaoQDC0qL2iUKqm2jxmIv6Q07V9vKCpYwRemM0Rqn7MIy5nJMZ979/dn5zM/S"
    "xC2IhV7iq98lO8Tw1cibVKwG9gYOLeaMj3I3iq9xWmsFoE4iWRs1SeuLI22d3Gg262AiNfZ7UuBzX9L2wachvj5KMj34zF/AmE12"
    "4Na/N4+Z1D8EpR8cUpZjSVUHv9PXxcXx3s6nvZOLg6OTvU9Hb94fX+x+uDj6cHLx+Xjv4sOniy8fPl+cHrx/f/F272L/4NPebnBB"
    "5dDr4K8eAt0EbUkWZFBdWQvILJgmu6ik007AOFErXhtNwFa6jDTglbPkY7uVDCHHIGQxr0BKVuo0awJ+gZwgWlhgbuClBYyy+HEg"
    "ELssUFicjapTV+ew9Fhg6ShiMMsFKHtioewCmyTEiUkQBxUWt+eCFMF1ZULBwvi7izF+im7kZ13C+Ls2+hzqPm2HSGlTssACuw8Q"
    "BF0BohYTBF3vLpSEQNfrqNtfEARdJgjCBQSBVVk4+wmUO2GUO5bodq4Q7Yw3vuBv70iqc8G5BbzUlb8b+hdyjf4grACkgvO9ThHY"
    "hbgbdxiGrPkfJQuL4aqPdgoMRX5dyAUSdYmoQZJdhgkxnSUkjpqqCqsjf1BHRJ/bEeVRFQeRGZQ6Mfs9HQWGJXEKg3nYtt9rXuJx"
    "ocG9iDR0SAXPHGfN1Psp6gdzzCX3UqHMkvvm5I7maaTToS+Qj7aARHHxB2FDqvM7BF+I0/ZoJV8wH+Pwlljx7Tt5N7ZXW768+WiO"
    "Lug5pv3bkBshtl6FH1St8tehoga7AHbA1NqpPgiCW5dyVWgsL0/0/blgaidJ09yvHeeLmFVlfnsXNUDfxCkO5e2dm0E0MgHCRfyf"
    "Cw0TgY/tIPtl2L1aOBDAMwVO7LycZSbLP7zpK4VFRqTLkrvR5WTAu9beCDqRHxp6lfSHKneymyb2+n3caD8zNJHTHhgYNXP7s1Lo"
    "AHiIyj0aE4sVV+avYOAn0dwNs7iCSimZWdWJyy+nOn5+GJUi9njeh7iJyp+vys5v13P40K6vlKd8drlPEZAwwJafmhiZ2Z2PxUBg"
    "rmTfrH+VZftAGcH0NKVu0+7eFDxCHKVjQLqfXMy5Ym7vF53uB2oyWcX+wntkQeXqrZfNjWar3nnTa8q3qOB3RibeBCbqB69Sq9+K"
    "6WqOeyUeRf/nvVB9HQZv/CfDR5+potHjD1Hp6Ics2nIUfB3+Czhpc46y8YvR3+Xtvv0xb7ec49SWP2LhPsT57RjmsJeOHC5vMfoR"
    "l/dxTmta5bSmizmt6UJO65PhT3Bay5HhtOaxIUmiUQefOArB254MFRS8NCcrj/loFYGJ8z9VXoGfRDT3h5XYz71HH4cLUMD07J//"
    "n3X8Gjac1Zs1bZz4h2KnngYnihl3Ihh6h+B5tWk7dNa2TjsiVxYFp6ut169ft/wB3n7OsuicttHaVtIYRKjK46jg0D85Oz0PEHUa"
    "ZJEgB5iHSrSoJRNxomGsapz4KgL3OjlbO7clB06YurLzKbYIHyrq3WFAhXwayjgbN3iHn+LYYIiUEJzKAcmRrPEYZIX+5xz9pZF1"
    "smjrcy4HfFMG6/9oZNFKywOy+T5GCzfluX8Esrhcafl/5Ig4KsUkvE4a72P/1POOyq0BThZF/JGjEBi6Yl7wxdmDUx/tH5VeWyag"
    "HFcsEm5Kw2506zpVM1ytqTLHcmYOzQQm7lJDMqg8wKabrh6asCIJaM7Wtk/bJ824h/S4NzNPqQAlmMJRmHYdZv98ajPNbhyOrOTj"
    "W1k6kUF7Kff81RtTLbhnmecrdmCwi1MFdm4mkn5ch8y4Gs4kGQvWZI/+9MHrGwvIPAo2/CkeCvxb+nNEf27UiwNeWU9wHQPfcp7l"
    "TbSg64YqfxfPEPmiEnaCKDOx2jgYjaIeQYyt+oRr1xFtcWuInGl4HQ9IXICyQRhLfTYl4AJDyLooFiWD/jpIx5PyI2iyv51bkpAL"
    "MlrCTld0WNVBO4RET8/rHMrXoA4f40O+qpi0UexjyqQ2/aGkuTBXW8EJp/nWPg0OCebHOQuFUSY/bXT9Q886BB3RrP3EJiEILy71"
    "0F+6JZmxElBc9s3D6q/5H9LGsajqbkH/l5evysaOb/Vw9cRu5licM7GPcEdyc8PGpedfEouYdpl8fA5GTBjSPF0B2GIrUlc6Y91Q"
    "Y6kxrgz09SFYiSe43d/hBcPA5LGezo45qVnkHj+TSe35Me64OCMRs/fRdSRgKEBiFs21uwUYiil1z1pDP70MXIkVq6VB1B5jiUtm"
    "OIE95fk0VvGEk/NwOY0AjBo4c7gAjeUrnQLDvAo3pbsMN6W1DphDKtZS0O9zrilufcxP+ZgLSDCgpbkWKbQ4/n7wzD9AwOzkd0a0"
    "plEd/OrB1r71ZgkCkffXtRoGd/xkbs46B8GJvK0wQtoBh8F1A/vuxDAIDrdBKONysHooYSB3mns/iay1njhL7RLtk0ZC1JM6W7LE"
    "YVQU4SDaGYZpGiUETESHf0tZxMJN9nej4LeUpcXWOzLQAl96JHIFSeS7be6CesmKUtbSsAfgZrxB5/DyacuYpHRQr4MTf3B/TzOw"
    "5tNkWDONleczdhnc2IKtJ3MrBEY/7TUTewAy/qPc8lhrO0UBW53cspPfZzc6YdNOOKKrLNFpG3aaYKoDNIotZqV8BiPgbZJ1Iew7"
    "0GXX7Rxduh+Tef4PpubEPcczpxj4OHE6ifamUXdSJWfxyjvFlBog5zllWegHOPgo+uQQ5mhy7fXJ/X1r/dnWyTZJ3eChvRkJHrxb"
    "SElI1bD4MXFOgKUS8728iaK0tsbYMarxa1QMY6/1qWQtJzy5NgROzUgwHiGRqdYfF3MvRnWvvR+soRuHYTls9pMMfWhFG09PvPYz"
    "ZzCDSBFyH20QtwA9GFXL7cd5UaqZJzHhBYUYZtnlUofNhimT8gEjKRbQElIB6+Jnoy0AwIaULJB0VvswGM3U3TAKDhk6KATZ4h8C"
    "jM2c1schcckWrbmTLY8g8VWUH8PYfmWpZpqkp3hs1tvSDIrOnBzWyQPD4p9N8fOs7Q7uJNiwBndiD+7wscEpimzBYfAPgRGrS3AO"
    "0Mq+SoB3aqOrpxJIbzdOg1OQuQmEv04DK6cU/wDivXW6DfT/tJ1FXpuoGd+MXd6XuDCMgAjmAlHrz2yhEUwF4lprLzZebLZerm/Y"
    "SZucFG1WdgIin0Ub6ibD1+kKqCloDMQQ+1xZ8RUIaB/6zh3ePvH1hdg+9d1bHLX6GokC83zmn77OIhAnFmp1ClyqhzH6tMUDddme"
    "8B3eIwbC0XbDoDPtIwImfBWfrmKGPKJorNoGAjVDdfPAx/NP3HUeZpOk9yWOkl7wzk64ycPxQkgoDtFIkS3Wjn7oED3wJuzsPRI2"
    "/0wYn+E2fO6JV0FU99OcvF42+j+Pg5eMwMH7CtmlkXVhM0tBYvvggw7LEkyep095Gr4VzSwfPIWuRPGUr4zVXkRdz5ukm7Mdpyz3"
    "Suo1KxAPDVqdcqv6ytgp8UqYrgT1ZaQUZ+eUNaU6Pn860K/UDfOCWGp2VP0QL0L9GJMjn36pA7X/i196O7XrGHcUnn3TlTrdRzwV"
    "fez2msRqSIKXZGIoHuoPqyNVGVSAalF6HeeEAOF+o8JckOsveAGhY8I84jCpDaNkjGTIxOYp7jwI+DIY/KPHiBbEev1e7ohQnwqW"
    "/t0Vi1IDY8bvSn0nHGNMUZ2Y9gYVEll4+nv5GRgDKSTLgDhvpWr2IszeHz1SemmkyCDect+lwZICjEIn6TUwQC22LtWUlIbLY2nu"
    "SyTl9PxJ9kMebTwKnv4/Z+03q18vwtW//jlZW9tZW6Wf3ef89yV/7PPHPn+s7+/j78YLzrbxYpf/7uOjtU8p66hhlX926S9nW2+9"
    "pJSdNf7Y38PHxtpaCx+7L6jM/itO2d/doY/dff7Y3989//9qx/652lxbfUVNv31BzayJNp9zMxv73Mzm2vk/njz1f+0S8/NL19lZ"
    "2ch6Zplkgl/8pYvX4O2ltbaK+FVEtNrxqAnoQ6+C21+6tLmQCaki5C+1rI0YjpTEppC712RaqVSyFLsO0pjuxZxK8UtNvwgBzIJf"
    "ASA9KEqtCfFLJeUpo2s59VO1tr0ErYRuNxqXxVuRryCFCwgKZEDgo3wHNTS8ZkHAsbHmP/NIxDKoQ+Q8XJUCq3UCR6uQAlEXsVas"
    "sKRT3bGmVaWPVJwXa0o8PQjkz81EWDPlqUnh+ZIoxoZqPlXIgmJ5ok2Ul8iFYpYVR+ER5I5E9PNqNDD41+lMj0cP5zAywraQv8uk"
    "zH5lIgNqcv3+nn42xM+mkNkPS8gGQZgmYj26fEEkBMvALUxECsnjgP5RkCAofa0iQN9cidQUEAL/IlyEpGv5F4D++yBWmgOj7Dra"
    "G43LWyF/GWRCZYD4/p26EiGp9aAAGuVQXkugewjEBE8Pv54cvq/ZshnqY2cYda9YMk3lItoDMgbFjtAD3QNcJ6zkVEBznfzrbU8g"
    "WjqhvIUaZrMYJzG0KiGc2ZSSaw4r/ihioM0UN5aBThXpdhC9iBAdMa9zdlYXi7EjNFYhRCm+V6UKKzSHzurdBHJMNHtI5jDH0i0L"
    "DY8663TImHK8930SXyOOwqsRf5yfL+yfFLEE97yDrqa6q6nf4q6etc6rva133ZlCO5iawUCGITeWJDzN+GDJ2/r5z0zNOrfnHuW5"
    "psNJmX2K6EmWmorkg++nSOAy0CPCWCGJwNPRnRSyS7SApNL5JhkPw7/Tm0r7dUDP7GYfcce4FbHzwgLPzjXq1D41x6GPoDVYqTjP"
    "kkJtO/oF9taLuUs9FfgImTvc+QepDKj4T9j5YFWgJsKJCQEZHWUsVENE+DCGgisYUlk2BuJyyFqsCOh0HDTIXaIwOLtgT0SEsPY+"
    "kJBhLucHAZ7DHp7DkBs/UTiCbhII8jIaHVPc393ZGz+zfF1x+rAkI0xKPObVGU1KjipYbxjB859sb23+JNW7CouqA4lJharxz1S3"
    "ufBgYqtDjdavQyiRfgrAJ97huKB+qtbni2tFdcdUB6oiWu7n6nr24wmmw7wXBk/P/rnaPm+cAb8592yljktbC4WONmr7PB6r2mYM"
    "dtJydRgx7YL9NGAMeJU01HknhXl4GXdXaUPWVORqMYz7kEoNx6pgN4nHqxA2HopQTvsTMwnigHSe83GWhOKinY9bBeGCz0KmSfVS"
    "+SWkzAj4gvgCSWf3LErp4KzSeRnkTBShYLKa4WoC7Sw+uCPEVOqtcoUyrPPg0K72w1GcyDCttwmthr1vJGsqIkA24TpXH7eJzCjJ"
    "HfFxI6ZjkNyOh6tkd0AGQc5jVsV4h/j4C5lBSMwnXpM8UZdoDMqFDlyvTmVYaF/jMx6BlrGmJolKTOAq3cn8SV1AQI54FOZXSEVu"
    "FRzFOsi7sYY7N+d1FUw+QitVDK7l7lVKcGJMPCZ0gmhSbOUMmuctcAV5LVcBXECo1XSfeIkxKcUwHNtdLcpsLPvFQbUQpKhzFZEs"
    "8GQwNN1wo01fEA8zC6u9EPWzcoMVkfX7uEBVDA0C+9T+JOUK9T0iVd0kxo+KsXpEn2wVokaSdKvg3w6JqKQwkbwCORDfZoRMtLuT"
    "aaLMCCZpTATv6mXci/VHTmgNfZXF6phmdVS7Xg3pCgPDNe7iA5zUAbVyvQrh0mwANsqQ40c4ehH+8Na5ZrJ/NWJZshrtKN5HtyKo"
    "t5H9dVu7wcrqLXQD7hOtIumB16ajBFj3lOw61KbywP/wrlCKHErLaC+E0QtvMcZRvXO5qTbI+wndbfIrh/2CRH1ZQSz4jQyyZQ4V"
    "vv2JC+1vdZJRKzBBbm5umjcbzANpvXr16im3V7eBPSasTVAK0J6CZK1EBhltrp//b+nMn4fvqUMvn6YKP3c6BcSNGXiESxpLED93"
    "EbV+fBEdRU2eiF8hFqQK1nVMXVQhV3bIMT+aTyZH0fEi71JmUSYU9CTjvqM34uN/OgQ0tObZlj3ehIYaZBZZcFTldoD42uaVES/5"
    "jUTRqwmTOCRt0c7v75ca65ptA2otBdJNFGlGz/wy/KFO8S0Opxwvwkes9gjClDqSsAAYlAaZrvRRcyJJ1G0wAFKRJiMiSUW9UfQa"
    "0tusUW/F+CyiBj3CKvG2HZ0lDuV2HuiaE0X4bxCJDm3Csg1SOXEpQygKJgtoRf/x/kFXQtSOfImgR+lnE9wGoovXSHeRuuzn2+5Q"
    "jo4bOQvnzQ8R4/MEb+w7ejn6F8QH/dPHDXD8Vj5mgOOifFzu8WP4QwMc/exxAxzveo8b4DjtPWqA4334QwMc4+xxAxzDx9IvEjbX"
    "4++GD1vp+Jo+bKXj90Xdp/udaTFk+OURMx6Hxd814/ELm/H45V8y4wGpZdeIxofYsihSSNWwD7EWtvToEcNWfvJm3ZDZReoqYEGI"
    "7hUUC+IReFwjTn36z7RR+0cjLGvetvfU66DGVACN+/t6XfKC/us//mvlQ7wScc8OYuIrGWsesTalsRTd3x/EkndVr3cop5BkKQPu"
    "E7ZSRFoUx9QPSElDvuuBeDkofpkhBprHXDTr+cYdqS/nSih8G6BquMtEwkOytO7f4VS3H6xopgVWIIhOxKT9JCijjFkJlEb/5qIB"
    "K87O1fT3pJhv0JvNZ4yQkbj1LMVCdUktV6swFYyk2K5luMIUWbTmqhyNSMdgCnuQsNGSeD2xHzBCqdZu3miSQCZKjAcbwIOIcj4f"
    "mQHOSlWvFkTuYv3RaW0FGT2OBuHycnKW0SUUk/K2F66uslCylaOTra76iKdltvJynzN8tMArpR+vl5GAisztr70OAdft/EJ8j/Yr"
    "RWvcp17DBqe7Gzc9BS3NxyYYJsTpoJtlebnblBauYLlsS5u0ei3uTuiK6wrtRN+pBK+W3RmMuUDaxwzQE4+3eDlUD4l8jPyHtn8p"
    "Tx7xpred6kmlmDAyXF/eNgMChAyrdsL8e216ALbLJKNY84CpjOAgCy5w67mVUn/PkFKmbNgpxxpIy9RXi1KFQTWRY815+m/pHkCk"
    "NpZ9IJzMj2SFrQUZmoIScvItrGeN0l2WPObFTAxpsyzSRle2VBZBZG/RJlELADRrvqg6SVrVXa2EXIUL3Tclyl4Xg/pNJ3wU972I"
    "7mc6Wt3SIuFjqBKM3q1MGusyeslEwnAugVdr5g5BGS54yHzFaa+t9qY7LfUdhQhAS1bpIsqm31mFlNLiI6WVtqMs/T5sG2qGtoM+"
    "vYHTBx/1kGUPt+ZULhfZywj4BQdGE/a1YmKDH3s94IMmrq43225oHlQq42VsP1WIetqmHSYOFtoi9SnZ+6/QpyddYKmbSJ1osiKi"
    "LXdAhXHNSQB+p+WzWX5Lb+LeyKbs2KDSgqO+rh6B8CIMfqnshjqujfTnl621Zgr9/WVrvVT92I2G/PgR9Srb3j7zqTrrUfDAgcMK"
    "Vjrf+Nn1FM29eOD0adBUeUVzD6MCh/VPEIeou29o9ROahCpExaqqx7aX9sPcx3DbPrftunV819dVlR80ZirrXX8AGKy39MFmxnsF"
    "fFfhgIbcLhyQdT3TI8qZeXPInD1VtG1D9tYLF8JvakhvQEq6CKA+cEIrADWdB6jp4nMxLq1bT8Ey+Wis34Mdoz3z5nyMuSC9JV17"
    "Pjr2kVvm197cATUXObQMekzBeqy3b7MOyLJLTEL0QDOFnRd+6LjMpnXxklrPw14M+sY01bdgATe7rR9H2vLVDMSvRIwhtGhxG3Yj"
    "YQ+WDODYRtIsdBlCJTmplxFPosO4/TzHQmOSpdA0UF/UWuCYztMphZui+CFcBAgmZ1DAfTFOT5wUMpMKUyOTnBj2pGg3cHF6bTpV"
    "mIzBSzBIBAfvzwhBxvAyPzaZ8LBNBMAj7UYpAUduFXS7/kChO3RBqPDP9yPnxiupugdIBOeaDhvJ+trFcU3wOnIaVG/5woEkYgQu"
    "Jq0LCaLp7fB7TtuhUoQAZKUS3jbWNvrSU2ZGIiN1oM3m2EV5G6RGUEEQdmlTjbwhtoy+m8l8hNyZ2GVia27XsdUI4PVhBRa/kbCs"
    "xMauWNSi3MZVo2aLrCUBsWvbsgh7icbjCP4rWkbKGrFmjPpoS8pYU9sse2TjfdYFHJGpEcgjSzElunQus96tvI91Jo4zvZkKHek7"
    "NRdymGoOoEQMERtsHFd2QHbMd0w/yLhr+0NW1y63MYUs5YjNyOrOTWlYWtY4s1b0e9ftk92KRFbA/XLjsXK689IMm/42WWVjnTIA"
    "wE3F0uncouMlWzGyewqBVKerML4hI8S4YTxLPHUn3JQxz2zgn44UQHC70tW20xVrdX7piZlIzeD8VFk6Y66seU9OXWmlgVxYWYXc"
    "7GbYHs8YA3ghoiNoisAIBm8zC3WNQP21mHocDtpWsq+lMAYl0ph92tZp/F1N1voZ3AqMSJNd5ft7/iLxBOBgd/PMUHkVKIJ3llbh"
    "uMqwfctDllxTsrxXzWhvGKKI7QI8M3YGNvsmZ1dJelU3kjY6F1USgqWlal5rbf7sWnZ/HhwP7ZvHR6A4M2Ydlxr5kplbMEuW9NxS"
    "dWp1tDacjuHVV/aqU744F59XcdpKcanL5WUoLRY6pePjHNh0Rqb9CD/yS94YPF3CBH3dym1m7nFIMVdLac2sWFGaWTJYpLfy/T1B"
    "3SarZO9K4EoacZF8KJB8eKffP5iCtpvd3vLVakrFdS9cW6yGBzkpHHE7QrWyMaUU4vSTgKPmbK11kq1Sib6SKbn0jCxelmfJOQkt"
    "cs4SuUpje5DEi5NgfjuRoUwIE+s7jMJKBgUj4p1txwV4a0mYBSfi5UiPVTK9GzFfT/QBY8exIs1/cfWLvkd233m46LkGMVg6/i5M"
    "nb5oL1nYngYLS4qhLXJKMSNsTZLtSsDOTI3WYWpXb6s2XmeaGYzzu1ioboEV5Q+NVy3Pm7s0natw0V2p5PfaP9hs9u34W+V25EYY"
    "hgfGQpe4yqXZw7Ryh/qlbctr8XDWPVYt/15g+ThfS++5atYNZIXuIumyg0eP/3qW+YCjK7OHblQxGbxHbEO0PXuE7pU1D6Y7pWVD"
    "lJ/ECEBIeGRdQWyAYh6VsKxDqIO84BRjEvx8HtrrI55bC3TRdUgokNVSrrIjQObDywyALGGbtVcNZLUukJ7NJFW2Xa8HisZb8JQM"
    "4ey1p5RF0IQkH/FIbn43JwU0/nP4vl6lGR96qyZhTJue/JY5JnoifUjp0n+0km0Mkh5qF2fUw8FcUQ4AHMhhpB/kC9bjVbfFQ9Cv"
    "uf9bb5F1HqU/evxmPBaUIQehFhN1P6dF2I/eZyC69mXJbWMQUdnzfTR/Y57CinRRHHV0rzFn5l1cdvx0DKWQpccnBZwmLd2LEFgJ"
    "tNFkRJB2NIz+FQQOiKyHHKX0IDULnwK5Vbi+hQZek9kW3pYf+niJ0xaOwUPbesrpADoo1mc9Q4JDsGFgfXgKzePPhp0m7L100kp2"
    "OjFpT2S304jgNfdoPzfgW8EPp2ECjeIJHbdQKGNJgp84GyfyMR+vYvwt8Rd1w8ycwwyoRvU/KYI7iG2PWPTpgN9HERB283BzhQWZ"
    "tPxEkfR5ydJiBySu9mFSEkHvRh6T2H4l7pQErkTcdD+BUpsJ/oLLaSy/P+Q9epjRUZApm4xMR8RnQcG+rKQvarhR4Y9SoVV9Hw9z"
    "Ek6RX0fRILRTP1AHmXWRx7032DYq/EnUKIN7MP1rvkjk0/4kYTv1vcM9dL+s0iLCrkDGqDpI3PCUZbHoi6TLdpJwNFYfv+okKdDG"
    "QTWILIdMmZgeyAUdQ9SRgpB1g9Qrhf4S+oQUyrIRNwdpyg+mJhajtL6JJeJ8kvDcrhLPc6OEgJ6JO9QyeCZuri61LWb+eBSc1U+j"
    "y6uYxOZHJKV7mP2Fvx/q5x3bjvKTYrHU13g0Hy2IzhXie4T5m7Kx5rmCskgBkSH4jw08bT0pSCoLfyOyqG4dyYtexWhZWlUlsQyb"
    "S1Zhnej70uRYshD5VJglflJUkVnC5bn9bbLpnXpSTKAN3bfx1Hpg/CqxC0KyWWpVo9alMDK1iCYrNa1VAhZiKwDu1VehREO9AV6L"
    "UZY+mZMHBt8p+ULCUwkzQ4GUdItinz89Ja5jKgbIbxMuHSTCYsNwFBD+CPg7IUF0XuG7UJ4vdpNFv7k80/QTYWb4mAw5Nh4N+IeY"
    "sRTA0g+iVB4DPs7kA4x+8WQb8l7WRr78kjhlvPW5CXshrzIbtuLvcITJZmRaYZpLcmV/hDpXMMjWxgtoYzG++aOSAjF326vU9nxN"
    "VKU2z8M1KsY4iaXB9xijBuyD4oES1X4/B84/4w7xPlLooW5YxlYsqevSQLEtROkms656s8V4h61q89i67rgwbwuVN1p4soJBASE9"
    "PSVshyMdYXIZJ6W9u3PfqyRjWI2b5PFcHJs5KueiCVWRkaO4IAvOqyzZrVXdWlXlszWx+4+k/TijeevI6xM+DS3YiLmb6KPmdQqN"
    "TZ8eA2ARoYDCLFnygRifzMEOEx5MJS6EjQDgjJI4Q1qSaQSJLB5nkn1diN9+Uenp167m654QK9t2znOc2Z54Khth/SXtWEUvsKsc"
    "areTMgnVjXHc/GN6mtVJ0niynzo76AkTBb1iu0//hIEzCFegozinbfQ7MnnxyijkaQoB16KgB1ZD0C/o5KCEGiUPCu0IVwNzSrdI"
    "Fgq3pua07yL8DZtuKalZns59Vwir6Fscsf3Ys9Fir7MfKzsy6g5R2bU0CtfnYzyaDdBXQebxoGGfBm13dZzbdKY99YKanhezEFcA"
    "lqRkEJMvylMGOT05Rcp9htL9BFYI7O5KHgv5pTSeVeRuNgHXws1oxVWzw0sWbM+CrTUfszDrIVDu+ZiFWT+Pq98Ls+2RtgPcaMAo"
    "Ua6ZLh5LMchNihR2TFIHN7fM6I6PzGOh/BDcGPVFWDbdeGBw4lllKe9Im28aZkRkIIhO2pwMjHmpe+zAbbRo88iMhm8jfAvsKG8q"
    "71IWSWRTTQWx4Ba/q30uIJpHMo6YWn5Fs1/AdoSDFM+XKuVQUd8jzRB6r45wrTTqpH1c91HJ50LnklqfD2eUjzrcVUtCaORqufoh"
    "TKPfCWPkgvFo+RMjSkO8HGqzAv6G1xEyfNKEhN9T8nh9qTELw748iX1PwOuIjFH5l4mAFm8SFgmTkHIKw6Iyv+MRgMqsURkylW3e"
    "KxZ23q1/NJI9m44c0xaa+7uwDizlYLTYKoYfSYZrrubpMuk4bQqDThV85dVLbJo3gDENGvEajdixw/Z7aXGAwABjgAIaNmFdzTLy"
    "JIkr2e1eGugwU+ZEdEJQkAqD1k3CQbG8ufbqpRB4lznpaOhSQloPQpXG4Hk44JtMmjI3Rib72tGIyNLaMLwqkkAG6dNjzlTH0vuW"
    "16cegB9ZvNRqQXo4WaoARhwaJUCzWADiibo9ee6YNV+Z9Jcv7Vffa0eQSHdMPvEKnXWuyldjWFSfNhBPDQqxZ1ySihwI+FWx0zGP"
    "/HK6SchT1Sps2gi7j4nbkTiwOLI5ey+l4sRIlPG4KzrKntVMCFiy61BGcFE6FiEh10r1dwUXQ1gYjJldLofwhLwq+brd3I1Hn1FZ"
    "EV+Sra7Zopkl6Ck7iO7lapdB+wCTEBuOkfI3BVlZ1Z1QdCcU3HuCeL4qpscUcp9EYk568joRTth0x2j1MjHaUA1+cfUx1fJQ9TG1"
    "/2D11dG/IqSAh69Xj2agmu/VmpolHJwlYhM9sqFKg0wo+7/UfZKQt8zp9R3clre0PlnbGaVWTm9WPb3PCBEWwedGZlNga5Gcv8iY"
    "pRTnhWuRPj3cY9pholjOln1O2SNHP/j6iM0qP5o46a55N//byC1tLCH5V26SbcLLhyjxV9fqlX/jZn/ADJp/EDrZ5qzf+V13PIsM"
    "1vkfEyePawrPP3J7YlnQ8ydu5bZVPtDh4jrbSyskxPFILu9eqhGZPXKOAxtA4Abtx2CBkOieI4FEN/aiTI0khl6cfGhqGPvu4j5p"
    "rb8kypJ+tMQm2/pKA7Y7103+2ljfNsH25cjfGYm0JBv4ezL8/mjdUq62ba+QoWHy+sTmjlHBRmu1sUMZnu6N7te8+zVu70sePN/0"
    "f8mDzdarzY21TVPZn4X9xrG8GmmbZLKBljJGJr/XKwZENityiy+rwo2t51IsUlexIet4rgQB119KAcFnz6XFt5aSFVxbl5lgj0bm"
    "wiUts71svVL5nm+8lBk31l88lzmfP3u2IbO2NmA1TWZef77e2lS25dY311++VI1tvnz24rlq79WL1jPd52iZpm59c00OX8yj7MbG"
    "y5fP11Qlz1+8eLHekrVsbDx7trm5IRt+/qK1hqybptIWLO+sb6BeJYu5ud5CcT2bOkKuwvOXmxvPNp/pydURUkB14/nLF2uvtASo"
    "iVCCutJynO6CianwChwD2+8Tl4YbCxu+70MoFSsyTlvRXpME3Br7OhJKWfCTzpnZ7dEYRdV3hndANYhnHanHsSZagmnm5f9OOiEb"
    "kc4DbNUQKnvxcgBxvCWWmWlwbEwKd4xBUm3/DfP4pkTmtat5FU1pdVhC6TXxJIiH8CX4qpf+DfPl1Zzs7i+vpn7yOoiFimDrOVnW"
    "V5vC404bAE8tLG9Sm/foUes54UewdAlte/KyJYfOLXrqFlGJgkZIl4GzrG0Bay0DHOkBsYoxna2tLaDd9wGxMikPZkcLDxo90pFY"
    "rIpOgWth0RgAWiETg/IMq6OrDuz/745pugJjh//GI7raqh7MyjmsHLvFp2y1yohbta1AfRwZ02uaSeKemrxyauhguRYZ5cmyz+Xa"
    "VqwMO8s9FJP3SuyhDC4qSfGp02W25zYEmsLlEvyEcFm6dsjOA2yjkHhf7e4W6fo1ZIuyC/dQVvJxFP87tEZymVXYiHZ/llf1vDxj"
    "/GsNeBogoJ6sbWve1ixlhn5Dcc++aI2OL/nWFgzrLjW+5PoMoo98zwG7M6X/il2jglCkI6mdjdbrUpgDVBw8TaSYsh+0d0p3JPcw"
    "JUWHVy87z467ZOyJ0VqygBSPaNWI3SAWLDUnm5XtSwvejh6Gt8v/DQTSiSFTfT9s3nfXb5kLwSKOsAIU2rEunKK4tAqgJIi3x6Px"
    "4crGxD4sNXEnRlySliD2YdJJITNEXl7pZ5WsQInfEhsrtjbWSejOh9tDrEdnIRjtqIZz0zAD0byTLKcQYcrPl3lrI3BPQnXUrnwh"
    "+gW7xLx4OzTEcrAKzf6taHsT/yNzfW0DpBhQsNkW5rXHfX8/9Id9f9T3p33/DZN134VfU6FZ78fyN5O/w1xYEAjH/sgEIROPMruj"
    "oE76hBGZHapxaDKGL8dJdyhoAREmuyscEKZWwsm0S6zNWu8yEQFpQkWWkV9cpwyjVrK2RRXRr6inB35cjZycSSMjlGp9ikx4C+OK"
    "8MsWzSiA2pgXyXZL2A8Ayo1hvwoB8PUgqi661R2yMRKpRETvczUWrKxJYUvLtoZZnnSy6MYTlrniVL+b4AsOE+ptOe22M2Yx0lKr"
    "fNA33kqJjxvP5+ZZJ1s16vWFv6nqbD6znE4ru4qhAsO8KUT1SW1XxB/0PLv8ICv1Wtms4QRm0asJo4W1WQfpj8Lm3S3QUycBGJZv"
    "p3NN+rLbOFZ3l0SxRTDtBZ/ksIjEiex3sPQZABzfYgVH+0TzQG7bqgEOe8RTEslzgNSEwaU2zvjMt8UE6SUn9ayo/ZB03PBa2W5I"
    "CGM1cA8VgFQ/UZl6/WTJCBCrp73Ekz5ytW9p1GpB+JHtHrzylKC3j9ITKQNMX1L6poivrEla+0cZS+Tc8cLc1v5RrkU4d7Ywt7OB"
    "FAtMr666t7CRcEzgZxr1IDygsCe1D02lptYF20r13K4eAMjUO3q03gUWIQd9wz98XzbUorlsEQnVwUdMPceQpeAvMieI+YvEROUo"
    "sFdLi/2J61lvUFxWU2LcKFvWtuvdIRWbeUbSSArKsyVKEk+a4ya5LFc8BxsNRbfV0rCC7VrU5jxIoaHLgEG1PXP67GpvatUVk8Vl"
    "IdGbnsZo5k8CEQ7q/VDN7kd62rSPrj9/snwyDuM7EMBzHunuhIy5TpVYAF1Qpa0gJm2P0qMinpphyFN2kdX5iA3CpWG/1Jcv0dKN"
    "hxJdATwo5+CB78w31DDA2meDcA3FkF+ysMZyonA3nk5aXQUZrfN/ANGVO3EjJ8bSLEokrHaRKMs3sZMYc2KsEjMnMePETCXiKCqp"
    "n3Li0WmyPi1H6NL8sj3GQKLd7j4BAkEvIsyDfYxR2HiEo3Yw8mwu/zSv+PJKjCdqADyCmOya63uuZJPvEP89591ifPEKo9s6E6PX"
    "EvtC3pKc8dqDY8WvyuDoqkJt1lq8ExDXWYJ3Aq46M/9OQE9nwlNnvgm9E/L6pd1DILElSxT9uHMd6cNMV8BPRRHJZGOLOwvH2b0B"
    "w6n5JEhDl3rvMo5YBN/T5gOu0v3dhBUONDI8qtqJ+gXo9LiwPcc6X4FWYvsFNNNfxsyUftf/BW8FbhEb+97/nzS4+S80aJUgOLib"
    "qHY/ZjrBeR76wtZlcBN9wJsHGdjCZ240oXDN68sKXJomiQ3Sy3I4CMXVoHPKkuCtgHuz2traHWlUgmRNeAMkLqc/JnCVcH9ivR3H"
    "fSK2Y7vDfqxXv9JdSlBPXAkmwiAyC7oqQKWugUFCKd+JPyQVVrfVPNsBki+8MBoUEvSN+FI2ryHeoge9SNSpvf4E/OzJhrXkhRzR"
    "hZxa1egnksiC7vIikXf437tr5x5c08dvWbtdfnXkp1VxKpXacBIIC4DWw3Z/gby/IJCUeJclMgJ38UWkxb40uaJjxrcqOFGiW4oK"
    "U0SGpMUsmgP0lPUljLaq72xsUzIL6Br+FBIfKnxNpnrllyTLzBcTZ+ZzMrbJGSurJDIV9ULUmg5P9ByQnr5L4DhTZ1GYboyumJZa"
    "kH8qgjXqdJhs4kqF/Chi/XXxIQhD8WHRwXaMmVZDE8uIa5Jvdtt1PoTQDLaHE6upWL3cLg08H226YEVOxmRHWcZfRqRecZlMFJ0Y"
    "9jE91rfIYC+wlUh+I4QZCKejvDtkGNK2QycRvi35GDlDdT7kYJy3IN6azp516eZoGpfzZLT+rtLNIyMtZejohWS23DBWAZuSfoDY"
    "LsiAp9kMg4GWy+StYFV2M4z0ruGm7YFxhD0U2ZKdR0bJXM77WF26AqkrebUbYJ6SMX8QVt7auv3K49rHRDCWj0bVR7VJf/6lp/KO"
    "03o+m4/h66KU7Ka3oRS2rF4f11J+sa9Bel9I5wFyBm9DUjpTTk/JP7FUqSVnMOV2WSpV79JW6PBjbQmsY8QdS7IlF5FL4AQ/LPTY"
    "EYzrclU8tOdALnO2kwX579VcZI0R6OSUWXcPtQuvDMShy7dbq7lS77ckEhNbqgWQb4ekEaXKFUni0zcr9GzLB34RJV5ZhSpUa4Ov"
    "FNyApDyVclJrTcX5G+tbZHeAYyHoavOz/8yNK0ArupiYaIuCjqp+dqveFS7YPCE7O5AOEC4EsQUn8aVylcCK8dKhgkW/Kf8HogCe"
    "1fhL3scnIlLsCInihzWp5lQR3A+Fhm8E42pcB34hhkGcgjYbXNMCG1Q/3ezSGzRToFAPbcTGQ7SMkwYD5hPasZSakeqFIN687T/z"
    "djHxZfUWvgQP7dCm6AUycWZ0R22jf3djUbnsl2v3D1VWu2DsFVZntEMy0GQL065vuxoBfQlt6sQaC4QpJ+lVSjck12IPkwybPTR7"
    "f+aesA5iDbxd8WH1YFcr5bbLeZTTdFbcrG8nl5fJXG/tNNL3fWQ1uMNjcndfOJMN/+bFRxFNvMM/c4h0CgWwfYiG8nA/Dkk5A4KN"
    "3E6BkGiXja1AZAkvDsAfoZC0QOEQnBKVfH9Pzn+lT2B/botBsaM4yWGilsIz/1MY4BzuQ5LxIA+E3vF+AcXjOLppk8ox0M8E+Tz/"
    "rxFlPABq/Tb2P8GFM57lYlniIIdRSb6g/0QhEfpC/U/IDPufOkRxmLDoT/nLeco8eQf35yhHVKMIQo5KBEjTRIRwYGEiipxLCb3X"
    "9iGsObNAME8ZBWjKcswXhiZO+OKZcrJo66EQ2e/nYCKJ9xXW7zP6AdtkrEiG207GdqW+mU/X7oiHPd96XScKGIxnKp2bDXmdFthw"
    "9CfSFj8MJrHdeEsvoXKmV08LFcR66PgvJv6L10YCyqxhtSAPiZXzTP++PNa/L9X+fUFVJIacT2gbxKAA347k6scxrLvAPdAJUbzw"
    "0MHb5RNvl7cj+CQeWbvEXR7KeBhTxkNk/DyyNqBWiWRePJ74knAMzJ099GHzAGnv6QWhav7g9j6jmnd2NeQ74TKDCTSciXDRgJ0M"
    "atBuKSlT7UTSVJxyk+/Q5O92kzQV3KWEp+p3pP8KQea9otuu4w+s99f9Y9LCvQzzNh57/PdRv2zXIV+d3VAQItpj+QkReiwtaR2K"
    "bw7XfZLOlzEsug/Ps0kbFuaIB1j3T2Mkfjiu+4cg2drKOh191H3oFBeVqGNGItt18Qs1Y1gKh/YfGGopM9jo9NU/pzBqBylTcu1W"
    "h8csjOdlu/4WvDhpFv1Vu34SXsIo+TqqJxfeCG5gvIxC+ng8rB/T6UbwhWgfjeEDlbxJKBblPzLB5a+vtcmNWyF6sv7CTBrkGGi6"
    "NjYo74D0C/yNTREW07DxjFqEJRuIXNR/zcjLz8YLZ2Y3Xlozu/HKndbNNWdSN1EbEA0gAQg/N/PbojHutyiAnuyvUwDd2N+gAMrs"
    "b1IABfafUQAd2H9OATS9/4ICaHb/JU0V2tt/RYEWVbhGIa6a6l6nultUOeRE6keTkZiPFvXKXqp1SBTA1CL27sz/BcuC6WzXBfis"
    "+3Ki23UJZGlPYHPWJVTF4tOitOsK8tYtcfrvlnz03P2qmRZVqLw9H9Xgt67gF1L2g8e0JcKGHXtWh6FRY/8ufLv+acMMYLHOyeXn"
    "A0Rq02+omb7JyDT9qhcYd9fO2c8zEFbzCwgnZgzal9it3MBtoZ3OcH9HYszENGs7dTD9z+K0Jg4cgO0vsn9UimxKO90i07U+uaoA"
    "VAMrVSA4P38rwmwu9O1lWUYTFt2TCst/AHOYmwaeA8IOZK9/WO6hoetxU2XQMegO/14X/nYjALu/MVj+E2D3wr6h9LNfm9WyofoM"
    "fVeh0o37hBrFQyGhWcRESMmixkcrEg51/pS/hLSUN4TeoZyolNT+GLEC1IQbmFsG/zGD/wv046u9mwXTpuCW6BI80d+Cf9EzEQvW"
    "e+G+WLDkaP8Jz8NXtA8fs+Z6sj0R/MS9mk6plmgKnHdq3/dRUoYLMRyRom5SmU8wIHatpNWoacXR9uCsXx6s8otT5Re7yi8LqnQy"
    "LEjXLX5lNBeBQ7GDPL/gIZcYcj4Nzl7hIsM1hNvn3P8cBu/wcFXfMWwuhodUv1QgTYWRwg7nU1YxDiXRrb5JMgDWyZXNDDubYA4k"
    "U9EQmVSttAABzjT3v/U5Q2PpM+x/p5DqfLlFf1ut10EKFD2bBHRVhhNHR/Kqv1CWRPJHFf041c8CqTpYJAMqxQUNq1XfATIT8qyv"
    "v+os4sBWua6Gr6tNKT7iSvKmXxG9E1SJP2+xmabcQuMYE9PaB19LZzLi6cLJqLI1ZbM3fWXG1hqbngGGbKTRsS49H9DEwybERBax"
    "WKqWrV/qHl802WR5OZxI7aEqj6ti0C+bai3vr1p1R5gLdHsOnfTPsDsv15xuNmJ5ESMMPDHFHuM58aWWSFULXHLDbQ3JygSwvTho"
    "0wugRGr7AmRRSMIsNkInM5Coisig1fBD2rRbIqReYPW0UqTQ6ecJVgmLLmOVZTbX2wcW9FufeiNuTcIVrjLptUKsy+JVYD7RNLhj"
    "VXgyckAsbvVLBDiF6+pjlWuvCwsLREaT5QRgZGyLRZijEEYUioJcRVGY3VWxQQWg0F3OWEaJ+JmyMQbVyiTn6Bs8F5CZBbOvuxOL"
    "A0h0pDK5a4dd07sdyy6zfGQBnhZOz8RVC488jlKt2YxHffMGB+VxelwMDhLyhQNlEsGN93wjsSHUDyFR8SlsmBy+epSQD370nhgJ"
    "kSbBF4EkViKVWAtoP0lbeKW0BjvIK5zd7pQm4IS6ZnNGs9jMS1pI/aUvZCFKnyLLh4A5ZdIUpxiMxiFZob9v9HyFkm9sf/0RAy6l"
    "Yjot2M8Khn/EIs9kEjxqOakzmbg+eHSN8KcoVAkxw2hJwkJklxlsDZ/Z5zj4IxZPhp9ZbR5d/xzT9bHwDrq/f7W1+HKyJHmIp1uS"
    "Xb0yZ4CsJF/QQ4ViqHXd6Xu0THLFrEp2jDaa49o2UPz25WUs2yD31MKdwcMq4AFqw5s3W3bAdd1vdKfkQsTq3FRLNwvTXuJRcbtB"
    "vfapH9wfhMiv0g+6Li2I6TsLojCoxbJCPTVuFYK5NzWpkS7uWPPBl6HaTmKMFhO/uvv4JdXKbcv5DCuZHbX4yr6tFB1Nq6bVhFjO"
    "EhvIaT1lIugpOUWOxEMziy3x3v+Wqi0nddrZnIhx5KNj26OpOZq3xrrWN2GYzHH6PO9ISAzDtfZjp6ZBVXhMMIRto0Vs9c+OkKJ4"
    "Eiixrqpz80gRNGj54FlGC9TkSuQHaryQqeZjrJyBQ3sGk7REY4IEqE+S33pkrQUSXP2JktzvMFh2LJW59sbmYdN4YguMc1UdempS"
    "Dxk5i4bzCF2bZKwbFK04b1bqjStiRYgc2KPs9x2VBeSVpqXS1WiGVvJZ1Bb9Nm2gsmOh8ElCdE6Esrswo3hjEAWfguc64/47phv3"
    "KtY/sOm2eQ+Q83V9h51YXtPIWZMbKeqwGoSDGClJUWgWn/wWrtwISUBuZdn1o0QYcAs2Hkwk8+9QfwIrw+FmXNLDolqLKFBkQQD7"
    "sV4HaCc9ooOrT/u8STaBDuCIYaTAfkf4U5KvGspUj/QVfSr4kIpL0CQHfsaGj1TCLKVli5KEW9ySQs5FyOJwfyIN3A3eZMlTh/86"
    "IqFM+GuD/oZoZ1cZNhUvUB0nCjiP8w1kx/lWKBObOHZwE8pVca3N6WRy3RYLnJqx0YL5bOWPIHzUo6VgrSQNyj8REFVcJbIQQiKX"
    "jing5eU9OgtOnJ5cuba+tIOaaxEozLCMS4VjqbwkK/BQ9OgxXaCMLDfYKrK5WthiHb9Fe2XTjSVP8CYKzFChZAtHvzgS8tlaQTst"
    "9xQFLIvs9N6YdPQsq9V/4FnIspUExsOxakvYQ7NjGpKWDRZCnNj0TI2dJJjE8M2rTNy2stHEkPQ4KeKgLthdjF/nQpORlfZjNi8c"
    "AELiMV49s/MXJOYw4RnvREay2a6h8KsF6w/sh/ZIELEJb24T/YEhICcIYEhJvFdkgUwX4FidP5P5PT4NqUTweDORp0xC7HjNGqJF"
    "X9VP6K+0YZ4knL1Afox0m0yA9HqiBpYaFtPQED3wdYNguHL1ewvSfKcOT4qlsvYYntlZf98ATjKcaYFWo2xwF6nnLz+h5wt+fSKm"
    "ND58PIXqiJNsPBPSpfqllWep4h1DRDaUHGtqi7Fi95MUa6TcRFpNkRFOarGahlZJeBxtC510yU55mB9DjJOFKK//RJLK76VRmkLS"
    "HbuZw04YaqFsZeVPnBI22mCqbDuX8qttinDOXWcXMtBPSoX0PKGNBFCdk0WkPHhSLgIDOYOS3INa8B2fpHZeAQs+dokdiY0xI5NL"
    "OFMVOJZXgdj8wfcqpxxH786cIDRjPnz7COkU8enrM9TOzXnyrTOk4sUXceYwUuCQBU47zQeWgs49KM73GZGcok9McuaG5EwtklPm"
    "UJMoSU5atgrJmVokJz/VK0GSJ6UjX/6bYwEMJp6UNMhZ5Wo8J9lSx1VuqW1urkA8qH4jwyklkPlNjh1RAFHCVpJtKpZWFK3X36gI"
    "jEqH6RUMCrHqM1ZmZR8uoS3P2uXEZnqwjNiARFApUWfVqRMdg/zmg7s189/FmCn/TZ/mi7mYCD5KBgtDiPb4XJ4o9oJyClM07Rky"
    "H/6CDHpaHs/Gs2A+PWdE1Y6Y8s6sWF+Wcl8YS9LxXUyPY0oxgT6Ex6HCio6UhT+K9EsBUx8zOAqwSslv+k7FDEwNWUF1fuwH6End"
    "njhyZVuJja0dsltJK+RO+CDinaEj+qBvlD7BmQ5hnJj1NneEXqTQ08TPR8jZqt8T4aJe6U6SRLJSnaSHa6NiSYKX/GdPqnPym50I"
    "QVyTA+9JbpFDH65l2rFR+uxNpNFloaAZjeA5IepBPq2b345LDvXoL9npgVsUUAD86iPN2UnlTymQTAqhu1JD9KPSEP08rpHfO/4T"
    "sfyADNJzbE99ih6R7mOlgZEyySdCZHFPhGACWgZoVCNhZU/qnLL8co0kl/kP+aAfq2ptvdhdSy+Wa5ZhqlsFqXYZpvrzbMAjI6lm"
    "OWdCkVVIMteEDDP/ULPYHOTZRqq51qQ2d404mZ9ZSFho8+5YKr57SsVXzIkQZJZNiRu+JuRdRS7u902IHYfmhKzrQmXaQSmg9UGf"
    "Ff/Yx9cpO6slE5SKaDuFwEznNN4aTRQWchor4v/3OBhNzk7jc/92GvweV0D6NcVBZaZi6Rj5hOAmvK+jC7dTuqzqK9dTb4bPj336"
    "dEE3ZXvvxlsAmlJ33VQJiinFyN77FXuQIllxwyh1n0WorfiMWYtZ+pakrzn+AzdUgeGdq6LhGnD0z4yIs2+JN587efkc/jiv3P+6"
    "ZksW2nfkoKsldP2PlTgtF3CfJZyRk1NTkyEPt6X2DW3vKo/P2muqdo1o6IpstW+lfK5ac6ufV4H/iQbfsgC9eGTC+CuvHr55tPGt"
    "1yhfvvGYSbEeNrlYRR9ej+YBPXjz0Legi1blYrv6c7oF/7YGBGBxWxAaCf9qE3T6fyvU5YVLaiwvK/ot5WWlbpLuz9wk4gromdtg"
    "ZN8GYj4WQXEb/HY1+H0U8BqIKyfBVg1RkNMer/9tylc2rFc36uqC5jtY3XN8oTmw2C5PTBgwpBq/FZ4Ff6cVIklwdCASI6VtVxn5"
    "rneiiqB26cMwJxTClDEyEtBZIMttGdXoK7dnMHa0ySaMLF3OOc9GqjtEZibEgRBCTsQYVlQAzPFKlTjpl52tmBt7hrlx+w1v1xm5"
    "81aWnnKYnIFVmrCpeH9+Dx9O9ztsgTDUzfldsk8Ar+ELhYyhXqEM2mJGExgp7ZGmXVe88FCfMowx00RQJ5N+kn6qL/6/oSNsDvGN"
    "spgZBXtZxbSrxc++cLwRnf0F2z2lzfySkWo7eso+ywosrgtR6XqnJOxXEMn79D4U+evsL7skXgfiLYrt19jdg2tsJhuGp2BcB2XJ"
    "TEFOr0mUegFvjkIJQVjRpUOywvwoXIfQOLc9l2w89+Qtv27t+Otc+5Y8u8jPyTUVfkg44I/evM8EdIp9k1XhPTr4bcpDJEtGGAHp"
    "iNMpEEE6EKT8r9Q+HA4D+RlzOQypflJJqTPk4Ep1CvXNNU5NuXbC961nXykzcEunQVvjEmy/k5Fl6wNWuZJgX8Wo1/Uk+CvEI0DS"
    "vAT51FDEOI0skRvAX9oBQ4TF+Sz9NunnyKg5yQiB+2FECYvp59vJkiXfPWc7mdq6kzYi1FM8eShJZvQosDA7OeP8iUp/pibb2aJU"
    "epXWOgSgEe5GAcBanrDatu4Jf3xCd7XN7zAd+a7jvIN1FEyCTikbnqNnkft7+tnUUOkhNdOOtIaK/RHaWwnWg0OLNWgp9soWNj0B"
    "epTp107mahN3wRGVHWp0RY+6XAzbm9Ie6I/fFZ3pVjrTrXZGDT5DXdIWBU9RaLrBPYViMAx8ZZUpQ5LsIDf4THTuOfmojQHPlZFd"
    "kMwEH63HrFmuRzzDW3RFOaUHtnSfdJLBYhrT+7W8R0YBiBCyOCIEEUZ6S4li0+BT6N8GUWdeVsvI3kBGsmT/IRoKL1aGJemuafCb"
    "fRyNou2tfNqu+9PgMJ7LwlJayMPqmHNZHtPrrOaV+sD8aCj0NdD1dbfrj2sRL1TerepYuqq+D2tcOnrNEG2cVG0mPai6/K8rhS5W"
    "fMZaO0vzc4q+1rhtxd9p8MQBux/7Qr/yvfzd7SPLH06WDxSVTu0uKM3SafCX0zWpRzoNCif7Qo1wKT42DU5H/6rNp7+vcf33FGgt"
    "Ne1pEE+EAxGDMvo3wdIRXjv5lVLMiD8MjrZHysLyaKWufRqw8Nioc0RnXKGFkO7xrzoTA3+uggnD5p3gynUWcaXMMS8v7xjzUVfB"
    "jj80nzsBHE5M/KHn7yhXMUeCa/2N4nf8K/Cm4QNAguVJMFFwaW3ryDDER4xKTRsj/1aJXEFAZ+zwv0cW//toJu1b0x30Arc8QBiB"
    "rMCoJ/GcSpkTe5oBMKxMRi7FJs9H4FNijEf0OHfLJtItFSGIfdjaVnRVAHyTVOHt2Wl6bvBPulSm9/cjjwfYN68v/e1+m2Nc363b"
    "I/dpYyRBungqlzo//nR7cZe0MhgG2AOcvt3mXvEm8G/Nit2QxYlbj6PQyK20/I1VVsHnHg9beDVqN6YCPb6FOwB/iuRb8T58BPjk"
    "7wQVNsowqPBgJnKm636jOs0LFodaPsK2FxW7HJRhMMeGmejSIA9vgqk6A20IUUBW+iq4tWMwaLHPjho7/mSlLqCiPxWbbaSeU24Q"
    "dPXxrtAd8eBWwkkE+tzjboqqhlSVgL/YvFzVkarqCkG3qhtUdUR93fGnmHEvFbIrR8EU44OFbZzwq+Coc9W5Cr6XDRyeycoKn90r"
    "pOwEw85OZ4dSdjzvSqaAuJusXnW8I4pH3ZPVVRV/tTrpeEOKxwG9UvGUQS5hEAzv781x5gjLpYPYyWlHVS2rmh1ZBj9EuDPVlQwm"
    "DfDUMa1HTO+YrXfjZrnBdB357KpWnd7eNpap5+mtHowsCY/RAxIeyGZ7W5naQh4jLZ/BHqI8lpEMJlMtZwDRVFhnQuC47x0HQ5Fw"
    "dxz0pwwUB0FvysNs2H3BLp26fXAES0aL3KWPKu7SaacfB+Mpo1rH/HEMfLsHaHkHecKxf8x7SYsrDTBrSB8ROVsV/msM0DnHAytq"
    "HzSNB3d7IqTTOXYUPvLVJ/a8cEc7k9jdoLoYc2Yeae4GgHqDh6Vb0DW8Gw/oobqnXqm9xfgcUpHryQPWH8WtSu/ba+4lXzUE4+Jb"
    "GlHil3F/SNvOzGpnscURcq0y9awcC5FXXRff0Ne0ip9DUECPCO9LdIjyXwaLmI8dB/GsSolXyxA39MESytRJtZBkQuptdanE3vhA"
    "fC23WTifL7VF7UnBUzUjJCUhVS0CVrVYUEw9A1wSx6BPJRwJd8R+xf11SZ8Lym1fBsGCfiwvfyWNlWtWIMAdBeWBPhnW+CmbGKRh"
    "APPh/oCe6Xv+JT3ODwwucsmAPZk0Lv3oQWTk0kJGBniMv96+ZCH94LqNXt2wJbJrc+mqREaGkCGZbrOyR+m1M/FLM94THaqwzql7"
    "PdO9vupelcPuGKx5sON9q+M9dLyvezY7IbCTerZf7m+56+jyTvHoSMhG1gPBBIdZ1y4tvsxBUrW2nRoE1c+Z+nRJcjIURVZLDC6a"
    "GETUmPwCO4WEq9jdGRn1WtI2vGCGj229cd9jtpYp86VOPoWlykzCYLRETufNvH8vLZHqOf9ocGxkSivPRawxL5ArLYYYCVuels3O"
    "ic1lUdMEA/iWqREwBjBPxvoehfKO4pqUzDw1boyIe+og8l1dsMseZQRoC82s9syshgDUyTbYDpgwElgjZqtIyuyJRZt+iDlrk7+o"
    "hZnV7KqcJEalbGzMMiPovEaz9JCYSzYT4PVqGjz9Z/7PdPvpwL+h8AROodfu/znZ39/ffTqwpLknRi+rYSljSYFUcB7JKb2HfuDp"
    "AnzRq6n/X//xX+b7Bu+gtlDm19xy4ZcGqB57iBtZYsH0suIvZ3P9mc3YPUmUa8APksl8UPUFeTLnS9wVHeUrOwOpF48JuzECuNJd"
    "qBnc4kTtY/ZHrkNtlbVH/Itqm78P5GgKn6NiIwhjIpkSG8YDNyl1Zq4qyLaJlsaD/KOpKtIlxf1FhewEVex6oorhXQA+OiOnhIxT"
    "mY91G/DMM4F/YlDTZVhcOWXcJGWZ5XpCDtS3F6gNXxN5W2TJdcScY/Dih2xSqCk8zu3geb29n5nV32GhXzMBDccWDj9U2OD4l9h5"
    "mPDpqaCXaU9etpg7a7DY/sjJGDs9mtgcS4+tBCZC7Y89/D59Utfc2zUykGpXAUnWKdmOVmZ189VV6UqObu8ndQGZ6k+2dWgJGw9a"
    "Cng9SWYCKuKxhOswgwpLo3mwJK0f0ouBLcRffUZQftxaQth6w3B9Ux6XOK5C3ZJtK6J3Ui6b+yRC23W3HI/e0a6bV3X4xhCGRVJh"
    "vybG/lczbmwEw8ZWR/m3t2dbG9RndT5poZF7Vuqelapnd7JTa0bYKtXzLTuLc7iyMlvQmTk/V38VwU88Evk7KV6XxMXDPpee1Ff+"
    "KvyrXMfSg1shYk9NXm0MWaT8lekUfmOQBfamOlq9OsiUS5PyKzoIS0Mcb87Je9v54NlOei7eOrUHGNuZhyUqLDVCIElOnBlMLhUV"
    "SiJBal2ZEmJqN6vWVeukSPcx34SCi8PDL0W/tE/jjsxmtBjYYpjTv8VeA9nRrqVbTNXiIqARQMxc+kYTHBsVfG6CZClNhTe09z9t"
    "0Kz4GV9rFvrgXm8bG/bt1o3tjp5d0bud3nBvM3b+UZCStrmeS1PiTiKNbdvz0VdKX3tdFuRsVTuZe5udlcW5L37EPVoWeMy2sDMB"
    "F8tiZUVl08XNu7xUFBuSVKz/MQrQnSHA4jsOEa/ibRkMS9Pdm8L1g8FORiXNSYeanTEtaZXnYan9dDj4V07YptzeBynvueRQWl/9"
    "nI5wsUQ9BrDSCA4hmKrOBwsezhWTmg1kDYHPQ1xjdQzY7SMBy1gLWObS8aXtefnv9C59OP98p1j7wazTaVTRm+9aeXlKfXkHWE+7"
    "hER9bbzDC+zXxkdb4fNqYmFnH/UyY+cPq4hZ6zk5MvyOXEQFfEdt7GhZm0DuV6VAnBVkVYm5nkpsgK3022N2vPRqeEBPcpWMDWPN"
    "O6HFyj3maCdCgrY6grWXfo8M4LC5FmEJjuiWjjGyh6UXZp/1sBJnut1l9whQPLSQESg5ZyHBJizpfJhp9nk2Izmb73Q8OycwZ2jy"
    "6MwuzbmkfA7XlZ2SjAPIRXmLGvOf7yjIR2uzqE56bRGpVp46cyJNvE/YzfZ313n3W9YDPlGCCdsIkZGgE+3ByPIAxkgc1bLmczHL"
    "o2spTHoufYfAyolxofA9VkYNoSYJBOWXjtGxOxHXGYyHk6lO2zO50uMgWWxQnNhRDTAyJLmpX+Fnzrikr+NE4ZMnlisQZMR4pAHP"
    "lRZotLDfOAj965IPrTYenorJmc1hFUVBQD4nf0dvpbHrTwkNSHh+Aibkf1JWT1MYQ/8ElKFu5nhPyr4WxVkOyH0efIIuiwq/TajO"
    "iCq0NAA/6YOaQmg85YxwmKTCn+xwSY1HEia/JT+gn1IJJDfWyT9R7uFyyuGEqEHekUChrgQt6fVWZEi9FXbBvQHnXsq3V7Ka/N9w"
    "nQc9lWUqlqEOG5sCEpXDR2TmJ6v4Q6Pe2jKV3Zdo6D6niYhXIoHMiTyxlWRd2O9Y4zEyTmzl0vHU4cbi+Wj5a/a9fBoahBrb9y0w"
    "FMwkJnZ1Ncc1yjN8rldrUXxHF/4EFIqWMEWmEggIz64qnC6Of7s4XogvCbvg/p/yNyVbm/606jT0sG/fvEnaeCbVYugPtnyplKsY"
    "t67v7r3fO9nbrfuWOxBWOxTTRqbH2UYL9CCID6utrZP2mo4NhEZXX3i9ITVaedbti+Ko4vuIcCcpY/SsbeMJxoCF0QQWun2l+3RA"
    "a/rAy4a0/qFdc1B37fFhMiOaSVBQqaWg7bFE0JI0b6ydV6bGsxlj8URDEClkd2/jZ5vkhbCbgeG5xSN+OV9liW2lPu7iXhsnmF7/"
    "+gleOT+lM/FkWXHAHdwZb9uorIQxSQnwoRGOlvNbck7WNk7tZj5vnNZLZ+c8vEMkLgIkfdEYH7EF9Mlyw9cg65Q9uNnzpBfMyHVN"
    "a12Mh5lExVNN2fwpkA1N3/MFKXccZ+WmqiynFmE2KW0CV/NdAr6LiKQJZS3bOFg5cZ1VxwLVwVU4kHxxvy4PJE2BJ1z2PN7uj6uZ"
    "WVN1rI0MWNxS43Z9AWWzYVM2whKBLMZ1G1frSqiRaruIjNkE9p0eaTs9E3a2QBZzfWmZgWe5IRz7CBfYLNkWGN6t9AfPtouxuYmx"
    "MYQLPyXgd5n1bhFeIk6eyGS2Lh808h3PdfwZzS/jZ1L1dueUgS98kUog6KfigNtrS6IPYiy2y3vmTlfODXG11VmLmvYZ4t1d9Ui/"
    "0XpBq9rWi2S16v9dzoZiJgk2xp2AVC5nRz9EpQ/wkpYsrhKAlWR3WFXM5EmVDqbwdRFtcztGeM9u0XYMZSOqn10jCTiLpGo832Pr"
    "LoBy8B23Z91lJvl3voan+q6ZCgxyajBIVnSbPuKLxlyIvxcWqRMxJ73vm5NjmSmxVZjnjJdIAxkXLHgi+RbqU1auXMG3qjtj7ZWn"
    "YIoFRGcLkfjNF4RzS2SL/PkS211fiRYXGcOoDoIjXV1sjmpeCEb3J0qFpzyOhFZ5oHmmmXoSSSip6Ch5ym2pARmCCm7TnyCDSzy7"
    "vpjevVxzL5KrXhnZ+stN4dJ4Sc9iJcMrIfo8zzmM5FOYEkCX9l+0XXSNREoDLgYsbLTEk/+ZWEVp3+a8vi2XFZqe5ZBURYraXX3F"
    "tSvT/AYBmUbdhwLESn1Wb0c2prhjG+ZqXsRQqNSLhG1/MQ5vSafCKvFHv2IgH+IvYk+Keq4gP6IxKgixqCt/aONZk3N/aONZV+JE"
    "TGyB7lLXvBQ5T21ChEXz3kQPfBIsKyQjdiFXLRf1Uemh0vy0qpnQfCk4OWRVPI5Cmbb6ZBuEDzQ2NC0loiWVEPTFUDBkrgA00VCV"
    "lv5HTdmYskJmTpeWZa58OEe4smVz/CuNTl1Bck/07WprQlMtp3adOn+Fu96Jsb+lb2ff9o2WQcDHMnVjNakdKlkVenbvQ9F7f0dX"
    "MNFy/RPFqtxuTII0a1xhFghVQmZfyQQGNE9tpCcNmgQ33uI7mmaEPM+Vg3Efo82LcrsvcrEVr0K/iJFEIhvqbU8MMTVxqIkgONav"
    "Zcf2q9ixLnHcfPJE5EDur7jccZCOCb+bcE9g2nBHjEG0Dr46wzQAcbG8/C1HtoMR7wTfkoYYheieKinQVjNTj9ZjGRv7iYXYpOAD"
    "8u1IvnJj3MzxaCwmjDVvOLcbRYtc/swi64W5vz87f3DF+2o8/vEjI3pBrZ6UVqvI/nc311idQHMbTMwb6/IybZu6eU6dmCdWT3cM"
    "2xv33UR1o9JYx61Zb6+J5g5J4nKid5mkME9zRWNd0YYRm82XcGrBhkHDV2bDCJ6QiJJ9kdLWv2mbkrxqD3acM39N20JceOJeGDRx"
    "O+iTvjRQnK7U7wUA+/39If2YKcIymWZ84bzRaSsSYHTxE8moCgHU3G3zZAgUz0zzlb2AV+4CXs0voDrngnAVQA3rSc1VKtVrd1Vd"
    "u6tH1o66SFBm2wCytjYOai2GydhblBELoSHelVgLX0zMMZo3y7CjluFKLMOVt3ig5pAJMT1egasHVmBqn0gzKTv2TO+4M70zP9ND"
    "3GikcHKlXNyGtCtosqnejluvnuyd6mTvPDzZqoUdOZc83Ks2f6pGu9wot1hZgZ8p3auUludjEOy450PN2AC1mcU5VouzIxZnx3tw"
    "bvqqIbM+E1rchetza06IommOpXFS8XMdTPzLgOSN9wUKZKTVLreuFNf5krnOArt4fbnd2A+uUZLbbyOssSCq/yCg3XftX51dnsuj"
    "cqBd2V4b5OE62Jdk3wz4xfXy8sECFIPQumvCtOLGAQZySdJ6cv6Pg4P2QGNQByTGhz7t0zySsOBVxWZvKWpK0dYehVHVMfXtWveN"
    "McrKoK8DgmdyKLYkH/Xoeq5H11aPrpFwbezO2e0Kew5Bzl2qNrkfTFEzMupm902zqGXfTJOOv1ZudvftHXrZ5k8xfftznd23OruP"
    "hH0jnUY1zqmAvtN3Lq3KO29WmU2LIq7CZQY31jk+dt7GKkTjszVBWl0Fx4IEovtLLlI1a8szb2eD4HjxnvYPsBtS8dBmlnDpAKav"
    "0ojm3Mrw09v8ndzmB0K4VO70dz+10989vtPfzS3VO2up3vn0X+50MYa/uccfGPkB73UzHv/A3e4/cQB/Zrs/2Lra9ot7EDkAYn7n"
    "H7g7/8Ds/L/T78U7P4mcrY/Ph/f+jdn7P0ASEFLS+BclfZgBsIJVlWbx/H8Z5ZCMPEUmEaI4gL7XwBFdGSg8g78UOeULOkrmEEzG"
    "F+BeYJh6Emmek8bAn++xhcsNg4nm8mnftIN/G8k1ECTXox0T/ZF48KCC19r940r0mWV/tiJmEOi6Z9bqKYqjSmVqAuRKbkenuX8T"
    "xTcMzO1PVLvGXuSqD8SK28p+mPmJXO2Bxx9iYeF++UFiMJgjBt3MLuUXzBODYm0m7to8SvvZS8JvEIKFUl0XxFismNljJCdqnJ8q"
    "g0EPNAYtjvHgIQxaQVyDXxGcdbBqcwlWUei/R44QY4fJDsOpUMsFJsriKV2w00rFIEsfmxwon2Na4HvQobpuhFH5IgDbj4wXvOtz"
    "CO/OhwnJTAm67bN8+k8K8ftrWHnN/ULelBCLDDKvJdJqmfQ9TJQMSedr4zChx40LGSHcMlqCAJ8zxRBXkqO2EgHJmeg7gx945PMe"
    "PRIWyym/um47kfckT2uundxNwtQ8kCgrW1CEmbalFDG1lAssQ+lSwOwzCTqICZIew+mphh5rYaYnFkJR+o1MPPQqUSN9TTYT0RuE"
    "/xAeId2sVUP3k9Th/drzTBP2K5koiDx+bbiTMm9Q+lBvS5yPHnUpmleUll/dSKQMpb3FV58R6IkLeSPsG2eQwR2PAL5v7G631aWB"
    "IknBSENgXhJ4f+6Wlf32nffUbqkufoTo5WW3nJfdObXshojXirRp3AprW+eJZmSLN1a8EqORlFWPRETCP34ik8k8p1UP8v+esq97"
    "631ImJu/kyuHHdNRr2hm67JFRbPKpc7L9qH9Bc+oZB/X3dVOjb5TW2XDVqpUYEv7gbfefYwTmyepIzj1p5RYERpov5MAfXB3CXAr"
    "/EBVnyd5rd+GhbS7J54lk3A+roBfFTxb3kkRBhFpTbEqyVto5kf9PjnUbld81fwuBUtolFYPsVp2f4UL+/ThMejwXP/loTMx1cHQ"
    "cjvpcmB4r+SA7jkMCIuQrQHwObXVRYTKDDvKinjoJBkRDtiVKd9dYlKImLqEY8S2fKZUR9ZiqZdVKT1r6J15ay41xWEjqUbZ7y8w"
    "BiPPUK4ETebOj3jGDtK2fNCunJuURP1kWexcPiLGEjxVbK24b06lqpZOZS5sTT9Uu30qTQsGJCeOxk/q7hJzdihJDrxRLm+2Xm2u"
    "b66x1IenJjEVh5UkzLTkDZ81v7zHo6hMBmg4CUUnLJcDE1fy2O7E3N1mX0yYITtvyQpfGrTxkQk0dxTvuNXNWmqqQuqVZIG1ycqm"
    "DovtJuAR7zmGEnrfkW8FDpnNVzZV0NqCEKSTa5iQTZt2HMRirTJfOW5QiiOqZ26R1BRJ5UVBsdA4sQ5s/siBnYM2sTqRefVE5vpE"
    "+i58U0w+kvGvHm9F6W/PTTb6Hql9Wy1mozp/JNU7yj2eAgALucVkbkUz8gDvdokeyMXQ9DklA0t66aupkkHI9pJgTy3ocq87Xdl5"
    "2lX6qT0Oeu1MJPQQ2+ViffdOM/u1DyMY9n4N8V3tLJmtZ81E2UJ/bh577VC1WC0edD1G3mM9OOrPmMx7qR0BMQGgHAGGJYYSBrFS"
    "qhqR2Tna4FME9NZnfDJfHhH1OQL+6Q6HO2Kdmak4KWt8SELnkITzhyRcdEg8ZaEJ1pf8oyBUFphgzQI9K9nexEBbOkPvboMjXbUk"
    "LG5tiQrvbhzcCh7b1IexBiOGg3hHp7y20b6VIl63SsTr+bNnGy/uIdEmcqxVWxwFi9rcdhps3yKbWBHV3Fj6crT7I1pYb9MWhydN"
    "Mzt6zsUCudJ298HzTVSfqONKTUmIoaKCs/C8PRL4INRTBeSYLli30f9g3fy+vqB6QR8mPqAp67X1Jpn62X0wUnYW+aIKbRR6/pia"
    "dEFUYH8iaiTKjqzjWD3yAYznLDrUMwlcSYwcLfYNG4q66lunJOj6yfzBm2+oDykx3ZR9WRvhd1xEJL6OwSfidCXynpaS7GTLLpVL"
    "Epse6VrFtYkef8Y9mvkSf+aQKzI6tm7Uy4kjQJXqvaFDkvSyVb1I4C01djlT2y5nKuxyqmWn6UuWrNUzSaJidu4lzkXyGBf8VYu1"
    "OhJxWkAwCH8R+zlp9lymRHbvwx3dTa5CRypkcPAPtrL6/px01otNozZiCSj9Fjqyzd8bR7lQlrnJhZrHZepTg5El4KvMgtReCVte"
    "LTg/Chg5qria8Qj1g4QzO+f+/Omg/S0TxhXrda9igTFiA02QG7ZU5YjUJLk/qwb5LBYJSU3Wk08DqhV9mn1FZ2WXbV3TnYJ1iSjt"
    "K4ZFf49smuxXFmTC9B3lWp1F2rBE5GVqdFxK2ZTgPnakG56GM1mlLWt1wXTRja5XEhlWZ6QTQdZGW7NW812ipGYltd5JHY5eaomA"
    "Sslh9yAwsmeRfUFpCYL6pXFnJmxBKGFL63Op7hlHg4qHq9t9RRJ6jsgrKMjrKEw+5L0ot8wIciEjEL2gRkfb8k5+K04V7QEZpY0f"
    "zqR8qTRWJIVnNZffnSdZj7Y1aiJcGTNqRmJ0uirdCRngvhQPqNv+GbPNNa3WGDqypZCi3foztjV7/iQ3CDDhk+VXB+Qvga0p/wH9"
    "WJSWDpzFQHQxiJIzhpJUxUd3YxwQnF8IdP4WPyJb6h/C6jCcegroNJa/t/L3lE3j5jn9PYaauf9+SvaKtSB3pBXUNWNnvWVv9yeh"
    "9qs37xHPtXtsfHFWbCCT8B87sCvJgV1pObBbIL8bdY0hDdiioIYxwphH6FcOhJTXdXB4GSUvF3+keZGB8fdXvWCUbti0vT8lV0UN"
    "MuKBWUPrQjOf7gEzh+vPtoJ4jh9GT5kxNI9o7scPd83q0F+mMXl/o0k6CFae31FJMDZ8w7EgNeS3WHzRYOEseTrXv7WFl0XaldZE"
    "o+A4Z2PWSqiERmplPEp1xjtn9gQ3whBp+pMHLT6/m6BFMyoevF6AorowSIrat/QrOYYYqyUelwqtvHEU2FQBTYVFpjiC8/M9F0CL"
    "ZlDgLgI2P9yntuyLctrG7dJxo7MXdZSqRfQA27RFy0A5/bl5HFd5amZOxzarysytjBY013cV9V3wOAz6+ncmeKYXxbptc8e2iZLv"
    "dqgC4kK3LWL3wvKJS+vk0232XbGhyodmhw6RoKE/EUMZaOKnqDfpRrlWABxHjK+ZccfkANKQv7GNvCUOuZgp/FTykQS/wVeciplV"
    "a0BmiUoXx3YxQ8WTygOLK9ERcuvSSIwkRHuGEAV5ypCJSc/DcpmtEPY9Y9kH+Lokx+8kuRnyfLbhb4gDPkx178EamrAPh2jn24/s"
    "JPNhE6HocaXUtp21DSjkq9aEIz9Ja4se9f/tPep0NXkVgngfg92Qe209EWOAfsUu7/tEK/RnPQzB4ikZw0cUgns+XSOqast6Qh93"
    "UF69Qsiuu3xnqV4ulNfQTZn8Etuj67u7VJaYSa0Om2CKLIIpIoIpVvSSGVfM44oXUVCRp9hh1dcDIp3EkTyrdB2d60n04dwyyvC/"
    "60ia1vzEHEbiUM7jr+YElfNsKRxQNQE8T1EjhndBuRV9Mr5tTQ5JN4OLiEWN/8aixs4yGjawtdKxt3BxYwkaz2I/t2b1C+kbWe+g"
    "jsZrQWxenmsQy+RpMSBEKK+sVsJEe8xPj25vE18Og6CMgOtlt/Fb3zJq//9y9+bdcWTXneD//hREuszOEIJgJhYSzGQyD/daWCSL"
    "S1WxIBhKZkYCQQYikpEBAiggfWrxUcsz9nHbcktjS233aqu997GnW22rW99FVEnWX/4K87v3bfdFRIJQSd0zZ2wVkRHx4sVb77vr"
    "7xKjBEGF0gyFjEzwMB1MpjsZswjHxzGgYR33cFii/8T5I8hRxQuZWAAEEyBkpXkp/LD8nYTkSI27pGzGL+edc6sUZQQKt4J0zy8o"
    "9wElMrYGAIH4YQPBRcjuyvoqHY+iM5AbNQYgIn7ofPfU+c5+QERqWtxkTYC2NxUA09P2o9B/kRlK9ZwMi2QE7JkbVpzqyyIda3oU"
    "LPKHwvaYKt8n6AhSORegJVsUEQq8Qx9Y4O2xD8x3xoOO8t6RMuhY2nzFd9g8zS0QQASpzZ7LXDhZKFRCX8t8CxohamabSjvoOmvJ"
    "YcoJMNrhOZlg4KqIPrrrPnZG4LaJGDCKRmwG1Y0pdyAzR6cyEIaG8jiDY4lKda7nYWUzwxodatqnTaWmnt5bB2LRTxkYo0JeI7H/"
    "b+Zu9i1CxxEpG6NQJRzsUOo/OIpkhwhxhqUcBgjJnf1yl7Mr3zMsnV7X7olc2zXlKXunMtmEhWG79bO89AVCWxSyIpFCPQZE9PxR"
    "E07nFUMIL5uppQCUsNZfHRjl9jG9oqlP7tL4stO7VP6M4nL1I16VvcpL3XLanUlUYhjLPDkTapxDekKFpwkE5TykBxQofFTTfmpR"
    "TNmCjfvIqfobe74G9/c8ThwDub5yqXVh7UK4TiCnomQx9EpiTJiul4tFk3KxVeS38cukNWVWy5+bWDVBnXgQOKggyk9MAc+CzKXK"
    "AWmmRSppn9YvOBnee88BQvlm8OmkTFV7xYKx3un0UUzwFX+uOlRMvFQxaKK0J0+H3jGfT+Qxz+sLeqTS+kotf+SvIYP04+Jn5SqC"
    "+9JGexMZd5Htj9xS/IWxgc9uhvIISf53NUXNxesbFJdHH2zAcrvfxOGDY5F4MzSTwuUd/1sw/0sQX+4QYO6NEQ7sPTYNiRLt0LpI"
    "+Y2SM3fjQI7P7e5tWgtkZlq9AmzhDlYym03U+Lwdi3SqXe+KUsrSoRqx4xyGWSDrFKFfNBeLMZucjireO/B9N0YmgYuRBXMjeRUl"
    "kYsSNrmrkpYlHEyIXRlOiAC5xOxFT7hMCXcBRTBvYaa7h6lOWUUxXRNm4XLp3PBWXYPB6P4irWUrmmtwIgTQuOwvYQxGymYYW+1e"
    "7O4H/CCtk15CqygIDKuUlUqqwx525GZGQ0fSiy/cEvxEIoRaJWMOwiwwaYl8LzQn6GoNRGLdz/QNJauGWmRNyu5niT08FAdnl+DM"
    "zmci55PxlWkyw9rJlLPJo255SjfQAtB2Gql0WZpS8B3he2SOibxHKsiW9YIzyplirvOQz21w+nkrGwpPx4kw/TlfnS/tpcNJV7Fc"
    "waQZ0LHOXhoCeP66MQc/jPhSP1RXmhtTF2/tTjh36stIAV6a2+kUmZIJ5FwWvjM4BDasd4vwz/RPw6+aq7H+pfaJ+n0jerq3rXw2"
    "zY0xMj4aP051zyVUNR/ZYzz/h9lePjSFHh6mw5sHCoTtIfGUpuUj/kHw4HhlK57ejfYfRHRmQubOsXln4aODE8fMwekKpuFuhfDx"
    "wVE+pXCQzOSIq6r1iN3fqx1x+b3THvlgnGj5wIl13sFfma/abnn1MEdUN/tzXzWsll0Jfkm1gaRIVXOwhyceyzO5ssojpTaOX3/h"
    "EtDBLxzDFZZ1EkLdSRiSvzxBLaqR09JZmNfLafdq5LS8KqeZvSRBnquiKvlGWxjTimiqRlE16OpeaR9Oh9V9WIMoXbMBVLVit5by"
    "u0U9SNbMa8BNoeUSq/duyK5HxKGFddVDbjUj4FMA8Z1ZPS2oXylTUr3zsGm4K6021GbhEq5UixCIsAubgcWfYl3EqXVGOX97VhaN"
    "Ci21HWmFUOipiaxVKdHLJg4hNHkaMxz9QmN2staLyhYVrVcx06SyMmM0OpivlwingTt8EY/jKEeu9nF80BUQYQUBHDKWYUH4g4xb"
    "6KAMAx+HcBHf7zU6jUVkXHjQWCTp/SGwuJFNghwV0sVe403c9V5BExbpFYMyfecA5W0lebn4Ih7Y1VVWy8xOPgxunXwY5JO55LwY"
    "1pLz6aSOhEaTCkFOJ5ZsJhNJ5rZis+nfGLuNK6ZKdxUmquu5Ir4/x352+nMzZDFxqhXjXRS8dnurBmBrh6rCWtmMCXnNJn4yrt+6"
    "t8d6bWaTk2fu4//vzdxHp5y5j35JM2cNx/0Kye986Vn96P/NWXWuHTup1chwBhPtlaWQ7JC9WjlppoEOUnIPnVcH4RdHAXlsyKTJ"
    "fE2+HI5rcODoztk5E0rxCphdwW4PHKlSmBno6BZRGpiKPB/6wp6n9xT8iEYEHuN0iKdIX5cSQl71NGZEPB+IeBr03yP5lXyIeHtE"
    "KZ8fyIlRWoXGXFGtQusQWN5KtDgc9x6n7OHRjY23KbmJmwQrzdi5F1KwUY8jOCiRjQxS0Hp3Fu0Q2MC/IbyZNj5QWU9+ae0kd7B2"
    "+L+uvbcyLHXtpe9zvPMaW6jGOh3DYxJn80DnFFoO0wXnXur8NW0DuSXVBhJWnmkgS8MiU8GedEOCRC/Rzh3kurFxwKc12yPsaqS3"
    "QpqvQnvRSg+JOWWaOVdPILUGQY7c8BycHLKjI8mS8v4yr/YXDnMegONj+kWOUh3pRDWa+JwbdC4JwNTZJCuA70uWmliGbBv1CCIB"
    "EGIYk4qiB9h3YI9egyjm0MNzv8ppSJDKvVyrcfuMvQ/4hR1eLQTYlqocQxVGQ42qwBQ010bcUTc6nmNV3huDmfOwYNPyCgIn/Iti"
    "5Sc/F1Y+eico4Y09RwltN0OX48fM6QdxkoCYRzhQNa6vD504t2BTqfBMhY/vPrx66+bWqet9XXlVvZsOLM9xvFRDepqpKRWWYlTf"
    "yaqRLzIvGEfM9yi+a6pO37KBnHEgyXGaoxK7JrWWXMonruHEFDVrOa5dy64YL9s4COY2iT4PweNGlGOc1L1bSEzEIxaKtkjLpz4T"
    "Y6I6c+oV8zivdlmpjTdPpBVYpZOrkiBRum7S+bysRR5Nlk4uCJV+alK9hSe8449HXYlmEL6+jeVq5hZsKqKvWzZ33SZmNrR4x4Fa"
    "hTo0XjdPohM34lFN81wwi9YUiX1xU8eNO1t9g5LpcVgFQOz3diEPhi4HvMkQYABZC50UICbXoq/9CsvRZ7YpHw/Y8nT7DFoORv7M"
    "1xZjNH46hZp6EVnScMUPNNOmxWh4IykONA3Va2QX24aVsxxi+kZcSiVYfl9ZqTlSsN/XBjZVkboUdX2Quf5j5yHhFoJlWRuQmjSm"
    "qofFycm1iplW516zycA+gBM5oEG9E1jf6xBkqMMktEdlQVzFuTbtThUqvRLa8EdEFKn4B22mMDpn5WthA6wt6yGa+IRy6z0hjXj4"
    "Bnm2hbrXADYXcIUntMJmo2F2oIYs8MQLdKbcjxEz8fDaL8R2qSpXgZOgZtV2w7R6ZmwxjoAbObiMABx7e+M6q+38vXHip2xiFp8m"
    "NfesIQG/iKMAj97cKHbiKdS7e8XSYIQsabjSwMWZOnMR2kM3q00yay08so8e8vLNzOmRIdvgjCCDxITdq+RDmWDLXQfskB9nfeQ9"
    "4uZeO9D7V7e9mzMwLTtIaVc/duQi6OBESl72jdC9QSwwbFLYIVhlieo7yXRbno5QSVWpTmMXeu5Lb7H7jnZQ9VDUVSyKhk33jz+F"
    "n65FZxeEou91lO3WJjwToBk6p6YNAq5PneUl03SaKYbk74vwQEQwXrCiIfpJ5mIa+b5fpONeQbxKaF3d2nDHvrhsrs/2zq0tr7fW"
    "QgOU0OYVWob66qvH7YuEWa32apvHlgURiBtkW2tzpkxj3sZzDRP+oAITfo8xu8mOLcAX7kXSpUwlNLDff2dMnJb2yQs6D6ccv8SF"
    "SnmDbnnjqBJ3knbdMlBgqyzy8ZTXE4WluwgMFuywyeD8ILBLFt6P+iVUhTIKgxnQ5dbaipkgJGgBqIwSTDkjPSFwQYf5DplAzTsY"
    "rFD3nm2VuvcyGZLXKelqr83EhQcjXM+LLYyGODbBIXqqD7HZCiYUiFvruRRytUX7On6qvUZrgACl4nBnohm9XHU0IpSoQmceUGpl"
    "jmUhQYThcQgbKlVY8CJIyky8inw2WbbCBQsSkwTGTyn247YMLIDuQ8jGML16O4cQe2HRzjlxFGO0q2+b/WqnyKp13NREBINNPkmv"
    "bbSAYpiUJ2zBn7Co2ngItXFNC/GEdwo+46VAyTHoYlQYvsGm7OBNbuF0lAeE7ZkiHfrVsNL19zLRdgFcW5Kv/eaogFKDIRafHH/C"
    "pwUvBYrQ24lHsBs0VAKx1CQhCcrqScZEuKMta0M6We5nWaJ4L+eGYtwEXzSzafiCohkjONnYEJUFGNFdnpXAuVw50X/JfueY8rOY"
    "4UoF4EzPVRGe0Mzo9c2sCZbyWq72TvcXG4u8tnedwv9UrkMZLTY7XpNjURuIBmipXrkeQ4U0SUvUMcyjJ/whPQ8uRZWbgvDYfJYS"
    "PkplXOAM73Z/rrWXHR1dRgaX9tqyRCqSi1nvvQ8olasvBlt+jqTglHQ15mwoKmdD/r/ybMjnnw1F/dlwrXw2cPdMX+GT8jElZDAh"
    "6SqtjOlcKrRImj5tq1QP4Yidp4jqvZM1TfXoOyo0/lT+IZT1RG3wICqF1XYzrfIYaDSOzCgeECxU1Kk1RlKtYdis/ojUGSOM1qhu"
    "HlEXT+BIM8JjVD1XZTExgtO4VmOQnUa/0J2I8q9TK9UqGrKlU5UHq0twIvnxMUVOjbAHoGRD8inMC2D+HI7KbiUCJdPi/C4J+cRi"
    "ZDSTw3K5UFe/iz/D42OXFPH4+A3gzdUNldLv0OIY00KpVBmEiG56AxEZd/a41AAf30VSdcxOv/m6gZuvmsler5o5oaTfgexEhUx2"
    "WoVMdpJCRlT3OsVJWlackCP7l345LO3BXiUUDBgzodmY5Mo91XgZdnMCJyPvDX6xVpAuXjtE+ERCI5pViQW2cWqQSlMJt9ofdGDk"
    "U8/CgWv7CJu5xJDsCgoz9CmMmY+hpDAmILE/JAozRJeHtRRmqCjMUFOYgxMoTBeoJPpTB1+exAT/eynMRJMASWGGmsKEFeoS1lKX"
    "rkL8KVMiUf3hXApzUE9hDojCHNZQmJGkMCOmMIdoMKxEbVCZ8WsGTw33aYatWnIunanOYYXQWEMYtTU8RRNPQ2+8SudQnbraxJ4V"
    "b51iacpX2y1iqOcQirrBI3iOkhh09uyud5PnmDTtP0f7fvGPcE9OQTsP62jnoaCdQ7Le/v9oSBQhNyJz5rHFAogm89EsNKuvFZMe"
    "igqDL3AWNnDRmZHGwFLvq+1MnoCaQ44pmkkeHg8OXCiMiUG3e7eYqzNe8CL4OSRKa4iES6gQ/i2Xn/UNxkvPUz8pF1DLmauHCo2N"
    "rGkdzb0PVJmyX6mywYget2qEpW3PT90poe2Jp62wfZVVvHS3coPTtuo1SkZ4/ROAzup1c2rS6CtgJR9DW8z1gzqtJSUXDJFCMBFS"
    "zDLitYSGz/aROvUk8zOkKinWJUlV6iObJ7UlXBZuiwSmP5fkLdKNvE6vUbizn7Nt16zhkBNHgtnNSCU96EmhtRZ2ZaEN3wKAjrLW"
    "Jhz0m5yB28mJ7eVLRq9bh95ilEmkIGdV64smr6J2YDEbzWZCrtZU4V6VvLoE/nJPZtd0wft9q43pRxJPqW90Iusd88spRNwtZVns"
    "NDOpGaI1PzZwczEpGbROMDYaFozvEd3pGMVQaF7uIPXhAnxH24Ewc5N3jlPMtMiFR2rJ4GUS93YpmiUPjStrRLj37Amjb8ROlyfU"
    "erFFYors5o7Nr9K0Yh0W1e39JCP1fD4kLkrlB0mqdn43DwSaJ+bBglraqVTBR9SVAatVODKTcDnEmGZmQBOrPGUwPpEGZDh3gN1E"
    "GZ/ihWbG4+3grRI1aarq3B/83B/8YZiK3Il6OeSkTk2I6wH123tKG/0WgzQm3uXZ9uqF9VbrAo6dgXPLwatESMmZ4REpZTMxhy6v"
    "n5jPXP4082lnEec2qVHl2ovq5pdwGMzW5anuCGKTeVqyEwhPJsLlgMMal1ZLFnpL2UN9/42ibnHlM6u2MnMNTabpZpgrxbWe7Jcx"
    "3Y/qZxt5t53qlUEZdOhQUD+CHt4g47KJmXax1k05/3A+F1ot5M50wAJiPmrhrnIRheoH+aa0uef2MCW0W94NZu+n1azZwm8pTSqB"
    "7S5M9D3CZw6rZz/bHnmT+0eHSCkSuSyWtf0TlgO9yYUTHtk1Ap8zOYvjtN8UasW1i5htuCnYSITlZbLG6f6Q4YMO+rozxHE1tlPS"
    "bqg3rUdiEkNi8hMHXywvdMVMgN64gN2tbFy51OLX7VuzWpFepTIjWTCfTGe1ZDpWiXGF+cEMuBlBjd9M8ZASWpBh0jSAi06zTO45"
    "4pKLT8mAHSguNV8abU+txhnaFYyJy6KNeBA1lWRJ01Emch5njK4Kqizpg2JC3gfLPtAtehnZOH2LipmdPZdpyMvVTtJb1tiVCvzy"
    "Au6syzsXVjUs5vK6+oE1p35A5a4fQSrQzxBKon4hiboutt6+ZMoRuon6ubJ88YIuqczUqgDbq3RVF5bbq7r02vLq8vq6+RgnfDXf"
    "Y0W//iQrmvQr6yvr6xda5p0LFy9eXG7rl1ZW1tZWV1f0WxcutlsoSiOx4g0FWrV+sXUJncQYXVhfXVlbXbtQwvlMgGEI3B4ilNO9"
    "KSeC0LkIsqDfImBuFW9Nf3gpK96VnYntFaz3jDeScKhqzt7DFApjqPresBmUt3W7tK0tvIzEv+w3/T1c3uC9jzxPCfL4Uo6eD6hp"
    "vdTsejpMBCMeqizo3uoOwi12QOW4YKQJLx8MKVzngT27icCf0P5+IH8X4TWSauJR+ID+Zi+jfJxk++GDQjkzM2XNBTF1ki+WmofI"
    "8O6eA9bxElP4uPNeNhSXlILSsliATA8IIaoxIlVAMnr1Bk/yyr8Gqrk/yEdTCi1kWdPGDtpLFM4VenOLYwIRTA6JK4GVjv68SzQ2"
    "mYEQL4nqNJ3UNWiM/KVqlcwWU6WUz3yJ6usV+gdV3JPS+8vXm3kFQGpIBwPVQ5TR+DA4bp/YByk/5RB54Nt3tn287B0zDkJQJoux"
    "IhZc5rH8IwugGnkYssJvp15MOnuWFwbFtDnblQWADeoe+liukY/lqqIyq1iuLHpZTHCV26cWzTUqo7nKG7YC4UEUlZFc7UJlD2+D"
    "5Hq21+ZsTyQM5h5LF9SxHaq/+nBI1MnQQLN5bTV4zAvLGasUDN3CpWrpCT8hseUZ8ldAX/cYcbiwEgh5ljsGMbEfMFRK057EvRIW"
    "Ht8JdopUwuTfT2AxgaDdjadma9jmc+Rt7Ue6ib+McIq/rj/OMykxCb2cbBXaXwSX3aPPIgUYN7WlxZRSa4sMWiqg3SK1ve6RcvTn"
    "hJDq6C+dO3XT6FxWymojZco98lh7KfcLPy8dYVC5YYUqod9LJRy5IPV+SiQ/DVTAaCdaNxCSG4Z0qAjKuVlkTITZi3rLVfJprijR"
    "ugzA7JEMzMeYZP7Io2ZO7iAgBsNwuk0r1nrkFqNbmPV1ipr8hTt3oh5bVBG9GVORFWGlA/UfjifSqnlsSudNgkrzmLgOefgrWO+z"
    "Z9nuLx+vdt4euICFarY8v65WxxwA7IO7ZbSCSdlYp51sXyDtGWi/l40rKN8w+0Z/Y6XDzGpZN2U5V8MjV90t+4rKubPlbDuok1zs"
    "OhOrrW9Vfp26WqKeXeGhcGPSM9lRgkD1Pa9jl1THysuc2XR5sjGzbrppj96u7AhjsFaGSKiNkjILkKgjXmRT0NhlinqWmo450vjj"
    "cg8qLtuw5CudkvMYQKZNY2e+C50OR3w2CV9k4fNJuD/pPpv0/JA3h6FtTvTCI8XGGXWNgNx12kCc7YMJbTQOO2qKdF4C4IcKL3BK"
    "yKJEDQr/CC94G1eP8MKdwOoAL2oP8KJ8gMsbejq7yveUz++ifH6bJ5KaIBTvRSZ9wmfd5/7I+dFEFQdCWhMy4IrNJD72v/GCpZ5o"
    "WlPogz9OJ3tFA5LNQaZkklz9yklmByK8OLem0OkMuayKX01CHRGhDi3G21VP8sqTcl1EU+CuOaDaXtovv6x+2RyBNgglS68nMaVT"
    "qbHd5uZpJTAFgcN8/xGY3ueZiqhky1TXpOLDtI8oDDhhj8ScXM3hsEyjjCDvwya53iS1NzdGmzoEEC+Oepwq8xAqETVl0MKiAFef"
    "UfWDYFCuJSPVW8FgYUfker+RbSI6Rvtu0VpujAYpgJeyvWlyCJ/4t1JQ7jcfvXtHO0g1DONtrqd7kwnB8bMAh3wWo5ijqD8Y5KlK"
    "4emVepNJLEaq9HywV2S3kBJjSiM4qhmQPhBXmzRVrCmKOSeq0u0phYxOeM2jmhuYqJxGQ6WK6S/hd1g70uSVMSCM6AW90wZ6iMtj"
    "TDUpyqJHd6FmeOE8hSrr7tcMu5uqYTCsm6oBCpKnBP5U543u6pmjJ3aEyEChRqYgEz2yTKnZ7Z0wu32CyO4PEY65U+wmei9BrT/o"
    "D0r3hiYmmHTmQ0YC86cDfgEd/pZdKn3jDLMgUruKezqlK7ffrwsZXuEm88tZaPXrqmn7w23O0ofDPEsSlN9qNqbqN+kvYmXVHppB"
    "rlmHlEyrqAyIXj2hpowEW17y5BwFvn8EqPR+HVWmEywvFXV2yjenFplgAYgomvRGVgTXNFgbZDoqGCVORLYJ5Qdsj8m0Jq94U2tM"
    "UiFrWfbFsgQdnymVtHiI8YT3QDRqdIpyC/Ky/FfUtSAvS3u5RZsgKZcbUdMk9dtrV8c3NgiD7fWoFrVNaA7sPc3dW9khpNQRufI5"
    "SAPTNWspExJhYTI8TY8TwcGF+fE8O5V6NPbvJU5nkAgrHG95+vwv9GnxxXkfsnFE8j3ChpPaY0JuFigWBycpgAzX8IF2UnZyitX1"
    "6r9rHZ1izSRX4r8XtZbW6JY7XgamVcNnXo+4esuJts0DKeDcSqAfLZe0rKrvLULZk5Cq6J2I/r1P/w6aImHndeMCQbmvtPdO+WGl"
    "tOanPTO9WXDGPP9GTiHXjih05tr0odi7YaUcuMM0ha0nKPviQNUqtv2geYAx0NpXUhC/0NGE5cFZ62zRvOlYvFKuKAVWpVwrK5gE"
    "NIj65H0uY1tC45XPLvyvdcx3gRi5zmtUcUAvifcXLrgcLq47St1WymvFY03Rh3LiTZds/JfPNuvlnG9cTzfJ1rTxPN+EnSnqOZ0J"
    "C22GSx7FgyTbbnRw/gwH6TDC+QM2la6SDI+JmxQENR7nyO3V4NVtPE3VRYRDdcTVUFxq+b2XQNLKdMnB3ijOlDoLVoducvntqUk0"
    "lCDR0Fbz7elGslmqQAUmc/0cXFxp2O62rh4JmrZNC0EynvvvhHMaOIqIYE+5MLRY20m160qceDEksA+uJ04hCsSVqowwAU3Bfk4i"
    "nsYVPdofTN8Fwx9PgLO0sABrub6YnVCZkyberv2wYvnjwKgzzRHAbF5MTGRc5fQM/x6DpetmtczToGeZpz4U4miF5oQ0+wqj/Bze"
    "BwUWYCj6KG9678HDg0FfNty3wgH4a/E9zZghZqT0QfBlv7RvUl34bJU7YwbYcGfZfO4MY14vaL6Xkzn9Q54mcnurn0ZVamvYrF80"
    "amNNWLzr1MqJ8RxJMPckQZhwS7FYucA595g67cee2DyC6PulftKBQEphrTd07sBQxbYVxaRz/vz+/v7S/spSlm+fb1+6dOn8AfHs"
    "KjHAhxS8HJyidL9gaWeYx5MCEkFE7u2Mta+zFDZBm142iCDHRnDoNS6r8lcuf/W8/tXQWdJ3YWhTqhSd9psvArvCkG16KhZ19XNF"
    "CMtWh4rN2FRYeR6EqsVqqtDZjFBp7DbuZ/YnViOzex+TgTTjHz11jcOsU6n67kNGswUMpCLaERPtPHymDiao0RlBUhwtEWWhNVbw"
    "3n6m4WPm0/RI0nTeFPmXo+vVd78EbYeKq1RJlb7XNPJUND4SNL5aRx2dr/mSpfWstEms4kgS38jbwGbPlvul93V08mGQi8Mgmatq"
    "mv9175jQbX55Upud3T9XR0hCUSvq/IiVvoEUEGUiGVtQ7MFGvMk2Yi1x9j/CxoNQ2ol/fsHfCsVvqzp0JVWJXuxfTqLp+q2iyKDk"
    "AEBMrhoiXrInCz9TYn58KjE/fo2YH59CnxQHfdvD+CSxv2OLXR0wItuQ3CznHzcRHzfk+LnQnn/cRHzc1K/WXNk6FqykCb+eqwWG"
    "+Oke4i4a/JDPzAmw/jScS1C/vh3tE6uZzekKmSPWSM57pDnwy1DzO7kJzX9ftqha2i8nDtp5+tQTNaalsUW3CxoXOdDV89kNb869"
    "tfPvpcpW9IoDTM1t00SKO5jNytqV1EgepTO6PiJ4jmB5oaPAIqtizr46TUp6duI3LbSvw2qxirNTCjQsa/nyV1gvzWgDmS/QlJqk"
    "z0H20iOuRC8JFSkNXBQnzwVS9eQsjMwJ2jch2jUjKf2U7I6lITkVm3lC5bO4hsM6Q8Yzn8XCUvVZrECzBY+wvmhoGDlKj4Wch3ze"
    "5Cv740dNiiOrWiFf531fce6vWimVjIvl9aEUqI3j4oIXRxA8pvwgHDthB+PS+tqFFkcdWBtX3OOFIbjTfM53I5mQfaGSvLW9rtZh"
    "JWUdvifwAsqBGTUVEeh1rMZdzR13wu8dT3ENfoDw5uqq6aHe6pz283UcIUe2q36VXGPZrRDQqr7F3baEfONMWoSU3dHNSPKQNufO"
    "rou5UIRI2RN148nXUbikCpWQtBH3dyIN5oofKwBugoMfOz8LwaNW6BCKnMDY8s2aprE2+h4HoPAyb86381f0QjD26+puD5olg39N"
    "6Yun1sYpQ7jaYXULzbfzi7eV+bwSZ5P1hH9baHzyA7aiQ8fOR6Olzzs0mC0fQsLVd5JLWdZjr58w87xJPPcC8zUQjswDe/DERl+i"
    "lDOa+sEPpJYuwjqDeExIwOy4p729tXL5Ag+G81iyAQrViBgN+GLiC4yjYKkBJTwdU6rGXT2uopbEvvOP+YLDKNV+5LJpmdRum1Zm"
    "2kXItFUXqmuuH1pSaX9WOiYr8Rbl1ej1yp/UWEWjZ1o7ytnQXHfLvXcQ22TIOFLpIAzejhK2dWibkb3V5axkO1G7ouJqcrzs4uek"
    "/5/y6LTLbwj44CtPp16MLhYucVhu9RpiqH2oXd4CKGj5DMFGyAKR0JWVtuXqihLgSTFvDxTeHlCtaAXGKdW8JFxTHT4QRYi65Y6r"
    "NKrSDXVwLH+F+n6uzhWWB4Sa5yLWfr4B6noeuH1WV2gzVcnHMOMkhMrxNnRYVLZ81rEljXtuZvlUby4pK6K64fv7mnGzBr9679+h"
    "yifnxe4U0i1XOYz2eWl1lCcV2l45c6ruQEPloV4fWRK+7igtW0zpEA0It9iGHb6IznrzpJvkG+AuVOoIOuVzaNmel+Lemrw3K7sV"
    "XtDWLYnpq9OqzbWBzTdT0UmjLHWR5lBMmwEufI7uXDxmrzWVradky6q3XlXqJJYy4sPtNLXb7m8N5rPFJwWOzmV4K/iBlawnlBGe"
    "uMSZBeD6EsMD5sIkR+C2uic+d3RaPuckxzde6XPXkxVUxXpiN7gioYjhm4zf9oEH1Ao9TwWoFfc6BHV5TRsnbHbBqQTLYosbS5AL"
    "jv0xce8ecAhhzBY60aQClSWrm/bSN84pfkJJl+E3s+isXEttDdzHx3sejuN7B9bV4V7WuwEy0HtKks37BGPNt7V2AIWZRjU45YLq"
    "29GU7nRIsSKLAEV/JG/eTEczJRFBr4t8MjQovmgosAvfj6P94+N9xLtk+zYlJCElmNqorLxWyX5ykqxyUsxdVwBDEFWPyCoMFfFO"
    "lnMAvrKjmlv3xmOK8+JYOVJvKKBYc6WecjpFJ9iCYJufOr1dIbwyzkQzBZpAzj7A3BzSPyNcjfHfBAzdrnYLYQ1yt+s8Kw+6E5L/"
    "j491HNLEfgbXKxyjni1CjKJS8IfJ55QCStcihOqJFMRXSEe/2Js4kV6rrGEJP8BtYUywPOwuMtpPegdd00xKO0teGTrWgRFYCYEC"
    "BvjFRTKfq3BoMB50N6a7BIhIp8WQ7vKHZBSS2QlKTzEBGg0+uUQ4kCmrBmb4OvIFkpPQuTaUn/xXs2dqyQ14jQ1nJn+QOhNoCHWB"
    "FhdoeQW4Q28hYJ1nOBqRgYJgoc1KekDLh/J332A6gH3dveYYe1DK3rXQ+ag3SwcbDP1K7HFe+4GIT79GZg3jSCLqRe6RazYVNiHm"
    "eBkkrUhFiB417uYlfw24cXgO5oRT6UFZ3u0dlvjsfXFHHRk7ngJrr7czD6ik6YE9MfgTEbb+XYH6dDcI94PuTjk3QS1Uzd5MNH6F"
    "Hdqf9+bKxd3ncp23+8+lcRTK8o73/BLwMpZGmt5oyxTdkqa1SoGSJk2rIPWZZYTrkn62pD5coaQdihZfZ1qc2qDm8HqgHCMcQxiJ"
    "ICazckxpWkAqiuWavWkO5MPe472QKXt4KPLu5mXfIMHcK5ndiL/9fKmcxzsvZVwl0kibGNDvRBGanNjkrMpHY8LsEpN2umt/aRBa"
    "TmZqoGs/VCBRcUBRmVypRl1WPtHCe2wS2+Mp9dvvAzyXG596jcf276Ve44tK4+mYUQrKbmHbDpSZmUn+qZvIx7hs4tuZdHDTh335"
    "+xIHpkanCy0tYE/9lYQ7s7pM1X1KE9QRCadFW+7OSZGanhBGdJfiVQIXX8+yQFlaj0pYAsblX0NvO3IhvsRVRGdS0jWG9gLGX3fx"
    "cSYubh6Ii6cHm9woXychAD9MM8tqjKhOLxLVhvH78Bemn+UPlpUnbrQfTkT6xMhFQZifK+7nqvDYYzTzyGMCTht5SF/U9/wgLBF9"
    "yJqy00QgdiMdgLFGwoH6ecH9bK+bRmjHtrLDnOhdYKIyKBBybvjljIP2bX0Oz9cNuljLW1kZvx4fM8j1GOVcxZn4q6/vWSHW+4Xg"
    "KuBpQYnf1JHDZAUmiuq9ZqmKJsV/uFo437H3TsFosKwskTEvUaD0QzpWO8v4bOLjy2SrQrJiY6+zCLrNVJrwXLRMriJlmpEDD7FW"
    "IppyO1z+FFs+o/a5G+2PvuRo142pPwqn7sFHr+lB7XNmuZ/rzbqberLNlg19VNGlRUVbe92ERXmRPc53WeZzvplaR/ubNEdIdbUb"
    "F7di2N6RkakMrcnS3JxyzYQS7JgE2cZI6x0HNwEOEU85G72xfKp5eU4ew7tp13TZ9jF8TmpnjECCX44I76bkfPQ8Uh0UyaW8NR7J"
    "bSJZIgTdlW8EneelWyK4y4+rW+/8/E25jRNfbjdugWT0zp6lItTjAzL/Bx1cUqXzWgHZ34wajVExj5/k1dOqG1BZW5nhXrWMNxG3"
    "m5Hyqp9nYiAeyrEqjsUKKD+OZLA0O8VGA8NSxaxV3GYzh824ERNdjs+uBsxVUWKHLAjruSrbs25ZRlDt1uuNTBvV/HF5CRCzZsXz"
    "ks9Nqqyy1VsDLhbl4NHaeq3+YsA8M3VrMKcDy+1O/X3oRm0+Dqh0MPY3IwJnrdd+umlHWeSsKNdpuDJ7X5xU7+xJrqvEY6eCpS+z"
    "Et0qc1j0RHyIx40gscoHB2yBzfKbgK1ySYZslOEbfkoVOD8UnHol55ApTr1CRneVZCXhjIces536KO+WB/TUVy7EpNXNLxfGAw4J"
    "f00zio1804q0wN4glDOoRLKuZnoGTvjVxG/gET9svIFYgYqqS+cTCId+mbqd7L+x+nO8MUOsluGm0PPnc31DSC+KMyJWGN3+KaQc"
    "yQRIQXfo6MBQsrGBCwdh/lKt/BGvfEr3Dvj4mXK+99QNy+trqzwZqTVDuoCjm4QHH3nhRSKp18RXUDqrJJ37zJ3VCSknkr5Jqj64"
    "T9IJrAKrShMJERQI+pZth3Iqphtme9/V6knLnt6FvKVeW5OvnVB85hGzcjPgXeTSE8BURSTORPOWpPuaTpz4to0MR37qmpyB1I0x"
    "Jb6kkNATms+6y1WG3pC8VWICJ+szkGBLCRuV96gTY6+pVFxQQVboUZUKhWZhMgFnVCLlHMamPXXqNvIB+b7SnRS+tMaB7faIM3uG"
    "8NEd4ODRUXl8FeuITFCJ7PLQUAmoIvVojTnmEnpG/FlsI9LW97ZMwknQGZ/obfm2LOXcKXnQcRtehgmQ7ie0fwyZ8Z0Mt7NmBePD"
    "Or+9GFUeGjc5Bdyf+E6vS8LntXvCs54MjtCY5LEGZThwXoRw3RHlgKdNXoQExS1vc9hA1bGw5v244lfYqStkvb03NpFRjL4JFY0K"
    "sjnlFrwwhxjwynuts90yZQvz9kE19w7TB6fOPnXLVmpbJvd3cUKIF++NA/IqKYHrzv+4x4N6Hy6haviNckigJj6RrKQcC5vU8y6J"
    "ONbi6ZtsgEdU1AJMBUlNxKW4V1sfeIVsyGboQA8RMzgl5gqDOe7NHTtrVPZYsJFiwbApdY9vUsRuhWizVfiII8brWxjKteS6TMG/"
    "C2O2XyuHRSJAUJvCAGPiNseO9aCHk9613lgq4zWh2IWm/6C3q+dh91SHIM6sVaDZ79adLuCyp035TCn7d8V54ayCh69ntRE1twsx"
    "ytTHewLYa+Gh5r7LPqeHmvsuW4cPT+a+1aom5N3SXlor96eyNnbr3fGO3ttrTgIH4jE7sE4TB4YJ2oWq+yDocMnZuDe2DIxiH8dq"
    "CcCgZmxTRvPGV2PrRznuTRSxgG3JEZRRnzcSnzQ2DS55hhuPdk/X6j2hmJ0psrIewmk8xaDhT4zRy4tBWjTgc7+kH/fUU2iFBt6n"
    "h7gq+eJyK7KedY2vIBfYT8LN3tSvVNwD9bb96NZItI88608gizOjk5lYwBZv7GjYRMsFtR31YVkpdeOkL5kPqS9hspeXyXKpf0ND"
    "OqmF3MZ9Vs1TWR8aZuKrF8lSOamBhpEGS43uNqnVsU7KOlZxQ1SAqwlo8Fhz7PRRo28tPyrrXk1Jfsmix/j4QzXnUpXotku2Ju8l"
    "IcfxtZVHFT9PAgRUrsyUwwrvkAoiS0M8n0pomk1aqtyYJiAZSZScqjBk+KzcE+eM2V2kY7WcM42bZpLD3ALkrqwY6BtWlndZ80dp"
    "C7reea6PVmV0z+fKdgNdC2tAmU092WTXdia7YXlJD+GH4Zo5S88SqqVLoYybuHFRwq/Z+Hw6iJ6SxcA9fDqRCko11r67vTyb1Dhe"
    "C4l8qQXP+LZqA9O2yk1qr2TOuV6wpy5SNxiIGyH6IejJHuaDOe/fRFKYXpFoNv+mOrQSOMTR6U4paBZG+sxNRMMztHloPUMz0eCs"
    "HuP4zT3gG3Zshh8nLWc4GRDcxM/Vno7tV66B48F4xuS5bEG1u9cIvjABaC9xGrMPaB3oDLa+NL1+kRIwSph6/ckEnwSCuXpT5IVm"
    "lU/ZlK+23DVpuKeKnUbFKQNoH5aLncq+T5phCNFrYZnDMDZej6Uw9YOeQMkXGMws9uKu5oZqam9sk4+51rpfFjedrb/0BEAANSlU"
    "sNmrOsBTeAcEMwMJ4Am0ds0+pYwcsR9grp0IsqrlO5MecIWBT/ROGjsb6ryRFM06fovB9uaipsDsqUrPVAQ+I6V2YmnanBbQTiB5"
    "M5lkfHNgEbQP45cL9hq6QC/i5tlFplmDQrA0zYecdRh/e3xVFgA9uUcOy3KngiaY1p7+asOMys4wI8+oPu6NyqC+4GC8IkD+EU6P"
    "7GSlRhWC3ITYIP8QNh4d5rQtOxcaP9TXe3zQJjUzx0qktymvhz5Udst+ILtawaecEa4Jl7KZRvmwaJYCIa/qH1JU/UNEas3XUqya"
    "zxu6Zcip1AP//E1488QmEEU8FQV0SUit7AOCuBraAR7qAS7ouH49jaxaOOpy5bks9eK7tTS01ApKnjGbuXzW9mW5JkzhuNTkNUvA"
    "XvNixl8p3UwF23LCDA/8GbaZTI4GNTM8qJlhTgt00Ht3UOwsIVsd8qQm5STiNyCZUNtg/E6G9RnGB2n5/jV6A1bzcbwdPoET5Uut"
    "sDTOGfuElf2C/smmvcOiidiEHbp6quCvAGKLi52Ywk+G9I+5rV/P6OZT5L453wrf0i4lT9j1741MXe3po2HKd6f66nZCX8wJHHSg"
    "7hwm5Ov5klABXGpzKFCMc8iTsxf6pFDpHJItDr6Mhwl+so7FbY9R4bmTaMXJk7MgH/scG9Xfh3f1ftS5fyBSk1iW5WWio9XwYzSm"
    "PJYvFSr87VBHVuG38qtdAiQ4Y15ELkk4kKAOGWibjhDKBt9pi6xLAjoNK2StdTnLtfLOGwdLBdfXoMm7lzNUN0xOcPtAPwIV3PUy"
    "CnTM3UvSYKpHFGUXHxMeGUfdgV9JCa13n9ryXqRi/Qtl/n2i+umnQME00mgurrVa4R5cUF9SJk+ZWTjybR5DnR6DicD9XZfzLO/d"
    "ISBm1TyMeKcVGDeIVuD0XdEeQWb49RiVl7l3P4+zPIZGwSXhhZLm7Lm8pgx7lR0p+iq/QHu2HRhHm1b/6kHzyZ6XDiDoXBtX7oUP"
    "D5oCm5TG+EKgRoXDliyguCG5Y4rJs3ERRe+tgW9DB/ThuJSBoujdT+ozMRS9vXFZyEJhSI+3IFaGVyd+Y2c1Q5aWx7YQB8nVifUK"
    "dDsvpC6WIheWL+q8n5UpJxUV+BtSFsr7HIYtHateuyRKUNj52RXstBzVRgeTODd5Jo7TANQt4XWsxh0rQTukP+k+QeS7FnjvTMB0"
    "NV9SQ8BD8L5PaX0b+iTX+VsFD0MAh4EzdC58eGAYNmc9v09DBdu58gQgPIEnFIzyZmL9B2OQViKp1pmy1+o0X0oKm/Z2InWAKLd6"
    "fZQss9HqacZKa+X43GRknl46YGTYwCxfNStF72mu2kw5Ugq1p3lfsq45LAwXciHQT21sKOvEVXuFyLrAo01i5+2DJuO32TEOTQNj"
    "3cDYNjA2DYxdA0/dQmsWHcdpPN2JRh9k+fMebXpzQwVL5rQ8Pf6lUw6qIQqpofie0qceRziEStILDYhuBmVSW2m1lldW4Qmuvesh"
    "EQ9pJZzjmLF267KGIODl2lLx+qo+PYZ+9pMQSe3yQMEQ02lFHpHgAcyarZQ/a2H0lwpEqmV7xZuDdAST1q2s+bTwXA9UZ6yMOpvT"
    "w9VSDylsbxnhRtQ/getMaiw+sihAjrJanGt3W5fzrtF3rLTPbZMbBFxk2pcvZ+RvQLbF7IpKaZCRRq33G/FMZf+BlZsDDimbWLO9"
    "3LqS9/FvZ3WdfuHfDjLN8M0W/b6kCuBPZyVawU/820FaGi6MPyhxofWVJwfN/Dz9CqhezAQhO592lPLXjNJazQKplz5WkIiQ2EBN"
    "lMTSLVFTkLl+iQx3fOdW3iL2wIxzB05pNuJJeIhNTZtEQkly23uh09UTsVnmBfyY+kW+k86SNFD+yK4pBcUiHT22cbr4FXUeR4wJ"
    "S86GyWET1UjFGuhB5JRqqTUV2HAKSnHk1DIl5UAhMVrJFwpKiKmTvU7pAcN6OhE50SWvLGXn1cqfhWdpM8a2szkDAaWgnALt5cxI"
    "gCZY1fcBoW44C2bgJDLQtcJST6HKVlqztFYTnpY14anUhOsmtbpOGpilZVW3lROk38nMvCoWV+Gg5VPamsg9iD87cVimOcfMCQiy"
    "hGLKi5nPVwYwYaoAgpB2zZQqgsC+bCAIGImNYpP4BPpILhiJJyyRou/zeAfiEbpqDWmiqjOPiaRjYpcJpy691Lsme406f4iFXTZq"
    "dT6Zujqai1hDYswGTAwDA28///BMq4dnwYdn3UFjN693btUdquWTLA0F8QlLfXUjORhKcsEsTVuJyPrLJLKiZhChw6Mn2PCai69n"
    "3MUUvc9S0dTtyalJMsAygOJrxTTpT6t2DFIhKWEx3DZbz3ugpTrKH2xd0puutbd7JJvK8tR6INdJpto1mGJPjyCUZlMbsf1RM5sK"
    "6qRp41FpNrT04A9/y7Kv3mFiyNQ5hi8pHTRY6HcPGKfQcnWB8oAe1Vl7jI3HxUkrJ0EZJ015oyj8lsmQxj8gtfCUfFjVvFDgtM+9"
    "1MZB+wfb1sCHigRHcL2UOQWKQg4YLmXsqN5rdRAmnJfChEuWaavKG+rIHufmB5Y3Is1CxHli7Nwpox744BeUOc1TL0CpAOUCKxlw"
    "JBntwo3ChyHBFKaXb9hTAmnUlBr+RrGBuBhyto1J7Z1EA2S/FlFX3n3nLppoL2EcL4UJYGFgIE/zSX7D7Eus/hDTo35kM/sWkJZu"
    "FF6qG3Hm3tcilvZFpqVj9g4LELtOgHgvCT9IpAlrWs62lpeNWPnSCz5svbwopllqxI039OwD0r3QBL1LA30Y9WCMmJpMo4Q1Fj4k"
    "FUQy9EKjbdIqP9sHDxAmsc2TaBRJhq3tCI9Vm/MDFi+Yr1IlnOxDmDI8DSdHDJ1Xp4Dk0yCT7h673FbViSMk3R3DOkWKah1vsdAc"
    "C7UGmbFbyhjebuu/a9ouu4uXnH58t48XpWvfrueEPi4p2kv+GXiugDN21V8ojsZVR8FxHSbUTPmwvbUH5BHqwIFdiAdextNHe80D"
    "qCnhGUhH14FFX7q3BwfaUchY+AcY6VHXRMKW2LLDnh/JSh7R8Ajs3mXH5mEJmal3Vxn6DvVTa8K2kCnqED9y3yeAJ1ts6LJ8Ll8I"
    "hCcDAYQNzBRxU/Zd5/dt5xea+xLiiiZz3+OGMR77bjyQrvbmtDmEqO6aMIt7aIW6GzI80qoCo6KkyRaqH7+AVtmJc5UjgQ2gGcUQ"
    "aHoee9hxNn8rt4oYonOpQfMx+Rd3emNyah4S+3KTRmcn8J2p250BMmFQ0b2echENn/diX6u+0Ix9QDG9FfaIJ74BzJOXehXdyrNd"
    "Hmq5PY6Pn5f31XNP136d+OQS+OGe2/MLe8rz/XlAsRWn6fT13oQ6PbCdvu5NhDEIa0WKpbaze+QoofUtDyma+2Go5CvpWdgkBVbP"
    "OR5bTxVFeKxyxtFf0gPx4kJ+K0tqDRv3pkd8rVz0HlIzuBpoNR81FYbZ8TH/XdF/lbo1IlCfl87jZqH5uDhrUqiukVoFKllxAwJB"
    "gVOSdLLuK5rNlXzfslGavUaVVVZfvSirrxKtvkqk+socQMRDinHIBa/jM8DL5NBhRs7Ta+2I0aKPK9PUyEWc3Zhg4kRnP6wWwig9"
    "20W7K2VviFDcRxMZdgvB/wWFxZUCVf1w1NAcV/17VFGHTqryGec+dk/G/XbtmV2yn0ZCPrMeODjDtBEceDkc/yMtfJqAU7GLtK7N"
    "EpyJrH9B5J+IURn7qxxNrARTrL8L9gA2liSbG6z3PreGRko0qNQCIWWKiG+q0xSi34iQVsvHFulKZL816ZBT+FGQt6Fr8lh/5oHm"
    "CA9v21zgTnbwi1I5C2/pz6B4GTzXGRZoVKut6KPW/hxBlSQEKU10TUSCJ050PQeQUhLH00gjzFa5ZHQl2/dFasmpbSKK1yo0GS4E"
    "vBw1584uq2hDaydCXXL3EmRl4atDlpHDhcmWWbd84/h4Si7NZMJrhbA/3Acf4ywjehB2DfLQLKDz09bQXrt0qaVzSpR0L/QEoXfY"
    "PCUxs7o8VMoySJ+3tWQ6UJRytcK1MhwPBaGRnQRL/+AAgCUBA5Is3MtCgJfcy+yQ6hdBB0naC5/vMlkcYJFlpUbEamOJd2iIp3Qy"
    "WdNmRHZNxuq0lEhj/em9smdSqDzc9WI+PaWAlDcpmgioKtGQskQT8jQvFMrq0y0up0YgKiAQwawODU0IT0CNp3xkz3rwCMPnHXZx"
    "RzL7UbyNaEhcqh8ztScMyVfG26j3RmYtuJGh/LcTYjaFKoanvNpZmFxpyUWDfgaFXqdp7JugwfyTpP2S7oNqIhLqdqo+uWFUu02g"
    "qaUFUrxOD3HhSkT22IimRdeo6JFGllV4scCp8yzSNaRhpR0E1spEU8KL7prbwWVHjBi+eiQ7Wv/Ca1ZjavNq+HGBA0/aVf5Jre7w"
    "8sDM79CoRUeAVR+qlHrXwOWXvjyGC4ixRZ7o/gE/+3XE9cRK8CDJyTbWOPgE1od3jM5O6nF36INGjDKHyAF+awUJqgMyxjgIyb93"
    "VHXL2bX9Nl7wkF6u9Xate8TBTDlGHErcz24tIo/twF376FCmPtYH+n7vrvXTuOsDctzt7etDzlYxQxti1h/HVTIJ30tTLjPNj9H8"
    "zOB0lUeLoYevWVjT5dbqelAjYNRO1yWIOLEN5VMSRiw9TnZst3dsY5zHyY7lw685NnympA+3kNWy2pNtzvQMPzfOp+z5VzcYRtgI"
    "nktX0+dyMDK/bk6FeM0oA9R4CA+mwYljAnelS2SUdWID3HUGoXG3CR+y+pci8TJ/4WmIsesUyeqG77odvuum+QM3fNfF8NmwVqqf"
    "zL5MzcrIBvczwji1qAUEXVEPbVBTkLANIottQOCcht/JhUK1KB+S1kggnE5u7xlmLCUpuFAqgrHymebMv8PC/E57yoDpJC52Pmlb"
    "LXkqnUE0JF7hJaRfCfiDdPwKgpEu+CYSU/boNrlzRjZA3KkHTKp6h7pU522m4QxPJwvXeqidUgLOSQCO1AAyQuSEQ4PVoGEA9e9I"
    "DWDqDSCGNlTnO8UZmJ7O0jrnvq2DMoAIGW2uI1Dd6f8U+jkh/DCEZe9URudCyajEAsL/qQiUbK0E21Uj2KqHnoEc12dhVLjCtt5s"
    "2NfGk048ZDcjvSqEVl5rPFPN7rjQtbR3Ow9v55cvg8lfaN6WhniUu51btFnYUDHvWmNPnQMuz3upM3nKpclYA+9p/BiBw3IgYzd8"
    "HR0xTqmXP5KmIT+kcQpCbn8hqnrjQIrmrbqQ7vZKx8yWCD0uf1iqaaFKFh8t6eS9ek42VLcxWrP6dWE6Qi17NOk+Kufv9DLZM+yx"
    "L0lzejspSx8fv+NElvcpf5FLbNfUQM9ni6AC8a8J1/uMB2qzvnfp2sEYtVeAebusowpU0TRyftttHAxrFxEi8gCkIXyQMHzQKDoI"
    "nNO2ydHtp2eU6dy728ZuXs7vqHi7/Snqvu/62N2hGwXHkg6VfR/WL2z0JHRJpUnZ6QPuw25mIuISqcROyqo4k8Pcpz7J0htvqALO"
    "q1CTw3ZYl06gpLDlWx9QXggK0YOw9nFCngCdmMe09L6OeRVBreZaf1nfULFyHzJmbqI/l/fGsZdygkJo/QgEsnu+Qyh1OdN40Ko3"
    "MzeQaFusYZ+4ey2echgv3+Hv3ItM0US9q833+Gmd53I/vEJkvJo315Q6aWkL4jh0BL0Ehq6tyeCQMkExqDGFaOSUJ48blG6TDS/q"
    "ITYj5wxQlhVJe+9lckUUFdUufLH3TixBRW6dXGQVRT4WRagdGow9EKVLMWQrrQsoi1AwCzScGtAdkSWUq0mqg1MOV8mR5Y37Dwns"
    "PQUdlasN4IM/f9k6r+1V6lzpYBpBVbYJUi+cB6e8TlqScqbWmnwLCbhd/fnwvbFaFO8nvCaVhUunQi+/qHwTM/tu7AeyMyd/pB92"
    "kKlAPOxgpw3pyO6AY6a/oW7jQz6Tp9E1uLiPBjnQ9lBi7rPQsXZUTlzN/D2/9BTDpjZ0XNnicShzqiKMFzyMs8mskLaBNtcDMw+F"
    "DRDUVh4DOpZUXl49xcvE/n0IzJhifmoOiZ4bbpGGNqXTxeQ9wYH9DlF9ZapkUqClOgALU0pmBZltdE3nVo4pmtBLKmDOKc7RQiaf"
    "hBiUN31wIrT4XmT6EcwsvSntIosg/ua46WUfeTdTrjLz9gGUJAs2DbQf/KX86E1AIk6F8FHG26Ov9C8dF6DFD2IvPzeQU8IDxXaF"
    "ugeZGCYTUGRRx/0GexDoBgjVRFSWkMXfHjS9LEPlFCuV7eiSQugpeziVM9kRA+43t/0LE5ZbVcJiU7joz5bqK7dh/cTibq4qbV/+"
    "si+2NOUzfbYOGHWrKa1g2Ri134vmu+SpsKUZGQ45D8o3KAGD4P7IiU6/nin319g2lDaMvQB/J/jA2m3kdn5sfe7cCnZRoeTX5auv"
    "lF7MgZH6qjGnUnNKsoGXTMSiQylBc2jzWrN3LnfKypXD3uO0CSef4uw5TMSQHyzroNy4bDV3QXMjBMxNdxDtpyzsFD9n/EdM4D8w"
    "BthLZNhp6l9j5Wwy1vfhUmT9NIC+bW2o5CIh09t4WFemTBA+zuwYhizPD+xDY/nrqQ87U5DteCvIehaQSAejKhpjsgKV31jX6YHs"
    "N7N5GQ5IT5q5zgCsTHTGBUY3B35nMtWLzKmzVLM9FWqNps0pGFCym5WyGXEoSFbSN8Ko7/KGuOhVq69yXYz1S5m9Cft1Zo6IxN/F"
    "c84Km6shMUSsTCFdNU7Y2AOqHHvuNGWqsHY4n1iu1hBLpoP+xwJ9WxcJwo+rNLJtz7ediSZeXLpCK8tpsb4snTaMuhFxtOgSCdGF"
    "xUEzPqMJ8254U0sWLB2U5IrINdDOwUv/UFu2VHrXPDghHYoISNMKDv3yYFxSgETbzgRZ7MRT7hbaQz+fR4eU8Ip+Gr0zX2h2hn7q"
    "hajKWNFKVUSDx7/kaCoWie6yREwmNlXPWDzyIZrVPQ/0me/4jCPf8vIYyTIC7Vnd56SDum/ScM13xtqGrT/sgWK7EVDWUb420jxf"
    "+FDbApldxNOZjQdvJjEDIixwKMMCSa+WZ0XGC3ahuQDPigVyvldhk0Y9KF6HKKhcnLXsHnmqXF0tf6Pf7nCSPpNSU1mZIivVM090"
    "Z2Deabe7Om3hDXdv1dCRZdeCcTEHbtCoHwqbCw3apVQpqDiXJ1adRpCC1OitnUhe4VmhbmoYApFKWiKZiukgP2d3VTDqc3mplSq1"
    "K6Hs3lCU1kVgC1sdkcoBtxpKI7fBpFJ2x8KkfdN5x3RJiwVWVLxFfB6qFI5R1R16GyIqIen7QOrcI4mrXpcgLa1LkJb6CdJClz4r"
    "cjHsertH6i8DKo4Vcn5YuFXzLDF7ISQcPu3VuqyEW4vc5K9mXsacurztYKdFSZ33FXzEmjHtGKWoVpBs2axAj5AT3Z1xCXvpKfp7"
    "f9DJeuthgvRVUv85zpygglWMtLbkv5JQ+jdvtfYASaNnGSKu1phMSi+vqJfLr05qXt0pvXqp/tWdmlffG9mTJKYs2aqTRmPrj53V"
    "BkYlgAxHIPQYvjPC+LRL+Ksf0M1L/r07NJDtErTrDb656t/8KKWbF8Lct4WVTr2VFpEoJaeaRMmRr0+iEcrMAPmHe+TUaKkdqNQt"
    "yEdFhWbzgF8kpF1W2NlMpcKvbDeuf2t52b0mW/HeSNYjKNmRgbmDjmYmv5Ba5HZZ/wVUr/iKOQ0ryq/x2KyaPBBY9E7mN3c6G5ua"
    "Kqcu1V7hqVKPPMG6U8Zi0jT2uqlQ+dHvTtQIcDQP3vFvzOQsFNuOLAg2RXMG3scM7+K5NSmmwlimNBNjnGIEw2FaKE76SpCFetkL"
    "UpY1aAHONowuBN9QcYhS912cY+/jmBAN1F0/2IkenWubZ+hzup1Ekgvx3bYUn7PH2d/BKMi7MkrZDY53w7fHeX28I5kd0w6aOK/x"
    "MVZtEY/jKL8PIh8fGG6r6hvUMzyZauvDbC8fRjcHwH+12apvDIpBiZsaD+VRwT7VQ7EbiLOyy4YeqaBfsuu12blpgcOvQM7ZgEcZ"
    "nLETVvT2sXvIxUvLTKlRJVHpPNVqoTWragkIBamCM5yrZ+W+kgUj9oIip9u+vXXl8iDf5uRFU+15Azd1c2djZdNZRuTdjvC+PDJ0"
    "vPN2ATDrQ9goxLHfaCzmoSUEkPC9fZ6WN7EM1/94olnQBRtftVNwypKS0aWrlEjvUciX8hq2yUgqroatwER8RcLZPfWc3dNK9ijS"
    "tJTsHfigy/9IaiH5TgmY6l090+9GOfbIdREM5VRIwjpedjst96Gt4vwi32Wg0DxnV7WssIbIj8eMp5G648yN8bXJiXsAW6QwAqZ7"
    "HtpB6WGONO/qfGpw3LKFHngiBTkYxqR3YgE2tuSrl/b7CkQaRRijz20VfUAkIRu8ExtMn3sL+UCckAZixzQgVg3IqAFJ4OSFjydN"
    "pUqwSjKjqzVEt5NW6DC2PdofU4IEPFS2M7dboxkpLpzlkhd97ueHtp3OtfdJovItCNs+I6VAJU6uqzuJ+g1jQyacyBO9GyIx0gv6"
    "kPWcci2DVUUgc8HYJRiyUm7LSgGxLV/sWRSNqrzwmryhAjtSuQJ0xW+GBaZg18vIENORTiITHSWqPx3yh60cBtZdP3Bv5NvOSZcp"
    "IX35wcTk5swjwl+tuMz0xf2O8x4IiDuZZgBNjXgPRlI9ssNyNh8/W7He7+z6FM22Yyd0G9P3zrB6T35J0aZqdQbkokYNCesPiJre"
    "D/b0QRu97+9pPGCvAeam8GxWLqj1DXB4vDX9tR7LJBf6KfcQjCu+gJZqIAPRWGyujQ/STXVEi+Hdjk83vHvplM/+rSkOy9FeEtmT"
    "3xte6oQZ5N0xe9ocPU2y4fNodE+zlQC2g3sVjqqJZrGwFLsO+JSckKPCnpWpWrMp7sEVecm8w+7JXZQDsG48pFQkLbZhKyeh7THD"
    "Qrpe7gpljdLORDJLJ3sgi+tLpet2Wyz9w/gXrIudmMSddVODxorvNc7w6XaO1865SYZ5OWfG/0xDuiV9uIf5FvorjwsncBGpYsqr"
    "gY7IstrNy6tz1Psw4bg5JqzNkYZJg9vmRHtetNTKghIV/wMg/Yd7IpS9JrEWTEMRr77MUtaXefOEZEcdzOX75AOZcd40Bp+nBD18"
    "tHcDP9GRisCY38nB3E4i/HDgd3LYY661RR1zjObpOzrUHR3+fB0t7V7E+LGyEVYkN7kvYzm5JkqjphEcdmzjjcXYJHVjk2BwS2Mz"
    "1AtAjw0h2HGrspCDvrQpBYuNBHbFQZhR4Rdnk7FHFGo83JSDm5ejUOGivh7FxJxyH0J/7wk8QVcfcM1HZFYujtvaR1LFQBhcAA/a"
    "QOOR+XHt/oQoPp79BdsKYKqUgZM9Cg/ZpQeOmeThDbTpIRcHDbo1qBBIw1euGEqpKofnIkJ14OFWl6nSfIT9Qk1JMjGoL9l38cWd"
    "8eu/yKB2IJfaDdJHkFQ9Nl8sQp2nWnMJ+MLuuFeN1bk96x6MPZ9A0/bbEnHiNml0PBgHyCTdh1nFm9CIDn5yEHLjyZra+avgrCdG"
    "JSzSoaQLIvgBZ1lXpgqEi4eXOrBr0tAh+D0/VAmss/wqVr766AZ9pNdYfPvhPbj3s64yHgMCvrGYBov/YnODP64/vfkvqF0ELeAh"
    "CxgwB0ALmBUUkXclvrzLkVv0w6ynYcyYSZDLypzIJZKunnC2qG3lz+GBpfppUiI/85YFmKVhU3b51GBE7FFq9IWFwuUcSSnJCOYl"
    "RRj8sFuMe+8XykFxu3e0NyX2PYkpIW+Kmb1PBxS5KN0kHcm0s/EICrRpOIzDN6A1G4eD4eYsfDJFfmdoltkj/drhm3BRf4uOtHQY"
    "de4U4dM90t4QiewQnmQ+JWG10V5fWllqN0LFx0FPASYfWoe7mI9OQ52Ro2y3MQszNEtU8WS65K5sdbirf9ZW+GS6VHPbFlV4l7KU"
    "RsAkTUkOXcqbWfb8ofNtrNy+wZ609wHGOafAg4gWWrWAdOmRt+ZVyA/LlSFfAq8ipSbL7U2j2fDvax5PQTyre8MyYOiDaNyZjyZK"
    "cy0n+dohz7zH9TvFKPFrwreHZDyZfTSct3KesEqt7hHA/rYrjZjeyqjZgI3a8TtafxOHqh0nXcIbJrCxuuOqb8oNCboz2GdQ6H1/"
    "GZ8j/4lz4/bKyvp4HRhm55aRPLwFFIPGTJzRW1sPbl69/mjrxs33H927d+fh1u07965dvbP15r1772xtXW7s6YM7T3onF2UCkid0"
    "dMZT4hwB/5UTvPqERLApt5hDRhIwgSiWkh2hmW1T3AlumFCR2RukbXl48/qDm4+23rr76OaDu1fxqRv3tu7ee7T1+OHNrXsPtp7c"
    "e7z1wVt37mxdu7l1660HN2/04u0uXlSJm+9TKo6k9mRYPlE7tlyrHVvW2jHqH/j6NCgHlrdaLrBcq+O0Y+bMNYplHL9JusKoUuGl"
    "SxauElQuRxJz6F4eTKyb9oJTRTgxCefEsHhXgbqxJhMvE0ZURe0q00aSz0P5Ob1TVcnKt0g1Uy3BKIrMzbZ9bragS9YXKV41/Tl4"
    "VVLa7tCg81DS/rpx713WuJZZjnnRzDJnqIV1snJtWfOopXLVVYO5pU1INd7ufYd0S1pjtOIe28fIOIIzLlh6hrOqiQQxQehwCNYp"
    "iMbx9USN2A9zLj2Cmox7nwDY4+FhOuzVEDXGx+Jimm+ti5ZYgCx58vp96WR50hIWXpWVNWyqrVvFq621wEDpWjDbwlQ1Ujp9QkTl"
    "1FW00GNa6BktdIl/C/PrCYs84UVenLjISWypLvLiNYucoH/mLHKWS/UwwfyjNZ8strFasW6ZE7wjp+QmFODLuWHWIjBrQK3YiDYx"
    "BpCuQOI1Gafsrej71pQHijbl66whRvn5unIbMPGCpr2unMKRYYdo4ZuyHZvNWFF2fdll1jbLTGuvrPvK1aJupy+wQqSy2oKTJeV+"
    "syRl6RboZqAR4mG9rK2KOq0WycuUQQ+GWNV6vUqfMkui81xMiZ+VT9WwPVS+IyA8mfuAP5QaZJu6W9QPpiN7pNEpR66UqJiLO/Cm"
    "QX2KCLSaA82x9l7LRDhl17sTFfe+cDqe4gp4ChvLeHJRaK2j4fMb128uVBIMn/LF5rsTg8pTp/adUdvDByOyfxKX0ntDHQ2QXt3N"
    "8PEkfHuvB1yux5Pe23viQMdtSRsJz2danDkYGnz1hx9sXbt379Hx8VGRPYe5DPTtOZ50GvvUokZIYQ+4OQu3hz3mCXpXIKYtMOnH"
    "hz+Ii51mY2sLSb/AFIfvT3rbw+YBHH2pMs6VNM30LaqWD8vHD+48jAb5cOf+IB8AkQC6UN7RSGBGdwMKNW02qHgDkBi6IXCkBFwb"
    "eZw2KN/YAOIopkjdAH8ZTdRhN81sy4fb+sPUBW7K+72Pc6+CEEKsuuWqCN8Boku/cf/qjRv3rr9z5vbVRzcbnd3I3XmIv3dwz924"
    "fu/xo0a4t03v/fgHf/TFv/179cYXv/vtH//j/4WSWAc3zty7e+dJozuY4nQ84wyOanX3jmZq6gvy8XSmnSNliEWWtnOM7dqYdY52"
    "o2InwwTdv/cQX92BkRz7oXPUYOsR1KLESeCbhDYbq4E9/2xKHWt8eO7hB+ce0cw0Ou9PZuHTbHTYKYnwoJxM5odFwpmYd6d9mrOr"
    "T7HM6At5lhCzr/dtl1OFw2FqG/uZIt34R6BXGazTnG5x2teLDULDI+Wa0GxiISGpE1XbpJNuF0BuLakUGewP4uLMaJutcFY1MgTI"
    "YG7qALDCrDSeXD41YwlYTa5lHPHuIq0O5EMM8dFMfUo/L5ZohJo2GJwOd+Zt9ohGrbZWSDERKdNNr8Fru6Fpll28eURWuqbiBxUl"
    "a6h7DaW5wFn9XL/kiuhqsczffPTo/pnGovmuJYD5TPXlKbivdIjD5vGDt+zxE94ES3blSAzbQ57JZtRH9rsAnGW+O0igNGw27t66"
    "btL7lstiGMMBrBK073j0qD4zgtTB5CEWH05f2plvFdFuszHdT/eXGouRsHTqs10tKLDI08jCjVmzGD40lR/xKp+WKw8ra9POkLRk"
    "fFjLXzcaehWmvY3GNaz+d+ifd+mf2/TPo2uNTV4NhNUIPz2FN5xfgT/Y8ipbBDUDBATvID/Pt0OYWHSHm0UfPt7ZrfgggvLpcrtF"
    "PqlBRw8pmLDFBmaTsGL0/F1NaarskGOESJGL1b8cNlpYIi5lwNScA9R2Wio3KBlV9JV2tGKH+yqlssJsvAnOCAFX+FqnsWhuvgvA"
    "Nhzr5dsPSQwf0W0RSh6d8DEC+dV3TK/hfJDRte4Hh7iXblHaRdUMkIsdKJXbi43zGApGEKDKeWiCxVN2QViZhrKtnMJld3DQbIVU"
    "K5b6fjM4j2afc4syvXyh1eeC4yQjhFN85Kd/9vtf/NbvoImXVy60/KfnAYq+2PjiG1/XBdYvrJZL0Dso85M//Oxn3/omF/Me8xv0"
    "/Nv/iR66tr/DjiWRbLV4kRALvH7p2+pzmAZ589foJjWVVu2vXWjZqemnZggLuxALN66gouobW3s9Jr96KLHx4bfWayorCm7TRqCN"
    "gWw03fgyZFQIANGGqnBpDNyH6wjNuQ5K1CwW42CzZ9Y8LmZ25JvtFnYMZI82Sfh01fault3VpdU1/HRXF9ri0cU2LE+E+jALyL8j"
    "4RX57mDi9svbiVwWHv3T+zthdPOm0+nr08uQLj4LCKPAI5fvOHqJZzNL58gLGKlLYS85v/Gjf/Nfz/3oj7/5o2/+xbkfffOHm+e3"
    "MSdXtvaAqe7UNHzZyanxOB8/jq4sR6AvuOCzrKnuU/NIgV/oORpvc0fBKidL13HkErvSbDwbNMKjFEofyJgdyL7TiF2zXpLFuEFs"
    "TgP8/puFYdTG2wzDAW1FkwcpfJtjPXCu38TV5Zu46J9rd+jiCl8QCXMDa5RA5iSI2LIM1ux8Q4UhusuuWTOUVyi5rFY51ApG4x8a"
    "aRJTQrp/wx+8CVecjQRwWvgnUEY6Pc6xHXBDhk0VeoSexURPqe2iHVqZceZHn/zDGUlTb6VyjWwsLS1pSFbc3lyaEhPSVKs/P8ee"
    "RRubtksKO9+CgCFCl/uZqwMjWWzbZzCybOB6k5Qk6NAiDg70lgwtJKZyTGw/xWIAffjjP/rpd/4aNIavXn3yXToqEveAxhc1uTFQ"
    "/Xr1yacNQRAn2/MnyJ7LoDYT07lmYm0w54DRm/Zx8kAXC2Iswzh2th3kvT4g4YBg5zQyc5raOS0UUjRh15PFDH+sGgu/N1rmLn71"
    "9Z3L5hoLsN3BOqD7S1P2XCDAF3klxGbdePNpgQI9FZqmdPAy3qYtgz0WT55mgxyaXs2DxlOcg3t5pJ2t+jVll/bhTxE9wlPCs6SV"
    "AvvBbgyGhjeppZx5b4Tcg6SC1QLXTeWh1XRWJ8osyZalHiWPVGmQJ5nGEmqMiXto2AfZZDAk/1rMSmhrJiadUkdAJle2fYY8V5ar"
    "pqJwpJrS+aPta9FBNCTAIyjnm41hNjlsOKgj7SpApKcPrrcD2uN4VlUWigO9zx70mtguEcl9UG6SA1TzWgYJdZDa3YblurvdO//r"
    "zX7nq6Ojdrgy29j66rmvTpc2FxFl1u+MBodfnX5l49zW0mYfP5pcaHkWHNtfuIsjEyv/+Kd/+ZeyiH3Q9wt/9xvVUlxila/oW1/8"
    "97/fLBWi23h1s/puPzgfO3Lx3CMXinYih/k2j6o+Rxb87EtmRZAY3SmwsN0p8evlQTlP0iiwBmKCQcwJJTDVa51f1LvKnqXFRnsT"
    "2gho+enflU0wnmlvsVm+jXncWKWHI/bt3e0s0nU4or9rmzM8vbDJ0pp6fkj3L2yGXO6iLre+iQPESBwf7ZGc5MJcCjkoH+1twAdh"
    "tKnSNZ9NOTSGzLbbebY3mdKdqbk1HSHUhu4gVqfY4Vv8K3CRnJqCCfaoqQsdw2eBHMg537Cq/Ph4YzNgujbGIUeK7KCyNMniBECE"
    "pv569RUwpdBamA0EJt+QuzGlxrsM4KbkMn6402piYbyppNajnCH/GlPisHcgKPDGeLN7aFTEE8b2PjSbateyMRPmCagA/b2MfCBn"
    "z9L5NNkk//r8sHlgyc1hD+vywBLDQwBDMuNwSNqWEHnst80FjnhwoRg0lDlcohUmeJavTrEOl5rBP//gG//8g9/65x/84z//4H9s"
    "fHXz1ef/GOJ8+cl3vosd8tNP/+Inf/v3P/nu9372L3/vi+/+CTYI8Ta0atXivNxbnwWqobuKvoFVFy0+YFMGK7/Hps+xPFT1IPP4"
    "UiZUDFGsjsmxYYUpMll97UpvuR9jZ3QQyTDw79ozohPzTA6JFJKX1+UWYZ/rraQHcGxmEJuAlsJu78qunLABvrGpl8SEGkg+CDcH"
    "lAgVk7AL8L0UKVExV4uL5IfUm1zBRyZfWb7CuIwfR7qjcNXFyu+Y1RpO1RWvw5DXdEev7XCUdIBsl3Qy5G3sDMLpqDMM78Aj3cyx"
    "2WW9UTgSiNuRf+7zzsQG0bxvKjkiVua8TK6QE1C+QT9BLqDkI4vDNOFhGIDr2Rhs2j2E64FZtxRQbhhpMjeMXE0jVZPK0016numI"
    "JtEf8gGtWZo7uE6xxWLA61MzNkfwjtiLMAQ4IWgMEEMQ60OFmo7rd8i5X09yKwQdEI/Jmt/JN3LL0WzKtNeT048RiwVqkAxJEkOl"
    "l2PCvVfOlDx06qt9+k1rs2UVNhvqPQFvticpZ9Tn40XGM5yB7MZkmVCo6O/SIbgzI4yzQvQWSj9heSGAbL66qMvtfqXdapmLEc4R"
    "bXlFfWnnkvm/Tju6pBfn89hIB5CRkBIsOAfBkf4eH3Mzz+HfFBdvKi2NI/93PLVExJshUidhishe1QSbHcpS9JIC4YxpNysOpJKA"
    "zwfuhXmkOk95N8Wg6F+mjBgW3cH3JiQXkLu2G8Iw8ssuNs6xSBx5LfBvq68HUjGTSwNS4fJMmbOf15hdBlgtRIQWsHxH/YVWR+9a"
    "dIBbr5v70qnV2XbcvDMl+HptdJwO9IJdygf7X7M8C3iqTnOjdW5t86uj4BjKiGZ/AfoIuq9u93Efeox+0A++Fh5sy0qYDfoNiByv"
    "Pv/Bj77x+z/65Js/+uQPNhdx+2vhtpI6H0TbNwF2I7/cv7yAKr+2OB0sHmzjXxwtpygL0H7whfoGWtZGe4+X0UJwK7b98xs07w30"
    "Fv+eD59x5Z1fPwZnNd0M5hfvUQEcepvHbwTnhQt0UYn2EbycZvyUDkHHcxLOgiuBraSiU+wRPeotZpQmxSef/cVBZ2huDfWtoaMY"
    "o8s9UjmOSVs1+sqF1uJYhVIpDPRty3YGSAnJbF9IXF/ITB9hbzWZ0SMuLySWTgQU917KlxfpXar/zCJXkNCdFXtndVO8eHjiVx0q"
    "iD6rzzBQqCOpJA6ilme6FgSWnD3LH/21Nc5FelRpjYYCsUgXws+gmZjBSy5zNslER68fTRH3gvPDCisInsHm91RorNNTGjDSlgH9"
    "KqEy0ZWerxvUJZVmr7HIhfv0D2sEUUMDIBnqt+CJh3XqU9KbCs0m9dFXai76+lh8mdaX5gitROcyoWkuhCOC7FojTghynqb3/LsT"
    "bWTQP/TVH9xRPnKKM4IMT4Wm/eYQeohGQvCC6BZZT8l5h8zETb1w+8XlQUcXX2yvt4L+sNdIgP3a6ODHCKYHFlrBSMUcY4ukZ2Bc"
    "6PDGCyEkVfAykDE7prqy1pMybzcH5wiXUCWvhuND0nGPuB5CDJoMi47bTFdU+60mAkdfKCWG4hwXCOhMPI/61ZX+CNvCjWhzbcpr"
    "wPhK91nqpYB7cGa7z7dGcBfsN+hfcwNd7quOqxvbWdFv4B+6BNsUTa+0yMCNJ7AkvuyTPfGleRdRq0OUVn9pxHn8nm9bbnRDFQ+5"
    "wlCPrymPLb7Pqi67zK5NxTHzfJuxc+nIJruh7QgOHkb+rLRN/8Sn9C/6nPnJn4QFcH97/hf5M9RS/UVubv3XK99B1XdjNfSa2Ux7"
    "V3C86zFHZoAhPV2ws4CK9smXItwfwj4F50NtYP3id7/1xf/89k++/w3yhB2+7GhbK268+vSHsP2qdnQarz77u1ef/wFOlh9//68a"
    "IY18p/GT7/65tsyGI77x0z/8h3/6d9/76f/92Y//4eu4h8+i0A/+4Gf/7rfxmVef/R8//v7/+erT38cTHh7ThJ9+5+9hFn8CbavU"
    "pWst09bWo6sw1MHn0Oxizt8ME66FJlWX8DJ8CXui57HlPdFRtfmAv7Ow8IS0Pi68BQlmjvQ3x9D9EPgelegvwYy2k+1DYlOuBdxI"
    "7IGSvfRNcowwbeeqOVyJc4ewaVRrvnCygwPfgGIcvPgo2oIJPWWAilCqxzCZwsSbhivkA7JpvBtS592wP4DBolQV+9GXmvfkdc3z"
    "GrQ1HmC5j5ymq1zd3e2a6kqHv7OlLizYb4BabyHaPBWVy0i/8ncebstjwX4ofc2HaEjch8IjQhiY1X6vZEg/MlOOI3R0WJlzygWq"
    "uf8ExtBfXVl/Ohqvg8T86uDi+tPxgH6trI5WLl2iX+OnT8fLq/xr9eLy0wvq3qXllSH9Wh6NVp+O6dd6e32oahmvX0SEMNe3El1Y"
    "WWsgo2zSew42CQFK0zPXt9VQ5HsURNDUoXUPBcLALfF7nCVwaIAyklztVMmbd3qDSHmFQO/Z0IkO+dn7N+8+vmmfsjjZYF8PVe+9"
    "O3fufdB7//gY7hgLyAWmy+EbCfZGuGDi/l/G0b6rBReoJImnRYMMnA1WCjf6+m9HPTHAAMnhY/smXzUoTsA9ves9vSuektnBdQwX"
    "+CjJtKb1L+wIPHU/b1x9IscDwoQ3HujxjZ7oJi2jmRmr6/fciy+HWSKeJdn2Pewg8nFU+FHg5KPcXgLYaJBIgIkMkWfvTrdts/jG"
    "w+iFQVjAhKeELmaQqaY7kOSn5sRTtx/AtYZsj2qS37n5gXn5qYnt1G1D1W+NzEO6gv+hRbXgJW8bymXJvwx+ZvYNMC6PUypn7qj5"
    "R4s8zAxESxswrMnkfeNkpjv4Yi8u7FeMB5r5QKljQF2aDnN4k8OV50pTF2EFIAUS06Y09yyUuJmHKVIwM6GX35lFyFtg9o2+t7ho"
    "vm3ZQ3ws5Yy02kDGjbq+7Q6LN1xk0tWlPcDZgmjdPFDOeOSEETWfubaHz7gxQfhsRuwjEnu2XE03SGYFKCro+9EztxroJbMS0MBn"
    "S6rhoee1g3C1ELXVuwTJ2jD0poYZHQ6qW7fJC/nKs6WH/aUc60RFO3DfoSjj/M/hQaTPSvTn4dmz+GeJOAn1F+Af7PofhLfV0X0A"
    "Mb+vn42gKp0a1oTZFFO6Q8pLS99jcY7gVXPIc1Vkx+GmLTaOSY6gSyZMpBQKOs8UzRKZnUtmVqq8O0fDoBGp7o2bqDsw8dGFVZDl"
    "Lj+39hPX+bGJjIFJWzBF80WbFdpWn3BXKC8mq10S23CwLgxPqvsVGIeDRTa5CkdA9wo/smLy7Ujwj3H/A0pfmCrfEdecjpQfoVEr"
    "PXYD9mAqRt9svFSNmxNJCxJJaZnQ1PJKwRQGOpvm2dQOWeoNacDDGY8CZf7U405VFdL4QAFrbHc4MkN3hwKu1T3S8HQZjoC2PALS"
    "KjU5k0TN+8owUalES8akco+0yfp5LEblWi55jmf6oBD6OXD+SitG40cwDlpTW/aXKkhli+JKLUrKThvNgSx9hfNTZNErJ/iXZnPR"
    "aivfm5B+7VGr1eH/NYJz7hm97z0LyGMmWlMxpFdabji0Miy2nHXGimS7iKBwzpZSXiLpYq6Sa9nIimRm0wRjcofJHrY19wha0Zcd"
    "qZm9zW45ZrCgmj16iSj8QdGhXsyUcDpgzzR91JqigSNNtrKb26oyxZNE9kXNlUR17zzV7zADIl5hFoTfECczx3My8wEdyDN3RtdV"
    "PMgVVXkGv31gTumKGcqiWviqboXml1w7DKNU2/b7xE3z2dCzCt/U0JBUbqBCqYd4F7LC7RmhtEDBfrkVmASjlsZJ74ymt+sMYcaq"
    "iNVOI/MFrnjz6Fs82hV7oPHyeJPRX031MhLmGfNH/jcEaSOisMgUwnxUvYCEtoEkO7FnEcx65r3FuKtfyGAdaNrfYJPVUofVZSFh"
    "WX5ALjrPkw3lLvRrz42pAQo7Jgb2XYrIoVSsM8rza1YO83W6M4YVuGuVzPaUkSR5oSACoXRtPJRpYE4sJXw+yM37+tsRdyklO8ev"
    "Dtr4f8gQD9nBcWGBl9ENLDt3Xg6mOmFN3z7stTuK+Tljb8lVN6I+0P26hfdRYrPSa9anQM9s5UW18oLs2qet/uHQP5DVUPGJTONE"
    "abrZend5WRMcsAbWd9s3vQGFLu55Q2pPQTpg2eCpxjIOrI/UlXbp2RwDGD4gbILaaUc57GA/6l7YIcqZueLRyDc5SaUcoByKXV5L"
    "4EPdYvJGSiSM3S6xP1KKxjJnXp49Ms/5rpldqSn1LelMIiJNIk46ellfnxvNXZl8JG7D8WHaTfX5aXkRvPr0sKCwrhYiuZ6xFAKL"
    "nTJjEhHUNxA93UHqlA43P3ypNfI2HbLRwapuInMEw6hfbi+tlZuEvRejwNPg/ADA3S97wyutPv7Sf19ZWlsc4p/OsDO4cgFmONwL"
    "URTIbahR1T3ziRS1LvDXPRONAjTDTil3gdZ8WTFxXTKuSunwMdbSYBKf51A+8GzMMkdKBuvR7PJPugXJ4zJd4y9TsIc4KGgphHQQ"
    "YJWwJMZPtEzWouNLCW8Kq2SLIQO34hEe8AfUd8K3tgmN4hlJ+lD43SY5BD8Vs8lHHR3O3mEs9ADPtPogCK8Pm24/m+pAuxcIvYw2"
    "RuoJMWOKo/JEk5Qy1MwTTWjstGIFdM7TZMF/NyRZSK+KFxPa+PeUDvXFRG9lieD01naJhWWcABXmZucDo7jbB7DAkJAWzEhS1lqs"
    "aC5/B6xAhKisZiOC9jgV1F344LPFdEDzqqfCaszNHY5NRDIH8haeEShatX40Aho+VtL1rjzablbrD+pfVMEMr20csQR6nRX8d4GW"
    "Hv0IjioRFiKt8jNWNPCa0xoHnvcqAdGshyESWGI5dZo4bL2/oKlC8EqTkFtmBa1xboLWNvSb9mePH4a0eEiY04dHfe+fHoLv02It"
    "KRC4oUqTQLmmh0k2jeSSLQvDpCLUi1GXtZrNcJ10q/xd6LA5NEV/SA1EO1RfYrVz6TvCTeIRc344sx/iaCNJlEcq1L4rgdrnIEMI"
    "TD1cMqsAI7OAM+qNCS8M5g4/nLB/Mf/LQ+M+cWvbF0weerpQEGgmCqQO243olMq1HE/zg+/b53oXhfaGPi3hcU+SiallJx4TgA26"
    "UEyvlCID2ssoWu0lSMzH24zHTF2ivVTqkS5o432tl+UO49xi6NydARAVWA+vKJdTPkEh8pjoXBCCJIhTmd3/edA0+fh4W3kwcMTc"
    "lCaQfxiHE33Z2VA/wBbzyBWsFNFTpRxxQfdElMxEz7Ri8skow50yKgI3VOeeeWq0y+21aOX4WMsoVh3KvXOKtMipPHTF4YIRUQJ6"
    "m4mxo+s8wznveHVTN8Z4EB4fP4lK80TqWpGGfGKRfEQ/zKqyfiqVZoEQWn2k0clVlVCuiMv255RRyxccsd9iYp8l5CvJURMDqAWH"
    "U+kncI0nFGFN56gVUjUkWt5v/GrD+IwF4Ufai2VpkA6U7MOTzGouOnLExL5R8nS6Rt5NOs4NZIYsuwb+ntY27RVaN9pcF5NJgxW9"
    "icnZfGZ+6cMtkBourysul3eu/VmCRXj2rFhWfOfySrTGyV4Ur8L3CDTdyEsfTdiWudEY0QnfUNaALXWRjcfAZY8am1Kqp9ZRkrIM"
    "Dcp0Lhautec+3d3Sh/ARx7ZG4QFiVYH/BKTbKekvCD2T3QjCGKPdxBRWWYB3t8PVtZYkbA88wgYhwCod9gH3wpkV+aPPYMBUtwLG"
    "82Q6BkUrnLPzQyIuowjR1Yktf7NpbgWEO+mWgOD6bNGCTbzk4oBwM1yR5zlJKPRO45/+7D/85I//FUyfP/rkTxtEeZpWGWZljRIh"
    "CGwzGhuNxZt6C24lg6dRgq9sksVPiSBf+5WvicF4lzgaWvtdw9ZgzDUSYUvb2fQ3j49JwXh8/H55s6JxDOrqieA0P9pDz0RZRCSO"
    "835QmgC9Pnm5NrGA4qUDXkJmvYR1i8muZrGa8KJaTwGDozXuEjHVQbQ46s6oVYG65QOIIjmsn6SUJ9eebeAlF7ypZOece4cTWmM6"
    "65QTBaWRiG0QWMI6kNw51rJ2y8zYittjVKdsii202PjxP/7XV5/+9Rf/8bd+AjN1eMShvomVI1eVFiMDicnQZ16cfaxTe0ExehxE"
    "Q34vWAb0oIgLXmlnaKVldtiJBVCxzj/8d2Rl71BZs7oDt1YWXRdW+1/7FSzJr3XYUod9SLTxqQrbziOwLXlkTh9CC1qA9nKPtDEw"
    "0RyGU6x3AtfSN2l9sGLbRBpF6ghEfBSpBcEdIa4Dph309QiJAHPmE24o7FmKgBgQ30Vxu7HlsQyDmcipOnJeyQfwQq4MPUaEQZSB"
    "AJIhWmPUb2z8+Pu/88V3v4cxsTOxqQe0Gc8bvo4pkbHLdh8xP//qi//2168+/fZPvvPDV59+o7GoHsAT6Tt/jLiIV5/8npsjNUN6"
    "tkGeMjW6an19yYHVv9y4UiKnGSEhmpEd0uDMGdlMck79Js70TJ3pmTnp+GOqIuYtih0+dHAzm7JV/+zZp8PyW0GHp2xgp2wm9bAk"
    "5HIIM4T85pCNc01N0K/uAZJOh/4cH+ub+9HT53EhH2H7D3VuIGqVxZVH04ZkcsTylsy4S0y0YzwK2UDlhlFTPAq9i0n7PpwGZeo3"
    "nLLfmEZkoWNncQkRlODrNQy2U98NqRxHHN2bAldLRQcibZO9fRtoHTj2hgoFsDFlKjhE8CbWAKLID3VMEhyvl7ZRlKgQI61e5e82"
    "29E5inWOA/OcYCYo3jwGEu5gd/Iok6WXEMuJwmhte/l0b5j6FzNKCkcCCwUzjehlc5GyLQ5R/zSuVIp1sRxxyhfZpMkV4Ktr2LHw"
    "nM6bF1dbCBZFc6BLa65eWsVP/LfCsEd589L6Oj1tX6CnyIV8Cb/X8FjrBramUjfweFsBhmxNK6eV1XjjDccm8LbCqCoGklZASUg4"
    "e7ZORlD6B/vyFvKHUUPCZ77V+rpLgTzDtyMXHsZbHoaLxo++/btnfvKtv/3pv/nkDGsLnNxBZwFCDXeIc73kGNd0x/dcMrayPX5r"
    "CyDHg8T6qMJZvNEE97rYCDSBeqcQ+gxq3xGNVbPUMPpqRQt1c6g3qNJAeYcpr9Bpcd+eqW6b8c6xTHipzvf1hJnJOrrR1H5arz77"
    "81ef/9Grz/8SXmCvPvsh/fv5v+d/f+vVp3/26tO/QdTLq8/++6vP//Orz/4j3fzsv736/M+owKd//bPP/vxnf/UHrz79i1ef/vmr"
    "z36L/v30N199Biezr//skz/66Z/8p1effu9nf/J3qOSLf/kPoNGvPv2frz79zqvPvtkIL7hofdJUcOPnMBRnz87hJ9i9ThFUUB41"
    "WjR4YcRKrS9Vn+VPPP2Td5S9A/nkzKvPv86j8g3VUcNDNF59+k0aGN373/6nP4VvHMbjT3lgfvvVp3/7T9/7qy/++o/uvcOD+4cN"
    "e75D5woPF3vIeARyRmotc57wquTTI3L0nfl6zKn78Pf+yxe/+zevPv3X/FX+vBl8RDbxpODU/OEXX/+dn/7BnyDQqRGuYkaE2T0y"
    "3vxKvXhEBwxEAz5ggL/tqxq5TBBqLXtYKwwbe1xL6STxH8m2t6y4q66MnMvmCmVhfOY7PVl1EKkulUKrv8RIGRQLgWOrXtlgFbkR"
    "0EnCcncQb7gTpc1xWnYOI3L2Bst+DqxAaiffsEEqXAqB+GxiGCkBt7QLi52SrsdYoP3Djs45KwanWi5nibVbjPoGFcap9Ee9Ggwa"
    "D8Hl4+bXuPNqIPs85G8cPSUNI2uRZ2fVuOt7iouYfS1UMfrhEeBulBs5j02skMI1nI1qD6EsYwqbb7CrtNjZC9xNreJw3RJaDfIp"
    "cNYR7ewmJ50Ss0ynwECxc2/qP13lrKa7hWQ1pZXk2msrFjsAMh4tfufqVTWFEZd1JGzQrToTtjaXmfVHPJtbf1Da8upTAwvJ9QaB"
    "CuneQrGkT99sIBUmHyjVOW5G4pB5b9uCUmYDpB0dqAglPVI20EsrGAu1ZfggePU5qMR/fvX5X7z6/JNXn/3+z74FmvW7TB/+5qff"
    "+Q//9Kffun+dqRURDP7xO0xL/lDRDDnXhWBMddWfvPr8W1T1Z3/z6nOcNJ/TD9RR/8m/UOcNoi4VmUTs5Y++/vuvPvltBNEk8MDK"
    "z5w/c4scUvIzqES/9cnvoAY+xv6Oa/g20zvU9m+J/H36m6B32iv6079/9en3Sdr4H//lZ3/yQ/oudej3Xn2Gev7k1Wef4tMgoF98"
    "//vUDKrwXysqzfTxouirntRwzuD9pqC4f0jKhbBN+mieSu0o6OYt3zGU1sjCg0SFtvw/rP3JzjRrlyUIzbkKyEGJlIVk5m59qhCy"
    "vndr3K1FSGV93/eWSgliWDVDQohRqRjDEDHhblKUmHELPN+JiD8iMimBgHN03uPf56+7m9vT7LXXWns/f9UW/vt/chaG+V/l9f/i"
    "di9/+i796Zsw/Hnwp1339q8YJdCB578EpAw4ZvuPphEn658TSP7qwhyA565/+19S/y+eCsFTN3jqnz8YTKx/+cHgr/896Fz7d3/o"
    "oe3f/fPHAdbob2//d/ffHof/4Z+u/D/FJF31D5gk/dMVeen/p97//L/6j38PoMf/7s9E+fv/zT8Yzv8JNfzv/+P/+r/5f/xf/9v/"
    "0d8c6//x7//+v/8//R/+PPf3//U//AYY53/pZ/8zX/+MzX/3F275M7P++//jfwcmyP/9//x/+b/9N//bv973vwX45K/ZDKYnCM//"
    "NfCs/+3zwJj/x//V3/9Xf3Uq+397Wf/m3/1/cOn/sJb+QKJ/CtL/yRf483n/9l9Cv3/aM/4oFX+5Uf/ZKv4PTq3/cf2PfYqBivOn"
    "sdk/drgEK2/42y7yL5HWf/hnfeX/K1XlL2L3n/c2+U8k/E8CK+hD9he38J8G1PzP3pb/01X9y402jv+TWtR/EGj/0UTxR9n9G3f4"
    "lwB2/PUDyMTg579D/gVk+XM1/4t/89fpF/kCrv9PUzfw6n98BIgbAFX+l38jLcAF/Q0p/GfaVP5PutS/csz+82T/D3/376c/ktiR"
    "/2k0k8YTuLz8r+/9b//uf/hd//W1CfWf2pW/bvR//pt/VSv8TR37z7Odf5GWABDxF3j6FzDonwHYX36oPwHyH7WG/xQI5f+DyOev"
    "mfGv87bmLxvwv7Cu/oe/Q3MM9B78x7ec/qp5+Ic3zP/6/X9hFf5bZ8q/Cqz/WRr81x/7d/9aR/73/ypk/9PS/VsI+gNn/zC7+X+G"
    "EP5UM8V/fJr/E++/+C/+f0ss/qQU/xg/F1C8/lf/xH/3b/4os/+u7sFnwhM4eP1PeyFwLmztsaZzIppUjgz45/N1K8EtwSPlzx85"
    "8G8I/s/zVi/r4EFLIp1gew723t9ZHrGZh6KDRdLPs7wOwvPmLZlfPp/kuICGynlVacKkA8NFrdoaCDKHi+iqBu4xk1OHnlEZ0fid"
    "3cOyVOasSsduZ9+ejdPRWUENE/u8L7E9r0XYVA0O20l23f6YvJo+9iLPKXyFyeF9BO/98vfZ13mPrluT7pbD2uGCKvYchUlc9s1v"
    "Ne9hZTA0++aw73PwhfxjFF7yz20KT0v172kSLtegwyHoiLhuFwb//WwxjWd5shqOmybo9jSuNBWuMu1CfQnfH1x8JHmslbFUmFix"
    "jdPuY/GjK4j7ceJ2rez6PB+2WryatUyj865GdbMLXWtn2Bq+NOWSs0BRkaz+jjeRxFPP4eUmmLaRk7OthJuQycOo5CdNUxedi8HG"
    "+Bg1DDyJOO1bjukHQWt+vvM4DOr561FZeI3ax4Y+ugp/eFErnvtmaIjxylGREFN97OCLAL7QP17vOfR/7x3xehhBhMv8FkvIvTDm"
    "Ej4T1bGQV3v122W/M0diAx/JsCqLuBMddCki1Mezmhx83d+pG7WxBTiabO8522/2SwEGZ7xLbY6HL5s4v5thkmeeNqGnYbwsl4IK"
    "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"
    "8xY1GxsjHVWX/DPX5mizCGtiMqDNyTCxZVRgobdyuIpzqBas0/qVbBPseKLZEhuxDJJvU4JfpJEMNmQl/PaKtiFmiTFiLOm3GUbx"
    "4o+33/yGhJEffrv1xa/1iwHkzf+V0hMRG6V+UhRvhSjeSjieLEejUKhjcOHh0dySBIMdfzw60YB8BWh+RnPF/n2p7A7VnIvOaplm"
    "tRzOTCZnVclaIlGnC3VCIN10Iuq+w//l55m+n5RLK9YP826Q94n8FuB2eUsYUpsHou02z5ah+4GSAiZufMS9fLT9DgnuukRLzaHI"
    "uP6a+Am8NSfFYoPT+tfsQP0ymTu0nFXyRXZ5CKtf1wVfLntTHD13dS9i2XxMjdm2SpqUm8IXR2YMJy4lyO8nPm9/jWv8B2W2+oC4"
    "AGJlP/StZUKjKDNRPbrzqe7ULySS7q03/ihSLsp5qRKSyl5+7dHdK4/e2p1trEUiK8LmXWeyikGDpk6vTyvLFE3whB2oggKC47PE"
    "lEc6Seju+Rf68g4Wc2HneJWFiUKLtMsR6ZR4PhGfoFGgmOCECKGSJSlVLAAaaM+RxerW9q8/DLnqtfbnivPkauF83MxziyBLvlt+"
    "MWRBu0NSie+alfDTyyW0wpXdRuwuyNu1QTIxWgaXRTUBup+0EAlBJFkq3NGVUZ2OnVKhtQbOqOYSXg7BhXw3C9YFKAq4eICgUfLU"
    "I8xOeZ0oQyodfN9FQ/Di/dvvvLb1BbK3/4EUleq831FqhQ3239JhW0qGAbo757WnlDwsTrXJlIMYBk2EbHNCacHmknoysMihMDio"
    "nfO0ZmWe1kbFohro0FKTYaqmXzC2wcZ9HzXT+cN7nGeTUqX6tjypubmy7geFNDfPB7f4V1/qiUpba1exqRlWCCqrnhlnRN6JZYiE"
    "8u6ctK4WylrHmxTSRVQ4eCWivPTZ2OGK4rJwn1FYbDvEk+ULc65TYaGW6+r+6XXp7xfkKr1uxOxAQ0M2G5HnM+RtOji/oe7xWZbT"
    "0F4nFVsQuUmEU7IDT8hsNUjBEOyZ9H/ckOIVZZ2W/JQ9oPP/569NcUKMJM57E91cZQexKFYW0LhMShiC1LacJ0hKNnZD3i7B38fw"
    "9l7WKHpedaizM9M9AEINUj1EsCblYLsYQw4AzWd2ehoJcojwGWF26pqfu5I9en4RYW7YT8KcpioJ4C+MDBpJLTo9rRXJi9jQeDHZ"
    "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"
)


def ui_page():
    return zlib.decompress(base64.b64decode("".join(UI_PACK))).decode("utf-8")


def page_html():
    return HTML if (LEGACY_UI or not UI_PACK) else ui_page()


HTML = r'''<!doctype html>
<html lang="ja">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>PADDOCK SCOUT</title>
<link rel="icon" href="data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 32 32'%3E%3Crect width='32' height='32' rx='7' fill='%23050505'/%3E%3Ccircle cx='16' cy='16' r='9' fill='none' stroke='%233ad1ff' stroke-width='2.5'/%3E%3Ccircle cx='16' cy='16' r='3.2' fill='%23f0f0f0'/%3E%3C/svg%3E">
<style>
/* shadcn/ui (zinc · dark) 風。外部ライブラリは使わず、オフラインで動く素のCSS */
:root{--background:#09090b;--foreground:#fafafa;--card:#111113;--muted:#18181b;--muted-fg:#a1a1aa;--dim:#71717a;--accent:#27272a;
--border:#27272a;--input:#3f3f46;--primary:#fafafa;--primary-fg:#18181b;--ring:rgba(212,212,216,.35);
--emerald:#34d399;--amber:#fbbf24;--red:#f87171;--sky:#38bdf8;--violet:#a78bfa;--radius:8px;
--sans:"Geist","Inter","Segoe UI Variable Text","Segoe UI","Noto Sans JP","Hiragino Sans","Yu Gothic UI","Meiryo",system-ui,sans-serif;
--mono:"Geist Mono",ui-monospace,"Cascadia Mono","SFMono-Regular",Consolas,Menlo,monospace;color-scheme:dark}
*{box-sizing:border-box}
html,body{height:100%;margin:0}
body{background:var(--background);color:var(--foreground);font:14px/1.5 var(--sans);display:flex;flex-direction:column;overflow:hidden;-webkit-font-smoothing:antialiased}
svg.i{width:16px;height:16px;flex:none;stroke:currentColor;fill:none;stroke-width:2;stroke-linecap:round;stroke-linejoin:round}
button,input,select,textarea{font:inherit;color:inherit}
button{display:inline-flex;align-items:center;justify-content:center;gap:6px;height:32px;padding:0 12px;border-radius:var(--radius);font-size:13px;font-weight:500;border:1px solid var(--border);background:var(--background);color:var(--foreground);cursor:pointer;white-space:nowrap;transition:background .15s,color .15s,border-color .15s;box-shadow:0 1px 2px rgba(0,0,0,.25)}
button:hover{background:var(--accent)}
button:focus-visible{outline:none;box-shadow:0 0 0 3px var(--ring)}
button:disabled{opacity:.5;cursor:default}
button.pri{background:var(--primary);border-color:var(--primary);color:var(--primary-fg)}
button.pri:hover{background:#e4e4e7}
button.ghost{background:transparent;border-color:transparent;box-shadow:none;color:var(--foreground)}
button.ghost:hover{background:var(--accent)}
button.danger{color:var(--red)}
input[type=text],input[type=number],select,textarea{height:34px;background:transparent;border:1px solid var(--input);border-radius:var(--radius);padding:0 10px;outline:none;font-size:13.5px;box-shadow:0 1px 2px rgba(0,0,0,.25);transition:border-color .15s,box-shadow .15s}
textarea{height:auto;padding:8px 10px;resize:vertical}
input::placeholder,textarea::placeholder{color:var(--dim)}
input:focus,select:focus,textarea:focus{border-color:#71717a;box-shadow:0 0 0 3px var(--ring)}
select{appearance:none;-webkit-appearance:none;padding-right:30px;cursor:pointer;background:transparent url("data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' width='16' height='16' viewBox='0 0 24 24' fill='none' stroke='%23a1a1aa' stroke-width='2' stroke-linecap='round' stroke-linejoin='round'%3E%3Cpath d='m6 9 6 6 6-6'/%3E%3C/svg%3E") no-repeat right 9px center}
select option{background:#18181b;color:var(--foreground)}
input[type=checkbox],input[type=radio]{accent-color:#fafafa;width:15px;height:15px;margin:0;cursor:pointer}
.mono{font-family:var(--mono)}
/* header */
header{height:56px;display:flex;align-items:center;gap:14px;padding:0 16px;border-bottom:1px solid var(--border);flex:none}
.logo{display:flex;align-items:center;gap:10px;font-size:14px;font-weight:600;letter-spacing:-.01em;line-height:1.15;white-space:nowrap}
.logo .mark{width:30px;height:30px;border-radius:8px;background:var(--primary);color:var(--primary-fg);display:grid;place-items:center}
.logo .mark svg{width:18px;height:18px}
.logo small{display:block;font-size:10px;font-weight:500;color:var(--dim);letter-spacing:.12em;margin-top:2px}
#roots{display:flex;gap:8px;flex-wrap:nowrap;overflow:hidden;flex:1;min-width:0}
.rchip{display:inline-flex;align-items:center;gap:8px;height:28px;padding:0 11px;border:1px solid var(--border);border-radius:999px;font-size:12.5px;white-space:nowrap;min-width:0;max-width:480px}
.rchip .t{overflow:hidden;text-overflow:ellipsis}
.rchip .m{color:var(--dim);font:11.5px var(--mono)}
.rchip.off{border-color:rgba(248,113,113,.4);background:rgba(239,68,68,.08)}
.dot{width:8px;height:8px;border-radius:50%;background:var(--dim);flex:none}
.dot.on{background:var(--emerald);box-shadow:0 0 0 3px rgba(52,211,153,.15)}
.dot.off{background:var(--red);box-shadow:0 0 0 3px rgba(248,113,113,.2);animation:blink 1s steps(2) infinite}
.dot.busy{background:var(--amber);box-shadow:0 0 0 3px rgba(251,191,36,.15)}
#conn{font-size:12px;color:var(--red);display:none;white-space:nowrap}
@keyframes blink{50%{opacity:.3}}
@keyframes pulse{50%{opacity:.45}}
@keyframes flashbg{0%{background:rgba(56,189,248,.18)}100%{background:transparent}}
.hbtns{display:flex;gap:4px;align-items:center}
.vsep{width:1px;height:20px;background:var(--border);margin:0 6px}
.switch{display:inline-flex;align-items:center;gap:8px;font-size:13px;font-weight:500;cursor:pointer;user-select:none;white-space:nowrap;padding:0 4px}
.switch input{position:absolute;opacity:0;pointer-events:none}
.switch .track{width:36px;height:20px;border-radius:999px;background:var(--input);position:relative;transition:background .15s}
.switch .thumb{position:absolute;top:2px;left:2px;width:16px;height:16px;border-radius:50%;background:var(--foreground);transition:transform .15s,background .15s;box-shadow:0 1px 2px rgba(0,0,0,.4)}
.switch input:checked+.track{background:var(--primary)}
.switch input:checked+.track .thumb{transform:translateX(16px);background:var(--primary-fg)}
.switch input:focus-visible+.track{box-shadow:0 0 0 3px var(--ring)}
/* alert */
#banner{display:none;margin:12px 16px 0;border:1px solid var(--border);border-radius:10px;padding:10px 14px;font-size:13.5px;gap:10px;align-items:center;flex-wrap:wrap;background:var(--card)}
#banner.warn{border-color:rgba(251,191,36,.35);color:#fde68a;background:rgba(251,191,36,.06)}
#banner.bad{border-color:rgba(248,113,113,.4);color:#fecaca;background:rgba(239,68,68,.07)}
/* layout */
main{flex:1;display:grid;grid-template-columns:330px minmax(0,1fr) 340px;min-height:0}
@media (max-width:1180px){main{grid-template-columns:300px minmax(0,1fr)}#logpane{display:none}main.showlog #logpane{display:flex;position:fixed;right:0;top:0;bottom:0;width:360px;z-index:20;background:var(--background);border-left:1px solid var(--border);box-shadow:-20px 0 40px rgba(0,0,0,.6)}}
@media (min-width:1181px){#bLog{display:none}}
section{min-height:0;display:flex;flex-direction:column}
#left{border-right:1px solid var(--border)}
#logpane{border-left:1px solid var(--border)}
.ph{padding:12px;display:flex;gap:8px;align-items:center}
.ph h2{font-size:14px;font-weight:600;margin:0;flex:1;letter-spacing:-.01em}
.scroll{overflow:auto;flex:1;min-height:0}
::-webkit-scrollbar{width:10px;height:10px}::-webkit-scrollbar-thumb{background:#27272a;border-radius:999px;border:3px solid var(--background)}::-webkit-scrollbar-track{background:transparent}
.search{position:relative;flex:1}
.search svg{position:absolute;left:10px;top:9px;width:16px;height:16px;color:var(--dim)}
.search input{width:100%;padding-left:34px}
.tools{display:flex;gap:8px;align-items:center;padding:0 12px 12px;font-size:13px;color:var(--muted-fg);flex-wrap:wrap;border-bottom:1px solid var(--border)}
.tools label{display:flex;gap:7px;align-items:center;cursor:pointer;white-space:nowrap}
.tools select{height:30px;font-size:12.5px}
#venue{flex:1 1 100%;height:34px;font-size:13.5px;color:var(--foreground)}
/* sidebar list */
.rhead{padding:12px 16px 10px;font-size:13px}
.rhead .r1{display:flex;align-items:center;gap:8px}
.rhead .rl{flex:1;min-width:0;overflow:hidden;text-overflow:ellipsis;white-space:nowrap;font-weight:600;font-size:13.5px}
.rhead .r2{display:flex;align-items:center;gap:10px;margin-top:4px}
.rhead .r2 .prog .bar{width:90px}
.rhead .cnt{font-size:12px;color:var(--sky);font-weight:500}
.rhead .p{display:block;margin-top:4px;font:11px var(--mono);color:var(--dim);overflow:hidden;text-overflow:ellipsis;white-space:nowrap;direction:rtl;text-align:left}
.rhead .tb{display:flex;gap:2px;flex:none}
.rhead .tb button{width:28px;height:28px;padding:0;color:var(--muted-fg)}
.rhead .tb button:hover{color:var(--foreground)}
/* 会場（大見出し・色分け・スクロールしても上に残る） */
.vhead{position:sticky;top:0;z-index:2;display:flex;align-items:center;gap:10px;margin-top:8px;padding:9px 12px 9px 14px;background:var(--background);border-top:1px solid var(--border);border-bottom:1px solid var(--border);cursor:pointer;user-select:none}
.vhead::before{content:"";position:absolute;left:0;top:0;bottom:0;width:3px;background:var(--vc)}
.vhead:hover{background:#0f0f12}
.vhead .vic{width:26px;height:26px;border-radius:7px;display:grid;place-items:center;flex:none;color:var(--vc);background:color-mix(in srgb,var(--vc) 16%,transparent);border:1px solid color-mix(in srgb,var(--vc) 35%,transparent)}
.vhead .vic svg{width:15px;height:15px}
.vhead .vn{font-size:15px;font-weight:700;letter-spacing:-.01em;flex:1;min-width:0;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
.vhead .cnt{font-size:12px;color:var(--muted-fg);white-space:nowrap}
.chev{display:inline-grid;place-items:center;color:var(--dim);transition:transform .15s}
.chev svg{width:15px;height:15px}
.fold .chev{transform:rotate(-90deg)}
.vhead.fold{border-bottom-color:transparent}
.flashh{animation:flashbg 2.5s ease-out}
/* セッション（折りたたみ） */
.shead{display:flex;gap:6px;align-items:center;margin:6px 8px 2px;padding:6px 8px;border-radius:var(--radius);font-size:12.5px;font-weight:500;color:#d4d4d8;cursor:pointer;user-select:none}
.shead:hover{background:var(--muted)}
.shead .sn{flex:1;min-width:0;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
.shead .sep{color:var(--dim)}
.shead .cnt{font:11.5px var(--mono);color:var(--dim)}
.shead.fold{color:var(--muted-fg)}
.pdot{width:7px;height:7px;border-radius:50%;background:var(--amber);flex:none;animation:pulse 1.2s infinite}
.grp.hier{margin-left:26px}
.grp.hier::after{content:"";position:absolute;left:-11px;top:4px;bottom:4px;width:1px;background:var(--border)}
.vbadge{display:inline-flex;align-items:center;gap:6px;height:24px;padding:0 9px 0 7px;border-radius:7px;font-size:13px;font-weight:600;color:var(--foreground);background:color-mix(in srgb,var(--vc) 14%,transparent);border:1px solid color-mix(in srgb,var(--vc) 38%,transparent)}
.vbadge svg{width:14px;height:14px;color:var(--vc)}
.vdot{display:inline-block;width:8px;height:8px;border-radius:3px;background:var(--vc);margin-right:6px;vertical-align:0}
.grp{margin:1px 8px;padding:8px 10px;border-radius:var(--radius);cursor:pointer;position:relative;transition:background .12s;scroll-margin-top:60px}
.grp:hover{background:var(--muted)}
.grp.sel{background:var(--accent)}
.grp.flash{animation:flashbg 2.5s ease-out}
.grp .n{display:flex;gap:8px;align-items:center}
.grp .nm{flex:1;overflow:hidden;text-overflow:ellipsis;white-space:nowrap;font-size:13.5px;font-weight:500}
.grp.unread .nm{font-weight:600}
/* 受付状況：受付済み=緑 / 未受付=グレー / コピー中=黄 */
.grp .sti{display:inline-grid;place-items:center;flex:none}
.grp .sti svg{width:16px;height:16px}
.grp.st-recv{background:rgba(16,185,129,.08);box-shadow:inset 3px 0 0 var(--emerald)}
.grp.st-recv:hover{background:rgba(16,185,129,.13)}
.grp.st-recv .sti{color:var(--emerald)}
.grp.st-none .sti{color:#52525b}
.grp.st-none .nm{color:var(--muted-fg)}
.grp.st-copying{background:rgba(245,158,11,.08);box-shadow:inset 3px 0 0 var(--amber)}
.grp.st-copying .sti{color:var(--amber)}
.grp.st-copying .sti svg{animation:spin 1.1s linear infinite}
.grp.sel{background:var(--accent)}
@keyframes spin{to{transform:rotate(360deg)}}
.prog{display:inline-flex;align-items:center;gap:6px;font:500 11.5px var(--mono);color:var(--muted-fg);white-space:nowrap}
.prog .bar{width:42px;height:5px;border-radius:999px;background:var(--accent);overflow:hidden;flex:none}
.prog .bar i{display:block;height:100%;background:var(--emerald);border-radius:999px}
.prog.done{color:var(--emerald)}
.prog.zero{color:var(--dim)}
.rtag{display:inline-flex;align-items:center;gap:5px;height:22px;padding:0 8px;border-radius:6px;font-size:12px;font-weight:600}
.rtag svg{width:14px;height:14px}
.rtag.recv{background:rgba(16,185,129,.12);color:var(--emerald);border:1px solid rgba(16,185,129,.3)}
.rtag.none{background:var(--muted);color:var(--muted-fg);border:1px solid var(--border)}
.rtag.copying{background:rgba(245,158,11,.12);color:var(--amber);border:1px solid rgba(245,158,11,.3)}
.grp .pre{color:var(--dim);font-weight:400}
.grp .ago{color:var(--dim);font-size:11.5px;white-space:nowrap}
.badge{display:inline-flex;align-items:center;justify-content:center;background:var(--sky);color:#082f49;font-size:11px;font-weight:600;border-radius:999px;padding:0 6px;min-width:18px;height:18px}
.meta{color:var(--muted-fg);font-size:12px;display:flex;gap:4px 8px;flex-wrap:wrap;margin-top:4px;align-items:center}
.chip{display:inline-flex;align-items:center;height:19px;font:500 11px var(--mono);padding:0 6px;border:1px solid var(--border);border-radius:6px;color:var(--muted-fg)}
.c-PPT{color:#fdba74}.c-KEY{color:#7dd3fc}.c-PDF{color:#fca5a5}.c-動画{color:#c4b5fd}.c-音声{color:#6ee7b7}.c-画像{color:#fde68a}
.tag,.kind{display:inline-flex;align-items:center;gap:4px;height:20px;padding:0 7px;border-radius:6px;font-size:11.5px;font-weight:500;white-space:nowrap;border:1px solid transparent;line-height:1}
.t-ok,.k-add{background:rgba(16,185,129,.12);color:var(--emerald);border-color:rgba(16,185,129,.25)}
.t-warn,.k-mod{background:rgba(245,158,11,.12);color:var(--amber);border-color:rgba(245,158,11,.25)}
.t-bad,.k-del{background:rgba(239,68,68,.12);color:var(--red);border-color:rgba(239,68,68,.3)}
.t-info,.k-acc{background:rgba(14,165,233,.12);color:var(--sky);border-color:rgba(14,165,233,.25)}
.k-ren{background:rgba(139,92,246,.12);color:var(--violet);border-color:rgba(139,92,246,.28)}
.t-dim{background:var(--muted);color:var(--muted-fg);border-color:var(--border)}
.copying{color:var(--amber);animation:pulse 1.2s infinite}
.empty{padding:48px 24px;color:var(--muted-fg);text-align:center;line-height:1.8;font-size:13.5px}
.empty .ico{width:44px;height:44px;border-radius:12px;border:1px solid var(--border);display:grid;place-items:center;margin:0 auto 14px;color:var(--muted-fg);background:var(--card)}
.empty .ico svg{width:20px;height:20px}
.empty b{color:var(--foreground);font-weight:600;display:block;margin-bottom:4px}
/* folder */
.fh{padding:20px 24px 16px;border-bottom:1px solid var(--border);position:sticky;top:0;background:rgba(9,9,11,.92);backdrop-filter:blur(8px);z-index:3}
.crumb{color:var(--muted-fg);font-size:13px;display:flex;gap:6px;flex-wrap:wrap;align-items:center}
.crumb svg{width:14px;height:14px;color:var(--dim)}
.crumb b{color:var(--foreground);font-weight:500}
.fh h1{margin:6px 0 6px;font-size:24px;font-weight:600;letter-spacing:-.02em;word-break:break-all;line-height:1.25}
.facts{color:var(--muted-fg);font-size:13px;display:flex;gap:4px 16px;flex-wrap:wrap;align-items:center}
.acts{display:flex;gap:8px;margin-top:12px;flex-wrap:wrap;align-items:center}
.pathline{font:11.5px var(--mono);color:var(--dim);word-break:break-all;margin-top:10px;user-select:all}
.sec{padding:20px 24px 0}
.sec h3{margin:0 0 10px;font-size:15px;font-weight:600;letter-spacing:-.01em;display:flex;align-items:center;gap:8px}
.sec h3 small{font-size:12.5px;font-weight:400;color:var(--muted-fg)}
.ana{border:1px solid var(--border);border-radius:12px;margin:0 0 12px;background:var(--card);overflow:hidden;box-shadow:0 1px 2px rgba(0,0,0,.3)}
.ana .hd{display:flex;gap:10px;align-items:center;padding:12px 16px;border-bottom:1px solid var(--border);flex-wrap:wrap}
.ana .hd .fn{font-weight:600;word-break:break-all;flex:1;min-width:150px}
.ana .hd .x{font-size:12.5px;color:var(--muted-fg)}
.ana table{width:100%;border-collapse:collapse;font-size:13px}
.ana td{padding:10px 16px;border-top:1px solid var(--border);vertical-align:top}
.ana tr:first-child td{border-top:0}
.ana td.k{width:120px;color:var(--muted-fg);white-space:nowrap}
.ana td.v .sub{display:block;color:#d4d4d8;font-size:12.5px;word-break:break-all;margin-top:5px}
.ana td.v .sub b{font-weight:600}
.ana .msg{padding:10px 16px;color:#fecaca;font-size:13px}
.evlist,.tcard{border:1px solid var(--border);border-radius:12px;background:var(--card);overflow:hidden;box-shadow:0 1px 2px rgba(0,0,0,.3)}
.evc{padding:12px 16px;border-top:1px solid var(--border)}
.evc:first-child{border-top:0}
.evc.u{background:rgba(56,189,248,.05)}
.evc .top{display:flex;gap:8px;align-items:center;flex-wrap:wrap;font-size:13px}
.evc .t{font-size:12px;color:var(--muted-fg)}
.evc ul{margin:8px 0 0;padding:0;list-style:none;font-size:13px}
.evc li{display:flex;gap:8px;padding:2px 0;align-items:baseline}
.evc li .op{font:600 12px var(--mono);width:16px;text-align:center;flex:none}
.evc li .x{color:var(--muted-fg);font-size:12px;white-space:nowrap}
.evc li .fn{word-break:break-all}
.o-add{color:var(--emerald)}.o-mod{color:var(--amber)}.o-del{color:var(--red)}.o-ren{color:var(--violet)}
table.files{width:100%;border-collapse:collapse;font-size:13px}
table.files th{text-align:left;font-weight:500;font-size:12.5px;color:var(--muted-fg);padding:0 12px;height:38px;border-bottom:1px solid var(--border);background:var(--card);position:sticky;top:0}
table.files td{padding:9px 12px;border-bottom:1px solid var(--border);vertical-align:middle}
table.files tr:last-child td{border-bottom:0}
table.files tbody tr:hover td{background:rgba(39,39,42,.45)}
table.files tr.dir td{color:var(--muted-fg)}
table.files td.nm{word-break:break-all}
table.files td.num{color:var(--muted-fg);white-space:nowrap;text-align:right;font-variant-numeric:tabular-nums}
table.files td.tm{color:var(--muted-fg);white-space:nowrap;font-variant-numeric:tabular-nums}
table.files tr.hl-add td.nm{color:var(--emerald)}table.files tr.hl-mod td.nm{color:var(--amber)}table.files tr.hl-ren td.nm{color:var(--violet)}
table.files tr.pend td.nm{color:var(--amber)}
.stl{font-size:12px;font-weight:500;white-space:nowrap}
.memo{border:1px solid rgba(250,204,21,.35);border-radius:12px;background:rgba(250,204,21,.06);margin:0 0 10px;overflow:hidden}
.memo .mh{display:flex;gap:10px;align-items:baseline;padding:8px 14px;border-bottom:1px solid rgba(250,204,21,.2);font-size:12.5px;color:var(--muted-fg)}
.memo .mh b{color:#fde68a;font-weight:600;word-break:break-all}
.memo .mb{margin:0;padding:10px 14px;font:14px/1.6 var(--sans,inherit);white-space:pre-wrap;word-break:break-word;max-height:260px;overflow:auto;color:var(--foreground)}
.memo .dim,.memo-more{color:var(--dim);font-size:12.5px}
table.optab{border-collapse:collapse;width:100%}table.optab th{text-align:left;font-weight:500;color:var(--muted-fg);font-size:12.5px;padding:2px 6px}
table.optab td{padding:3px 6px}table.optab select{width:100%}
.opday{display:inline-flex;align-items:center;gap:6px}.opday select{font-size:12.5px;padding:2px 6px}
.gone{margin:20px 24px 0;padding:12px 16px;border:1px solid rgba(248,113,113,.4);border-radius:10px;color:#fecaca;background:rgba(239,68,68,.07);font-size:13.5px}
/* log */
.ev{margin:2px 8px;padding:10px 12px;border-radius:10px;cursor:pointer;transition:background .12s}
.ev:hover{background:var(--muted)}
.ev.u{background:rgba(56,189,248,.06)}
.ev .top{display:flex;gap:8px;align-items:center}
.ev .t{font-size:12px;color:var(--dim);white-space:nowrap;font-variant-numeric:tabular-nums}
.ev .ti{font-weight:600;font-size:13.5px;overflow:hidden;text-overflow:ellipsis;white-space:nowrap;flex:1}
.ev.u .ti::before{content:"";display:inline-block;width:6px;height:6px;border-radius:50%;background:var(--sky);margin-right:6px;vertical-align:2px}
.ev .wh{font-size:12px;color:var(--muted-fg);margin-top:2px}
.ev .sm{font-size:13px;color:#e4e4e7;margin-top:2px}
.ev .dt{font-size:12px;color:var(--muted-fg);word-break:break-all}
.ev .an{font-size:12px;margin-top:4px;color:#d4d4d8}
.ev .an.w{color:var(--amber)}
.ev .rl{font-size:11px;color:var(--dim)}
.ws{display:inline-flex;align-items:center;height:18px;font-size:10.5px;font-weight:600;color:var(--amber);border:1px solid rgba(245,158,11,.35);border-radius:6px;padding:0 5px}
/* dialog */
#modal{position:fixed;inset:0;background:rgba(0,0,0,.65);backdrop-filter:blur(2px);display:none;align-items:flex-start;justify-content:center;z-index:50;overflow:auto;padding:48px 16px}
#modal.open{display:flex}
.dlg{background:var(--background);border:1px solid var(--border);border-radius:14px;width:min(880px,100%);padding:24px;box-shadow:0 25px 60px rgba(0,0,0,.7)}
.dlg h2{margin:0;font-size:18px;font-weight:600;letter-spacing:-.01em}
.dlg .desc{margin:4px 0 0;color:var(--muted-fg);font-size:13.5px}
.dlg h3{margin:22px 0 10px;padding-top:20px;border-top:1px solid var(--border);font-size:14px;font-weight:600}
.dlg .hint{color:var(--muted-fg);font-size:12.5px;margin:8px 0 0;line-height:1.7}
.dlg .hint b{color:var(--foreground);font-weight:600}
.rrow{display:grid;grid-template-columns:160px 1fr 110px auto auto auto;gap:8px;align-items:center;margin-bottom:8px}
.rrow input[type=text]{width:100%}
.rrow label{display:flex;gap:6px;align-items:center;font-size:13px;color:var(--muted-fg);white-space:nowrap}
.addrow{display:grid;grid-template-columns:1fr auto;gap:8px;margin-top:4px}
.addrow2{display:grid;grid-template-columns:minmax(0,1fr) 120px auto;gap:8px;margin-top:8px}
.grid2{display:grid;grid-template-columns:auto 1fr;gap:10px 14px;align-items:center;font-size:13.5px}
.grid2 input[type=number]{width:90px}
.checks{display:flex;flex-wrap:wrap;gap:10px 18px;font-size:13.5px}
.checks label,.lbl{display:flex;gap:8px;align-items:center;cursor:pointer}
textarea#ig,textarea#coi{width:100%;height:110px;font:12.5px var(--mono)}
textarea#coi{height:100px}
.foot{display:flex;justify-content:space-between;gap:8px;margin-top:24px;padding-top:16px;border-top:1px solid var(--border);align-items:center}
.err{color:var(--red);font-size:13px;white-space:pre-wrap;margin-top:10px}
#toast{position:fixed;right:16px;bottom:16px;background:var(--card);border:1px solid var(--border);border-radius:10px;padding:12px 16px;display:none;z-index:60;max-width:min(440px,80vw);font-size:13.5px;box-shadow:0 10px 30px rgba(0,0,0,.6)}
/* 会場オペレーターモード：コピー状況 */
.cp{display:inline-flex;align-items:center;gap:3px;height:19px;padding:0 6px;border-radius:6px;font-size:11px;font-weight:600;border:1px solid var(--border);color:var(--dim);white-space:nowrap}
.cp svg{width:11px;height:11px}
.cp-ok{color:var(--emerald);border-color:rgba(16,185,129,.35);background:rgba(16,185,129,.1)}
.cp-run{color:var(--amber);border-color:rgba(245,158,11,.35)}
.cp-run svg{animation:spin 1.1s linear infinite}
.cp-warn{color:var(--amber);border-color:rgba(245,158,11,.45);background:rgba(245,158,11,.1)}
.cp-bad{color:var(--red);border-color:rgba(239,68,68,.45);background:rgba(239,68,68,.1)}
#opbar{display:none;align-items:center;gap:8px 18px;padding:7px 16px;border-bottom:1px solid var(--border);font-size:12.5px;flex:none;flex-wrap:wrap;background:linear-gradient(90deg,rgba(139,92,246,.09),transparent 60%)}
#opbar .opt{display:inline-flex;align-items:center;gap:7px;font-weight:600;color:var(--violet);white-space:nowrap}
#opbar .opt b{color:var(--foreground);font-size:13px}
#opbar .od{display:inline-flex;align-items:center;gap:7px;white-space:nowrap;min-width:0;max-width:440px}
#opbar .od .l{font-weight:600}
#opbar .od .m{font:500 11.5px var(--mono);color:var(--muted-fg)}
#opbar .od .p{font:11px var(--mono);color:var(--dim);overflow:hidden;text-overflow:ellipsis;min-width:0}
#opbar .od.off .m{color:var(--red)}
#opbar .act{display:inline-flex;align-items:center;gap:7px;color:var(--amber);white-space:nowrap;min-width:0}
#opbar .act svg{width:13px;height:13px;animation:spin 1.1s linear infinite}
#opbar .act .bar{width:80px;height:5px;border-radius:999px;background:var(--accent);overflow:hidden;flex:none}
#opbar .act .bar i{display:block;height:100%;background:var(--amber)}
.dest{display:flex;gap:10px;align-items:center;flex-wrap:wrap}
.dest b{font-size:13.5px}
.dest .pathline{flex:1 1 100%;margin-top:2px}
.drow{display:grid;grid-template-columns:140px minmax(0,1fr) auto auto auto;gap:8px;align-items:center;margin-bottom:8px}
.drow input[type=text]{width:100%}
.drow label{display:flex;gap:6px;align-items:center;font-size:13px;color:var(--muted-fg);white-space:nowrap}
#opBox select{min-width:240px}
/* 差し替え・受信の進み具合 */
.t-repl,.k-repl{background:rgba(139,92,246,.15);color:#c4b5fd;border-color:rgba(139,92,246,.4)}
.rx{flex:1 1 100%;display:flex;align-items:center;gap:8px;min-width:0;font:500 11.5px var(--mono);color:var(--amber)}
.rx .rbar{flex:1 1 auto;max-width:180px;min-width:60px;height:6px;border-radius:999px;background:rgba(245,158,11,.15);overflow:hidden}
.rx .rbar i{display:block;height:100%;border-radius:999px;background:var(--amber)}
.rx .rbar.ind i{width:100%;background:repeating-linear-gradient(-45deg,rgba(251,191,36,.95) 0 7px,rgba(251,191,36,.35) 7px 14px);background-size:20px 20px;animation:stripe .8s linear infinite}
.rx .rt{white-space:nowrap;overflow:hidden;text-overflow:ellipsis;min-width:0}
.bp .rx .rbar{flex:0 0 56px;min-width:0}
.rx.op{color:#c4b5fd}.rx.op .rbar{background:rgba(139,92,246,.18)}.rx.op .rbar i{background:var(--violet)}
@keyframes stripe{to{background-position:20px 0}}
.vfmt{display:block;margin-top:3px;font-size:12px;color:var(--muted-fg)}
.vfmt b{font-weight:600}
/* 表示切替（リスト / 会場ボード） */
.seg{display:inline-flex;border:1px solid var(--border);border-radius:var(--radius);overflow:hidden;flex:none;box-shadow:0 1px 2px rgba(0,0,0,.25)}
.seg button{height:30px;border:0;border-radius:0;box-shadow:none;background:transparent;color:var(--muted-fg);padding:0 12px;font-size:12.5px}
.seg button+button{border-left:1px solid var(--border)}
.seg button:hover{background:var(--muted);color:var(--foreground)}
.seg button[aria-selected=true]{background:var(--accent);color:var(--foreground)}
.seg button svg{width:15px;height:15px}
@media (max-width:1280px){.seg button .lb{display:none}.seg button{padding:0 10px}}
/* 会場ボード */
#boardpane{display:none}
#dhead{display:none}
main.vboard{grid-template-columns:minmax(0,1fr)}
main.vboard #left,main.vboard #logpane{display:none}
main.vboard #boardpane{display:flex}
main.vboard.showlog #logpane{display:flex;position:fixed;right:0;top:0;bottom:0;width:360px;z-index:35;background:var(--background);border-left:1px solid var(--border);box-shadow:-20px 0 40px rgba(0,0,0,.6)}
main.vboard #center{position:fixed;top:0;right:0;bottom:0;width:min(820px,94vw);z-index:30;background:var(--background);border-left:1px solid var(--border);box-shadow:-24px 0 48px rgba(0,0,0,.65);transform:translateX(104%);transition:transform .18s ease-out;visibility:hidden}
main.vboard.drawer #center{transform:none;visibility:visible}
main.vboard #dhead{display:flex;align-items:center;gap:8px;padding:8px 12px;border-bottom:1px solid var(--border);flex:none;font-size:12.5px;color:var(--muted-fg)}
#dhead .t{flex:1;min-width:0}
body.vboard #bLog{display:inline-flex}
.bbar{display:flex;align-items:center;gap:8px 16px;padding:10px 16px;border-bottom:1px solid var(--border);font-size:13px;color:var(--muted-fg);flex:none;flex-wrap:wrap}
.bbar b{color:var(--foreground);font-weight:600}
.bbar .prog .bar{width:72px}
.bbar .st{display:inline-flex;align-items:center;gap:6px;white-space:nowrap}
.bbar .st.scp b{color:var(--amber)}.bbar .st.sun b{color:var(--sky)}
.bbar .flt{display:flex;align-items:center;gap:8px 14px;flex-wrap:wrap;margin-left:auto}
.bbar .flt label{display:flex;gap:7px;align-items:center;cursor:pointer;white-space:nowrap}
.bbar .search{flex:none;width:210px}
.bbar .search input{height:30px;font-size:12.5px}
.bbar .search svg{top:7px}
.bbar select{height:30px;font-size:12.5px;max-width:220px}
.bleg{display:flex;gap:14px;align-items:center;padding:7px 16px 0;font-size:12px;color:var(--muted-fg);flex:none;flex-wrap:wrap}
.bleg span{display:inline-flex;gap:6px;align-items:center;white-space:nowrap}
.bleg .sw{width:10px;height:10px;border-radius:3px;display:inline-block}
.board{flex:1;display:grid;grid-auto-flow:column;grid-auto-columns:minmax(270px,460px);gap:12px;padding:10px 16px 16px;overflow-x:auto;overflow-y:hidden;min-height:0;align-items:stretch}
.board>.empty{grid-column:1/-1}
main.vboard.drawer .board{padding-right:calc(min(820px,94vw) + 16px)}
.col{display:flex;flex-direction:column;min-height:0;border:1px solid var(--border);border-radius:12px;background:#0c0c0e;overflow:hidden}
.col .vh{padding:11px 14px 10px;border-top:3px solid var(--vc);background:color-mix(in srgb,var(--vc) 8%,transparent);border-bottom:1px solid var(--border);flex:none}
.col .vh .n{display:flex;align-items:center;gap:8px;font-size:16px;font-weight:700;letter-spacing:-.01em;min-width:0}
.col .vh .n .vn{flex:1;min-width:0;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
.col .vh .n svg{width:16px;height:16px;color:var(--vc);flex:none}
.col .vh .rl{font-size:11px;color:var(--dim);font-weight:500;margin-top:1px;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
.col .vh .s{display:flex;gap:10px;align-items:center;margin-top:6px;font-size:12px;color:var(--muted-fg);flex-wrap:wrap}
.col .vh .s .prog .bar{width:64px}
.col .vh .s .cpg{color:var(--amber);display:inline-flex;align-items:center;gap:5px}
.col .vh .s .cpg svg{width:13px;height:13px;animation:spin 1.1s linear infinite}
.col .vh .s .uc{color:var(--sky);font-weight:500}
.col .list{overflow:auto;padding:4px 8px 10px;flex:1;min-height:0}
.col .list .empty{padding:24px 12px;font-size:12.5px}
.col .ses{display:flex;align-items:center;gap:8px;margin:14px 0 5px;padding:8px 10px;font-size:14.5px;font-weight:700;letter-spacing:-.01em;color:var(--foreground);min-width:0;position:sticky;top:-4px;z-index:1;background:color-mix(in srgb,var(--vc) 17%,#0c0c0e);border:1px solid color-mix(in srgb,var(--vc) 45%,#0c0c0e);border-radius:8px;box-shadow:0 2px 6px rgba(0,0,0,.45)}
.col .list>.ses:first-child{margin-top:6px}
.col .ses{cursor:pointer;user-select:none;flex-wrap:wrap;row-gap:4px}
/* セッションの時刻と進行状況 */
.tl{flex:1 1 100%;display:flex;align-items:center;gap:6px;flex-wrap:wrap;min-width:0;padding-left:22px;font-weight:500}
.shead .tl{padding-left:21px}
.stime{font:600 11.5px var(--mono);color:#e4e4e7;background:rgba(255,255,255,.07);border:1px solid rgba(255,255,255,.12);border-radius:5px;padding:0 6px;height:19px;display:inline-flex;align-items:center}
.sst{font-size:11.5px;font-weight:600;white-space:nowrap}
.sst.done{color:var(--dim)}
.sst.live{color:var(--emerald)}
.sst.live::before{content:"";display:inline-block;width:7px;height:7px;border-radius:50%;background:var(--emerald);margin-right:5px;vertical-align:1px;animation:pulse 1.2s infinite}
.sst.next{color:var(--muted-fg)}
.sst.next.soon{color:var(--amber)}
.sw-un{font-size:11px;font-weight:700;color:#fff;background:rgba(239,68,68,.85);border-radius:5px;padding:0 6px;height:18px;display:inline-flex;align-items:center}
.tbar{flex:1 1 100%;height:4px;border-radius:999px;background:rgba(0,0,0,.35);overflow:hidden;margin:0 0 0 22px}
.tbar i{display:block;height:100%;background:var(--emerald)}
.col .ses.st-done{opacity:.55}
.col .ses.st-done:hover{opacity:.8}
.col .ses.st-live{box-shadow:0 0 0 2px var(--emerald),0 2px 6px rgba(0,0,0,.45)}
.shead{flex-wrap:wrap;row-gap:3px}
.shead.st-done{opacity:.55}
.shead.st-live{background:rgba(16,185,129,.08)}
.dsep{display:flex;align-items:center;gap:8px;margin:14px 2px 2px;font-size:12px;font-weight:700;color:var(--muted-fg);letter-spacing:.04em}
.dsep::after{content:"";flex:1;height:1px;background:var(--border)}
.dsep span{font-size:10.5px;color:#082f49;background:var(--sky);border-radius:999px;padding:0 6px}
.dsep.today{color:var(--foreground)}
.col .list>.dsep:first-child{margin-top:6px}
.dchip{font-size:11px;font-weight:600;color:var(--sky);border:1px solid rgba(56,189,248,.35);border-radius:5px;padding:0 5px;margin-right:6px}
.nowl{display:flex;align-items:center;gap:7px;margin-top:6px;font-size:12px;color:var(--muted-fg);min-width:0}
.nowl b{font-weight:700;color:var(--foreground);flex:none}
.nowl.live b{color:var(--emerald)}
.nowl .nn{color:#e4e4e7;font-weight:600;overflow:hidden;text-overflow:ellipsis;white-space:nowrap;min-width:0}
.nowl .nr{font:500 11.5px var(--mono);white-space:nowrap;flex:none}
.nowl.done b{color:var(--dim);font-weight:500}
.bp,.grp{user-select:none}
/* 会場取得済（「取得済」の目印） */
.bp.st-got{background:rgba(56,189,248,.09);box-shadow:inset 3px 0 0 var(--sky)}
.bp.st-got:hover{background:rgba(56,189,248,.14)}
.bp.st-got .sti{color:var(--sky)}
.grp.st-got{background:rgba(56,189,248,.07);box-shadow:inset 3px 0 0 var(--sky)}
.grp.st-got .sti{color:var(--sky)}
.rtag.got{background:rgba(56,189,248,.12);color:var(--sky);border:1px solid rgba(56,189,248,.3)}
/* 現場の目印（発表終了・取り下げ・会場直・動画有 など） */
.ana details.vok{margin-top:4px}
.ana details.vok summary{cursor:pointer;color:var(--muted-fg);font-size:12.5px;padding:3px 0;user-select:none}
.ana details.vok summary:hover{color:var(--foreground)}
.rtag.done{background:var(--muted);color:#d4d4d8;border:1px solid var(--border)}
.rtag.drop{background:rgba(239,68,68,.1);color:#fca5a5;border:1px solid rgba(239,68,68,.3)}
.rtag.direct{background:rgba(139,92,246,.12);color:var(--violet);border:1px solid rgba(139,92,246,.35)}
.fl{display:inline-flex;align-items:center;height:19px;padding:0 6px;border-radius:6px;font-size:10.5px;font-weight:600;white-space:nowrap;border:1px solid var(--border);color:#d4d4d8;background:rgba(255,255,255,.04);line-height:1}
.fl-warn{color:var(--amber);border-color:rgba(245,158,11,.5);background:rgba(245,158,11,.13)}
.fl-direct{color:var(--violet);border-color:rgba(139,92,246,.5);background:rgba(139,92,246,.13)}
.fl-more{color:var(--muted-fg)}
.facts .fl{height:22px;font-size:11.5px;padding:0 8px}
.t-drop{background:rgba(239,68,68,.1);color:#fca5a5;border-color:rgba(239,68,68,.3)}
.t-done{background:var(--muted);color:#d4d4d8;border-color:var(--border)}
.t-direct{background:rgba(139,92,246,.12);color:var(--violet);border-color:rgba(139,92,246,.35)}
.bp.st-done,.grp.st-done{opacity:.55}
.bp.st-done .sti,.grp.st-done .sti{color:var(--muted-fg)}
.bp.st-drop,.grp.st-drop{opacity:.6}
.bp.st-drop .nm,.grp.st-drop .nm{text-decoration:line-through;color:var(--muted-fg)}
.bp.st-drop .sti,.grp.st-drop .sti{color:var(--red)}
.bp.st-direct,.grp.st-direct{background:rgba(139,92,246,.08);box-shadow:inset 3px 0 0 var(--violet)}
.bp.st-direct .sti,.grp.st-direct .sti{color:var(--violet)}
.bp.st-done:hover,.bp.st-drop:hover,.grp.st-done:hover,.grp.st-drop:hover{opacity:.9}
.mkt{width:100%;border-collapse:collapse;margin-top:4px}
.mkt td{padding:2px 4px 2px 0}
.mkt input[type=text],.mkt select{height:30px;font-size:13px}
tr.mkrow td{color:var(--muted-fg)}
.mkt input{width:100%}
.mkt select{width:100%}
.mkt td:last-child{width:34px}
.mkt .x{width:30px;height:30px;padding:0}
.t-got{background:rgba(56,189,248,.12);color:var(--sky);border-color:rgba(56,189,248,.3)}
.gotc{font:500 11.5px var(--mono);color:var(--sky);white-space:nowrap}
.gotc.done{font-weight:700}
.dhint{font-size:12px;color:var(--amber);white-space:nowrap}
.col .ses:hover{background:color-mix(in srgb,var(--vc) 24%,#0c0c0e)}
.col .ses:focus-visible{outline:2px solid var(--ring);outline-offset:1px}
.col .ses .chev{color:var(--muted-fg);margin-left:-2px}
.col .ses .chev svg{width:16px;height:16px}
.col .ses.fold{margin-bottom:2px;opacity:.92}
.col .ses.fold .sn{color:#d4d4d8}
.col .ses .badge{font-size:10.5px}
.col .vh .n .cf{width:26px;height:26px;padding:0;color:var(--muted-fg);flex:none;margin-left:2px}
.col .vh .n .cf:hover{color:var(--foreground)}
.col .vh .n .cf svg{width:15px;height:15px;color:inherit}
/* 会場ナビ（会場が画面に入りきらないときだけ出す） */
.bnav{display:none;align-items:center;gap:6px;padding:8px 16px 0;flex:none;min-width:0}
.bnav.on{display:flex}
.bnav .nv{width:30px;height:30px;padding:0;flex:none}
.bnav .nv svg{width:16px;height:16px}
.bnav .chips{display:flex;gap:6px;overflow-x:auto;min-width:0;flex:1;scrollbar-width:none}
.bnav .chips::-webkit-scrollbar{display:none}
.vchip{display:inline-flex;align-items:center;gap:6px;height:28px;padding:0 10px;border-radius:999px;border:1px solid var(--border);background:transparent;box-shadow:none;font-size:12.5px;font-weight:600;color:var(--muted-fg);flex:none;white-space:nowrap}
.vchip i{width:8px;height:8px;border-radius:3px;background:var(--vc);flex:none}
.vchip .c{font:500 11px var(--mono);color:var(--dim)}
.vchip .c.done{color:var(--emerald)}
.vchip .badge{height:16px;min-width:16px;font-size:10px;padding:0 5px}
.vchip.vis{color:var(--foreground);border-color:color-mix(in srgb,var(--vc) 55%,var(--border));background:color-mix(in srgb,var(--vc) 12%,transparent)}
.board::-webkit-scrollbar{height:14px}
.board::-webkit-scrollbar-thumb{background:#3f3f46;border:3px solid var(--background);border-radius:999px}
.board::-webkit-scrollbar-thumb:hover{background:#52525b}
.bbar .fb{height:30px;padding:0 10px;font-size:12.5px;color:var(--muted-fg)}
.bbar .fb:hover{color:var(--foreground)}
.col .ses .sn{flex:1;min-width:0;overflow:hidden;white-space:normal;display:-webkit-box;-webkit-line-clamp:2;-webkit-box-orient:vertical;line-height:1.3;word-break:break-all}
.col .ses .sep{color:var(--muted-fg);font-weight:500}
.col .ses .prog{font-size:12px;color:#d4d4d8}
.col .ses .prog.done{color:var(--emerald)}
.col .ses .prog .bar{width:28px;background:rgba(0,0,0,.35)}
.col .ses .prog{gap:4px}
.col .list .bp{margin-left:6px}
.bp{display:flex;align-items:center;flex-wrap:wrap;gap:4px 8px;padding:7px 9px;border-radius:8px;margin:2px 0;font-size:13px;cursor:pointer;position:relative;transition:background .12s;scroll-margin:40px 0}
.bp:hover{background:var(--muted)}
.bp .sti{display:inline-grid;place-items:center;flex:none}
.bp .sti svg{width:16px;height:16px}
.bp .nm{flex:1 1 7.5em;min-width:0;overflow:hidden;text-overflow:ellipsis;white-space:nowrap;font-weight:500}
.bp .tg{display:flex;flex-wrap:wrap;gap:4px;flex:0 1 auto;min-width:0}
.bp .tg .tag{height:19px;font-size:10.5px;padding:0 6px;font-weight:600}
.bp .tg .cp{height:19px}
.bp.st-recv{background:rgba(16,185,129,.09);box-shadow:inset 3px 0 0 var(--emerald)}
.bp.st-recv:hover{background:rgba(16,185,129,.14)}
.bp.st-recv .sti{color:var(--emerald)}
.bp.st-none{color:var(--muted-fg)}
.bp.st-none .nm{font-weight:400}
.bp.st-none .sti{color:#52525b}
.bp.st-copying{background:rgba(245,158,11,.09);box-shadow:inset 3px 0 0 var(--amber)}
.bp.st-copying .sti{color:var(--amber)}
.bp.st-copying .sti svg{animation:spin 1.1s linear infinite}
.bp.unread{outline:1px solid rgba(56,189,248,.6);outline-offset:-1px}
.bp.unread .nm{font-weight:600}
.bp.sel{outline:2px solid #e4e4e7;outline-offset:-2px}
.bp.flash{animation:flashbg 2.5s ease-out}
.bp:focus-visible{outline:2px solid var(--ring);outline-offset:-2px}
@media (max-width:1180px){.bbar .flt{margin-left:0}}
@media (max-width:760px){.rrow{grid-template-columns:1fr 1fr}.rrow .pth{grid-column:1/-1}.addrow2{grid-template-columns:1fr}.drow{grid-template-columns:1fr 1fr}.drow .pth{grid-column:1/-1}}
</style>
</head>
<body>
<header>
  <div class="logo"><span class="mark"><svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.2" stroke-linecap="round"><circle cx="12" cy="12" r="8"/><circle cx="12" cy="12" r="2.5" fill="currentColor" stroke="none"/></svg></span><span>PADDOCK SCOUT<small>SEVENTHWELL · READ ONLY</small></span></div>
  <div id="roots"></div>
  <span id="conn">再接続中…</span>
  <div class="seg" role="tablist" aria-label="表示の切り替え"><button type="button" role="tab" id="vList" data-view="list" title="会場・セッション・演者の一覧と、フォルダの中身"></button><button type="button" role="tab" id="vBoard" data-view="board" title="全会場を横に並べて受付状況を一覧"></button></div>
  <div class="hbtns">
    <label class="switch" title="更新があったフォルダを自動で表示（操作中の15秒間は切り替えない）"><input type="checkbox" id="swFollow"><span class="track"><span class="thumb"></span></span>自動表示</label>
    <span class="vsep"></span>
    <button id="bLog" class="ghost"></button>
    <button id="bTest" class="ghost" title="デスクトップ通知が出るか確認"></button>
    <button id="bAll" class="ghost"></button>
    <button id="bCfg"></button>
    <button id="bQuit" class="ghost" title="アプリを終了">終了</button>
  </div>
</header>
<div id="opbar"></div>
<div id="banner"></div>
<main id="main">
  <section id="left">
    <div class="ph"><div class="search"><span id="qi"></span><input id="q" type="text" placeholder="演者・セッションを検索" autocomplete="off"></div></div>
    <div class="tools">
      <select id="venue" title="この会場だけ表示・通知"></select>
      <select id="lday" title="表示する日（日ごとのフォルダがあるとき）" style="display:none"></select>
      <label><input type="checkbox" id="onlyU">未確認のみ</label>
      <label><input type="checkbox" id="onlyN">未受付のみ</label>
      <span style="flex:1"></span>
      <select id="sort"><option value="name">会場・セッション順</option><option value="recent">変更が新しい順</option><option value="unread">未確認を上に</option></select>
    </div>
    <div class="scroll" id="groups"></div>
  </section>
  <section id="boardpane">
    <div class="bbar">
      <span class="st" id="bTot"></span>
      <span class="st scp" id="bCp"></span>
      <span class="st sun" id="bUn"></span>
      <div class="flt">
        <span style="display:inline-flex;gap:2px"><button class="ghost fb" id="bOpenAll" title="すべてのセッションを開く"></button><button class="ghost fb" id="bCloseAll" title="すべてのセッションを閉じる（演者を隠してコンパクトに）"></button></span>
        <div class="search"><span id="bqi"></span><input id="bq" type="text" placeholder="演者・セッションを検索" autocomplete="off"></div>
        <select id="bday" title="表示する日。day1などの名前のときは、選んだ日を「今日」として進行状況を出します（翌日になると自動で次の日へ）" style="display:none"></select>
        <span id="bdayhint" class="dhint" style="display:none">← 今日の日を選ぶと進行状況が出ます</span>
        <select id="bvenue" title="この会場だけ表示・通知"></select>
        <label><input type="checkbox" id="bOnlyU">未確認のみ</label>
        <label><input type="checkbox" id="bOnlyN">未受付のみ</label>
      </div>
    </div>
    <div class="bleg"><span><i class="sw" style="background:var(--emerald)"></i>受付済み</span><span><i class="sw" style="background:var(--sky)"></i>会場取得済</span><span><i class="sw" style="background:var(--amber)"></i>コピー中</span><span><i class="sw" style="border:1.5px dashed #52525b"></i>未受付</span><span><i class="sw" style="background:var(--violet)"></i>会場直</span><span style="opacity:.6"><i class="sw" style="background:#71717a"></i>発表終了</span><span style="opacity:.7;text-decoration:line-through">取り下げ</span><span><i class="sw" style="outline:1px solid var(--sky);outline-offset:-1px"></i>未確認（新着）</span><span style="color:var(--dim)">演者をクリックすると中身と解析結果を表示</span></div>
    <div class="bnav" id="bnav"><button class="ghost nv" id="bPrev" title="前の会場へ（←キー）"></button><div class="chips" id="bchips"></div><button class="ghost nv" id="bNext" title="次の会場へ（→キー）"></button></div>
    <div class="board" id="board"></div>
  </section>
  <section id="center"><div id="dhead"><span class="t">フォルダの中身</span><button class="ghost" id="bDClose" title="閉じる（Esc）"></button></div><div class="scroll" id="fold"></div></section>
  <section id="logpane">
    <div class="ph" style="border-bottom:1px solid var(--border)"><h2>変更ログ</h2><button class="ghost" id="bLogClose" style="display:none">閉じる</button></div>
    <div class="scroll" id="log"></div>
  </section>
</main>
<div id="modal"></div>
<div id="toast"></div>
<script>
"use strict";
/* 専用のウィンドウ（exe）とのやりとり：画面が出た・前に出す */
const SH=c=>{try{window.__TAURI__.core.invoke(c).catch(()=>{})}catch(e){}};SH("ready");
const TOKEN="__TOKEN__";
const APPKIND="__APPKIND__";        /* watch / reception / operator */
const SV=(d)=>`<svg class="i" viewBox="0 0 24 24">${d}</svg>`;
const IC={
 search:SV('<circle cx="11" cy="11" r="7"/><path d="m20 20-3.5-3.5"/>'),
 bell:SV('<path d="M6 8a6 6 0 0 1 12 0c0 7 3 9 3 9H3s3-2 3-9"/><path d="M10.3 21a1.94 1.94 0 0 0 3.4 0"/>'),
 check2:SV('<path d="M18 6 7 17l-5-5"/><path d="m22 10-7.5 7.5L13 16"/>'),
 cog:SV('<path d="M20 7h-9"/><path d="M14 17H5"/><circle cx="17" cy="17" r="3"/><circle cx="7" cy="7" r="3"/>'),
 cols:SV('<rect width="18" height="18" x="3" y="3" rx="2"/><path d="M9 3v18"/><path d="M15 3v18"/>'),
 list:SV('<path d="M8 6h13"/><path d="M8 12h13"/><path d="M8 18h13"/><path d="M3 6h.01"/><path d="M3 12h.01"/><path d="M3 18h.01"/>'),
 folder:SV('<path d="M20 20a2 2 0 0 0 2-2V8a2 2 0 0 0-2-2h-7.9a2 2 0 0 1-1.69-.9L9.6 3.9A2 2 0 0 0 7.93 3H4a2 2 0 0 0-2 2v13a2 2 0 0 0 2 2Z"/>'),
 ext:SV('<path d="M15 3h6v6"/><path d="M10 14 21 3"/><path d="M18 13v6a2 2 0 0 1-2 2H5a2 2 0 0 1-2-2V8a2 2 0 0 1 2-2h6"/>'),
 copy:SV('<rect x="8" y="8" width="14" height="14" rx="2"/><path d="M4 16c-1.1 0-2-.9-2-2V4c0-1.1.9-2 2-2h10c1.1 0 2 .9 2 2"/>'),
 chev:SV('<path d="m9 18 6-6-6-6"/>'),
 chevL:SV('<path d="m15 18-6-6 6-6"/>'),
 alert:SV('<path d="m21.73 18-8-14a2 2 0 0 0-3.48 0l-8 14A2 2 0 0 0 4 21h16a2 2 0 0 0 1.73-3"/><path d="M12 9v4"/><path d="M12 17h.01"/>'),
 info:SV('<circle cx="12" cy="12" r="10"/><path d="M12 16v-4"/><path d="M12 8h.01"/>'),
 inbox:SV('<path d="M22 12h-6l-2 3h-4l-2-3H2"/><path d="M5.45 5.11 2 12v6a2 2 0 0 0 2 2h16a2 2 0 0 0 2-2v-6l-3.45-6.89A2 2 0 0 0 16.76 4H7.24a2 2 0 0 0-1.79 1.11z"/>'),
 file:SV('<path d="M15 2H6a2 2 0 0 0-2 2v16a2 2 0 0 0 2 2h12a2 2 0 0 0 2-2V7Z"/><path d="M14 2v4a2 2 0 0 0 2 2h4"/>'),
 plus:SV('<path d="M5 12h14"/><path d="M12 5v14"/>'),
 x:SV('<path d="M18 6 6 18"/><path d="m6 6 12 12"/>'),
 building:SV('<path d="M6 22V4a2 2 0 0 1 2-2h8a2 2 0 0 1 2 2v18Z"/><path d="M6 12H4a2 2 0 0 0-2 2v6a2 2 0 0 0 2 2h2"/><path d="M18 9h2a2 2 0 0 1 2 2v9a2 2 0 0 1-2 2h-2"/><path d="M10 6h4"/><path d="M10 10h4"/><path d="M10 14h4"/><path d="M10 18h4"/>'),
 down:SV('<path d="m6 9 6 6 6-6"/>'),
 ok:SV('<circle cx="12" cy="12" r="10"/><path d="m9 12 2 2 4-4"/>'),
 todo:SV('<circle cx="12" cy="12" r="10" stroke-dasharray="3.2 3"/>'),
 spin:SV('<path d="M21 12a9 9 0 1 1-6.22-8.56"/>'),
 expand:SV('<path d="m7 15 5 5 5-5"/><path d="m7 9 5-5 5 5"/>'),
 collapse:SV('<path d="m7 20 5-5 5 5"/><path d="m7 4 5 5 5-5"/>'),
 chk:SV('<path d="M20 6 9 17l-5-5"/>'),
 flag:SV('<path d="M4 15s1-1 4-1 5 2 8 2 4-1 4-1V3s-1 1-4 1-5-2-8-2-4 1-4 1z"/><path d="M4 22v-7"/>'),
 ban:SV('<circle cx="12" cy="12" r="10"/><path d="m4.9 4.9 14.2 14.2"/>'),
 direct:SV('<path d="M15 3h4a2 2 0 0 1 2 2v14a2 2 0 0 1-2 2h-4"/><path d="m10 17 5-5-5-5"/><path d="M15 12H3"/>'),
 hd:SV('<path d="M22 12H2"/><path d="M5.45 5.11 2 12v6a2 2 0 0 0 2 2h16a2 2 0 0 0 2-2v-6l-3.45-6.89A2 2 0 0 0 16.76 4H7.24a2 2 0 0 0-1.79 1.11z"/><path d="M6 16h.01"/><path d="M10 16h.01"/>'),
};
const KIND={incoming:["受信中","mod"],folder_new:["新規フォルダ","acc"],add:["追加","add"],mod:["更新","mod"],rename:["名前変更","ren"],del:["削除","del"],folder_rename:["フォルダ名変更","ren"],folder_del:["フォルダ削除","del"],offline:["接続断","del"],online:["復帰","add"],copied:["コピー完了","add"],copy_err:["コピー要確認","del"]};
const OPS={add:["＋","add","追加"],mod:["✎","mod","更新"],rename:["↔","ren","名前変更"],del:["−","del","削除"],dir_add:["＋","add","フォルダ追加"],dir_del:["−","del","フォルダ削除"],folder_rename:["↔","ren","フォルダ名変更"],copy:["⇢","add","コピー"]};
/* コピー状況（会場オペレーターモード） */
const CPL={ok:["コピー済み","ok"],todo:["コピー待ち","dim"],copying:["コピー中","run"],wait:["受信完了待ち","dim"],srcbusy:["NAS側で使用中","warn"],busy:["差し替え待ち","warn"],edited:["コピー先で変更あり","warn"],err:["エラー","bad"],off:["接続できません","bad"]};
const MKC={recv:"t-ok",got:"t-got",done:"t-done",drop:"t-drop",direct:"t-direct",warn:"t-warn",info:"t-dim"};
const MKR={recv:"受付済",got:"会場取得済",done:"発表終了",drop:"演題取り下げ",direct:"会場直",warn:"注意",info:"表示だけ"};
const OPON=()=>!!(S&&S.op&&S.op.enabled);
const opDests=()=>OPON()?S.op.dests.filter(d=>d.enabled):[];
function cpPill(label,st,msg){const x=CPL[st]||[st,"dim"];const ic=st==="ok"?IC.chk:st==="copying"?IC.spin:"";
  return `<span class="cp cp-${x[1]}" title="${esc(label)}: ${esc(x[0])}${msg?" — "+esc(msg):""}">${ic}${esc(label)}</span>`}
const ST={add:["追加","add"],mod:["更新","mod"],ren:["名前変更","ren"],pending:["コピー中…","mod"]};
const $=s=>document.querySelector(s);
const esc=s=>String(s==null?"":s).replace(/[&<>"']/g,c=>({"&":"&amp;","<":"&lt;",">":"&gt;",'"':"&quot;","'":"&#39;"}[c]));
const nfc=s=>{try{return String(s==null?"":s).normalize("NFC")}catch(e){return String(s)}};
const ls={get(k,d){try{const v=localStorage.getItem("swnw."+k);return v==null?d:JSON.parse(v)}catch(e){return d}},set(k,v){try{localStorage.setItem("swnw."+k,JSON.stringify(v))}catch(e){}}};
function fmtSize(n){if(n==null)return"";const u=["B","KB","MB","GB","TB"];let i=0;while(n>=1024&&i<u.length-1){n/=1024;i++}return(i?n.toFixed(n<10?1:0):n)+" "+u[i]}
function p2(n){return String(n).padStart(2,"0")}
function hms(t){const d=new Date(t*1000);return p2(d.getHours())+":"+p2(d.getMinutes())+":"+p2(d.getSeconds())}
function dtm(t){const d=new Date(t*1000),n=new Date();const day=(d.toDateString()===n.toDateString())?"":(d.getMonth()+1)+"/"+d.getDate()+" ";return day+p2(d.getHours())+":"+p2(d.getMinutes())}
function ago(t){const s=Math.max(0,Date.now()/1000-t);if(s<60)return Math.floor(s)+"秒前";if(s<3600)return Math.floor(s/60)+"分前";if(s<86400)return Math.floor(s/3600)+"時間前";return Math.floor(s/86400)+"日前"}
function kindPill(k){const x=KIND[k]||[k,"acc"];return `<span class="kind k-${x[1]}">${esc(x[0])}</span>`}
function toast(msg,ms){const t=$("#toast");t.textContent=msg;t.style.display="block";clearTimeout(toast._t);toast._t=setTimeout(()=>t.style.display="none",ms||3200)}
/* 並べ替え用の読み替え：①〜⑳・㉑〜㊿・⑴・⒈・全角数字などは NFKC で数字に、❶➀➊⓫⓵ など NFKC で変わらない丸数字も数字に直してから
   「数字は数値として」比べる（そのままだと ⑩ が「1」「0」扱いになり ① の直後に来てしまう） */
const DINGNUM=(()=>{const m={};const put=(from,n0,cnt)=>{for(let i=0;i<cnt;i++)m[String.fromCharCode(from+i)]=String(n0+i)};
  put(0x2776,1,10);put(0x2780,1,10);put(0x278A,1,10);put(0x24EB,11,10);put(0x24F5,1,10);put(0x24FF,0,1);return m})();
const SKC=new Map();
function nameKey(s){s=String(s==null?"":s);let k=SKC.get(s);if(k!==undefined)return k;
  try{k=s.normalize("NFKC")}catch(e){k=s}
  k=k.replace(/[❶-➓⓫-⓿]/g,c=>DINGNUM[c]!==undefined?DINGNUM[c]:c);
  if(SKC.size>20000)SKC.clear();SKC.set(s,k);return k}
const COLL=new Intl.Collator("ja",{numeric:true,sensitivity:"base"});
const cmpName=(a,b)=>COLL.compare(nameKey(a),nameKey(b))||(nfc(a)<nfc(b)?-1:nfc(a)>nfc(b)?1:0);
function cmpPath(a,b){const x=a.split("/"),y=b.split("/");for(let i=0;i<Math.min(x.length,y.length);i++){const c=cmpName(x[i],y[i]);if(c)return c}return x.length-y.length}
const whereText=w=>nfc(w).split("/").join(" › ");
function sl(arr){const a=[...new Set(arr)].sort((x,y)=>x-y);const out=[];for(let i=0;i<a.length;){let j=i;while(j+1<a.length&&a[j+1]===a[j]+1)j++;out.push(i===j?a[i]+"枚目":a[i]+"〜"+a[j]+"枚目");i=j+1}return out.join("、")}

async function api(path,body){
  const o=body===undefined?{cache:"no-store"}:{method:"POST",headers:{"Content-Type":"application/json","X-SW-Token":TOKEN},body:JSON.stringify(body)};
  const r=await fetch(path,o);let j={};try{j=await r.json()}catch(e){}
  if(r.status===403&&j.error==="token"){location.reload();throw new Error("reload")}
  if(!r.ok)throw new Error(j.error||("HTTP "+r.status));return j}

let S=null,SEL=ls.get("sel",null),F=null,lastId=0,ready=false,lastVer=-1,boot=null,liveUnread=0;
let VENUE=ls.get("venue",""),FOLLOW=ls.get("follow",true),lastInteract=0;
["pointerdown","keydown","wheel"].forEach(t=>document.addEventListener(t,()=>{lastInteract=Date.now()},{passive:true,capture:true}));
function rootById(id){return S&&S.roots.find(r=>r.id===id)}
function effVenue(){return OPON()?S.op.root+"|"+(S.op.venue||""):VENUE}
function inVenue(root,group){const V=effVenue();if(!V)return true;const i=V.indexOf("|");if(root!==V.slice(0,i))return false;if(group==null||group===""||!V.slice(i+1))return true;
  if(OPON()&&S.op.venue&&root===S.op.root)return (group+"/").startsWith(S.op.venue+"/");   // 会場オペレーターモードはNASの最上位フォルダ単位
  const r=rootById(root);return r?fuOf(r,group)===V.slice(i+1):group.split("/")[0]===V.slice(i+1)}

async function loadState(){
  const st=await api("/api/state");
  if(S&&st.boot===S.boot&&st.ver<S.ver)return;   // 遅れて届いた古い状態で上書きしない
  S=st;updateRates();
  ANYGOT=S.roots.some(r=>(r.groups||[]).some(g=>g.mk_got||g.mk_done));
  if(!ready){ready=true;lastId=S.last_event_id;boot=S.boot;connect();}
  renderAll();
  if(SEL&&!rootById(SEL.root)){SEL=null;ls.set("sel",null);renderFolderEmpty();return}
  if(SEL)loadFolder(false);else renderFolderEmpty();
}
let rT=null;function refresh(){clearTimeout(rT);rT=setTimeout(()=>loadState().catch(e=>console.warn(e)),200)}

let es=null;
function connect(){
  es=new EventSource("/api/stream?since="+lastId);
  es.addEventListener("ev",e=>{const ev=JSON.parse(e.data);lastId=Math.max(lastId,ev.id);onEvent(ev)});
  es.addEventListener("incoming",e=>onIncoming(JSON.parse(e.data)));
  es.addEventListener("status",e=>{const st=JSON.parse(e.data);if(boot&&st.boot!==boot){location.reload();return}
    $("#conn").style.display="none";applyStatus(st);if(st.ver!==lastVer){lastVer=st.ver;refresh()}});
  es.onerror=()=>{$("#conn").style.display="inline"};
}
function onIncoming(x){
  if(!S||!inVenue(x.root,x.group))return;
  if(S.notify.incoming!==false)queueN("inc",x);
  maybeFollow(x);flashRow(x);refresh();
}
function onEvent(ev){
  if(!S)return;
  if(!S.events.some(e=>e.id===ev.id)){S.events.push(ev);if(S.events.length>400)S.events.shift()}
  const live=ev.ts>Date.now()/1000-120;
  if(live&&inVenue(ev.root,ev.group)){
    if(wantNotify(ev))queueN("ev",ev);
    maybeFollow(ev);flashRow(ev);
    if(ev.group!=null&&(document.hidden||!document.hasFocus())){liveUnread++;flashTitle()}
  }
  refresh();
}
function wantNotify(ev){const ks=ev.kinds&&ev.kinds.length?ev.kinds:[ev.kind];return ks.some(k=>S.notify[k]!==false)}
function maybeFollow(x){
  if(!FOLLOW||x.group==null||Date.now()-lastInteract<15000)return;
  /* 会場ボード：中身の表示（右パネル）を開いていなければ、その演者までスクロールするだけ */
  if(VIEW==="board"){followKey=x.root+"|"+x.group;if(!drawerOpen())return}
  if(SEL&&SEL.root===x.root&&SEL.group===x.group)return;
  selectGroup(x.root,x.group,true);
}
let flashKeys=new Set();
function flashRow(x){if(x.group!=null){flashKeys.add(x.root+"|"+x.group);setTimeout(()=>flashKeys.delete(x.root+"|"+x.group),2600)}}

/* ---------- notifications ---------- */
const nQ=[],lastInc={};let nT=null,AC=null;
const tagOf=x=>"sw-"+x.root+"|"+(x.group==null?"#":x.group);
const anaWarn=x=>(x.ana||[]).some(a=>a.warn);
function queueN(kind,x){
  const tag=tagOf(x);let sound=true,re=true;
  if(kind==="ev"&&x.kind==="copied"){sound=false;re=false}          /* 「追加」の通知をそのまま「コピー完了」に書き換える */
  else if(kind==="ev"&&x.kind==="copy_err"){sound=true;re=true}
  else if(kind==="ev"){const inc=lastInc[tag]&&Date.now()-lastInc[tag]<300000;delete lastInc[tag];
    if(inc){const w=anaWarn(x)||["del","folder_del","offline"].includes(x.kind);sound=w;re=w}}
  else lastInc[tag]=Date.now();
  nQ.push({kind,x,tag,sound,re});if(!nT)nT=setTimeout(flushN,450);
}
function bodyOf(x){
  const L=[];if(x.where)L.push(whereText(x.where));L.push(x.summary);if(x.detail)L.push(nfc(x.detail));
  (x.ana||[]).forEach(a=>L.push(nfc(a.file)+": "+(a.text||a.na||"解析中…")));
  if(S.roots.length>1||x.group==null)L.push("["+nfc(x.root_label)+"]");return L.join("\n");
}
function flushN(){
  nT=null;const L=nQ.splice(0);if(!L.length)return;
  if(OPON())return;   // 会場オペレーターモード：このPCでスライドショーをしているので、通知も音も出さない
  const snd=L.filter(i=>i.sound);
  if(snd.length)chime(snd.some(i=>i.kind==="ev"&&(anaWarn(i.x)||["offline","del","folder_del","copy_err"].includes(i.x.kind))));
  if(!("Notification" in window)||Notification.permission!=="granted")return;
  const m=new Map();L.forEach(i=>m.set(i.tag,i));const items=[...m.values()];
  if(items.length>3){
    const n=new Notification(items.length+"件の変更",{body:items.slice(0,4).map(i=>(i.x.where?whereText(i.x.where)+" › ":"")+nfc(i.x.title)+"  "+(i.kind==="inc"?"受信中":i.x.summary)).join("\n")+(items.length>4?"\n…":""),tag:"sw-batch",renotify:true,requireInteraction:!!S.ui.sticky,silent:!!S.ui.sound||!snd.length});
    n.onclick=e=>{e.preventDefault();window.focus();SH("show");showLog();n.close()};return;
  }
  items.forEach(i=>{const x=i.x;
    const n=new Notification((x.while_stopped?"[停止中の変更] ":"")+(i.kind==="inc"?"受信中: ":"")+(x.repl?"【差し替え"+x.repl+"回目】":"")+nfc(x.title),{body:bodyOf(x),tag:i.tag,renotify:i.re,requireInteraction:!!S.ui.sticky,silent:!!S.ui.sound||!i.sound});
    n.onclick=e=>{e.preventDefault();window.focus();SH("show");if(x.group!=null){selectGroup(x.root,x.group);if(S.ui.click==="both"&&S.ui.os_open)openOS(x.root,x.group)}else showLog();n.close()};
  });
}
function unlockAudio(){try{if(!AC)AC=new(window.AudioContext||window.webkitAudioContext)();if(AC.state==="suspended")AC.resume()}catch(e){}}
document.addEventListener("pointerdown",unlockAudio);
function chime(bad){
  if(!S.ui.sound||OPON())return;unlockAudio();if(!AC)return;
  const t=AC.currentTime+.02;
  const tone=(f,s,d,v)=>{const o=AC.createOscillator(),g=AC.createGain();o.type="sine";o.frequency.value=f;g.gain.setValueAtTime(.0001,t+s);g.gain.exponentialRampToValueAtTime(v||.22,t+s+.012);g.gain.exponentialRampToValueAtTime(.0001,t+s+d);o.connect(g);g.connect(AC.destination);o.start(t+s);o.stop(t+s+d+.05)};
  if(bad){tone(740,0,.22);tone(494,.24,.38)}else{tone(988,0,.16);tone(1319,.15,.3)}
}
let flT=null;
function flashTitle(){
  if(flT||OPON())return;let on=false;
  flT=setInterval(()=>{if(!document.hidden&&document.hasFocus()){clearInterval(flT);flT=null;liveUnread=0;setTitle();return}
    on=!on;document.title=on?"● 新着 "+liveUnread+"件":setTitle(true)},900);
}
function setTitle(ret){const u=S?S.unread_total:0;const t=(u?"("+u+") ":"")+"PADDOCK SCOUT";if(ret)return t;document.title=t}
window.addEventListener("focus",()=>{liveUnread=0;setTitle();if(SEL&&S&&S.local&&(VIEW==="list"||drawerOpen()))api("/api/seen",SEL).then(refresh).catch(()=>{})});

/* ---------- render ---------- */
/* クリックの途中（押してから離すまで）に画面を作り直すとクリックが消えるので、離してから作り直す */
let PDOWN=false,PENDR=false;
document.addEventListener("pointerdown",e=>{if(e.target.closest&&e.target.closest("#groups,#board"))PDOWN=true},{capture:true});
["pointerup","pointercancel"].forEach(t=>window.addEventListener(t,()=>{if(!PDOWN)return;PDOWN=false;if(PENDR){PENDR=false;setTimeout(renderAll,0)}},{capture:true}));
function renderAll(){if(PDOWN){PENDR=true;return}
  renderRoots();renderOpBar();renderBanner();renderVenue();if(VIEW!=="board")renderGroups();renderBoard();renderLog();setTitle();renderFollow()}
function renderFollow(){$("#swFollow").checked=!!FOLLOW}
$("#swFollow").onchange=()=>{FOLLOW=$("#swFollow").checked;ls.set("follow",FOLLOW)};
$("#bLog").innerHTML=IC.list+"ログ";$("#bTest").innerHTML=IC.bell+"テスト通知";$("#bAll").innerHTML=IC.check2+"すべて既読";$("#bCfg").innerHTML=IC.cog+"設定";
$("#qi").outerHTML=IC.search;
function applyStatus(st){if(!S)return;for(const r of st.roots){const x=rootById(r.id);if(x)Object.assign(x,r)}renderRoots()}
function renderRoots(){
  const el=$("#roots");if(!S.roots.length){el.innerHTML=`<span class="rchip"><span class="dot"></span>監視フォルダ未設定</span>`;return}
  el.innerHTML=S.roots.map(r=>{
    const st=!r.enabled?["","停止中"]:r.online===false?["off","接続できません"]:r.online===null?["busy","確認中…"]:r.pending?["busy","変化を確認中 "+r.pending]:["on","監視中"];
    const m=r.online?`${(r.count||0).toLocaleString()}件 · ${r.scan_ms!=null?(r.scan_ms/1000).toFixed(1)+"s":""}${r.last_scan?" · "+hms(r.last_scan):""}`:"";
    return `<span class="rchip ${r.online===false?"off":""}" title="${esc(r.path)}${r.error?"\n"+esc(r.error):""}${r.n_warns?"\n読めないフォルダ "+r.n_warns+"件":""}"><span class="dot ${st[0]}"></span><span class="t"><b>${esc(nfc(r.label))}</b> ${esc(st[1])}</span><span class="m">${m}${r.n_warns?" · ⚠"+r.n_warns:""}</span></span>`}).join("");
}
function renderOpBar(){
  const el=$("#opbar");if(!OPON()){el.style.display="none";el.innerHTML="";return}
  const o=S.op;let h=`<span class="opt" title="自分の会場だけを監視し、受信が完了した演者フォルダをコピー先へコピーします（NASには書き込みません）">${IC.hd}会場オペレーター <b>${esc(nfc(o.venue||"監視フォルダ全体"))}</b></span>`;
  if((o.days||[]).length)h+=`<span class="opday" title="日ごとに分かれている学会：いまの日を選ぶと、その日の会場フォルダを監視・コピーします">いまの日 <select id="opDaySel" ${S.local?"":"disabled"}>${o.days.map(d=>`<option ${d===o.day?"selected":""}>${esc(d)}</option>`).join("")}</select></span>`;
  for(const d of opDests()){const c=d.count||{};const okn=(c.ok||0)+(c.edited||0);const bad=(c.err||0)+(c.off||0);const busy=(c.busy||0)+(c.srcbusy||0);
    const dot=d.online===false||bad?"off":(busy||c.copying||c.todo||c.wait)?"busy":d.online?"on":"";
    const txt=d.online===false?"接続できません":`コピー済み ${okn}/${d.total||0}${busy?" · 差し替え待ち "+busy:""}${bad?" · エラー "+bad:""}`;
    h+=`<span class="od ${d.online===false?"off":""}" title="${esc(d.path)}${d.error?"\n"+esc(d.error):""}"><span class="dot ${dot}"></span><span class="l">${esc(d.label)}</span><span class="m">${txt}</span><span class="p"><bdi>${esc(nfc(d.path))}</bdi></span></span>`}
  if(o.active){const pct=o.active.total?Math.floor(o.active.done*100/o.active.total):0;
    h+=`<span class="act">${IC.spin}コピー中 ${esc(nfc(o.active.rel.split("/").pop()))}<span class="bar"><i style="width:${pct}%"></i></span>${pct}%${o.queue>1?" · 残り "+(o.queue-1):""}</span>`}
  const ae=document.activeElement;if(ae&&ae.id==="opDaySel")return;   // 選んでいる途中は描き直さない
  el.innerHTML=h;el.style.display="flex";
  const ds=$("#opDaySel");if(ds)ds.onchange=async()=>{const v=ds.value;
    try{const j=await api("/api/opday",{day:v});toast("いまの日を「"+v+"」にしました（"+j.venue+" を監視・コピーします）",5000);await loadState()}
    catch(e){toast(e.message,6000)}};
}
function renderBanner(){
  const b=$("#banner");let h="",warn=false;
  if(!S.roots.length){h=`監視するNASのフォルダがまだ設定されていません。<button class="pri" onclick="openCfg()">設定を開く</button>`}
  else if(!("Notification" in window)){h="このブラウザはデスクトップ通知に対応していません。Chrome / Edge で開いてください。";warn=true}
  else if(OPON()){}   /* 会場オペレーターモードでは通知を使わないので、許可を求めない */
  else if(Notification.permission==="default"){h=`デスクトップ通知がまだ許可されていません。<button class="pri" onclick="askPerm()">通知を許可</button>`}
  else if(Notification.permission==="denied"){h="デスクトップ通知がブロックされています。Chrome / Edge のサイト設定で 127.0.0.1 の「通知」を許可してください（音とログ表示は動作します）";warn=true}
  else if(!S.local){h="閲覧専用で表示中（別端末）。既読・設定などの操作は監視PC側で行ってください。";warn=true}
  if(S.op_moved&&APPKIND==="watch"){h=`このPCでは「会場オペレーターモード」（発表PCへのコピー）を使っていました。コピーは <b>PADDOCK GATE</b> に分かれたため、このアプリではコピーしません。発表PCでは PADDOCK GATE を使ってください（このアプリと同じ場所にZIPを展開すれば、はじめて起動したときに会場・コピー先の設定を引き継ぎます）。`+(h?"<br>"+h:"");warn=true}
  const off=S.roots.filter(r=>r.enabled&&r.online===false);
  const offd=opDests().filter(d=>d.online===false);
  if(offd.length){h=offd.map(d=>`⚠ コピー先「${esc(d.label)}」に接続できません（つながったら自動でコピーします）`).join("　")+(h?"<br>"+h:"");warn=true}
  if(off.length){h=off.map(r=>`⚠ ${esc(nfc(r.label))}: ${esc(r.error)}`).join("　")+(h?"<br>"+h:"");warn=true}
  b.innerHTML=h?(off.length?IC.alert:warn?IC.alert:IC.info)+`<span style="flex:1">${h}</span>`:"";b.className=off.length?"bad":warn?"warn":"";b.style.display=h?"flex":"none";
}
async function askPerm(){try{await Notification.requestPermission()}catch(e){}unlockAudio();renderBanner()}

function renderVenue(){
  const opts=[];let h,dis=false,show=true;
  if(OPON()){const r=rootById(S.op.root);h=`<option value="">${esc(nfc(S.op.venue||(r?r.label:"")))}（会場オペレーター）</option>`;dis=true}
  else{
    for(const r of S.roots){if(r.depth<2)continue;
      const segs=[...new Set((r.groups||[]).filter(g=>g.key).map(g=>fuOf(r,g.key)).filter(Boolean))].sort(cmpName);
      segs.forEach(s=>opts.push([r.id+"|"+s,(S.roots.length>1?nfc(r.label)+" / ":"")+nfc(s)]));}
    if(VENUE&&!opts.some(o=>o[0]===VENUE))opts.push([VENUE,VENUE.slice(VENUE.indexOf("|")+1)+"（現在なし）"]);
    show=opts.length>0;
    h=`<option value="">すべての会場</option>`+opts.map(o=>`<option value="${esc(o[0])}" ${o[0]===VENUE?"selected":""}>${esc(o[1])}</option>`).join("");
  }
  for(const sel of [$("#venue"),$("#bvenue")]){sel.disabled=dis;sel.style.display=show?"":"none";
    if(sel.dataset.h!==h){sel.innerHTML=h;sel.dataset.h=h}
    if(!dis&&sel.value!==VENUE)sel.value=VENUE}
}
function setVenue(v){VENUE=v;ls.set("venue",VENUE);renderVenue();renderGroups();renderBoard();renderLog()}
$("#venue").addEventListener("change",()=>setVenue($("#venue").value));
$("#bvenue").addEventListener("change",()=>setVenue($("#bvenue").value));

/* 差し替え（受付後の変更）回数 */
function replTag(g){if(!g||!g.repl)return"";
  return `<span class="tag t-repl" title="受付後に${g.repl}回変更されています${g.repl_ts?"（最終 "+dtm(g.repl_ts)+(g.repl_sum?"："+esc(g.repl_sum):"")+"）":""}">差替 ${g.repl}</span>`}
/* 受信中（NASへ書き込み中）の進み具合。全体のサイズはNASの一覧からは分からないので、受信済みサイズ・速度・経過時間を出す */
const RATE={};let SKEW=0;
function updateRates(){
  if(!S)return;SKEW=S.now-Date.now()/1000;const live=new Set();
  for(const r of S.roots)for(const g of (r.groups||[])){if(!g.pending)continue;const k=r.id+"|"+g.key;live.add(k);
    const b=g.pbytes||0,x=RATE[k];
    if(!x){RATE[k]={b,t:S.now,v:null};continue}
    const dt=S.now-x.t;if(dt<1.5)continue;
    const dv=(b-x.b)/dt;x.v=dv>0?(x.v?x.v*.5+dv*.5:dv):(dt>6?0:x.v);x.b=b;x.t=S.now}
  Object.keys(RATE).forEach(k=>{if(!live.has(k))delete RATE[k]});
}
function mss(sec){sec=Math.max(0,Math.floor(sec));const h=Math.floor(sec/3600),m=Math.floor(sec%3600/60),s2=sec%60;return (h?h+":"+p2(m):m)+":"+p2(s2)}
function rxText(rid,g){const x=RATE[rid+"|"+g.key];const sp=x&&x.v>0?" · "+fmtSize(x.v)+"/s":"";
  return `受信中${g.pending>1?" "+g.pending+"件":""}${g.pbytes?" "+fmtSize(g.pbytes):""}${sp} · <span data-ps="${g.pstart||""}">${g.pstart?mss(S.now-g.pstart):""}</span>`}
function opActiveFor(rid,g){if(!OPON()||rid!==S.op.root||!S.op.active)return null;const a=S.op.active;return a.rel.startsWith(g.key+"/")?a:null}
function progHtmlRow(r,g){
  let h="";
  if(g.pending)h+=`<div class="rx" title="NASへの書き込み中（全体のサイズはNASの一覧からは分からないため、受信済みサイズと速度を表示）"><span class="rbar ind"><i></i></span><span class="rt">${rxText(r.id,g)}</span></div>`;
  const a=opActiveFor(r.id,g);
  if(a){const pct=a.total?Math.floor(a.done*100/a.total):0;const lb=(S.op.dests||[]).filter(d=>(a.dests||[]).includes(d.id)).map(d=>d.label).join("・");
    h+=`<div class="rx op" title="${esc(nfc(a.rel))}"><span class="rbar"><i style="width:${pct}%"></i></span><span class="rt">${esc(lb)}へコピー ${pct}% · ${esc(nfc(a.rel.split("/").pop()))}</span></div>`}
  return h;
}
setInterval(()=>{if(!S)return;const now=Date.now()/1000+SKEW;document.querySelectorAll("[data-ps]").forEach(e=>{const ps=+e.dataset.ps;if(ps)e.textContent=mss(now-ps)})},1000);
function anaChips(a){
  if(!a||!a.n)return"";let h="";
  if(a.done<a.n)h+=`<span class="tag t-dim">解析中</span>`;
  if(a.err)h+=`<span class="tag t-bad">解析不可</span>`;
  if(a.video){
    if(a.vwarn)h+=`<span class="tag t-bad">外部動画⚠</span>`;
    if(a.vfbad)h+=`<span class="tag t-bad" title="会場のWindows PCで再生できない可能性が高い形式の動画があります">動画形式NG</span>`;
    else if(a.vfwarn)h+=`<span class="tag t-warn" title="形式の確認が必要な動画があります（試写推奨）">動画要試写</span>`;
    if(!a.vwarn&&!a.vfbad&&!a.vfwarn)h+=`<span class="tag t-info">動画あり</span>`;
  }
  if(a.abad)h+=`<span class="tag t-bad" title="リンクされた音声ファイルが見つからない、または発表者PCの場所を指しています">音声リンク⚠</span>`;
  if(a.links)h+=`<span class="tag t-info">リンクあり</span>`;
  if(a.done===a.n&&a.done>a.err)h+=a.coi?`<span class="tag t-ok">COI</span>`:`<span class="tag t-warn">COIなし</span>`;
  if(a.auto)h+=`<span class="tag t-warn">自動送り</span>`;
  if(a.noclick)h+=`<span class="tag t-bad">クリック無効</span>`;
  return h;
}
/* 会場の色分け・折りたたみ状態（このPCに保存） */
const VPAL=["#38bdf8","#a78bfa","#34d399","#fbbf24","#f472b6","#fb923c","#2dd4bf","#818cf8","#f87171","#a3e635"];
let VCOL=ls.get("vcol",{});
/* ---------- 階層の読み取り：日（day1・1日目・10月11日など）／会場／セッション ----------
   日の階層は自動で見つける（会場の上でも下でも）。日の階層がなくても、セッション名の先頭が「day1_」「1日目 」なら日として扱う */
const DAY_RE=/^(?:\d{1,3}[_\-\s.]+)?(?:day\s*[-_.]?\s*(\d{1,2})|(\d{1,2})\s*日目|第\s*(\d{1,2})\s*日目?|(\d{1,2})\s*月\s*(\d{1,2})\s*日|(\d{4})\s*[-_.年]\s*(\d{1,2})\s*[-_.月]\s*(\d{1,2})\s*日?)/i;
function dayInfo(name){const t=nameKey(name);const m=DAY_RE.exec(t);if(!m)return null;
  const o={tok:m[0].replace(/^\d{1,3}[_\-\s.]+/,"").trim(),rest:t.slice(m[0].length)};
  if(m[1]||m[2]||m[3])o.n=+(m[1]||m[2]||m[3]);
  else if(m[4])o.date={m:+m[4],d:+m[5]};else if(m[6])o.date={y:+m[6],m:+m[7],d:+m[8]};
  return o}
const LAYC={};
function lay(r){
  const c=LAYC[r.id];if(c&&c.ref===r.groups&&c.depth===r.depth)return c;
  const L=Math.max(0,(r.depth||1)-1);const keys=(r.groups||[]).map(g=>g.key).filter(Boolean);
  let dl=-1;
  for(let i=0;i<L&&dl<0;i++){const vals=new Set();for(const k of keys){const x=k.split("/")[i];if(x!=null)vals.add(x)}
    const tokN=new Map();
    if(vals.size&&vals.size<=31&&[...vals].every(v=>{const d=dayInfo(v);if(d)tokN.set(d.tok,(tokN.get(d.tok)||0)+1);return d&&d.rest.replace(/[\s_\-.()（）［］\[\]・,、曜月火水木金土日]/g,"").length<=8})
       &&[...tokN.values()].every(n=>n===1))dl=i}   // 「day1_第1会場」「day1_第2会場」のように同じ日が並ぶなら日の階層ではない
  const others=[];for(let i=0;i<L;i++)if(i!==dl)others.push(i);
  const vl=others.length>=2?others[0]:-1,sl=others.length>=2?others.slice(1):others;
  let sd=false;
  if(dl<0&&sl.length){const vals=new Set(keys.map(k=>k.split("/")[sl[0]]));let hit=0;vals.forEach(v=>{if(v&&dayInfo(v))hit++});sd=hit>0&&hit*2>=vals.size}
  const o={ref:r.groups,depth:r.depth,dl,vl,sl,sd,L};LAYC[r.id]=o;return o}
function parts(r,key){const y=lay(r);const segs=String(key).split("/");
  const venue=y.vl>=0?(segs[y.vl]||""):"";const sesSegs=y.sl.map(i=>segs[i]).filter(x=>x!=null&&i_ok(x));
  let day=y.dl>=0?(segs[y.dl]||""):"";
  if(!day&&y.sd&&sesSegs.length){const d=dayInfo(sesSegs[0]);if(d)day=d.tok}
  return {venue,day,ses:sesSegs.join("/"),sesKey:segs.slice(0,-1).join("/"),name:segs[segs.length-1]}}
function i_ok(x){return x!==""}
/* 「この会場だけ」の単位：会場（会場の階層がなければ最初のフォルダ。階層2ならセッション＝従来どおり） */
function fuOf(r,key){const y=lay(r);const segs=String(key).split("/");
  if(y.vl>=0)return segs[y.vl]||"";const i=y.dl===0&&y.sl.length?y.sl[0]:0;return segs[i]||""}
function dayOrd(label){const d=label?dayInfo(label):null;if(!d)return 1e9;
  if(d.date)return (d.date.y||new Date().getFullYear())*10000+d.date.m*100+d.date.d;return d.n!=null?d.n:1e9-1}
function cmpDay(a,b){return (a?0:1)-(b?0:1)||dayOrd(a)-dayOrd(b)||cmpName(a,b)}
function isTodayLabel(label){const d=label&&dayInfo(label);if(!d||!d.date)return false;const t=new Date();
  return d.date.m===t.getMonth()+1&&d.date.d===t.getDate()&&(!d.date.y||d.date.y===t.getFullYear())}
/* 表示する日（PCごとに保存）。「1日目」を選んだまま翌日になったら、自動で「2日目」に進める */
let DAYSEL=ls.get("day",null);
function ymd(t){t=t||new Date();return t.getFullYear()+"-"+p2(t.getMonth()+1)+"-"+p2(t.getDate())}
function allDays(){const set=new Set();const EV=effVenue();
  for(const r of (S?S.roots:[])){if(EV&&EV.slice(0,EV.indexOf("|"))!==r.id)continue;for(const g of (r.groups||[]))if(g.key){const d=parts(r,g.key).day;if(d)set.add(d)}}
  return [...set].sort(cmpDay)}
function effDay(days){if(!DAYSEL||!DAYSEL.v)return "";days=days||allDays();
  if(!days.length)return "";                       // 日のフォルダがない（別の学会など）：前に選んだ日では絞り込まない
  const d=dayInfo(DAYSEL.v);
  if(d&&d.n!=null&&DAYSEL.at){const diff=Math.round((new Date(ymd()+"T00:00:00")-new Date(DAYSEL.at+"T00:00:00"))/864e5);
    if(diff>0){const hit=days.find(x=>{const e=dayInfo(x);return e&&e.n===d.n+diff});if(hit)return hit}}
  return days.includes(DAYSEL.v)?DAYSEL.v:""}
function dayOK(r,key,ed){if(!ed)return true;const y=lay(r);if(y.dl<0&&!y.sd)return true;return parts(r,key).day===ed}
/* 進行状況の基準になる「今日」：日付の名前なら今日の日付、day1 などなら選んでいる日。日の情報がなければ全部今日 */
function todayDay(days,ed){const t=days.find(isTodayLabel);return t||ed||null}
/* セッション名の時刻：0900-1030 / 9:00〜10:30 / 9時30分 / 先頭の0900_ など */
const TMS=String.raw`(\d{1,2})(?::([0-5]\d)|時(?!間)(?:([0-5]?\d)分?)?)`,SEPS=String.raw`\s*[-~〜ー−–—]+\s*`;
const RE_TR=new RegExp(String.raw`(?<!\d)`+TMS+SEPS+TMS),RE_T=new RegExp(String.raw`(?<!\d)`+TMS);
const RE_HR=/(?<!\d)([01]\d|2[0-3])([0-5]\d)\s*[-~〜ー−–—]+\s*([01]\d|2[0-3])([0-5]\d)(?!\d)/,RE_HH=/(?:^|[_\s])([01]\d|2[0-3])([0-5]\d)(?=[_\s\-.]|$)/;
function sesTime(path){if(!path)return null;const t=nameKey(path);let m,a=null,b=null;
  const tm=(h,mm,m2)=>{h=+h;const mi=mm!=null&&mm!==""?+mm:(m2!=null&&m2!==""?+m2:0);return h<=24&&mi<60?h*60+mi:null};
  if((m=RE_TR.exec(t))){a=tm(m[1],m[2],m[3]);b=tm(m[4],m[5],m[6])}
  else if((m=RE_HR.exec(t))){a=+m[1]*60+ +m[2];b=+m[3]*60+ +m[4]}
  else if((m=RE_T.exec(t)))a=tm(m[1],m[2],m[3]);
  else for(const seg of t.split("/")){if((m=RE_HH.exec(seg))&&+m[2]%5===0){a=+m[1]*60+ +m[2];break}}   // 「1101_一般演題」「2026」などの番号は時刻にしない
  if(a==null)return null;if(b!=null&&b<=a)b=null;return {s:a,e:b}}
const fmtT=m=>Math.floor(m/60)+":"+p2(m%60);
const fmtDur=m=>m>=60?Math.floor(m/60)+"時間"+(m%60?(m%60)+"分":""):m+"分";
/* 同じ会場・同じ日のセッション（開始順）から、終了／進行中／次 を決める。終わりの時刻がなければ次のセッションの開始まで */
function sesStatus(list){const now=new Date();const nm=now.getHours()*60+now.getMinutes()+now.getSeconds()/60;
  const out=new Map();let nextSet=false;
  list.forEach((x,i)=>{const end=x.t.e!=null?x.t.e:(list[i+1]?list[i+1].t.s:null);let st;
    if(nm<x.t.s){st=nextSet?"later":"next";nextSet=true}
    else if(end!=null?nm<end:nm<x.t.s+180)st="live";else st="done";
    out.set(x.key,{st,s:x.t.s,end,rem:end!=null?Math.max(0,Math.ceil(end-nm)):null,until:Math.ceil(x.t.s-nm),
      pct:end!=null&&end>x.t.s?Math.min(100,Math.max(0,(nm-x.t.s)*100/(end-x.t.s))):null})});
  return out}
function timeChip(t){return t?`<span class="stime">${fmtT(t.s)}${t.e!=null?"–"+fmtT(t.e):"〜"}</span>`:""}
function statusHtml(st,list){if(!st)return"";const un=list.filter(isTodo).length;
  const soon=st.st==="live"||((st.st==="next"||st.st==="later")&&st.until<=30);
  const warn=un&&soon?`<span class="sw-un" title="開始前・進行中なのに未受付の演者がいます">未受付 ${un}</span>`:"";
  if(st.st==="done")return `<span class="sst done">終了</span>${warn}`;
  if(st.st==="live")return `<span class="sst live">進行中${st.rem!=null?" · 残り"+fmtDur(st.rem):""}</span>${warn}`;
  if(st.st==="next")return `<span class="sst next ${st.until<=30?"soon":""}">次 · あと${fmtDur(Math.max(0,st.until))}</span>${warn}`;
  return warn}
function computeVenueColors(){let ch=false;for(const r of S.roots){if(lay(r).vl<0)continue;
  const vs=[...new Set((r.groups||[]).filter(g=>g.key).map(g=>parts(r,g.key).venue).filter(Boolean))].sort(cmpName);
  const used=new Set(Object.keys(VCOL).filter(k=>k.startsWith(r.id+"|")).map(k=>VCOL[k]));
  for(const v of vs){const k=r.id+"|"+v;if(VCOL[k])continue;
    VCOL[k]=VPAL.find(c=>!used.has(c))||VPAL[used.size%VPAL.length];used.add(VCOL[k]);ch=true}}
  if(ch)ls.set("vcol",VCOL)}
const venueOf=(root,group)=>{const r=rootById(root);if(!r||!group)return null;const v=parts(r,group).venue;return v||null};
const vColor=(root,v)=>VCOL[root+"|"+v]||"#a1a1aa";
let FOLD=ls.get("fold",{});
const isFold=k=>!!FOLD[k];
function setFold(k,v){if(v)FOLD[k]=1;else delete FOLD[k];ls.set("fold",FOLD)}
/* 開閉のキー：会場＝「root|会場名」、セッション＝「root|演者フォルダの親のパス」（日をまたいでも別々に開閉できる） */
function foldKeysOf(root,group){const r=rootById(root);if(!r||!group||r.depth<2)return[];const segs=group.split("/");const ks=[];
  const v=parts(r,group).venue;if(v)ks.push(root+"|"+v);
  if(segs.length>1)ks.push(root+"|"+segs.slice(0,-1).join("/"));return ks}
function unfold(root,group){let ch=false;foldKeysOf(root,group).forEach(k=>{if(FOLD[k]){delete FOLD[k];ch=true}});if(ch)ls.set("fold",FOLD);return ch}
/* 受付状況：ファイルが1つ以上確定していれば「受付済み」 */
/* 「取得済」の目印＝会場側が受け取った。「受付済」の目印 か データがあれば受付済み */
/* 目印：「演題取り下げ」→取り下げ（受付の数に入れない）、「発表終了」→発表終了、「会場直」→データがなくても未受付にしない */
const recvState=g=>g.pending?"copying":g.mk_drop?"drop":g.mk_done?"done":g.mk_got?"got":((g.files>0||g.mk_recv)?"recv":g.mk_direct?"direct":"none");
const RECV_OK=new Set(["recv","got","done","direct"]);
/* 差し替えを受信中（コピー中）でも、もともと受付済みなら受付済みとして数える */
const isRecv=g=>{const s=recvState(g);return RECV_OK.has(s)||(s==="copying"&&!!(g.files>0||g.mk_recv||g.mk_got||g.mk_done||g.mk_direct))};
const isGot=g=>{const s=recvState(g);return s==="got"||s==="done"||(s==="copying"&&!!(g.mk_got||g.mk_done))};
const actv=list=>list.filter(g=>!g.mk_drop);
const isTodo=g=>!g.mk_drop&&!isRecv(g);
const STL={got:"会場取得済",recv:"受付済み",copying:"コピー中",none:"未受付",done:"発表終了",drop:"演題取り下げ",direct:"会場直"};
const stIcon=st=>st==="got"?IC.check2:st==="recv"?IC.ok:st==="copying"?IC.spin:st==="done"?IC.flag:st==="drop"?IC.ban:st==="direct"?IC.direct:IC.todo;
/* 目印のチップ（注意 → 会場直 → 表示だけ の順。max を超えた分は「+n」） */
const FLO={warn:0,direct:1,info:2};
function flagChips(g,max){const f=(g.fl||[]).map((x,i)=>[x[0],x[1],i]).sort((a,b)=>(FLO[a[1]]??3)-(FLO[b[1]]??3)||a[2]-b[2]);if(!f.length)return"";
  const sh=max&&f.length>max?f.slice(0,max-1):f;
  return sh.map(([l,r])=>`<span class="fl fl-${esc(r)}" title="目印：${esc(nfc(l))}">${esc(nfc(l))}</span>`).join("")+(sh.length<f.length?`<span class="fl fl-more" title="${esc(f.slice(sh.length).map(x=>nfc(x[0])).join("、"))}">+${f.length-sh.length}</span>`:"")}
let ANYGOT=false;
function gotHtml(list){if(!ANYGOT)return"";list=actv(list);const t=list.length,n=list.filter(isGot).length;
  return `<span class="gotc ${t&&n===t?"done":""}" title="会場取得済（「取得済」の目印あり）">取得 ${n}/${t}</span>`}
function progHtml(list,suffix){list=actv(list);const t=list.length,n=list.filter(isRecv).length;const pct=t?Math.round(n*100/t):0;
  return `<span class="prog ${t&&n===t?"done":n?"":"zero"}" title="受付 ${n}/${t}"><span class="bar"><i style="width:${pct}%"></i></span>${n}/${t}${suffix||""}</span>`}
/* リスト用：会場ごと・日ごとの進行状況 */
function listTimeline(r,v,sessions,SI){const days=allDays(),ed=effDay(days),td=todayDay(days,ed);const out=new Map();
  if(days.length&&!td)return out;
  const arr=[];for(const [skey] of sessions){const info=SI[skey];if(!info)continue;if(days.length&&info.day!==td)continue;
    const t=sesTime(info.ses);if(t)arr.push({key:skey,t})}
  arr.sort((a,b)=>a.t.s-b.t.s);return sesStatus(arr)}
function renderGroups(){
  const el=$("#groups");const q=nfc($("#q").value).toLowerCase().trim();const onlyU=$("#onlyU").checked;const sort=$("#sort").value;
  if(!S.roots.length){el.innerHTML=`<div class="empty"><div class="ico">${IC.folder}</div><b>監視フォルダがありません</b>［設定］から学会名フォルダを追加してください。<br><span class="mono" style="font-size:11.5px;color:var(--dim)">例: \\\\192.168.0.10\\share\\学会名</span></div>`;return}
  computeVenueColors();renderDaySel(allDays(),effDay());
  const onlyN=$("#onlyN").checked;
  const filtering=!!(q||onlyU||onlyN);
  let h="";
  for(const r of S.roots){
    const EV=effVenue();if(EV&&EV.slice(0,EV.indexOf("|"))!==r.id)continue;
    const ED=effDay();
    let gs=(r.groups||[]).filter(g=>inVenue(r.id,g.key)&&(g.key===""||dayOK(r,g.key,ED)));
    if(q)gs=gs.filter(g=>nfc(g.key).toLowerCase().includes(q));
    if(onlyU)gs=gs.filter(g=>g.unread);
    if(onlyN)gs=gs.filter(g=>g.key!==""&&isTodo(g));
    gs.sort((a,b)=>{
      if(a.key==="")return 1;if(b.key==="")return -1;
      if(sort==="recent")return (b.last_ts||0)-(a.last_ts||0)||cmpPath(a.key,b.key);
      if(sort==="unread")return (b.unread?1:0)-(a.unread?1:0)||(b.last_ts||0)-(a.last_ts||0)||cmpPath(a.key,b.key);
      return cmpPath(a.key,b.key)});
    const all=(r.groups||[]).filter(g=>g.key!==""&&inVenue(r.id,g.key)&&dayOK(r,g.key,ED));const un=all.filter(g=>g.unread).length;
    const hier=sort==="name"&&r.depth>=2;
    h+=`<div class="rhead"><div class="r1"><span class="dot ${r.online===false?"off":r.online?"on":"busy"}"></span><span class="rl">${esc(nfc(r.label))}</span>${hier?`<span class="tb"><button class="ghost" data-all="open" data-r="${esc(r.id)}" title="すべて開く">${IC.expand}</button><button class="ghost" data-all="close" data-r="${esc(r.id)}" title="すべてたたむ">${IC.collapse}</button></span>`:""}</div><div class="r2">${progHtml(all," 受付")}${gotHtml(all)}${un?`<span class="cnt">未確認 ${un}</span>`:""}</div><span class="p" title="${esc(r.path)}"><bdi>${esc(nfc(r.path))}</bdi></span></div>`;
    if(!gs.length){h+=`<div class="empty" style="padding:18px">${r.online===false?"接続できません":filtering?"該当なし":"フォルダがありません"}</div>`;continue}
    if(!hier){for(const g of gs)h+=rowHtml(r,g,false);continue}
    // 会場 → （日）→ セッション → 演者 のツリー（日の階層があれば、会場の中で日ごとに並べる）
    const tree=new Map();const rest=[];const SI={};
    /* 見出しの「受付 n/t」・未確認数・進行状況は、絞り込み（未受付のみ・検索など）に関係なく、その会場・セッションの全員で数える */
    const FV=new Map(),FS=new Map();
    for(const g of all){const pp=parts(r,g.key);if(!FV.has(pp.venue))FV.set(pp.venue,new Map());const m=FV.get(pp.venue);
      if(!m.has(pp.sesKey))m.set(pp.sesKey,[]);m.get(pp.sesKey).push(g);if(!FS.has(pp.sesKey))FS.set(pp.sesKey,m.get(pp.sesKey));
      if(!SI[pp.sesKey])SI[pp.sesKey]={day:pp.day,ses:pp.ses}}
    for(const g of gs){
      if(g.key===""){rest.push(g);continue}
      const pp=parts(r,g.key);const v=pp.venue;const sk=pp.sesKey;
      if(!tree.has(v))tree.set(v,new Map());const m=tree.get(v);if(!m.has(sk))m.set(sk,[]);m.get(sk).push(g);
      if(!SI[sk])SI[sk]={day:pp.day,ses:pp.ses};
    }
    const venues=[...tree.keys()].sort(cmpName);
    for(const v of venues){const sessions=new Map([...tree.get(v).entries()].sort((a,b)=>cmpDay(SI[a[0]].day,SI[b[0]].day)||cmpPath(SI[a[0]].ses,SI[b[0]].ses)));
      const vfull=FV.get(v)?[...FV.get(v).values()].flat():[...sessions.values()].flat();
      const vlist=vfull;
      const vk=r.id+"|"+v;
      if(v){
        const vfold=!filtering&&isFold(vk);const vun=vfull.filter(g=>g.unread).length;const vpend=vfull.some(g=>g.pending);
        const vflash=vfold&&vlist.some(g=>flashKeys.has(r.id+"|"+g.key));
        h+=`<div class="vhead ${vfold?"fold":""} ${vflash?"flashh":""}" data-fold="${esc(vk)}" tabindex="0" role="button" aria-expanded="${!vfold}" style="--vc:${vColor(r.id,v)}"><span class="vic">${IC.building}</span><span class="vn">${esc(nfc(v))}</span>${vpend?`<span class="pdot" title="コピー中"></span>`:""}${progHtml(vlist)}${vun?`<span class="badge">${vun}</span>`:""}<span class="chev">${IC.down}</span></div>`;
        if(vfold)continue;
      }
      const TL=listTimeline(r,v,FV.get(v)||sessions,SI);
      for(const [skey,list] of sessions){
        const info=SI[skey]||{day:"",ses:""};const ses=info.ses;const sall=FS.get(skey)||list;
        if(ses||info.day){
          const sk=r.id+"|"+skey;const sfold=!filtering&&isFold(sk);
          const sun=sall.filter(g=>g.unread).length;const spend=sall.some(g=>g.pending);
          const sflash=sfold&&list.some(g=>flashKeys.has(r.id+"|"+g.key));
          const tt=sesTime(ses);const st=TL.get(skey);
          h+=`<div class="shead ${sfold?"fold":""} ${sflash?"flashh":""} ${st?"st-"+st.st:""}" data-fold="${esc(sk)}" tabindex="0" role="button" aria-expanded="${!sfold}"><span class="chev">${IC.down}</span><span class="sn">${info.day&&lay(r).dl>=0?`<span class="dchip">${esc(nfc(info.day))}</span>`:""}${(ses||"").split("/").map(x=>esc(nfc(x))).join('<span class="sep"> › </span>')}</span>${spend?`<span class="pdot" title="コピー中"></span>`:""}${progHtml(sall)}${sun?`<span class="badge">${sun}</span>`:""}${tt?`<span class="tl">${timeChip(tt)}${statusHtml(st,sall)}</span>`:""}</div>`;
          if(sfold)continue;
        }
        for(const g of list)h+=rowHtml(r,g,true);
      }
    }
    for(const g of rest)h+=rowHtml(r,g,false);
  }
  el.innerHTML=h;
}
function rowHtml(r,g,hier){
  const segs=g.key.split("/");const name=g.key===""?(r.depth>1?"（演者フォルダより上のファイル）":"（直下のファイル）"):segs[segs.length-1];
  const where=segs.length>1?segs.slice(0,-1).join("/"):"";
  const v=venueOf(r.id,g.key);
  const isSel=SEL&&SEL.root===r.id&&SEL.group===g.key;
  const cats=Object.entries(g.cats||{}).filter(([c])=>!(g.ana&&c==="PPT")).sort((a,b)=>b[1]-a[1]).slice(0,3).map(([c,n])=>`<span class="chip c-${esc(c)}">${esc(c)}${n>1?" "+n:""}</span>`).join("");
  const pre=!hier&&where?`<span class="pre">${v?`<span class="vdot" style="--vc:${vColor(r.id,v)}"></span>`:""}${esc(whereText(where))} › </span>`:"";
  const st=g.key===""?"":recvState(g);
  const sti=st?`<span class="sti" title="${STL[st]||""}">${stIcon(st)}</span>`:"";
  const cps=OPON()&&g.cp?opDests().map(d=>g.cp[d.id]?cpPill(d.label,g.cp[d.id]):"").join(""):"";
  const stTag=st==="drop"?`<span class="tag t-drop">演題取り下げ</span>`:st==="done"?`<span class="tag t-done">発表終了</span>`:st==="none"?`<span class="tag t-dim">未受付</span>`:"";
  const fc=flagChips(g);
  const meta=(!g.files&&!g.pending)?`${stTag}${(st==="recv"||st==="got"||st==="done")&&g.key!==""?`<span class="tag t-dim">データなし</span>`:""}${fc}${g.last_kind&&st!=="none"?kindPill(g.last_kind):""}${progHtmlRow(r,g)}`:`${stTag}${cps}${replTag(g)}${fc}<span>${g.files}ファイル</span><span>${fmtSize(g.size)}</span>${anaChips(g.ana)}${cats}${g.last_kind?kindPill(g.last_kind):""}${progHtmlRow(r,g)}`;
  return `<div class="grp ${hier?"hier":""} ${st?"st-"+st:""} ${g.unread?"unread":""} ${isSel?"sel":""} ${flashKeys.has(r.id+"|"+g.key)?"flash":""}" data-r="${esc(r.id)}" data-g="${esc(g.key)}">
    <div class="n">${sti}<span class="nm">${pre}${esc(nfc(name))}</span>${g.unread?`<span class="badge">${g.unread}</span>`:""}<span class="ago">${g.last_ts?ago(g.last_ts):""}</span></div>
    <div class="meta">${meta}</div></div>`;
}
$("#groups").addEventListener("click",e=>{
  const a=e.target.closest("[data-all]");
  if(a){const rid=a.dataset.r;const r=rootById(rid);if(!r)return;
    const keys=new Set();(r.groups||[]).forEach(g=>foldKeysOf(rid,g.key).forEach(k=>keys.add(k)));
    keys.forEach(k=>{if(a.dataset.all==="close")FOLD[k]=1;else delete FOLD[k]});ls.set("fold",FOLD);renderGroups();return}
  const f=e.target.closest("[data-fold]");if(f){setFold(f.dataset.fold,!isFold(f.dataset.fold));renderGroups();return}
  const dh=dblHit(e);if(dh){openFolderOS(dh.r,dh.g);return}
  const d=e.target.closest(".grp");if(!d)return;
  if(d.dataset.g!=="")noteClick(e,d.dataset.r,d.dataset.g);selectGroup(d.dataset.r,d.dataset.g)});
$("#groups").addEventListener("keydown",e=>{const f=e.target.closest("[data-fold]");if(f&&(e.key==="Enter"||e.key===" ")){e.preventDefault();setFold(f.dataset.fold,!isFold(f.dataset.fold));renderGroups();const n=[...document.querySelectorAll("[data-fold]")].find(x=>x.dataset.fold===f.dataset.fold);if(n)n.focus()}});
$("#q").addEventListener("input",renderGroups);
/* 「未確認のみ」「未受付のみ」はリストと会場ボードで共通 */
function syncFilter(src,dst,key){$(dst).checked=$(src).checked;ls.set(key,$(src).checked);renderGroups();renderBoard()}
$("#onlyU").addEventListener("change",()=>syncFilter("#onlyU","#bOnlyU","onlyU"));
$("#bOnlyU").addEventListener("change",()=>syncFilter("#bOnlyU","#onlyU","onlyU"));
$("#sort").addEventListener("change",()=>{ls.set("sort",$("#sort").value);renderGroups()});
$("#onlyN").addEventListener("change",()=>syncFilter("#onlyN","#bOnlyN","onlyN"));
$("#bOnlyN").addEventListener("change",()=>syncFilter("#bOnlyN","#onlyN","onlyN"));
$("#onlyU").checked=$("#bOnlyU").checked=ls.get("onlyU",false);$("#onlyN").checked=$("#bOnlyN").checked=ls.get("onlyN",false);$("#sort").value=ls.get("sort","name");

function renderLog(){
  const el=$("#log");const evs=S.events.filter(e=>inVenue(e.root,e.group)).reverse();
  if(!evs.length){el.innerHTML=`<div class="empty"><div class="ico">${IC.inbox}</div><b>まだ変更はありません</b>NAS上のフォルダに変化があるとここに出ます。</div>`;return}
  const multi=S.roots.length>1;
  el.innerHTML=evs.map(e=>`<div class="ev ${e.u?"u":""}" data-id="${e.id}">
    <div class="top"><span class="t">${dtm(e.ts)}</span>${kindPill(e.kind)}${e.repl?`<span class="kind k-repl">差替${e.repl}</span>`:""}<span class="ti">${esc(nfc(e.title))}</span>${e.while_stopped?`<span class="ws" title="アプリ停止中に起きた変更">停止中</span>`:""}</div>
    ${e.where?`<div class="wh">${venueOf(e.root,e.group)?`<span class="vdot" style="--vc:${vColor(e.root,venueOf(e.root,e.group))}"></span>`:""}${esc(whereText(e.where))}</div>`:""}
    <div class="sm">${esc(e.summary)}</div>${e.detail?`<div class="dt">${esc(nfc(e.detail))}</div>`:""}
    ${(e.ana||[]).map(a=>`<div class="an ${a.warn?"w":""}">▸ ${esc(nfc(a.file))}: ${esc(a.text||a.na||"解析待ち")}</div>`).join("")}
    ${multi?`<div class="rl">${esc(nfc(e.root_label))}</div>`:""}</div>`).join("");
}
$("#log").addEventListener("click",e=>{const d=e.target.closest(".ev");if(!d)return;const ev=S.events.find(x=>x.id==d.dataset.id);if(ev&&ev.group!=null){selectGroup(ev.root,ev.group);if(innerWidth<=1180||VIEW==="board")$("#main").classList.remove("showlog")}});
function showLog(){if(innerWidth<=1180||VIEW==="board")$("#main").classList.add("showlog");$("#log").scrollTop=0}
$("#bLog").onclick=()=>$("#main").classList.toggle("showlog");
$("#bLogClose").onclick=()=>$("#main").classList.remove("showlog");
if(innerWidth<=1180)$("#bLogClose").style.display="inline-block";

/* ---------- 会場ボード（全会場を横に並べて受付状況を一覧） ---------- */
let VIEW=ls.get("view","list")==="board"?"board":"list",followKey=null,boardHtml="";
const drawerOpen=()=>VIEW==="board"&&$("#main").classList.contains("drawer");
function openDrawer(){if(VIEW!=="board")return;const m=$("#main");
  if(!m.classList.contains("drawer")){const c=$("#board .col");if(c)$("#board").style.gridAutoColumns=c.getBoundingClientRect().width+"px"}  // 開いても列の幅を変えない
  m.classList.add("drawer");setTimeout(updNav,0)}
/* 右パネルに隠れないよう、演者の列を左側へスクロールして見せる */
function revealInBoard(row){
  row.scrollIntoView({block:"nearest",inline:"nearest"});
  const bd=$("#board");const c=row.closest(".col")||row;const br=bd.getBoundingClientRect();
  const lim=drawerOpen()?innerWidth-$("#center").offsetWidth-12:br.right-12,r=c.getBoundingClientRect();
  if(r.right>lim)bd.scrollLeft+=Math.ceil(r.right-lim);           // 列全体が見えるように
  else if(r.left<br.left+12)bd.scrollLeft-=Math.ceil(br.left+12-r.left);
}
function closeDrawer(){$("#main").classList.remove("drawer");$("#board").style.gridAutoColumns="";document.querySelectorAll(".bp.sel").forEach(x=>x.classList.remove("sel"));setTimeout(updNav,0)}
function setView(v,save){
  VIEW=v==="board"?"board":"list";if(save!==false)ls.set("view",VIEW);
  const m=$("#main");const b=VIEW==="board";
  m.classList.toggle("vboard",b);document.body.classList.toggle("vboard",b);m.classList.remove("showlog");if(!b){m.classList.remove("drawer");$("#board").style.gridAutoColumns=""}
  $("#vList").setAttribute("aria-selected",String(!b));$("#vBoard").setAttribute("aria-selected",String(b));
  $("#bLogClose").style.display=(b||innerWidth<=1180)?"inline-flex":"none";
  if(!S)return;
  boardHtml="";renderBoard();
  if(!b){renderGroups();const row=SEL&&[...document.querySelectorAll(".grp")].find(x=>x.dataset.r===SEL.root&&x.dataset.g===SEL.group);if(row)row.scrollIntoView({block:"nearest"})}
}
$("#vList").innerHTML=IC.list+`<span class="lb">リスト</span>`;$("#vBoard").innerHTML=IC.cols+`<span class="lb">会場ボード</span>`;
$("#vList").onclick=()=>setView("list");$("#vBoard").onclick=()=>setView("board");
$("#bDClose").innerHTML=IC.x+"閉じる";$("#bDClose").onclick=closeDrawer;
$("#bqi").outerHTML=IC.search;
$("#bq").addEventListener("input",renderBoard);
function bpRow(r,g){
  const name=g.key.split("/").pop();const st=recvState(g);
  const isSel=drawerOpen()&&SEL&&SEL.root===r.id&&SEL.group===g.key;
  const sti=stIcon(st);
  const cps=OPON()&&g.cp?opDests().map(d=>g.cp[d.id]?cpPill(d.label,g.cp[d.id]):"").join(""):"";
  const cats=Object.entries(g.cats||{}).filter(([c])=>!(g.ana&&c==="PPT")).sort((a,b)=>b[1]-a[1]).slice(0,2).map(([c,n])=>`<span class="chip c-${esc(c)}">${esc(c)}${n>1?" "+n:""}</span>`).join("");
  const fc=flagChips(g,3);
  const tags=st==="none"?`<span class="tag t-dim">未受付</span>`+fc:st==="drop"?`<span class="tag t-drop">取り下げ</span>`+fc:st==="done"?`<span class="tag t-done">発表終了</span>`+replTag(g)+fc:(!g.files&&!g.pending&&st!=="direct"?`<span class="tag t-dim">データなし</span>`:"")+replTag(g)+cps+fc+anaChips(g.ana)+cats;
  const stl=STL[st]||"";
  const tip=nfc(name)+"\n"+stl+(g.files?` · ${g.files}ファイル · ${fmtSize(g.size)}`:"")+(g.recv_ts?` · 受付 ${dtm(g.recv_ts)}`:"")+(g.repl?` · 差し替え ${g.repl}回`:"")+(g.last_ts?` · 最終変更 ${dtm(g.last_ts)}`:"")+(g.unread?` · 未確認 ${g.unread}`:"")+(g.fl&&g.fl.length?"\n目印: "+g.fl.map(x=>nfc(x[0])).join("、"):"")+(S.ui.os_open&&S.local?"\nダブルクリックでフォルダを開く":"");
  return `<div class="bp st-${st} ${g.unread?"unread":""} ${isSel?"sel":""} ${flashKeys.has(r.id+"|"+g.key)?"flash":""}" data-r="${esc(r.id)}" data-g="${esc(g.key)}" tabindex="0" role="button" title="${esc(tip)}"><span class="sti">${sti}</span><span class="nm">${esc(nfc(name))}</span>${g.unread?`<span class="badge">${g.unread}</span>`:""}${tags?`<span class="tg">${tags}</span>`:""}${progHtmlRow(r,g)}</div>`;
}
function renderBoard(){
  if(VIEW!=="board"||!S)return;
  const el=$("#board");
  const q=nfc($("#bq").value).toLowerCase().trim();const onlyU=$("#bOnlyU").checked,onlyN=$("#bOnlyN").checked;
  const filtering=!!(q||onlyU||onlyN);
  computeVenueColors();
  COLSES={};const nav=[];
  const DAYS=allDays(),ED=effDay(DAYS),TD=todayDay(DAYS,ED);renderDaySel(DAYS,ED);
  const EV=effVenue();let scope=[],h="";
  S.roots.forEach((r,ri)=>{
    if(EV&&EV.slice(0,EV.indexOf("|"))!==r.id)return;
    const y=lay(r);
    const base=(r.groups||[]).filter(g=>g.key!==""&&inVenue(r.id,g.key)&&dayOK(r,g.key,ED));scope=scope.concat(base);
    const byV=new Map();
    for(const g of base){const v=parts(r,g.key).venue;if(!byV.has(v))byV.set(v,[]);byV.get(v).push(g)}
    if(!byV.size){
      if(q)return;
      h+=`<section class="col" data-col="${esc(r.id)}|" style="--vc:${VPAL[ri%VPAL.length]}"><div class="vh"><div class="n">${IC.building}<span class="vn">${esc(nfc(r.label))}</span></div></div><div class="list"><div class="empty">${r.online===false?"接続できません":r.online==null?"確認中…":"演者フォルダがありません"}</div></div></section>`;return}
    for(const v of [...byV.keys()].sort(cmpName)){
      const full=byV.get(v);
      let gs=full;
      if(q)gs=gs.filter(g=>nfc(g.key).toLowerCase().includes(q));
      if(onlyU)gs=gs.filter(g=>g.unread);
      if(onlyN)gs=gs.filter(isTodo);
      if(q&&!gs.length)continue;
      const vc=y.vl>=0?vColor(r.id,v):VPAL[ri%VPAL.length];
      const vname=y.vl>=0?v:r.label;
      const sub=y.vl>=0&&S.roots.length>1?r.label:"";
      const vun=full.filter(g=>g.unread).length,vcp=full.filter(g=>g.pending).length;
      {const a=actv(full);nav.push([r.id+"|"+v,vname,vc,a.filter(isRecv).length,a.length,vun])}
      h+=`<section class="col" data-col="${esc(r.id+"|"+v)}" style="--vc:${vc}"><div class="vh"><div class="n">${IC.building}<span class="vn" title="${esc(nfc(vname))}">${esc(nfc(vname))}</span>${vun?`<span class="badge" title="未確認の演者">${vun}</span>`:""}${COLSES_MARK}</div>${sub?`<div class="rl">${esc(nfc(sub))}</div>`:""}<div class="s"><span>受付</span>${progHtml(full)}${gotHtml(full)}${vcp?`<span class="cpg">${IC.spin}コピー中 ${vcp}</span>`:""}</div>${NOW_MARK}</div><div class="list">`;
      if(!gs.length){h=h.replace(COLSES_MARK,"").replace(NOW_MARK,"");h+=`<div class="empty">${onlyN&&!onlyU?"全員受付済み":onlyU&&!onlyN?"未確認はありません":"該当なし"}</div></div></section>`;continue}
      // セッションごとにまとめる（会場の中で 日 → セッション名 の順。日が2つ以上なら日の区切りを入れる）
      const sessions=new Map();
      for(const g of full){const pp=parts(r,g.key);const k=pp.sesKey;if(!sessions.has(k))sessions.set(k,{all:[],vis:[],day:pp.day,ses:pp.ses});sessions.get(k).all.push(g)}
      for(const g of gs)sessions.get(parts(r,g.key).sesKey).vis.push(g);
      const order=[...sessions.keys()].sort((a,b)=>{const A=sessions.get(a),B=sessions.get(b);return cmpDay(A.day,B.day)||cmpPath(A.ses,B.ses)});
      // 進行状況（今日の分だけ）：開始順に並べて 終了／進行中／次 を決める
      const tl=[];for(const k of order){const x=sessions.get(k);if(DAYS.length&&(!TD||x.day!==TD))continue;const t=sesTime(x.ses);if(t)tl.push({key:k,t})}
      tl.sort((a,b)=>a.t.s-b.t.s);const STS=sesStatus(tl);
      const multiDay=new Set(order.map(k=>sessions.get(k).day)).size>1;
      const colKey=r.id+"|"+v,fks=[];let lastDay=null;
      for(const k of order){
        const x=sessions.get(k);if(!x.vis.length)continue;
        x.vis.sort((a,b)=>cmpPath(a.key,b.key));
        if(multiDay&&x.day!==lastDay){lastDay=x.day;h+=`<div class="dsep ${x.day&&x.day===TD?"today":""}">${esc(nfc(x.day||"日の指定なし"))}${x.day&&x.day===TD?"<span>今日</span>":""}</div>`}
        if(x.ses||x.day){
          const fk=r.id+"|"+k;fks.push(fk);
          const sf=!filtering&&isFold(fk);const sun=x.all.filter(g=>g.unread).length;
          const sflash=sf&&x.all.some(g=>flashKeys.has(r.id+"|"+g.key));
          const tt=sesTime(x.ses),st=STS.get(k);
          const label=x.ses||x.day;
          h+=`<div class="ses ${sf?"fold":""} ${sflash?"flashh":""} ${st?"st-"+st.st:""}" data-fold="${esc(fk)}" tabindex="0" role="button" aria-expanded="${!sf}" title="${esc(nfc((x.day&&!multiDay&&y.dl>=0?x.day+" / ":"")+label))}（クリックで${sf?"開く":"閉じる"}）"><span class="chev">${IC.down}</span><span class="sn">${label.split("/").map(t=>esc(nfc(t))).join('<span class="sep"> › </span>')}</span>${x.all.some(g=>g.pending)?`<span class="pdot" title="コピー中"></span>`:""}${sun?`<span class="badge" title="未確認の演者">${sun}</span>`:""}${progHtml(x.all)}${tt?`<span class="tl">${timeChip(tt)}${statusHtml(st,x.all)}</span>`:""}${st&&st.st==="live"&&st.pct!=null?`<span class="tbar"><i style="width:${st.pct.toFixed(1)}%"></i></span>`:""}</div>`;
          if(sf)continue;
        }
        h+=x.vis.map(g=>bpRow(r,g)).join("");
      }
      // 会場の見出しに「いま／次」
      {let nowh="";const live=tl.find(z=>STS.get(z.key).st==="live"),nx=tl.find(z=>STS.get(z.key).st==="next");
        const nm=z=>esc(nfc(sessions.get(z.key).ses.split("/").pop()));
        if(live){const a=STS.get(live.key);nowh=`<div class="nowl live"><b>いま</b><span class="nn">${nm(live)}</span>${a.rem!=null?`<span class="nr">残り${fmtDur(a.rem)}</span>`:""}</div>`}
        else if(nx){const a=STS.get(nx.key);nowh=`<div class="nowl"><b>次</b><span class="nn">${nm(nx)}</span><span class="nr">${fmtT(a.s)}〜（あと${fmtDur(Math.max(0,a.until))}）</span></div>`}
        else if(tl.length)nowh=`<div class="nowl done"><b>本日のセッションは終了</b></div>`;
        h=h.replace(NOW_MARK,()=>nowh)}
      COLSES[colKey]=fks;
      if(fks.length&&!filtering){const allF=fks.every(isFold);
        const btn=`<button class="ghost cf" data-colfold="${esc(colKey)}" title="この会場のセッションを${allF?"すべて開く":"すべて閉じる"}">${allF?IC.expand:IC.collapse}</button>`;h=h.replace(COLSES_MARK,()=>btn)}
      h=h.replace(COLSES_MARK,"");
      h+=`</div></section>`;
    }
  });
  if(!S.roots.length)h=`<div class="empty"><div class="ico">${IC.folder}</div><b>監視フォルダがありません</b>［設定］から学会名フォルダを追加してください。</div>`;
  else if(!h)h=`<div class="empty"><div class="ico">${IC.search}</div><b>該当なし</b>検索の文字や絞り込みを変えてください。</div>`;
  if(h!==boardHtml){
    const sv={};el.querySelectorAll(".col").forEach(c=>{const l=c.querySelector(".list");if(l)sv[c.dataset.col]=l.scrollTop});
    const sx=el.scrollLeft;el.innerHTML=h;boardHtml=h;
    el.querySelectorAll(".col").forEach(c=>{const l=c.querySelector(".list");if(l&&sv[c.dataset.col])l.scrollTop=sv[c.dataset.col]});
    el.scrollLeft=sx;
  }
  renderNav(nav);
  {let anyT=false;if(DAYS.length&&!TD)for(const r of S.roots){for(const g of (r.groups||[])){if(g.key&&sesTime(parts(r,g.key).ses)){anyT=true;break}}if(anyT)break}
    $("#bdayhint").style.display=anyT?"":"none"}
  if(followKey){const k=followKey;followKey=null;const row=[...el.querySelectorAll(".bp")].find(x=>x.dataset.r+"|"+x.dataset.g===k);
    if(row)revealInBoard(row);
    else{const i=k.indexOf("|"),fk=foldKeysOf(k.slice(0,i),k.slice(i+1)).slice(-1)[0];   // 閉じたセッションなら、その見出しまで
      const sh=fk&&[...el.querySelectorAll(".ses[data-fold]")].find(x=>x.dataset.fold===fk);if(sh)revealInBoard(sh)}}
  const scp=actv(scope.filter(g=>g.key!==""));const n=scp.filter(isRecv).length,t=scp.length,pct=t?Math.round(n*100/t):0;
  $("#bTot").innerHTML=`全体 <b>受付 ${n}/${t}</b><span class="prog ${t&&n===t?"done":n?"":"zero"}"><span class="bar"><i style="width:${pct}%"></i></span>${pct}%</span>`;
  const cpn=scp.filter(g=>g.pending).length,unn=scp.filter(g=>g.unread).length;
  $("#bCp").innerHTML=`コピー中 <b>${cpn}</b>`;$("#bUn").innerHTML=`未確認 <b>${unn}</b>`;
}
let COLSES={};const COLSES_MARK="<!--cf-->",NOW_MARK="<!--now-->";
/* 日の切り替え（ボードとリストで共通。PCごとに保存） */
function renderDaySel(days,ed){
  const show=days.length>0;
  const h=`<option value="">すべての日</option>`+days.map(d=>`<option value="${esc(d)}" ${d===ed?"selected":""}>${esc(nfc(d))}${isTodayLabel(d)?"（今日）":""}</option>`).join("")+(ed&&!days.includes(ed)?`<option value="${esc(ed)}" selected>${esc(nfc(ed))}（現在なし）</option>`:"");
  for(const sel of [$("#bday"),$("#lday")]){sel.style.display=show?"":"none";if(sel.dataset.h!==h){sel.innerHTML=h;sel.dataset.h=h}if(sel.value!==ed)sel.value=ed}}
function setDay(v){DAYSEL=v?{v,at:ymd()}:null;ls.set("day",DAYSEL);boardHtml="";renderBoard();renderGroups();renderDaySel(allDays(),effDay())}
$("#bday").addEventListener("change",()=>setDay($("#bday").value));
$("#lday").addEventListener("change",()=>setDay($("#lday").value));
/* セッションの開閉（このPCに保存。リスト表示の開閉と共通） */
function toggleSes(fk){setFold(fk,!isFold(fk));renderBoard();renderGroups();
  const n=[...document.querySelectorAll("#board .ses[data-fold]")].find(x=>x.dataset.fold===fk);if(n)n.focus({preventScroll:true})}
function setFoldMany(keys,v){keys.forEach(k=>{if(v)FOLD[k]=1;else delete FOLD[k]});ls.set("fold",FOLD);renderBoard();renderGroups()}
function boardSesKeys(){const out=[];Object.values(COLSES).forEach(a=>out.push(...a));return out}
$("#board").addEventListener("click",e=>{
  const dh=dblHit(e);if(dh){openFolderOS(dh.r,dh.g);return}
  const cf=e.target.closest("[data-colfold]");if(cf){const ks=COLSES[cf.dataset.colfold]||[];setFoldMany(ks,!ks.every(isFold));return}
  const f=e.target.closest(".ses[data-fold]");if(f){toggleSes(f.dataset.fold);return}
  const d=e.target.closest(".bp");if(!d)return;
  noteClick(e,d.dataset.r,d.dataset.g);selectGroup(d.dataset.r,d.dataset.g)});
$("#board").addEventListener("keydown",e=>{if(e.key!=="Enter"&&e.key!==" ")return;
  const f=e.target.closest(".ses[data-fold]");if(f){e.preventDefault();toggleSes(f.dataset.fold);return}
  const d=e.target.closest(".bp");if(d){e.preventDefault();selectGroup(d.dataset.r,d.dataset.g)}});
/* 演者をダブルクリック → Explorer / Finder でそのフォルダを開く（設定で「Explorer / Finder で開く」がオンのときだけ） */
function openFolderOS(root,group){
  if(!S.local){toast("フォルダを開くのは監視PCでのみできます",4000);return}
  if(!S.ui.os_open){toast("ダブルクリックでフォルダを開くには、［設定］→「Explorer / Finder で開く」をオンにしてください（会場側への影響を避けるため、通常はオフです）",7000);return}
  openOS(root,group);toast("フォルダを開いています…",1800)}
/* 1回目のクリックで画面が書き換わっても判定できるよう、「同じ演者を0.45秒以内に2回クリック」でダブルクリックとみなす */
let LASTCLK=null;
function dblHit(e){const c=LASTCLK;if(!c)return null;if(Date.now()-c.t<450&&Math.abs(e.clientX-c.x)<8&&Math.abs(e.clientY-c.y)<8){LASTCLK=null;return c}return null}
function noteClick(e,r,g){LASTCLK={r,g,t:Date.now(),x:e.clientX,y:e.clientY}}
$("#bOpenAll").innerHTML=IC.expand+"開く";$("#bCloseAll").innerHTML=IC.collapse+"閉じる";
$("#bOpenAll").onclick=()=>setFoldMany(boardSesKeys(),false);
$("#bCloseAll").onclick=()=>setFoldMany(boardSesKeys(),true);
/* ---------- 横スクロール：会場ナビ・ホイール・←→キー ---------- */
let navHtml="";
function renderNav(nav){
  const h=nav.length>1?nav.map(([k,name,vc,n,t,un])=>`<button class="vchip" data-goto="${esc(k)}" style="--vc:${vc}" title="${esc(nfc(name))} へ移動"><i></i>${esc(nfc(name))}<span class="c ${t&&n===t?"done":""}">${n}/${t}</span>${un?`<span class="badge">${un}</span>`:""}</button>`).join(""):"";
  if(h!==navHtml){$("#bchips").innerHTML=h;navHtml=h}
  updNav();
}
function colStep(){const c=$("#board .col");return c?c.getBoundingClientRect().width+12:300}
function updNav(){
  const bd=$("#board"),nv=$("#bnav");if(!bd||!nv)return;
  const over=VIEW==="board"&&bd.scrollWidth>bd.clientWidth+4&&navHtml!=="";
  nv.classList.toggle("on",over);if(!over)return;
  const br=bd.getBoundingClientRect(),lim=drawerOpen()?Math.min(br.right,innerWidth-$("#center").offsetWidth):br.right;
  const vis=new Set();bd.querySelectorAll(".col").forEach(c=>{const r=c.getBoundingClientRect();if(r.right>br.left+40&&r.left<lim-40)vis.add(c.dataset.col)});
  let first=null;document.querySelectorAll("#bchips .vchip").forEach(b=>{const on=vis.has(b.dataset.goto);b.classList.toggle("vis",on);if(on&&!first)first=b});
  $("#bPrev").disabled=bd.scrollLeft<=2;$("#bNext").disabled=bd.scrollLeft+bd.clientWidth>=bd.scrollWidth-2;
}
function scrollCols(dir){const bd=$("#board");bd.scrollBy({left:dir*colStep(),behavior:"smooth"})}
$("#bPrev").innerHTML=IC.chevL;$("#bNext").innerHTML=IC.chev;
$("#bPrev").onclick=()=>scrollCols(-1);$("#bNext").onclick=()=>scrollCols(1);
$("#bchips").addEventListener("click",e=>{const b=e.target.closest("[data-goto]");if(!b)return;
  const c=[...document.querySelectorAll("#board .col")].find(x=>x.dataset.col===b.dataset.goto);
  if(c){const bd=$("#board");bd.scrollTo({left:Math.max(0,c.offsetLeft-bd.offsetLeft-16),behavior:"smooth"})}});
let navRaf=0;$("#board").addEventListener("scroll",()=>{if(navRaf)return;navRaf=requestAnimationFrame(()=>{navRaf=0;updNav()})},{passive:true});
window.addEventListener("resize",()=>updNav());
/* 列の中（演者の一覧）以外でホイールを回すと横に動く。列の中は今まで通り縦スクロール */
$("#board").addEventListener("wheel",e=>{if(e.ctrlKey||e.target.closest(".list"))return;
  if(Math.abs(e.deltaY)>Math.abs(e.deltaX)){const bd=$("#board");if(bd.scrollWidth>bd.clientWidth){bd.scrollLeft+=e.deltaY;e.preventDefault()}}},{passive:false});
document.addEventListener("keydown",e=>{
  if(VIEW!=="board"||e.ctrlKey||e.altKey||e.metaKey||(e.key!=="ArrowLeft"&&e.key!=="ArrowRight"))return;
  if(e.target.closest("input,textarea,select,#center")||$("#modal").classList.contains("open"))return;
  e.preventDefault();scrollCols(e.key==="ArrowLeft"?-1:1)});
setView(VIEW,false);

/* ---------- folder ---------- */
function selectGroup(root,group,auto){
  SEL={root,group};ls.set("sel",SEL);
  if(unfold(root,group)){renderGroups();if(VIEW==="board"){boardHtml="";renderBoard()}}
  document.querySelectorAll(".grp.sel,.bp.sel").forEach(x=>x.classList.remove("sel"));
  const row=[...document.querySelectorAll(".grp")].find(x=>x.dataset.r===root&&x.dataset.g===group);if(row){row.classList.add("sel");if(VIEW==="list")row.scrollIntoView({block:"nearest"})}
  if(VIEW==="board"){openDrawer();const b=[...document.querySelectorAll(".bp")].find(x=>x.dataset.r===root&&x.dataset.g===group);if(b){b.classList.add("sel");revealInBoard(b)}}
  loadFolder(true);
  if(S.local&&(!auto||document.hasFocus()))api("/api/seen",{root,group}).then(refresh).catch(()=>{});
}
async function loadFolder(scrollTop){
  if(!SEL)return;const want=SEL.root+"|"+SEL.group;let res;
  try{res=await api(`/api/folder?root=${encodeURIComponent(SEL.root)}&group=${encodeURIComponent(SEL.group)}`)}
  catch(e){if(!SEL||SEL.root+"|"+SEL.group!==want)return;F=null;delete foldEl().dataset.h;foldEl().innerHTML=`<div class="empty">${esc(e.message)}</div>`;return}
  if(!SEL||SEL.root+"|"+SEL.group!==want)return;      // 速く続けて選んだとき、前の演者の結果で上書きしない
  F=res;
  const el=$("#fold");const st=el.scrollTop;renderFolder();el.scrollTop=scrollTop?0:st;
}
/* フォルダ表示の書き込み先（受付アプリでは上に受付パネルがあるので #foldbody に書く） */
function foldEl(){return $("#foldbody")||$("#fold")}
function renderFolderEmpty(){delete foldEl().dataset.h;foldEl().innerHTML=`<div class="empty" style="padding-top:90px"><div class="ico">${IC.folder}</div><b>演者フォルダを選択</b>左の一覧か通知をクリックすると、<br>その演者フォルダの中身と解析結果がここに表示されます。<br><br><span style="color:var(--dim);font-size:12.5px">NAS上のファイルは書き換えません（一覧・属性の取得と、PowerPoint解析のための読み取りのみ）</span></div>`}
function sortKey(p,isDir){const s=p.split("/");return s.map((x,i)=>((i<s.length-1||isDir)?"0":"1")+x)}
function cmpKeys(a,b){for(let i=0;i<Math.min(a.length,b.length);i++){if(a[i]!==b[i]){if(a[i][0]!==b[i][0])return a[i][0]<b[i][0]?-1:1;return cmpName(a[i].slice(1),b[i].slice(1))}}return a.length-b.length}

function vfmtLine(v){const f=v.fmt;if(!f)return"";
  const parts=[f.container,f.video,f.audio&&("音声 "+f.audio),f.res].filter(Boolean).map(x=>esc(x)).join(" · ");
  const cls=f.v==="bad"?"o-del":f.v==="warn"?"o-mod":f.v==="unk"?"":"o-add";
  const lab=f.v==="bad"?"再生できない可能性大":f.v==="warn"?"要試写":f.v==="unk"?"形式不明":"再生OK（H.264等）";
  return `<span class="vfmt">形式：${parts||"—"}　<b class="${cls}">${lab}</b>${f.why?`<br><span class="${cls}">${esc(f.why)}</span>`:""}</span>`}
function vline(v){
  const st={here:["同じフォルダにあり","o-add"],missing:["見つかりません","o-del"],abs:["発表者PCのパス（会場PCでは再生できない可能性大）","o-del"],unc:["ネットワーク上のパス","o-mod"],online:["ネット接続が必要","o-mod"]};
  if(v.kind==="embed")return `<span class="sub">${sl(v.s)}　埋め込み ${esc(v.name)}${v.size?" · "+fmtSize(v.size):""}${vfmtLine(v)}</span>`;
  const x=st[v.st]||["外部リンク","o-mod"];
  return `<span class="sub">${sl(v.s)}　<b class="${x[1]}">${v.kind==="online"?(v.av==="audio"?"オンライン音声":"オンライン動画"):(v.av==="audio"?"リンク音声":"リンク動画")}</b> ${esc(nfc(v.target||v.name))} — <span class="${x[1]}">${x[0]}</span>${vfmtLine(v)}</span>`;
}
/* 動画：問題のあるもの（再生NG・要試写・形式不明・リンク切れなど）を先に。本数が多いときは再生OKの分を折りたたむ */
const vProb=v=>!!((v.fmt&&v.fmt.v!=="ok")||(v.kind==="embed"&&!v.fmt)||(v.kind!=="embed"&&v.st!=="here"));
function videoRow(a,key){const vs=a.video||[],nv=a.n_video!=null?a.n_video:vs.length;
  if(!nv)return["動画","t-dim","なし",""];
  const cnt=k=>vs.filter(v=>v.fmt&&v.fmt.v===k).length;const nb=cnt("bad"),nw=cnt("warn"),nu=cnt("unk");
  const nl=vs.filter(v=>v.kind!=="embed").length,nlb=vs.filter(v=>v.kind!=="embed"&&(v.st==="missing"||v.st==="abs")).length;
  const sum=[nb&&`再生できない形式 ${nb}`,nw&&`要試写 ${nw}`,nu&&`形式不明 ${nu}`,nlb&&`リンク切れ ${nlb}`].filter(Boolean).join("・");
  const cls=nb||nlb?"t-bad":nw||nu||nl?"t-warn":"t-info";
  const prob=vs.filter(vProb),ok=vs.filter(v=>!vProb(v));
  let body;
  if(vs.length<=10)body=vs.map(vline).join("");
  else{body=prob.map(vline).join("");
    if(ok.length)body+=`<details class="vok" data-k="${esc(key||"")}"${prob.length?"":" open"}><summary>${prob.length?`問題のない動画 ${ok.length}本（再生OK）を表示`:`すべて再生OK（${ok.length}本）`}</summary>${ok.map(vline).join("")}</details>`}
  if(nv>vs.length)body+=`<span class="sub">ほか ${nv-vs.length}本（表示を省略）</span>`;
  return["動画",cls,`あり ${nv}${sum?"（"+sum+"）":""}`,body]}
function autoText(auto){const m=new Map();auto.forEach(([s,sec])=>{if(!m.has(sec))m.set(sec,[]);m.get(sec).push(s)});return [...m].map(([sec,ss])=>`${sl(ss)}：${sec}秒`).join("　")}
function anaCard(it){
  const a=it.a;const nm=esc(nfc(it.p));const chip=`<span class="chip c-${esc(it.c)}">${esc(it.c)}</span>`;
  if(a.na)return `<div class="ana"><div class="hd">${chip}<span class="fn">${nm}</span><span class="tag t-dim">${esc(a.na)}</span></div></div>`;
  if(a.pending)return `<div class="ana"><div class="hd">${chip}<span class="fn">${nm}</span><span class="tag t-dim ${a.inuse?"":"copying"}">${a.copying?"コピー完了後に解析":a.inuse?"PowerPointで開かれているため解析待ち（閉じたら自動で解析）":"解析中…"}</span></div></div>`;
  if(!a.ok)return `<div class="ana"><div class="hd">${chip}<span class="fn">${nm}</span><span class="tag t-bad">解析できません</span></div><div class="msg">${esc(a.error||"")}</div></div>`;
  const rows=[];
  rows.push(videoRow(a,it.p));
  if(a.audio&&a.audio.length){const ab=a.audio.filter(v=>v.kind!=="embed"&&(v.st==="missing"||v.st==="abs")).length;
    rows.push(["音声",ab?"t-bad":"t-info",`あり ${a.n_audio!=null?a.n_audio:a.audio.length}${ab?`（リンク切れ ${ab}）`:""}`,a.audio.slice(0,40).map(vline).join("")])}
  const nl=a.n_links!=null?a.n_links:a.links.length;
  let ls2=a.links.slice(0,8).map(l=>`<span class="sub">${sl(l.s)}　${esc(l.url)}</span>`).join("")+(nl>8?`<span class="sub">ほか ${nl-8} 件</span>`:"");
  if(a.other&&a.other.length)ls2+=a.other.slice(0,5).map(o=>`<span class="sub">${sl(o.s)}　<b class="o-mod">外部リンク(${esc(o.type)})</b> ${esc(o.target)}</span>`).join("");
  rows.push(nl||(a.other&&a.other.length)?["ハイパーリンク","t-info",`あり ${nl}`,ls2]:["ハイパーリンク","t-dim","なし",""]);
  rows.push(a.coi.length?["COI","t-ok","あり",a.coi.map(c=>`<span class="sub">${sl([c.s])}　「${esc(nfc(c.text))}」</span>`).join("")]
                       :["COI","t-warn","なし",`<span class="sub">COI・利益相反・ディスクロージャー等の文字が見つかりません（画像で貼られている場合は検出できません）</span>`]);
  if(!a.auto.length)rows.push(["自動送り","t-dim","なし",""]);
  else if(a.use_timings)rows.push(["自動送り","t-warn",`あり ${a.auto.length}枚`,`<span class="sub">${autoText(a.auto)}</span>`]);
  else rows.push(["自動送り","t-dim",`設定あり ${a.auto.length}枚（無効）`,`<span class="sub">「タイミングを使用」がオフのため、スライドショーでは自動で進みません</span>`]);
  if(a.kiosk)rows.push(["クリック無効","t-bad","全スライド",`<span class="sub">「自動プレゼンテーション（キオスク）」設定のため、クリックで進めません</span>`]);
  else if(a.noclick.length){const autoSet=new Set(a.use_timings?a.auto.map(x=>x[0]):[]);const stuck=a.noclick.filter(s=>!autoSet.has(s));
    rows.push(["クリック無効",stuck.length?"t-bad":"t-warn",`あり ${a.noclick.length}枚`,`<span class="sub">${sl(a.noclick)}${stuck.length?`<br><b class="o-del">${sl(stuck)}は自動送りもないため、クリックで先に進めません</b>`:"（自動送りで進みます）"}</span>`])}
  else rows.push(["クリック無効","t-dim","なし",""]);
  const head=`${a.slides}枚${a.hidden&&a.hidden.length?`（非表示 ${sl(a.hidden)}）`:""}`;
  return `<div class="ana"><div class="hd">${chip}<span class="fn">${nm}</span><span class="x">${head}</span></div><table>${rows.map(r=>`<tr><td class="k">${r[0]}</td><td class="v"><span class="tag ${r[1]}">${esc(r[2])}</span>${r[3]}</td></tr>`).join("")}</table></div>`;
}
function renderFolder(){
  const segs=F.group.split("/");const r=rootById(F.root);
  const name=F.group===""?((r&&r.depth>1)?"（演者フォルダより上のファイル）":"（直下のファイル）"):segs[segs.length-1];
  const files=F.items.filter(i=>!i.d&&!i.mk);const size=files.reduce((a,i)=>a+(i.s||0),0);const latest=files.reduce((a,i)=>Math.max(a,i.m||0),0);
  const pend=F.items.filter(i=>i.st==="pending"&&!i.mk).length;
  const cats={};files.forEach(i=>cats[i.c]=(cats[i.c]||0)+1);
  const osName=S.os==="win"?"Explorer":S.os==="mac"?"Finder":"ファイラー";
  const fv=venueOf(F.root,F.group);
  let h=`<div class="fh"><div class="crumb"><span>${esc(nfc(F.label))}</span>${segs.length>1?segs.slice(0,-1).map((s,i)=>r&&i===lay(r).vl&&fv?`${IC.chev}<span class="vbadge" style="--vc:${vColor(F.root,fv)}">${IC.building}${esc(nfc(s))}</span>`:`${IC.chev}<b>${esc(nfc(s))}</b>`).join(""):""}</div>
    <h1>${esc(nfc(name))}</h1>
    <div class="facts">${F.group===""?"":(()=>{const rr=rootById(F.root);const gg=rr&&(rr.groups||[]).find(x=>x.key===F.group);
      const st=pend?"copying":gg?recvState(gg):(files.length?"recv":"none");
      return `<span class="rtag ${st}">${stIcon(st)}${STL[st]||""}</span>${gg?flagChips(gg):""}`})()}<span>${files.length} ファイル</span><span>${fmtSize(size)}</span>${latest?`<span>最終更新 ${dtm(latest)}</span>`:""}${F.track&&F.track.recv?`<span>受付 ${dtm(F.track.recv)}</span>`:""}${F.track&&F.track.n?`<span class="tag t-repl">差し替え ${F.track.n}回（最終 ${dtm(F.track.last)}）</span>`:""}${pend?`<span class="copying">● コピー中/確定待ち ${pend}</span>`:""}${(()=>{const rr=rootById(F.root);const gg=rr&&(rr.groups||[]).find(x=>x.key===F.group);return rr&&gg?progHtmlRow(rr,gg):""})()}</div>
    <div class="acts">${S.local&&S.ui.os_open?`<button id="bOpen" title="NAS上のフォルダを${osName}で開く">${IC.ext}${osName}で開く</button>`:""}<button id="bCopy">${IC.copy}パスをコピー</button>
      ${Object.entries(cats).sort((a,b)=>b[1]-a[1]).map(([c,n])=>`<span class="chip c-${esc(c)}">${esc(c)} ${n}</span>`).join("")}</div>
    <div class="pathline">${esc(nfc(F.path))}</div></div>`;
  if(!F.exists&&F.group!==""){h+=`<div class="gone">このフォルダは現在NAS上に見つかりません（削除・名前変更された可能性）。${F.op?"コピー先のファイルは消していません。":""}</div>`}
  const memo=F.memo||[];
  if(memo.length)h+=`<div class="sec"><h3>メモ<small>演者フォルダの中のテキスト（.txt）</small></h3>`+memo.map(m=>m.more?`<div class="memo-more">ほか ${m.more}個の .txt（表示を省略）</div>`:
    `<div class="memo"><div class="mh"><b>${esc(nfc(m.p))}</b><span>${m.m?dtm(m.m):""}</span></div>${m.pending?`<div class="mb dim">受信中（受け取りが終わると表示します）</div>`:m.error!=null?`<div class="mb dim">読めませんでした：${esc(m.error)}</div>`:
      `<pre class="mb">${esc(m.text)||'<span class="dim">（空のファイル）</span>'}</pre>${m.trunc?`<div class="mb dim">長いため途中まで表示しています</div>`:""}`}</div>`).join("")+`</div>`;
  const fd=F.op?F.op.dests.filter(d=>d.enabled):[];
  if(fd.length){
    h+=`<div class="sec"><h3>コピー先<small>受信が完了したら自動でコピーします（NASには書き込みません）</small></h3><div class="evlist">`+fd.map(d=>{
      const x=d.state?CPL[d.state]:null;const tg=x?`<span class="tag ${x[1]==="ok"?"t-ok":x[1]==="bad"?"t-bad":x[1]==="dim"?"t-dim":"t-warn"} ${x[1]==="run"?"copying":""}">${esc(x[0])}</span>`:`<span class="tag t-dim">${files.length?"確認中":"ファイルなし"}</span>`;
      return `<div class="evc dest"><b>${esc(d.label)}</b>${tg}<span style="flex:1"></span><button class="ghost" data-cpath="${esc(d.path)}">${IC.copy}パスをコピー</button><div class="pathline">${esc(nfc(d.path))}</div></div>`}).join("")+`</div></div>`;
  }
  const ana=F.items.filter(i=>i.a).sort((a,b)=>cmpPath(a.p,b.p));
  if(ana.length)h+=`<div class="sec"><h3>PowerPoint 解析<small>動画・リンク・COI・自動送り・クリック無効</small></h3>${ana.map(anaCard).join("")}</div>`;
  if(F.events.length){
    h+=`<div class="sec"><h3>最近の変更</h3><div class="evlist">`+F.events.slice(0,8).map(e=>{
      const items=(e.items||[]).slice(0,30).map(it=>{const o=OPS[it.op]||["·","",""];
        const nm=(it.op==="rename"||it.op==="folder_rename")?`${esc(nfc(it.path))} <span class="x">→</span> ${esc(nfc(it.to))}`:esc(nfc(it.path));
        const sz=it.op==="mod"&&it.old_size!=null?`${fmtSize(it.old_size)} → ${fmtSize(it.size)}`:it.size!=null?fmtSize(it.size):"";
        return `<li><span class="op o-${o[1]}" title="${o[2]}">${o[0]}</span><span class="fn">${nm}</span><span class="x">${sz}</span></li>`}).join("");
      const more=(e.n_items||0)>30?`<li><span class="op"></span><span class="x">ほか ${e.n_items-30} 件</span></li>`:"";
      return `<div class="evc ${e.u?"u":""}"><div class="top">${kindPill(e.kind)}${e.repl?`<span class="kind k-repl">差し替え ${e.repl}回目</span>`:""}<span class="t">${dtm(e.ts)} (${ago(e.ts)})</span>${e.while_stopped?`<span class="ws">停止中の変更</span>`:""}<span style="font-size:12px">${esc(e.summary)}</span></div>${items||more?`<ul>${items}${more}</ul>`:""}</div>`}).join("")+`</div></div>`;
  }
  const rows=F.items.map(i=>Object.assign({k:sortKey(i.p,i.d)},i)).sort((a,b)=>cmpKeys(a.k,b.k));
  const nmk=F.items.filter(i=>i.mk).length;
  h+=`<div class="sec"><h3>ファイル<small>${files.length}件${nmk?`（ほかに目印 ${nmk}）`:""}</small></h3>`;
  if(!rows.length){h+=`<div class="tcard"><div class="empty" style="padding:28px">空のフォルダです</div></div></div>`}
  else{
    h+=`<div class="tcard"><table class="files"><thead><tr><th>名前</th><th>種類</th><th style="text-align:right">サイズ</th><th>更新日時</th><th>状態</th>${fd.length?"<th>コピー</th>":""}</tr></thead><tbody>`;
    const now=Date.now()/1000;
    h+=rows.map(i=>{const dep=i.p.split("/").length-1;const nm=i.p.split("/").pop();
      const s=i.st?ST[i.st]:null;const fresh=i.ct&&now-i.ct<1800;
      const cls=(i.d?"dir ":"")+(i.mk?"mkrow ":"")+(i.st==="pending"?"pend":(s&&fresh?"hl-"+i.st:""));
      return `<tr class="${cls}"><td class="nm" style="padding-left:${8+dep*16}px">${i.d?"▸ ":""}${esc(nfc(nm))}${i.mk?` <span class="tag ${MKC[i.mk]||"t-dim"}" title="ファイル名から判断した目印（${MKR[i.mk]||""}）。データとしては数えません">目印：${esc(nfc(i.ml||""))}</span>`:""}</td><td>${i.d?"":i.mk?`<span class="chip">目印</span>`:`<span class="chip c-${esc(i.c)}">${esc(i.c)}</span>`}</td><td class="num">${i.d?"":fmtSize(i.s)}</td><td class="tm">${i.m?dtm(i.m):""}</td><td>${s?`<span class="stl o-${s[1]} ${i.st==="pending"?"copying":""}">${s[0]}${i.ct?" "+hms(i.ct):""}</span>`:""}</td>${fd.length?`<td style="white-space:nowrap">${i.d?"":fd.map(d=>i.cp&&i.cp[d.id]?cpPill(d.label,i.cp[d.id][0],i.cp[d.id][1]):"").join(" ")}</td>`:""}</tr>`}).join("");
    h+=`</tbody></table></div></div><div style="height:32px"></div>`;
  }
  /* 更新のたびに作り直すと、開いていた「問題のない動画」が閉じ、スクロール位置も戻ってしまう：中身が同じなら作り直さない */
  const fe=foldEl();
  if(fe.dataset.h===h&&fe.childElementCount)return;
  const openK=new Map([...fe.querySelectorAll("details[data-k]")].map(d=>[d.dataset.k,d.open]));
  fe.innerHTML=h;fe.dataset.h=h;
  fe.querySelectorAll("details[data-k]").forEach(d=>{if(openK.has(d.dataset.k))d.open=openK.get(d.dataset.k)});
  const bo=$("#bOpen");if(bo)bo.onclick=()=>openOS(F.root,F.group);
  $("#bCopy").onclick=()=>{copyText(F.path).then(()=>toast("パスをコピーしました"),()=>toast("コピーできませんでした"))};
  document.querySelectorAll("[data-cpath]").forEach(b=>b.onclick=()=>copyText(b.dataset.cpath).then(()=>toast("コピー先のパスをコピーしました"),()=>toast("コピーできませんでした")));
}
/* クリップボード（LANの他の端末から http で開いたときは navigator.clipboard が使えないので、昔の方法で） */
function copyText(t){if(navigator.clipboard&&window.isSecureContext)return navigator.clipboard.writeText(t);
  return new Promise((ok,ng)=>{const a=document.createElement("textarea");a.value=t;a.style.position="fixed";a.style.opacity="0";document.body.appendChild(a);a.select();
    let r=false;try{r=document.execCommand("copy")}catch(e){}a.remove();r?ok():ng()})}
function openOS(root,group){api("/api/open",{root,rel:group}).catch(e=>toast(e.message,5000))}

/* ---------- header buttons ---------- */
$("#bAll").onclick=()=>api("/api/seen",{all:true}).then(refresh).catch(e=>toast(e.message));
$("#bTest").onclick=async()=>{
  if(OPON()){toast("会場オペレーターモードでは、スライドショーの邪魔にならないよう通知と音は出しません",6000);return}
  unlockAudio();
  if("Notification" in window&&Notification.permission==="default")await askPerm();
  chime(false);
  if("Notification" in window&&Notification.permission==="granted"){const n=new Notification("PADDOCK SCOUT テスト通知",{body:"この通知が見えていれば設定OKです",tag:"sw-test",silent:!!S.ui.sound});n.onclick=()=>{window.focus();SH("show");n.close()}}
  else toast("通知が許可されていません（音のみ再生）",4000);
};
$("#bCfg").onclick=()=>openCfg();
/* 終了（コンソールを出さずに起動したときは、これで止める） */
$("#bQuit").onclick=async()=>{if(!S||!S.local){toast("終了は、このアプリを動かしているPCでのみできます");return}
  if(!confirm("アプリを終了しますか？"))return;
  try{await api("/api/quit",{})}catch(e){if(!(e instanceof TypeError)){toast(e.message,6000);return}}
  document.body.innerHTML='<div style="display:grid;place-items:center;height:100vh;color:#a1a1aa;font:15px sans-serif">終了しました。このウィンドウを閉じてください。</div>';setTimeout(()=>{try{window.close()}catch(e){}},600)};

/* ---------- settings ---------- */
let CFG=null,DEF=null;
async function openCfg(){
  if(!S.local){toast("設定は監視PCでのみ変更できます");return}
  const j=await api("/api/config");CFG=JSON.parse(JSON.stringify(j.config));DEF=j.defaults;CFG._data=j.data_dir;renderCfg();$("#modal").classList.add("open");
}
function closeCfg(){$("#modal").classList.remove("open")}
function depthSel(v,id){return `<select ${id?`id="${id}"`:""} data-k="depth" title="演者フォルダの階層">${[1,2,3,4,5,6].map(n=>`<option value="${n}" ${n==v?"selected":""}>階層 ${n}</option>`).join("")}</select>`}
const OPAPP=APPKIND==="operator";
function renderCfg(){
  const c=CFG;
  if(OPAPP){c.op=c.op||{enabled:false,root:"",venue:"",dests:[],max_mbps:0};if(!c.op.dests.length)c.op.dests=[{label:"メイン",path:"",enabled:true},{label:"バックアップ",path:"",enabled:true}]}c.op=c.op||{enabled:false,root:"",venue:"",dests:[],max_mbps:0};const nk=[["incoming","受信開始（コピー中にすぐ知らせる）"],["folder_new","新しい演者フォルダ"],["add","ファイル追加"],["mod","ファイル更新（差し替え）"],["rename","ファイル名変更"],["del","ファイル削除"],["folder_rename","フォルダ名変更"],["folder_del","フォルダ削除"],["offline","NAS接続断"],["online","NAS復帰"]];
  $("#modal").innerHTML=`<div class="dlg">
  <h2>設定</h2><p class="desc">${OPAPP?"見るNASのフォルダ、この発表PCの会場とコピー先、解析の動作を設定します。":"監視するNASのフォルダ、検出のタイミング、通知と解析の動作を設定します。"}</p>
  <h3>監視フォルダ</h3>
  <div id="rlist">${c.roots.length?c.roots.map((r,i)=>`<div class="rrow" data-i="${i}">
     <input type="text" data-k="label" value="${esc(r.label)}" placeholder="表示名（例: 学会名）">
     <input type="text" class="pth mono" data-k="path" value="${esc(r.path)}">
     ${depthSel(r.depth)}
     <label><input type="checkbox" data-k="enabled" ${r.enabled?"checked":""}>有効</label>
     <button class="ghost" data-act="rebase" title="今の状態を基準にし、未確定の変化を捨てる（通知しない）">基準リセット</button>
     <button class="ghost danger" data-act="del">削除</button></div>`).join(""):`<div class="hint" style="margin:0 0 8px">まだありません</div>`}</div>
  <div class="addrow"><input type="text" id="nPath" class="mono" placeholder="\\\\NASのIP\\共有名\\学会名  /  Z:\\学会名  /  /Volumes/共有名/学会名"><button id="bPick">参照…</button></div>
  <div class="addrow2"><input type="text" id="nLabel" placeholder="表示名（任意）">${depthSel(3,"nDepth")}<button class="pri" id="bAdd">${IC.plus}追加</button></div>
  <p class="hint">「階層」= 監視フォルダから見て演者フォルダが何段目にあるか。<br>
  <b>階層3</b>: 学会名フォルダ／会場／セッション／<b>001_演者名</b>／…（学会名フォルダを登録）<br>
  階層2: 会場フォルダ／セッション／<b>演者</b>　　階層1: セッションフォルダ／<b>演者</b><br>
  NAS側で「読み取り専用のユーザー」を作り、そのユーザーで接続しておくと、誤操作でも書き込めないので確実です。</p>
  ${OPAPP?opSectionHtml(c):""}
  <h3>検出</h3>
  <div class="grid2">
    <span>確認する間隔</span><span><input type="number" id="poll" min="1" max="60" step="1" value="${c.poll_sec}"> 秒</span>
    <span>確定待ち時間</span><span><input type="number" id="settle" min="0" max="300" step="1" value="${c.settle_sec}"> 秒</span>
    <span></span><span class="hint" style="margin:0">コピーが始まった時点で「受信中」をすぐ通知し、サイズ・更新日時がこの秒数変わらなくなったら「追加・更新」に差し替えます（解析結果つき）</span>
  </div>
  <p style="margin:10px 0 0"><label class="lbl"><input type="checkbox" id="rws" ${c.report_while_stopped?"checked":""}>アプリを止めていた間の変更も、起動時に通知する</label></p>
  <h3>PowerPoint 解析</h3>
  <p style="margin:0"><label class="lbl"><input type="checkbox" id="ana" ${c.analyze?"checked":""}>動画・ハイパーリンク・COI・自動送り・クリック無効を解析する</label></p>
  <p class="hint">解析のため .pptx / .ppsx などの中身を「読み取り」ます（書き込みはしません）。Keynote・旧形式(.ppt)は対象外です。</p>
  <p class="hint" style="margin-top:10px">COIとみなす文字（1行1つ・大文字小文字/全角半角は区別しない）</p>
  <textarea id="coi" spellcheck="false">${esc((c.coi_keywords||[]).join("\n"))}</textarea>
  <p class="hint"><button class="ghost" id="bCoiDef">初期値に戻す</button></p>
  <h3>目印のファイル（00_受付済.jpg・17_会場取得.jpg など）</h3>
  <p class="hint" style="margin:0 0 8px">演者フォルダの画像（またはテキスト）ファイルの名前にこの文字が入っていれば、データではなく<b>目印</b>として扱います。全角半角・大文字小文字・空白や「_」は区別せず、先頭の番号（00_ など）があってもかまいません。2つ以上に当てはまるときは長い文字のほうを使います。</p>
  <table class="mkt" id="mkt"><tbody>${(c.marks||[]).map(mkRow).join("")}</tbody></table>
  <p class="hint"><button class="ghost" id="bMkAdd">${IC.plus}行を追加</button> <button class="ghost" id="bMkDef">初期値に戻す</button></p>
  ${OPAPP?`<h3>通知</h3><p class="hint" style="margin:0">このアプリはスライドショーをしている発表PCで使うため、<b>通知も音も出しません</b>（画面の表示だけ更新します）。</p>`:`
  <h3>通知する変化</h3>
  <div class="checks">${nk.map(([k,l])=>`<label><input type="checkbox" data-n="${k}" ${c.notify[k]!==false?"checked":""}>${l}</label>`).join("")}</div>
  <h3>通知の動作</h3>
  <div class="checks" style="flex-direction:column;gap:8px">
    <label><input type="checkbox" id="snd" ${c.ui.sound?"checked":""}>通知音を鳴らす（アプリ独自の音。OSの通知音は鳴らさない）</label>
    <label><input type="checkbox" id="stk" ${c.ui.sticky?"checked":""}>通知を自動で消さない（クリックするまで残す）</label>
    <label><input type="checkbox" id="osOpen" ${c.ui.os_open?"checked":""}>「Explorer / Finder で開く」を使えるようにする（通常はオフ推奨）</label>
    <label style="padding-left:23px"><input type="radio" name="clk" value="app" ${c.ui.click!=="both"?"checked":""}>通知クリック → アプリ内でフォルダの中身を表示（NASに一切触れない）</label>
    <label style="padding-left:23px"><input type="radio" name="clk" value="both" ${c.ui.click==="both"?"checked":""} ${c.ui.os_open?"":"disabled"}>通知クリック → アプリ内表示 ＋ Explorer / Finder でも開く</label>
  </div>
  <p class="hint">※ Explorer / Finder はこのアプリの管理外です。表示設定によってはサムネイル作成のためにファイルを読みに行ったり、Thumbs.db（Windows）や .DS_Store（Mac）をNASに作ったりすることがあります。会場側への影響を完全になくすため、通常はオフのままにしてください。<br>※ 会場の絞り込みと「自動表示」は画面上部・左上で切り替えます（このPCだけの設定）。</p>
  `}
  <h3>無視するファイル名（1行1パターン、* と ? が使えます）</h3>
  <textarea id="ig" spellcheck="false">${esc(c.ignore.join("\n"))}</textarea>
  <p class="hint"><button class="ghost" id="bIgDef">初期値に戻す</button>　設定の保存先: <span class="mono">${esc(c._data||"")}</span></p>
  <div class="err" id="cerr"></div>
  <div class="foot"><span class="hint" style="margin:0">PADDOCK SCOUT v__VERSION__ · © SEVENTHWELL</span><span style="display:flex;gap:8px"><button id="bCancel">キャンセル</button><button class="pri" id="bSave">保存</button></span></div>
  </div>`;
  $("#rlist").oninput=$("#rlist").onchange=e=>{const row=e.target.closest(".rrow");if(!row)return;const r=CFG.roots[+row.dataset.i];const k=e.target.dataset.k;if(!k)return;r[k]=e.target.type==="checkbox"?e.target.checked:k==="depth"?+e.target.value:e.target.value};
  $("#rlist").onclick=e=>{const b=e.target.closest("button");if(!b)return;const i=+b.closest(".rrow").dataset.i;const r=CFG.roots[i];
    if(b.dataset.act==="del"){if(confirm(`「${r.label||r.path}」を監視対象から外しますか？（NAS上のファイルには何もしません）`)){keepForm();CFG.roots.splice(i,1);renderCfg()}}
    if(b.dataset.act==="rebase"){if(!r.id){toast("保存後に使えます");return}api("/api/rebaseline",{root:r.id}).then(()=>toast("次の確認で今の状態を基準にします")).catch(e=>toast(e.message))}};
  $("#bPick").onclick=async()=>{try{const j=await api("/api/pick",{});if(j.path)$("#nPath").value=j.path}catch(e){toast(e.message,5000)}};
  $("#bAdd").onclick=()=>{const p=$("#nPath").value.trim().replace(/^"|"$/g,"");if(!p){toast("パスを入力してください");return}
    keepForm();CFG._np=null;CFG.roots.push({path:p,label:$("#nLabel").value.trim(),depth:+$("#nDepth").value,enabled:true});renderCfg()};
  if(CFG._np){$("#nPath").value=CFG._np.p||"";$("#nLabel").value=CFG._np.l||""}
  $("#bIgDef").onclick=()=>{$("#ig").value=DEF.ignore.join("\n")};
  $("#bCoiDef").onclick=()=>{$("#coi").value=DEF.coi.join("\n")};
  $("#bMkDef").onclick=()=>{$("#mkt tbody").innerHTML=(DEF.marks||[]).map(mkRow).join("")};
  $("#bMkAdd").onclick=()=>{const tb=$("#mkt tbody");tb.insertAdjacentHTML("beforeend",mkRow({w:"",role:"info"}));const ins=tb.querySelectorAll(".mkw");ins[ins.length-1].focus()};
  $("#mkt").onclick=e=>{const b=e.target.closest("[data-mkdel]");if(b)b.closest("tr").remove()};
  if($("#osOpen"))$("#osOpen").onchange=()=>{const b=document.querySelector("input[name=clk][value=both]");b.disabled=!$("#osOpen").checked;if(b.disabled&&b.checked)document.querySelector("input[name=clk][value=app]").checked=true};
  $("#bCancel").onclick=closeCfg;
  $("#bSave").onclick=saveCfg;
  const da=$("#bDAdd");if(da)da.onclick=()=>{keepForm();CFG.op.dests.push({label:"",path:"",enabled:true});renderCfg()};
  if($("#dlist")){
  $("#dlist").oninput=$("#dlist").onchange=e=>{const row=e.target.closest(".drow");if(!row)return;const d=CFG.op.dests[+row.dataset.i];const k=e.target.dataset.k;if(!k)return;d[k]=e.target.type==="checkbox"?e.target.checked:e.target.value};
  $("#dlist").onclick=async e=>{const b=e.target.closest("button");if(!b)return;const i=+b.closest(".drow").dataset.i;
    if(b.dataset.act==="del"){keepForm();CFG.op.dests.splice(i,1);renderCfg()}
    if(b.dataset.act==="pick"){try{const j=await api("/api/pick",{dest:true});if(j.path){CFG.op.dests[i].path=j.path;b.closest(".drow").querySelector("[data-k=path]").value=j.path}}catch(err){toast(err.message,5000)}}};
  }
  const orr=$("#opRoot");
  if(orr){if(!CFG.op.root||!CFG.roots.some((r,i)=>(r.id||"#"+i)===CFG.op.root))CFG.op.root=orr.value;
    orr.onchange=()=>{CFG.op.root=orr.value;CFG.op.venue="";CFG.op.days=[];OPD.dirs=null;loadVenues();opDaysInit()};
    $("#opVenue").onchange=()=>{CFG.op.venue=$("#opVenue").value};loadVenues();opDaysInit()}
}
function opSectionHtml(c){return `
  <h3>このPCの会場とコピー先</h3>
  <p class="hint" style="margin:0 0 6px">自分の会場だけを監視し、NASへの受信が完了した演者フォルダを、下のコピー先（この発表PC・バックアップPCなど）へコピーします。</p>
  <div id="opBox">
    ${c.roots.length?`<div class="grid2" style="margin-top:12px">
      <span>監視フォルダ</span><span><select id="opRoot" ${c.roots.length<2?"disabled":""}>${c.roots.map((r,i)=>`<option value="${esc(r.id||"#"+i)}" ${(r.id||"#"+i)===c.op.root?"selected":""}>${esc(r.label||r.path)}</option>`).join("")}</select></span>
      <span>フォルダの分け方</span><span class="checks" style="flex-direction:column;gap:6px;align-items:flex-start">
        <label><input type="radio" name="opDm" value="0" ${opDayMode(c)?"":"checked"}>学会 → 会場 → …（会場フォルダが直下にある）</label>
        <label><input type="radio" name="opDm" value="1" ${opDayMode(c)?"checked":""}>学会 → 日（DAY1・DAY2…） → 会場 → …（日ごとに分かれている）</label></span>
      <span class="opNoDay">自分の会場</span><span class="opNoDay"><select id="opVenue"><option value="${esc(c.op.venue)}">${esc(c.op.venue||"読み込み中…")}</option></select></span>
      <span class="opDay">日ごとの会場</span><span class="opDay"><div id="opDays"></div>
        <p class="hint" style="margin:6px 0 0"><button class="ghost" id="bDayAdd">${IC.plus}日を追加</button>　1つの日で会場を選ぶと、ほかの日にも同じ名前の会場があれば自動で入ります。</p>
        <p class="hint" style="margin:8px 0 0"><label><input type="checkbox" id="opDayDir" ${c.op.day_dir!==false?"checked":""}>コピー先に日のフォルダ（DAY1 など）を作って分ける</label>（日が違う同じ名前のセッションが混ざらないように。おすすめ）</p></span>
      <span class="opDay">いまの日</span><span class="opDay"><select id="opDay"></select><span class="hint">　メイン画面の上の帯からも切り替えられます</span></span>
      <span>速度の上限</span><span><input type="number" id="opMbps" min="0" max="1000" step="1" value="${c.op.max_mbps||0}"> MB/秒（0 = 制限なし）</span>
    </div>`:`<p class="hint">先に「監視フォルダ」に学会名フォルダを追加してください（追加すると、ここで会場を選べます）。</p>`}
    <p class="hint" style="margin-top:14px">コピー先（最大4か所。メインPC・バックアップPCなど。バックアップPCは共有フォルダのパス \\\\PC名\\共有名\\… で指定）</p>
    <div id="dlist">${c.op.dests.map((d,i)=>`<div class="drow" data-i="${i}">
       <input type="text" data-k="label" value="${esc(d.label)}" placeholder="名前（例: メイン）">
       <input type="text" class="pth mono" data-k="path" value="${esc(d.path)}" placeholder="D:\\発表データ  /  \\\\BACKUP-PC\\共有\\発表データ">
       <button class="ghost" data-act="pick">参照…</button>
       <label><input type="checkbox" data-k="enabled" ${d.enabled?"checked":""}>有効</label>
       <button class="ghost danger" data-act="del">削除</button></div>`).join("")}</div>
    <p class="hint" style="margin-top:0">${c.op.dests.length<4?`<button class="ghost" id="bDAdd">${IC.plus}コピー先を追加</button>`:""}</p>
    <p class="hint">・コピー先には、会場より下（セッション／演者フォルダ）を同じ構成で作ります。<br>
    ・<b>NASには一切書き込みません</b>（読むだけ）。受信中の演者フォルダはコピーせず、NAS上で開かれているファイルにも触れません。<br>
    ・コピー先で<b>開かれているファイル（発表中など）は上書きしません</b>。閉じられてから新しいバージョンに差し替えます。<br>
    ・差し替えた前のバージョンはコピー先の「_差し替え前」フォルダに残します。<b>コピー先のファイルを消すことはありません</b>（NAS側で消えても残します）。<br>
    ・コピー先で編集したファイルは、NAS側が更新されない限り上書きしません。</p>
  </div>`}
const MKROLES=[["recv","受付済にする"],["got","会場取得済にする"],["done","発表終了にする"],["drop","取り下げ（数に入れない）"],["direct","会場直（未受付にしない）"],["warn","注意（黄色のチップ）"],["op","オペが対応（発表者ツール・演台上げなど）"],["info","チップで表示するだけ"]];
function mkRow(m){return `<tr><td><input type="text" class="mkw" value="${esc(m.w||"")}" maxlength="40" spellcheck="false" placeholder="ファイル名に入る文字（例: 動画有）"></td><td style="width:240px"><select class="mkr">${MKROLES.map(([k,l])=>`<option value="${k}" ${m.role===k?"selected":""}>${l}</option>`).join("")}</select></td><td><button class="ghost x" data-mkdel title="この行を削除">${IC.x}</button></td></tr>`}
/* ---- 日ごとに分かれている学会（学会 → DAY1 → 会場 …）：日ごとに会場フォルダを指定する */
const OPD={dirs:null,sub:{},root:""};
function opDayMode(c){return !!(c.op._dm!=null?c.op._dm:(c.op.days||[]).length)}
function opRootPath(){const rr=CFG.roots.find((r,i)=>(r.id||"#"+i)===CFG.op.root);return rr?rr.path:""}
function opJoin(a,b){const sep=a.includes("\\")||/^[A-Za-z]:/.test(a)?"\\":"/";return a.replace(/[\\/]+$/,"")+sep+b}
async function opList(path){return (await api("/api/venues?root=&path="+encodeURIComponent(path))).venues}
async function opDaysInit(){
  const box=$("#opDays");if(!box)return;
  const dm=document.querySelector("input[name=opDm]:checked");const on=dm&&dm.value==="1";
  document.querySelectorAll(".opDay").forEach(x=>x.style.display=on?"":"none");
  document.querySelectorAll(".opNoDay").forEach(x=>x.style.display=on?"none":"");
  document.querySelectorAll("input[name=opDm]").forEach(x=>x.onchange=()=>{CFG.op._dm=x.value==="1";
    const rr=CFG.roots.find((r,i)=>(r.id||"#"+i)===CFG.op.root);
    if(CFG.op._dm&&rr&&rr.depth<4){keepForm();CFG.op._dm=true;rr.depth=rr.depth+1;renderCfg();toast("日のフォルダが1段増えるため、監視フォルダの「階層」を "+rr.depth+" にしました",6000);return}
    opDaysInit()});
  if(!on)return;
  const rp=opRootPath();if(!rp){box.innerHTML=`<span class="hint">先に監視フォルダを選んでください</span>`;return}
  if(OPD.root!==rp){OPD.root=rp;OPD.dirs=null;OPD.sub={}}
  if(!OPD.dirs){box.innerHTML=`<span class="hint">読み込み中…</span>`;
    try{OPD.dirs=await opList(rp)}catch(e){box.innerHTML=`<span class="hint">${esc(e.message)}</span>`;return}}
  if(!(CFG.op.days||[]).length){   // はじめて：日らしいフォルダ（DAY1・1日目・10月23日 など）を並べる
    const ds=OPD.dirs.filter(n=>dayInfo(n));CFG.op.days=(ds.length?ds:OPD.dirs.slice(0,4)).map(n=>({label:n,venue:n+"/"}))}
  await Promise.all(CFG.op.days.map(async d=>{const f=d.venue.split("/")[0];if(f&&!OPD.sub[f]){try{OPD.sub[f]=await opList(opJoin(rp,f))}catch(e){OPD.sub[f]={err:e.message}}}}));
  opDaysRender()}
function opDaysRender(){
  const box=$("#opDays");if(!box)return;
  box.innerHTML=`<table class="optab"><thead><tr><th>日のフォルダ</th><th>その日の自分の会場</th><th></th></tr></thead><tbody>`+CFG.op.days.map((d,i)=>{
    const f=d.venue.split("/")[0],v=d.venue.split("/").slice(1).join("/");const sub=OPD.sub[f];
    const fo=(OPD.dirs||[]).slice();if(f&&!fo.includes(f))fo.push(f);
    const vo=Array.isArray(sub)?sub.slice():[];if(v&&!vo.includes(v))vo.push(v);
    return `<tr data-i="${i}"><td><select data-k="f"><option value="">（選ぶ）</option>${fo.map(x=>`<option value="${esc(x)}" ${x===f?"selected":""}>${esc(nfc(x))}</option>`).join("")}</select></td>
      <td><select data-k="v"><option value="">（選ぶ）</option>${vo.map(x=>`<option value="${esc(x)}" ${x===v?"selected":""}>${esc(nfc(x))}${Array.isArray(sub)&&!sub.includes(x)?"（現在見つかりません）":""}</option>`).join("")}${sub&&sub.err?`<option disabled>${esc(sub.err)}</option>`:""}</select></td>
      <td><button class="ghost danger" data-del>削除</button></td></tr>`}).join("")+`</tbody></table>`;
  const sel=$("#opDay");if(sel){const cur=CFG.op.day;sel.innerHTML=CFG.op.days.filter(d=>d.label).map(d=>`<option ${d.label===cur?"selected":""}>${esc(d.label)}</option>`).join("");sel.onchange=()=>{CFG.op.day=sel.value}}
  box.onchange=async e=>{const tr=e.target.closest("tr");if(!tr)return;const d=CFG.op.days[+tr.dataset.i];
    if(e.target.dataset.k==="f"){const f=e.target.value;const old=d.venue.split("/").slice(1).join("/");d.label=f;d.venue=f+"/";
      if(f&&!OPD.sub[f]){try{OPD.sub[f]=await opList(opJoin(OPD.root,f))}catch(er){OPD.sub[f]={err:er.message}}}
      if(old&&Array.isArray(OPD.sub[f])&&OPD.sub[f].includes(old))d.venue=f+"/"+old;opDaysRender()}
    else{const v=e.target.value;d.venue=d.venue.split("/")[0]+"/"+v;
      if(v)CFG.op.days.forEach(o=>{const f=o.venue.split("/")[0];if(o!==d&&f&&!o.venue.split("/")[1]&&Array.isArray(OPD.sub[f])&&OPD.sub[f].includes(v))o.venue=f+"/"+v});
      opDaysRender()}};
  box.onclick=e=>{const b=e.target.closest("[data-del]");if(!b)return;CFG.op.days.splice(+b.closest("tr").dataset.i,1);opDaysRender()};
  const ba=$("#bDayAdd");if(ba)ba.onclick=()=>{CFG.op.days.push({label:"",venue:""});opDaysRender()}}
async function loadVenues(){
  const sel=$("#opVenue");if(!sel||!CFG.op.root)return;
  const cur=CFG.op.venue,root0=CFG.op.root;let vs=[],err="";
  const rr=CFG.roots.find((r,i)=>(r.id||"#"+i)===root0);
  try{vs=(await api("/api/venues?root="+encodeURIComponent(rr&&rr.id||"")+"&path="+encodeURIComponent(rr?rr.path:""))).venues}catch(e){err=e.message}
  if(!$("#opVenue")||CFG.op.root!==root0)return;     // 待っている間に監視フォルダを選び直した
  let h=`<option value="">（監視フォルダ全体）</option>`+vs.map(v=>`<option value="${esc(v)}" ${v===cur?"selected":""}>${esc(nfc(v))}</option>`).join("");
  if(cur&&!vs.includes(cur))h+=`<option value="${esc(cur)}" selected>${esc(nfc(cur))}（現在見つかりません）</option>`;
  if(err)h+=`<option disabled>${esc(err)}</option>`;
  sel.innerHTML=h;
}
function keepForm(){
  if($("#nPath"))CFG._np={p:$("#nPath").value,l:$("#nLabel").value};   // 画面を作り直しても、入力中のパスを消さない
  CFG.poll_sec=+$("#poll").value;CFG.settle_sec=+$("#settle").value;CFG.report_while_stopped=$("#rws").checked;CFG.analyze=$("#ana").checked;
  document.querySelectorAll("[data-n]").forEach(x=>CFG.notify[x.dataset.n]=x.checked);
  if($("#snd"))CFG.ui={sound:$("#snd").checked,sticky:$("#stk").checked,os_open:$("#osOpen").checked,click:(document.querySelector("input[name=clk]:checked")||{}).value||"app"};
  CFG.ignore=$("#ig").value.split("\n").map(s=>s.trim()).filter(Boolean);
  CFG.coi_keywords=$("#coi").value.split("\n").map(s=>s.trim()).filter(Boolean);
  if($("#mkt"))CFG.marks=[...document.querySelectorAll("#mkt tbody tr")].map(tr=>({w:tr.querySelector(".mkw").value.trim(),role:tr.querySelector(".mkr").value})).filter(m=>m.w);
  delete CFG.mark_recv;delete CFG.mark_got;
  // コピーするのは PADDOCK GATE だけ。コピー先が1つ以上あれば有効
  CFG.op.enabled=OPAPP&&CFG.op.dests.some(d=>d.enabled&&String(d.path||"").trim());
  if($("#opMbps"))CFG.op.max_mbps=Math.max(0,+$("#opMbps").value||0);
  if($("#opRoot"))CFG.op.root=$("#opRoot").value;
  if($("#opVenue")&&$("#opVenue").options.length)CFG.op.venue=$("#opVenue").value;
  const dm=document.querySelector("input[name=opDm]:checked");
  if(dm){if(dm.value==="1"){CFG.op.days=(CFG.op.days||[]).filter(d=>d.label&&d.venue.split("/")[1]).map(d=>({label:d.label,venue:d.venue}));
      CFG.op.day_dir=$("#opDayDir").checked;if($("#opDay")&&$("#opDay").value)CFG.op.day=$("#opDay").value}
    else CFG.op.days=[]}
}
async function saveCfg(){
  keepForm();const body=Object.assign({},CFG);delete body._data;delete body._np;
  if(body.op&&String(body.op.root||"").startsWith("#"))body.op=Object.assign({},body.op,{root:""});   // 保存前の監視フォルダ（1つだけなら自動でそれを使う）
  const np=$("#nPath").value.trim();if(np){toast("入力中のパスは［追加］を押してから保存してください",4500);return}
  try{const j=await api("/api/config",body);closeCfg();if(j.warnings&&j.warnings.length)toast(j.warnings.join(" / "),7000);else toast("保存しました");setTimeout(refresh,300)}
  catch(e){$("#cerr").textContent=e.message}
}
$("#modal").addEventListener("mousedown",e=>{if(e.target.id==="modal")closeCfg()});
document.addEventListener("keydown",e=>{if(e.key!=="Escape")return;
  if($("#modal").classList.contains("open")){closeCfg();return}
  if($("#main").classList.contains("showlog")){$("#main").classList.remove("showlog");return}
  closeDrawer()});
setInterval(()=>{if(S){renderGroups();renderBoard()}},30000);

/* 画面の中身を簡単に覗けないように（右クリックメニュー・開発者ツールのショートカットを封じる。入力欄の右クリックは可） */
document.addEventListener("contextmenu",e=>{if(!e.target.closest("input,textarea"))e.preventDefault()},true);
document.addEventListener("keydown",e=>{const k=(e.key||"").toLowerCase();
  if(e.key==="F12"||(e.ctrlKey&&e.shiftKey&&["i","j","c","k"].includes(k))||(e.ctrlKey&&["u","s"].includes(k))||(e.metaKey&&e.altKey&&["i","j","c","u"].includes(k))){e.preventDefault();e.stopPropagation()}},true);
loadState().catch(e=>{$("#fold").innerHTML=`<div class="empty">起動できません: ${esc(e.message)}</div>`});
</script>
</body>
</html>
'''

if __name__ == "__main__":
    main()
