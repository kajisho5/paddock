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
VERSION = "1.17.22"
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
                                 "img-src 'self' data:; connect-src 'self' http://ipc.localhost ipc:; frame-ancestors 'none'; base-uri 'none'")   # ipc：Tauri の窓とのやりとり
                self.end_headers()
                self.wfile.write(body)
            elif u.path == "/api/ping":
                self.send_json({"app": APP_NAME, "version": VERSION, "ppid": os.getppid()})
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
        if urlparse(self.path).path == "/api/shell/quit":   # Tauri の窓（タスクバーのアイコンの［終了］）から。鍵はこのPCのファイルにだけある
            key = SHELL_KEY[0]
            if not key or not secrets.compare_digest((self.headers.get("X-SW-Shell") or "").encode("utf-8", "replace"), key.encode("ascii")):
                return self.deny(403, "shell")
            block = getattr(self.server, "quit_block", None)
            msg = block() if block else ""
            if msg:
                return self.deny(409, msg)
            self.send_json({"ok": True})
            request_quit(self.server, "タスクバーのアイコンの［終了］で終了します")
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


SHELL_KEY = [""]


def write_shell_key():
    """Tauri の窓から終了を頼むための鍵を作り、窓が決めたファイル（SW_NAS_SHELL_KEYFILE）に書く"""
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
    """きちんと終わるしるし：鍵のファイルを消す（窓は、鍵が残ったまま止まったら「異常終了」とみなして起動し直す）。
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
    tray = Tray(srv, APP_NAME, VERSION, "PADDOCK_SCOUT.exe", lambda: open_ui(url, data_dir, a.browser if a.browser != "none" else "app"),
                status_fn=lambda: "監視中 %d か所" % sum(1 for r in mgr.cfg["roots"] if r["enabled"])).start()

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
    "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"
    "giFzBaCJRqq0gBtW2ZiyQmZOl5Zlrnw4R7iyZXP8K41OXUFyT/TtamNMUy2ndpU6f4W73omxv6VvZ8RadsYg4GOZurGa1A6VrAo9"
    "u/eh6L2/pSsYa7n+sWJVbjbGQZo1rjALhCohs69kAgOapzbSkwZNghtvmSoyzQh5nisH4z5Gm3+Vm32Ri614FfpFjCQS2VBve2yI"
    "qbFDTQTBsX4tO7ZfxY51iePmkyciB3J/xeWOg3RM+N2YewLThltiDKJ18NUZpgGIi+XlbzmyLYx4K7hOGmIUonuqpEBbzUw9Wo9l"
    "gOsXFmKdgg/ItyP5yo1xM8fDkZgw1rzh3G4ULXL5K4usF+b+/vTswRXvq/H4x4+M6AW1ultarSL7391cA3UCzW0wNm+scDW2IMgm"
    "K00+sXq6Y9jeuO/GqhuVxjpuzXp7jTV3SBKXY73LJIW5lysa64o2jNhsvoRTczYMGr4yG4ZTxiJK9kVKW3/XNiV51R7sOGf+mraF"
    "uPDYvTBo4rbQJ31poDhdqV8KAPb7+7f0Y6YIy2Sa8YXzRqetJwJgz38iGVYhgJq7TZ4MgeKZab6yF/DKXcCr2QVU51wQrgKoYT2p"
    "uUqleu2uqmt39cjaURcJymwaQNbWxkGtxTAZe/MyYiE0xLsSa+GLiTlG82YZttQyXIlluPLmD9QcMiGmxytw9cAKTOwTaSZly57p"
    "LXemt2ZneoQbjRROrpSL25B2BU021dtx69WTvVWd7K2HJ1u1sCXnkod71eZP1WiXG+UWKyvwK6V7ldLyfFwGW+75UDN2idrM4hyr"
    "xdkSi7PlPTg3fdWQWZ8xLe7c9bk1J0TRNMcC25BIx3Uw9i8CkjfeESiQkVa72LhSXOcL5joL7OL1xWZjJ7hGSW6/jbDGgthpTEC7"
    "79q/Or04k0flRLuyvTbIw3WwI8m+KfCLa/ibnYNiEFp3TZhW3DjBQC5IWk/O/3Fw0r7UGNSJT/9RJ6t3BnQVuTZ7S1FThLbeURhV"
    "HVPfrnXfGKOsDPo6IHgmh2JL8lGPrmd6dG316BoJ10bgy25X2HMIcu5StcmdYIKakVE3u2OaRS07Zpp0/LVys7tj79CLNn+K6duZ"
    "6eyO1dkdJOyYzlKNMyqgn/SdS6vyyZtWZtOylFiFywxurHN87LyNVYjGZyuCtLoKjgUJRPeXXKRq1pZn3s4ug+P5e9o/wW5IxUOb"
    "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"
    "bSa0LJ3ybBcLCizyKNRwY9oshg+N7I84lY+KlfultalnyLZkvF/JX9dqchUmwXrtMlb/u/TPbfrnOv3z8HJtg1cDYTXCT0/gDWcX"
    "4Q82v8gWQckAAcHby87ybR8mFtnhet6Bj3d6LdoPoXy60GyQT6rXkkMKJmymhtkkrBg5f5cSmio95BghUuRi9c/7tQaWiEF2Gqlz"
    "gNpOS+UqJaMKv9IMF/RwX6JUVpiNG+CMEHCFr7VqM+rmbQC24Vgv3l4jMbxPty2Hh/CEjxHIr7yjeg3ng5SuZT84xL1wi9IuimaA"
    "XGxDqdycqZ3FUDCCAFXOQ+PNnLILpq37PbutnMJlp7tfb/hUK5b6Xt07i2bPmkWZXFhudLjgIE4J4RQf+fwvvvnp7/w+mnhhYbnh"
    "Pj0LUPSZ2qff+LossLK8WCxB76DMZ99984tvf4uLOY/5DXr+nf9MD03bb7NjSWi32nqREAucfsnb4nMUnGfd/A26SU2lVfsbyw09"
    "NZ1EDWGuF2JuxhVUVHzj5W7A5FcOJTY+/NaCurCi4DZtBNoYyEbTji5ARoUAEK6LCucGwH24gtCcK6BE9Xwm8jYCteZxMdYjX282"
    "sGMgezRJwqerpnM1b67OLy7hp7lablqPzjVheSLUh7FHcYUxr8jb3aG1/WN7WTj0T+7vjNHN60anL08vRbr4LCCMAodcvmvoJZ6N"
    "NZ0jL2CkLoW95Oz6J//uv89+8qff+uRbP5r95Fs/3Ti7hTm5+HIXmOpGTcOXLQIqpvPxw/DifAj6ggs+y+riPjWPFPi5nKPeFncU"
    "rHI8dwVHLrEr9drzbs0/TKD0gYzZguw7Ctk16xVZjGvE5tTA79/PFaPW22IYDmgr6jxI/vsc64FzfRVXF1Zx0ZlttujiIl8QCTMD"
    "q5RA6iQI2bIM1uxsTYQhmsu2WjOUVyi+IFY51ApK4+8raRJTQrp/xR/chyvOegw4LfzjCSOdHOdID7giw6oKOULPI6Kn1HarHVKZ"
    "ceaTj/7pjE1TryX2Glmfm5uTkKy4vTE3IiakLlZ/NsueResbuksCO1+DgCFCl/uZiQMjnmnqZzCyrON6g5Qk6NAMDg70lgwtJKZy"
    "TGwnwWIAffjTP/n8e38DGsNXxx99n46K2Dyg8UVNZgxEv44/el2zCOLu1uQJ0ucyqM1Qda4eaxvMLDB6kw5OHuhiQYztMI7+loG8"
    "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"
    "HPad9hqtCdqByiUohSV2KbTpF+w0+ifssHy9QNfJTK9/gAlAf4W/21mjOzttZdovwAmN13a2sNroY69datNf6nBt9Q8XLLqPqXhy"
    "k634c2ZMhfUfkIL64OBd25hqlBcQNQNgoCD7gJMshYkisDUUBFPQlls+vnSNAI6Pf0CJIBlFMNHJBA1z1Kk0Ziuf3IJdHKla2rY5"
    "2X9H3d5MQhQl3dhJCHwu1d29P9BWZrYWB2ItRvZZmJ6QzQb2MUc00NdljPLfxKPIYdBGZjfzCzHKf2l+bu6ge28GduJxA+KRvWuI"
    "wNXt1FtONChfcGBsjH3xT4RVQYo8i2IWVCUd4mmVUh9o+Ugv1MPyhpHV9/7No5MDGU/pGJzLHJ1XblEEvFx6ms4h+9eZ+YwcOnTi"
    "OALcY8MEOEdyk3TKlOac8jPoFR7xO7aBvQ79jm3HWYkdgDcJ+1b7d3rnI5mop1YLkZRSmGMdh3KsWGjGq8KyGmKOncjtG66cJXk1"
    "fqHRzi+GZ6cVy+yNhXEN1+I0kDpEMN9JjKUr14+Wzn2vRXle62a3x0RYb3Vr9UpveP/VefvGsJxz6WZBkdhW61uOvyGey8sMbX2L"
    "O1QRsxjDTuJReC6khr7gje2SWCdHOmT3h6/t/vwXHB7yEann0P2lK0rUFZi0nLIBQuDQTon3ScN0yV3bJ9Jt7ZvLpqhLxGPlNgKv"
    "a6vXUc7z0PO/Vc5E5/XY+TyCvHcYQZmOzP+HT2gz5/7x3ctJmtvYQRYiuHJvkYJD65CvSEqqt1KS5TFvXwYOIkD2UMKacgp1Scni"
    "5cdvNsPNZrr7f7f73M3P3/1nO348UvhHUrrV8dmRrWrV4VTMp+1WJZBajWrT4y+Rf0/BMSJtouioYzWkYS0jLOwEvHsp3mSZ1unx"
    "y3oeXk3NH/oKMqEhFxr/Dly8lM5RjLq7olFRFMVI4anXxL2o/Q83FWm0w8+ipiDmwlwmq5QF6IdjWv3ZS7+H7V1ztSkbNI5lWmOX"
    "f337+s29V65L7IKyLYL0RzVJ8e9oTjaThUjY4HR4WizKy63o2FERkxUNwG/YWPUnpjUZNlTXJcWMlcQnnHXRQZI40ifGVnHsahhD"
    "CP6/uyWRreksIRZLkx2EtiDB6S2vaC8OJ/F5/G0lSJAT5ZfiSsEcNjl96Ln3bClDwg2dhHVae+R8mqF5NDWEIEBj3x+478wJkR5c"
    "Tf81E3EYC8XkFkRPX9XhFlEBvdx+S8qtsbMeY++4JqxJ6KK9pzDY1//jwdMUF/m7F3ksXg7ZcyhU9L+EeUwYxpwUbnCPhU5AW0K7"
    "YQZ39wM88uztP8EA/8MI44EPFUNP2BGST3y8Re4pJMk9hX+A3KMlFKl4eHxOeHoW1OlZsE/PwpjTs2GOSDpGs9BGWTgiDdQkDVd3"
    "IFMQZ3zrfZN4HYA8J4xAftmJU/Xp73QBbQBOn3C/8TzDqwUgCgLPhQ3oi8EQg3WQ92A4Cwgnq1lNJrNd99jyIbbeUM+5/w4w+Hwh"
    "ES6vSYbPI480+RPBn6YIhRUgxPohZ9m+q6ADoMjpzYcqDMf3+7kNYgbTieyrGV9/qSKbUUZ9hvoGe6q/muvnKQu8wWJDvwvITsa5"
    "0+ERQ4oQdkinwAnZXWY+e0pzteJlVsQ2fhJbJ+eoA2ck1ZCs5H1lFl9Fwo9CepXRv1HodhjoxeNJ75BAJ3uTxoWU+MMNmLsBdHZ5"
    "dvV7YgmFl+QY3pzWuXSgFE5NpXFKczDH1rf1h0VaEGSjghXoJAFWYPCpFnn+wVizVFfJ4CtQSNV7avTRqKMqtbeidSLcPDb/kunk"
    "kjMEGcRoMRu+A+Xp5873QMGNLsfo2NnJlQJ7Jnf0DOUnpwAv78CB77bSVIbP16Cungjwcv6COiMFfa5CQBDIZ+hf9YaTjM3BwrIS"
    "1J8h3rpVPU8fzp0q62IyYmRcOEkuofTDwPKfJN7P9MM+KuWfnK3S54yc1GcylO1nCjcA9pPZRv/WFFNQudnpcfbxALTVQT1bNTEJ"
    "A7cSNMtO0nsxCCsgHwl66X9HBjBTMXnhGRkHkD09vNAgRvNyrlE22XOQWf0E/pXau8OPDHWNdYToIT15hhyUPPpJBeDx9RYCwEvm"
    "tsXobf1ihsyceP8ULiqE94EDusl4O+cpmMZYT5/hhvezZ/w+Mzb0Z/uNo7m5/BmTN6NfNBcfC9SYZrKNxnL13xp641zxkfVe30bJ"
    "oNxwhfySdkggmTulQHvYr3azlLhqYNZFM7dYB/Yb2O2mSWZVt9DYTf1xMbclNquACGDSm2yn2oJpyt8IH0XQ+5LBdOsnO5HfVT/q"
    "n9dzNevnqbTHc4MUpSXKbEnricb2GKlWmE1tczRNFTPbSLBjpssSzVnVB5nwcpUuO0sHpVRpMgC41EvzzK7K3MBehamFN80trKKO"
    "a6nyIApT3uf+MwkAbTXiURxu4wuhE+1Imm52L2m5LY4MFx0ev2/6MOch69somBqOxE5AaFB00Ca25a28pLokuDrOwMfKQTvBfKuN"
    "gosoepGMgtGg4oTWpLpF5VZdPdZxmd5dw2SSOLoxSfnrGkPw7ZZTvuQuAZpkSOGdMakMKo1R8abRuM462xdnwvDOQ4P9cK6lKquq"
    "FYSaTcSbsCTsItaMDuLoK2cb6TWfI/USTcUC/VU5ijQ7i7+PGnJmxf1UUSVCIrSVOKNx8We/UHojzYJ3ma+DNcyL12PAYmnP3HC0"
    "SqNR6HTLyVmXhg5vt1wIirWh9nT5NZ6FiHvgezrXuZAwOnyK2t9+K94ToDi//Ydfej4lnT4G/CplZstKnKyGNa5+z2V3oiu5CM+2"
    "QVPbCC3tJ1sVP5l/LOpp0z8qGhLLAxPlAv7bk8+nkEtHfLQRD+5nF34PY4NCEwpuS1yzpiIa8rnqYj7vlAhr9SE6rm0IHZ/fTi/V"
    "ERTYltuWEpB04U4gCZs/PzsXV2oxWqnFxEotDq+UyYqmKjVuysLXUR11isSaEAVLpjghcpjXXFyLiUFA48uqqpC0SALlOyxN+VFj"
    "Lqs7LK5Fp5nTzXdYkErYHDb09s//MCLOvw1Qeh1i7+zdSWxe8dJ1Ne0M0wnc+dHSv+LTznO8XGwHbIYlfDFOnx6sbuvVmuem7glT"
    "U3t31AUizHnOSqK9/KV3bv/3BYfhLNHBW7cdsp45AZJI9K4pZjWdsk9x52uiNQeS+m3iyAAqGQQqLId9iyPDWoU+fQhGhBHx3Yxn"
    "9o18Fwssixj4a+EHMoVgeVsibH4kQ0mfORwl3xt9JBpbpSJojgpvZqZf9Ejwx291S/ZPmEOx5vRrXpzePnZXa9hBt7qOq2rhDR3D"
    "fssJvaIW6OAxh2Q+HnjhJi4cGqDFfRneRy+YBCRh38csCy4jRHIW6ytJScnIqlf2pmVsNJTsW0zDsuSL6oJOAvkXMuUsZdv+mePZ"
    "IlKNdmFy6UIUyq6B+pMVDP3sXQ0cg8V2KEoYIN9vfs8M1cT47iwMFg5CavBLTzgkbLBIIi0FgdHjFnT7neotSVGssYZbbye6JcXI"
    "9qFKQjckLZHKf5FIKqcD6Ywh7FtbafRg2erBlvRgj3owsHsQmA4DmjoPkwzwCbDIwDDCFhlo4BhfrURWc0erUR2zlHRPVE+tJNhB"
    "WHmUZ3UN+mQMaSuVcaHCZpD+rFQW1pAKW0P0BX8bgT0UBdivczAgYbv6jBjD71m+i0iS2YhhCpnFM2I0qGYGsbpUodzy/VY1zJN4"
    "jX4yNEjBhFJxTShgke6H1sPVnBQIm99J9bFv8MFr9fQqV/gk50EGwqmFC3iff5L1ZYqxJB09Us9a2F26cNLee6FFfApIK+4KWK6A"
    "EqP4tDoZlnSdmqpHMmQPbFpGlKrfAws3cvQ6banO9ma7M336N2MIN7aKxMywxQO7hErIDo3R13WS3M5snwK9w6I2NmzYptLO5M3r"
    "8wDo5NbmgtRz1T+JenL3kTnupGwJpGXrbtigpMo5mR8d19mVEBxc6pahNPPdqghsiBT+BqwZ5HxbJTqR7kuSa5UUa+/KD7Tn8Kdk"
    "+42VMcwLKKK/gTRMV8lsxsOkBjNj5lRb27qqC4vSFsviOIVQtCX0RMY/g/YWwpV5HLa24+Xo+oWdj6pH93GObrqrTv6Abo22CF6D"
    "5n3Hy6pnYZ0zk8iHEW9Tz/Kvt3J2nRc4Jfm47sb9no9qeGSt9vyH6RNVALv3OsBeMDfMeNOUmBs4b89YvL3sqk004DIQRMNtp06q"
    "g+BEOq3GZAr/IxiS7YB8aZrzXDNg+ustgKZjlMNX79o+mdfae9ZSegfk9HGU53oXk3KKxwGG7ha68jji87PUu9tp6UZy3J+g/CXe"
    "zk54JcX5v/G9E3Cg83EBLJAh3SoyIaQ3KfCwVu57yeEMii1gZBS6LX18vWVj1pgC/HjZf6gVUoDflxjM9lBrJPiU11m4BlJ/u/B+"
    "ikSiEyidFgJeQHWMzM/jhkkqM6LsDpF3hGwTlm6DEs9MEsGs0deWHqtyxIV1PmO6sB0giBKCV5ZrS2j08iiEdy8hbrMNJb7HZmRV"
    "ZqFGSkgW1ge7ZM4NicJ5SdCkaQBX6PF32AmF+Uq3joyH9lvZIkrWRLlZtpsubzfYRPVRMZDdVXtZVnNH7VWc/iZO3wDiWJVyNpjd"
    "YVU2BxhI1BmL03FRb0zrbKqGebtKVEi8W6jzNWwB2aRH3tUiuw8luquS36Hi3FDuJqAql3KLFgZ6kbgDQPu51IrT+UykQ/AqjagP"
    "iIktDiYxRvdrE9msP7/KoDc61Iw8IBlbh9DXUEbxi1oChCK2u3mqNUEQWrHiJOs4J5gDw4Qct+Ihj3M+NHmaTdi6Ynbjc1E75iL2"
    "zUziRogylWHWsWjqqDo4gUaQkzQ8t2tx90jqyO4kSRSV2SS+rYisHBJi1qLXS6NDSoqd6ueGMZd0Ztq87SOvqvN/XQT3cVFfrfZG"
    "I8ULfgxblQrSGDnhndD6Y+l1GoAqEZg522Bih7QC13HBqGrP/3ojzQVkwvid7Fpie9cmb+/YpiKp+n7auTaa08ht2ibtkl3moX6F"
    "4SyI0r7GDWW3I1IWESwBkmGvDmet5Gy1Gt90eHyHDSjb1OLIfreRr7ytUsdGljeQdWKDYy4EGriVyc0bpLjpKnYmNnbUtat5Sj59"
    "O0++vt0fv+7YaNVt3za3LebtzfBmVLePGBpimvk3oZkH0MyrRDO7rYMlz8cQKT4h7zG7YmcaFA0Y0HInu+kWISgQ+RMU4HRH/aZ6"
    "s0snThGuCH/YjoYjs4zDWV9iPy0xhAlmIUewe3JtFzt5E9xTyx2lC8s1PLeiBnzVsEPUlAed+C/NXQO/xsYbrjf/C8NBnY9rmhKT"
    "8JR/jcSemMnSmJDNVAjwLNkyOH2qUOjyi5D8vLOfFwUOpVSyrXb4y/bZKndduCbncJcv8MtGvXzkG6eYr6jcpdNXC8cHDtQJuqJM"
    "6focS+xrK3hCzdtYvQrJNVNX78McKUgyzjD7e03ubMEpy6dGCdMVZj3ghRoSk5o+X1yur9CURviXakH+nDC5qq8DO9WA/PId3Mqw"
    "F+Zk5SfJwXK2p55VLvm7ts+Uw5+cmzsNdacVwcWvpJ8Guz9/1dzLHLC64L1XLmDchLhIF69usIoXBVs/oZ3hVLr8Et5ZadDyqxiw"
    "3rl/kZSCWVBQ8nW1Ik+ka4CGZUKs30WJ151Ol6wUIwR/UohoZrA59y9kOSRU8fWIGivC0zmb1jKGfms7xKkAjZlvmvsz9kjPwsPJ"
    "zsNqQUsAIVZp6V4EOec75cdlKPISBBFoIVawGAbqvu5Zkn885TYhYjmPyXF6EWuGW7GMNjZ42rYQkEwPTJB8q3pZ2S+HmhpEgK0Y"
    "mRMDVq6laz4XIu+wLAA1MgDUovp/zVX/a3Ht/7vltFVggv4fiKpYHylENB2JlVno7M4bpw1Yfho1l0cRplQjOoLcWa774QnonI0d"
    "ZrguK74rpHZtPwy2ofT2Kmb1GpEbFALmNRHMR3jBIK5aOYOahHh2olGmj/dvPVhKK3dTxgl7M1wFZYtUl3U+nLJlnygHUMz9BMrC"
    "bnqMGbq+xaxZOJ2HvqlY5jEl4ON5czg38nVCwjKH1wwHwMKULd/mDyG6MiCOK3zkE33ISxfactvROnigpY8og9F0joW4YrneSKs7"
    "ZuqZLIG5Kr17A/4zPX8Is8p+asZ6ytwzIw9lrDH5NnkSyN1XDt19Le3u6xkRJsglM6hxexw2NYT7RfiNC7lRZGhHiMJPw+4EpRYy"
    "r/Xa1WqjnGYyceBGpwpuyRBDho5gaYIRrFgjWBKIHtK3p4vSy741pCV7SDNZfUdNm8cX6gk4XjXXjJXF0FmmCDI4bBZsqllQlFE7"
    "gmW7KWNdmaEvNaJ6Bk2jRgDjHXzAEtdmciWIDNepRTOhi2EOQsoD3kDDsoFFaHPhmVjhBFM+jU0MJev4fjPONAHvzR1KemSRLTzJ"
    "j0xHSPWcaTNzaLAQ5/ULhpKND6X5k2CzOTM55TRElFE7F5RR327vvla9ye5/CGI4aeWGHI4FotOjnTlXwRWggXtBA9s+Oa5i3N2s"
    "wmCb4UmFnDwwZpXKjV7hu5mj0UvfwYkwYoVgYTudlNMlwfcVPUVQuVK8cmDcU5+aSIWiPirc830IM9igciE/uhe/RbPQS2ocQ3h8"
    "ndfJF9YH/1/1strZOT/bhB+FIrfiVQTDYUUfhuHL8zPz2flMSGteT+Azlz7ARgC0JGYv7AtAQQ8oVCR+70atzLx51q3zuFXiBxPu"
    "D5hekQMZRjCqo9rCj14SqkWwRCYyqZuaUuUS79D1M1VKvCupVok3WhUbWLj9ulkNbWvLLuTa+ejCVFvVAn6RyiPUYps2nWz9S+lC"
    "vjBst5rdEEbLQ9nDc0ASrpZrhX6dWAq6zTalvRuEQzocfoXTRmFG+FOUi3isqbHVtymveFMyBH6UG9xYHd+DcQQoPE7x8UEMD9mg"
    "EI1kbwo5Wk55IyEZtMtq6Iv6bBkw9AFHhx0J/fbIAEVeFzc5DU0ClLyYa4fe+Lrjja+QP9b1+E3CXitngpaAscmTHSRu+q6z6Vub"
    "m+vKtEwkKRffu331FiKkoonruUkVa7LVcpUDB8SNPvSAVHEtfDBZpxp2iLpCCuDUo+1JpuaZtpqalnGrps5nFn0q9pf5u5OnZTKM"
    "jF1TuqEjcd5FjC/8i6gk/ogRwHYbFxgtXlxxzLaTSN4l9thIw+0JN+n05wPWmPXffj02/X80dPqPmv1xS9fDFIzFQViLW4asthw1"
    "c8VYfJd7fuDw9kqA1pBTvDZeiuPTvWaf7k1zum/K6X5KNNR0c3oaMyWUfUiQgrEIVPfkdqHTc0seaOasudWkbaFJOlz4pOzC9sMD"
    "QCA2JFBpI37ooUr+6Of9Ka4lkQh5HDN5HZkfLcrUqyHGW+dys2FCnn8EhEM6EOjEFipBS+lMUGh1K+UAwTu1civdbmdmha2oAy9r"
    "2pNEnASFopBOHVdKJVNUJxIYTnccQqNwN68lHI/UGBkUfzPjD7ujUeZMSVvD7iDT3aI6X2vJx130RUNvst815CZ5HZialpNMHjwm"
    "OzuaZyrYPAia0C0w+Ul/QtkPoMzztYzuWn6QdphlfnolPI8nSQem8dF0CpYVHJ4MZWCzx1SqA9xOsV+01IPNkwbqaOIlBKAbIqZr"
    "VvYd2oZrWppj4xvF9KzwgYQUNOltugaefRDYZDdnaQuEuLtQc1DyiJTz221AgwZxDL/wSttVlmoeH1rNjfLqWr0nBsx2QHlevoia"
    "S6nfKiPmFZLf6QJxdUzSHkr0QZuJLMREsUUapMKWQjK94S7BYDPql3Acc/UWgd/3mWTA0wB3QveO2RYYlG5tJOwe+iuHbN+MsAkz"
    "9Yi7zYTscj/m/66GdmQAJ5/DJvEC29avGBaJ5KAX+5xpFobSW3Ya613BQyeRK6ocj8pD2SOvR5xpL2EAauxNcvLWnWl3svOHBuPd"
    "k8R5wHQI7+1+/9cW54GkW1B9QX1KJA5vkxEbUeaUrvxXhr2POFQv3nBz4q47oRE9wdvUkHbJoG3gA0ucB8OphlQDFZ36obv9CrAe"
    "S9Af0NLZLw+csx7Gxhp7kLAvstfIwRCoa7ZrSgzTAt9h+y0HpOPpFj5FDPie/x0UwQZ8f6o2W95E/3dHSECF5mo5cJwVFy4kAoyJ"
    "E4oi9Z+JwIwp30TGELcuaP3/O600edDq8dawow3C9vEiTcXcA+DOVyyjJZLmYAByo4UhnGI30jbcuu6ySq6YB5K06OsridSkd7xx"
    "cFjMJClcNmsTMTgGmz3XKeb63hKfcAHq7TieTNrluGtLZjWOOugaYs6Gn9Oi5RbfUykCf0+qmM3QX8kvVxj4WZEAa5+AxN0VrSPd"
    "34Y5H0n+LG9LJjKjiTdhSGwIRR5m5weTsVr/HfY5ee57LiV1Ur6bTZFlCqSN1DXXsL46SSxtvTr2lPL0QeBmdEdQXoQHF4QqQjb0"
    "+E9H5p4Bosaek99euj/GPMO0qFZ5Or7x0kPfIPIV2o2FtOPHIevL9fBs4p1Yxb/odJUaZU94fJxussHH6HhfVsmOh/dYhFl/1ARh"
    "9htDhFowM+U7W0P6XJh2uUeoe5/SebRfUmEE7NJmyf1C8pmb8DKalmWTE5GMjMW1oZOUJTgec3uotVywr3e2Jn4nB3uGb3UTWMtb"
    "k7IBq92VQ68jKuw3eOWYB/6dvvoi4alL37XWVvoB/hKlAIeeGBKP0LmycGp2vZNP07+Q+imdLCLfUexmDa4E/gMLL0HXEbgCIKel"
    "PxRV8tltOnBgGeJTmI8PwrnQ30FUkTDV+Aap3JBQ6bVhVAd943Muxo5ZD2kx60P5MBPOk0hHjkgAM79vxNmEedosCqf3LEHzaYGp"
    "gRuc7St1kj9AjOyx1QaTzJ4aE+zTpZLNV/3eb5Gb1gmG05H5bd+x2AQpdlmO3Bwah+zmfEeNBTE/HWQJSQ8I1R/5V9qI+2eTTH12"
    "o9aGEZ6nqOKh1TSCpJBTQ3FHHAsbElLriXoKh9wqazRlYmXpkrmFzPsBQvsTON2JSyc2hSxm1ZBSlVP3rkEsIiM+MgYhbNrLqyT3"
    "SZKbs7cSQDs7Yl9zxhrW4NxxVHsWELR0hlL8zqAac8QGD5KO76jqHTTWmnliTZ72DnLq3/83ZnqPeTPLakaXrRld/jvO6Nbnn9Hl"
    "yIwuuzO6pWd0Q7OqN8Ipara0R+BngKFjwPsaGl9wSYuSwEx0lwUJIFhuUw81pVAGc1befpoYsmyeOQ6B/eS9Z4V+MWvjmzCe8z61"
    "Cn9QDGZ6v14qtwGH4L9+n1i26BvKBCWv36/gA32vmAv6Dv5Alwp0C2ZsvbXWJU5D+usX23VC2LXr+Xn8RsQFhK3CH7/VLsq52ZpV"
    "H4U8G7iQeru7RveTrSLCjPXvNjPWKTZIwfTKGlDM4Oopm2l5bGrfTSpngjjTXm2SvDmbzigYyyPvCDpNlrLAlMXIo8PBVD3Ls9Sn"
    "5EKhvxHQ6nojpiIQI5o9bfipoaq2eRQgyL6dChNfaddkAjOtxsrSF26zAVkXm92qVkOz1p7aIHIsWhgdEgs4GQYBR0jxBFAC7SQ6"
    "c2KOw0fm+2xVoZfq5isFBjoLbFLlzWKD3fNkyiQYbzFXMJlepUE15HwkvRs5XqHJFqznG3mtiJ/lSmT1VyuE8wFG05EaPMHGGZkZ"
    "wzfOXm0sNNoV1l9z7CpGCrhhTCy2KaU7bqItu1Mp2Vqhd66VL0QJNEJw3ezKnNpAMHTIYeDmLoBMKKZpLRO2bJmwJTKhT7Gw7O2W"
    "iaBxJ/gKJ7Fg7KTY+wKTkaBGzoSaMeB/OZKRwDnFlHpnzFhQlX7zfpiEyRW6e9Q+ewj19dV2acu+rjtfad7GnhubzSDRGjpF4VhJ"
    "048RXnVhgpvXmjwuZaUs6yYQbC2KeBSd0r3AGTudVthLmKy9UjgRVNbCuUFsvxvGa6K5TKaakYkhVm74YbY7ER6TvOoewDzAZKN6"
    "KKsuks9K9dn5kLDGmplc3WGYwOXFibKTOBaDE8g+bfo4Q1LKCrtJN5wpUUqYD0kRi0gtXQSoE86w8BX4Ytt7Yi1Yt5tgjIsj2txL"
    "MGU8As2ukq3hqU0XKk2YYOMxlew8ig71+WcFP+BowE68P9kI9D3P8671nglosswRn3z037u//S/b7HD7QyCTn9177ufMPaBSA6nX"
    "Pvn93Rt/IRvzpaeG5giyDXkWyNkbxAbFnblH4jN3uGc5aDoxXNb2ILL6Gy9x9pi/y4aHGd6lwxd/V8y25y6J+I7XoR2vM3THi254"
    "iqFCSpOvfqKQYXnw71TOGCNmsAShBAi/nR9x8iakXO1GUu8Em99E955pW16PTcaSZY8cwtalsu84rjZ2Y1p+sYQkI5FkNZ4T9HD1"
    "FqaCcP1GPEgi2vnpCiE4Elg4tWWdkI2CP1NTIKOC/6UTEfzPvyO1NAOk9ZmSXDm51fFpRIJtIh4NvybFJmlbI+c3ias99toP7YO4"
    "V8446hNXx9i1AW0B0FxfvzPMZeT5hyk30Xe1JOf3hsgC0exEHojSw2ozukfYx6zAlMkn4xADaIpNzGFvQgIuaLnMgRFZQs16wTKd"
    "iaVhVM+w5HAW4nY2Qe6mHQSMpVnyJst+sjIYmjs7TCpZyjtbrMn9qkQj1x3rsfY7whQCgbMwUhgthgF6vmpBlFTNbMcRq/hrkZy6"
    "6gADEThVD/kaf0YS3YWLmg5K5bpLrKf2dw5JEDZO3FGdnijz1HiI+fdcLSL72EINORmviCEE3cBfn03MGiwtUTUWaXVcsGyr3Su7"
    "PKDDj3yKi/Up6VuK0hY4U0Ef3IkiAEUPRkSAMPIyNNR9bSu33V6jLLvhWa+iE32STUCCWHJPef1rl5tiSw2eTwolLD8ffoRkCGxA"
    "IzuGZ/JU4aE1yNbGNLRgTAjfdU0IWIGulSBiKeS8YD7lgaQ3TrPZBf9S6RxZ0V6blnArqj79gLqO0yvZjRUQWQgSfQEUBRLHtcky"
    "kddKQ8xzvZCBPFzRvTwY14MBJ6y/qZI6Xrh413ZPXQpHIgkWleTuF8EuFAuJLyR7Tm8MdrK5n+k3X/rRiF3CWn302Dnb2+KCB5Zt"
    "HSvd8OtjMQQJLB2p7oxkfAw78Wtby3RhhTKvdXujnLEVN+YIMhp4XIgeg0SaEX5/W6jnewX5yCzRiNiqWvvePtrRdhIVSrydN3n1"
    "5dWZSROh0Q4VxhNTkoEb8krCx7hjaDL50gvO0jq5swZyArw7b6L3tws/8SZunrsS3iK5P8z/HdGInglzWAzrFKw2B0ZjYzhiTrcH"
    "7A0JPi/C8TiSY4s9i7QPGfW+7FgFR+GBxkJ/fmzJQzeUC+Z3v9777R+G4njKhp3+HkWhAzScm+I2zKbYyCEuS2dTDMxOSd+j22Rk"
    "dnBYaq+rMTgIBy5y0Lh8bfBJRfkFdZF5Ijqyjw/Kdqh/ZGYjkuUDlagxCO3n3UnQOssM10EoN2+jOCrTgZXyMdBpIVeUXdRvuWs7"
    "GSJCZaopIxKAPCUigBygJNoK5idiCv+ee47Rc11tC0ck/uzJhGNNbM7AIWbGWz65QCFCnQR101jd52IV2mAHrpa17U0OpyDBufVi"
    "45V2Vd5w+ye3dh9/LoKlwDSYmztrVubs+U41ZVIg7X7/cXlIkt1omjNFIGphANl6ofc4JVgCRmFkRYOjLEsOk3+CLo3OWVUzGy6G"
    "JJMEKFSsCqJb0IWQU4E/Ia0Ysp42u078RXMNUflAIPG/nTAxAtvLZNY3DEFiOlB7mArHq1hYdxTFsXwLyjSa4cOXyPcYndxgUpKa"
    "yhCBV2UstJvM9PtlDeeEtxOOBUmqW2GJW99AUAUtZltJdWu5mCZKT4zUtzgDQ4Uz7jKam3Ybs3Apq426mhlIkrCoXAMZiaVXfT5c"
    "Ybqfq2x4tqWpy1KWGIQl3JEp2Q5/GWFHI1Rcu9HzfgV7wAD+lbBTdMulaysZGhuauzVDtog7KvWgmXabVTENeuMlkxkItsB/GS7T"
    "0boBS4DwKJ5wYv0HlKxp96mnP3v5DTtTuEXacHPvT5ft3E+SNOkcUi6MHdZmfFjXWxMNbJespRjZc6FIE7ZWScJ3bTcVsr6U1LDY"
    "IDVpkJpjB4mCLDXzJLQ/YKgB5i67y669JqcsfxHe3AzTlSbdPsX3L0y4F32ubWiC+lrzjha6rv4EoVtQkShhQI0yBhMNYgDBvTJL"
    "hAWZJDssmVNq+YJ5Q7aNjxLcJEYEkFKMnrJqwqfVClHlyB5mjbReD9Y8HT+Fsfz1epJK6ULGGSTO2f5Z1ydbrK0JwaCuKkQFXTqc"
    "4TD9NAyhqzU9ijIQGTNEo2xZldUUXRrS3wVKCqNYz/bVt5P16rmhBivdcG4yrYWJfD1D5A1pQClcYdyFduVsGZBy56kt/Jpow4BZ"
    "fkouD8kUSHh5ES/ImGLsX5BU/4cy20cFGl2W63mRHG6KxtkQJmuK8w9ti4zht1JbvRYOawDlsksCoLkuyHkDBIh0c+nYDik/YADU"
    "LWr3KmfcB0FLfBz7k+tviLzy6116LNyPW/H9eBVh0N1ynlJi50CzCCaQDCMM8SK+1uI/vr5CSEq+xhGWcpWlElzkv+oafAJ6E1X1"
    "b9Hu23LrawxukXp/R4ENY3Fpk9q2Y5Vwqoqus1oIBUR6hQbIt/tYzRVINAielXvQo/YdoM6RbOK+ijvPefjRCy2J4VBE88eJmMoP"
    "EcSDHks0d/HroD0w9FMs/vHbFEeGKk8EMJNTxNna0/cHEhODgHrw3sA1x0Fd4+nmS41qCpDuRoJ706sdchTYiYDDllWpE3lTuVt0"
    "7aMahMjgtCSdmVKgJ4da6IARBnQk4bVv2AY1GwJoBCvBaLNJlWJyhvpFRyb6KAU2Xe5yy51iefOd9rxGeAQkhf+WWPEukIQofwle"
    "GfS6j9R7NeznPB/ljM7sJ1+RG0KAia6KGgkSb/DePCajkxN2Mktme59heQzzeJY9D4gqD8pltlI1Zsvn4U8cz/MZRtrfeAr0ejx8"
    "NHDaN5zsENZKS2wn5Ld6xNoAZ6W0nUXQOtkHIferwik9ju31oo0MyNn22sjRSLfMZtMKd6GWvUVpMbVO+13dFVOtDcos6xjJHFdN"
    "lGBfvTgzHA4BOdEcvR0oSsTk7x3pbKbmnFwjvJZf51y1b8UWdXJYlDH58Er/MW3PlxDhdwvMZkgwgoPWDUgbCXeaaL6GAzymn6QG"
    "3h0WHs6eRnz2dHAvjDgcx7/QUMvTnBlqONQIN2iEG0OhAtH4A7GHiC97hVm1pPShew2gu+5eI8f1JCsqsgXoRzNOLqkXUp+8h+F+"
    "L8HwEW7ILdXkzEi2TcccKo/k1QKJgCwnBn7pxyM7qaCu/j4AK17HLMXrPdM4HOtM1RIBWcn9BKdS96sSFMREF1KOg6zGYKwaZEjM"
    "j9rq8TvBgPe52YfBMeRlYXGcrJ/myzAw1hRXaIQjxoCyGjYoq7EfUJa0GTkO6RRx0FnjnjxDXd3MOBsmk8SO4Hl19G46vyIhY1dl"
    "C560CF5IN5xddXg49cjUhu12byLTwTgbr8xE6kfyVIbflOMQddt7+lW4cM/pY0fkuVFBeRSyd/HjS1eFJNIbmmnLhOiHKRfvGYxg"
    "49FTOLA61KLqjuyU1oMmySH5gaw09hwzHQknhPU5FhMYNlzH60XIaALWJBKRJPVmB9AibQDr2QYwJcP6VOmu7NuUMco5wlT+9FiV"
    "xhxqbgzgVDisSSQ6DSY94HtWFr6IpjTcNuj5/QuJT+egTUsGN1gK2zWnEQvny7ntgIBmHufigRCF045iaBciOmSTGR+1FnV+dkn4"
    "GQH8cROBWdqlmzHpqlE7RqRIClVOTfjIzh6Y9HFUUOIfqHaENgGiIA/cW146KXte6JTPGzrlnR1VK9Io6yW2oZ4vUyxxgoUAV7to"
    "YjfPLgPW2hF6xHkK+PpwMUNXFkWjE3OBf54DfRwHRJBP0KW0d3HGAT17Xqj34jTrJCm+Z2OJ05fhmoxGhfjLgd9wLkrNktOnN/Sv"
    "fo8eBt2J0nx9adgKnZ1GteaaJSjNdU7g3qbgA3mM4vJH6NEU9WCEQSmiBLOH5CLn2VXiyWQvTkq2Fboe3hyOxNP0VXFEnhIrZd5w"
    "PX0RyrIyQYy7QL5iAnFS8TycPeYKjRT7SxDfvkDSMar5yYev7F1+3lZmKMavxGQ+WPFE9AzGrJzzYlncCks5EHu5TLYKNb0SAfkN"
    "tzwU9mdxcCQ0j4gy7z4019n0ERv4bxlvMNYiMSrYPdw4R9shVJBhlF4+BgoTnJtx30deil63fUvD4r/FyTIyJq6KATmURC7i5Kms"
    "R7KLT0SQMCxzBPZCW+bXuF/BvaopYiTfEvMQlIZBe3XFSEwvDcPSloiW2FIqSjpJoU+/ZFztIlbpyFBR1UcvmWjDBNBcWCJYmFTI"
    "XlROUxvDW6reObqhbitHgIW51dk7Fu9AXd2GntHhTPNeLFfCjTH5BZPTEAJj8wemuL9uT29v1NC4e2RCVmY7G7MaB2qhpFo+CWa2"
    "Ltktpfdabr7mT/76TDY1N3/o7N6rf4KMrpPKJORotkewFxvBkFkbP2+XXGJtuGcj+Zqj+0ckCfP/efRRRKtmU19K5VNe6t7U0dQO"
    "gTot5wFD/S5c+j93Lud/4aJ1wRY9ibzvVxxggllzfRKJUw3cA+1QPi7a2g8fQRE5z0gO/xGTHKKMfkMZ5u+vqvQThhbefDZMjp3c"
    "nJPoxGRpokorhj87UpkIdFLmuoWB7INJnOaF8IBH7TJUWqlWLpQm0s563jA7kAYce5NFAjIh43E+bI2d1E7bfqJbdGgY7+qMjM7b"
    "RxJ2RUBLFZCce8LNFpa+pXOXpR+26S+s/qLnxKwzNv630t0odGL33SXMG5DdIGDny0bMZm7+cpixJOvNeJk4/O8ue+ad91ssKBLx"
    "wEnx2og55ERAqVF640KZoyRs1uMm5BgVIsVEF7VVztP81qIRJYF1LbV0zn/VeEqTxRvR1F1HikPr+MxnF352+7VfD0vcTI5Ws8DF"
    "sEkkPP89xKl8IznRMx0hirdHMj5rt6xmuYm+IvnrkCTU2mjs0o05Ipu2sNigUYWytkLglN1adc3jt3Z/9+rehauMvqQk6NIdp9ug"
    "az+N87gnTeQ074w7vXhDgsq154jSv4uVWxP77XuaJIeph5CxmI4GoBc0mZ5iE6vnQgAZJBtkA2mExz6l+k6YMpeZ+CLaXdSOrHjZ"
    "5ZCP/xosB0qkmplfYV5+B6mGjHpTVcaoVQFYE6phHT2u0sBOU8JPAmtS/Hgx9rsh2cDX2aa+r5TwoqpK56fy1Hj6pWGs+fYA2Q40"
    "BK5KhOXL1VmCsX5y6yVvJZd2vjKUdH4QpuVFdEGXygd3NnhHTmx2Gu0AB0JWX28Wirh+EgQldNWOspEQiGZuragGye9pNjdEIOOI"
    "asSp37hBInaYm7dyiAoqtjtb1LzsZh40ZpuSk4HN5R4lpfEUzSXil3uzbYIOtjsMjne7qtxie1CGzCgbuLMJNBW93e8k9mwh4+Tu"
    "RVgc0jFjQDoAfKybJ1SuXmT9za5X+Q6MPSZkFiB7t4AS/byGAtYU9oXfUqdUjUmvt0bxWISZBckYH8lvbqV7mTj3yghFJ1HAmiyV"
    "YjFYb65OkHOPPNM6sbofWGpY4NhUGLItvYKp0Md4I0024sn7+NYcAYkudstDqdMUd/IIz2xfMUC71NuPBXqCNoeGqNkJI08gOa/g"
    "ovthwN7nqGrMt1/NqNJtYbs2795UH20eLxR7jh9aLSfW+/ZDGrhlB3ELZ+CmKxFFZ8CyYVAHebm1c3ojVNfvpAtuGs2kcj3JGSVO"
    "TXjR4c4oCj8pkbAU18imxx84T9WoglRWKy7Cfia5tJaej3YMuyNlWJmvPN88BjbYn79KRw9X230bpboKgw8FuDwu56TaAu1X/+2n"
    "z6XstJIHQboHe+7uX2GJeV3lmPSxpMwISsaghm9G8RH9SxUi5Mlsb9Skis4p8+yWebYlabNIF7GzaU09ErbMCPEssj+E3z0Lwmed"
    "x6FoByjvIMy15Zjwl+KnS/KSI8Wa6GNIplMlJRPrcbWOobNdH8d9XbyIfWbCR03X2PgJSP5fWKZUw+DAJYRcm+4Lf4aY9Ww81I34"
    "HoZsFlQXoQyJvotb8NAqITlwuMEyWyZgpXPo9JfnV2aq+Edtusu4vJIZgbgJfZRVq0JVps7qY1uqZka6uKmLKKeUE+rVs53jSK6o"
    "iWoTd6UE018kXCHRK3Tz9nN/3X3lmp5D14diNQT8DZmXA1AlBZ2W0l8DU9Wnj38IWVhZJH2WJ8Lhk5jzqHitMKNOpBU9LSxc/sYk"
    "7MlQyJNO4trhBD++TAwSX9TEIMSKUS26zUKjMc4erGy3aMqTZOjAvHoceLPLs73NnpHkUXHroIZEAtlveLgXVWeGbokMFcLbn8Hc"
    "kcexKV4gmTolL7qslCRw4Lxy8faLv5YN0T5YE18zkcjSHEuHdILEtczwYwlVzmPTxh+hrV3hhLhK1B6awrW5moqkhKTz5qPX0d80"
    "/RzI3RWcDB9fek40UK0w/jSE1uJsgISP9H77eFtEkTIx8p9+9JNP3n+G3DN0PPzKmq7hqzhYR9L9jhjo6CuX+Z3JAbw/o5HnYscm"
    "3tRmxaAcfZ/1ruos2Uh3dkYrynYI12ULt2BpcQNJb9wDRWNxeGLqePd+9uKfud9IEf7swk94FaHZV63RCztW2/q0MLf4xe0Ezp40"
    "Yu3L5MNUU9HXwl5w6alPf/AWssrQSEVPLuOoue4EaEfgn6ORTuV+JLPwotZ4lKGpn6sKTWb+VGtZfVwZwertlF1MlcrjI0uroomg"
    "ln2bpZBORFJdEb6cp3/MBWIvzPO/5hKNfZ7/zXqKfMbUQ99DHJ+WhmqTtfThNjHeiySCxVCNFbpkYex0jxc3i+wXxZkNeaaaJM9E"
    "D7r/dfFmX4JGNRQ0sLbrJR246ne+wIUX2sVSYhgbtfqeeRHBGIwQeotdCbA83jr20IP4VxbgZwDc4CTADZZR8vYTr+8+/RdPV12t"
    "HHnJeShm9R6sC3QUZZTKwjlwunfaxmgTSdP69KMXyBzI0pG3n4VuKhOJ0LaXPsaJ7R1i+tE3Hp7LTEBbgdVPR8o65aedjLGil0DL"
    "nl6Fd34NWwRx66o8953GCMsD3Zdamxmn/Uk5rPohsiZU7iZkqGVpgwPOU2lk3CnqbxlPZI8N3FkGaV+70ymXRuAMN7rGC8JysJVK"
    "46IQuf+CIgQu/ZL4bDDrgLr97S/5BH9THW6YkCy5kfn7p2Q0t8p5jUOPnuUsJtc//eOfecW/puaKg/Z7FhK5yJmxmRTZx0KT9sA+"
    "7EE4C6/ulqwEGE31DEfCw+ps66yaRXOZo5g84ayP8Hb0RYxd9U+GUJYzuV5teRXCPWyeyxTST/+t+A/n6BpbNtvk3MK3RuksIceU"
    "VHSOkmaHVxFQijiqlFzUmbTlk3rA/JBAkzwpGUW7k2pDITuDE0cN65nlQyu+VwjqhRmhKpIrIdYTJ48TrXeGj6KR1BU2tZruBXwm"
    "L/TOjr4gzpyz6vro3O0n0qsKZkvK42RstehNPg1SxEWwCjYihbxd1Tv7ZOU8zEfASbo/NlH2TwaCDWRyGtRQ5XHfPHN4Ds0ixoiV"
    "0APsnlKfWyS07W1hfaOnkmWiYwKLNeat0Ov9uoQEYk6vacoK5QRdj2DU4zttkVzCcayTAbNbs42YdJIoQMV3vB0vIxnQXnOPW9bp"
    "rV0m8vvtazc+e/3V6O9qDyLF4r5GvYr7OC+wExjy8aU/Mlnr+8MLF8skdsu9ly+NqMLTf9r7PsN1F+OUh5F7Q0nINtUVSrNfQycp"
    "m5uzqmPRAesJYreDdNR+LH81+ouk7jnJcnr+e1UW0kVC98/gIoUsHZuhv/fO3zM3N4b19Vtp9oh5DO6rMo+D11xDMCZ9c11Yef7k"
    "ZU8eOHAm79UaZInCLVkv8bRPig9wnceUmzJ7z3T/Sy5SDPXJe397CSxxJLJjg8moeo2mS0mZdcXy/HepX5prOEREsleWTHshEiZS"
    "4gEvv7H30m9FHpY1xlH9D4RFeAMxO1mx3Ne0Rnlz78V3bPetHZzs6eKYzL6quC10/o4l9C7GdtKWKUWFSbi1EHH75feh30aoiA7B"
    "vvbJrV+zuc2haSXzHFnTrrC0AN0ThAY/3v3rFekGxfsKjKiKTmRQtEQS2EYTfb+504tmJHGDL3hAPTLarOVHBmAkcglMQKRbtWM2"
    "qvuJ2VBV+w6GpjvioZ77jGt8Sm70yREuAwjL3R42fo9kh5MkO8S9xUZvtdfWSUL70cpGOgHArUlTLPZU1osh+5YdV1TDkbfUAUCN"
    "vLIbAfAq1roTz7hYAx4mo2IRE5P+XX4YJ+GKGrlV5AhguSb7sCjxWNPZ8C6qH6IU7SvzOEvpk8jbmch+eayMXYv2S59VJzl4O/rc"
    "HRG/kniiDYczRAIMD9mgs1HxMwnGFDfJ3OFDgwhop1JKb/c5nUPIFFhpSgb2VgL8u5dbJlKsVq8ApTnwdZ4FyoVQqgMm6X322ru7"
    "v4JjbVpd8olUMCG3l0JoEodmhvkH+6HxpD1TIllUXWOLCV0kWVpfXG+R3YUIB2fQSx7x9dgl7D757O2fvKbNCKSxGJP87htXo0V/"
    "+ubFT3/z5u6TL0eK3/3wl7sfPAf9Y++/fki0oVzoQ9/Afvu12UN3H7n9W0rBGBPHEzzG6FFX3eOCeaOFEZIZ3hQbmG2BMgVYoToN"
    "do9t1LYmgySPAwQFdggTSo0wXZb7OUydoGzoNqMRSrxj895Ao4DlJCkRyJabmPvPV2O7giwbXTpx+ESAV0EFlZPthhBFnOiSrl0l"
    "CrqRg8mAPFMs5jVLsM8yyyriY27yEXhTewTpBXw7TSYCI5Pxx35i74e/vv2nn5Gh86PvY16E91rMmxsNvWgY2KYT65TBWlXyMmOn"
    "g5tDbflkC2Uodrjd19BfF8VOyklmSD/CH44sU1lZKP2BVgXVwFYgxnGFVuw8K/1lyiFEZzhrp4jw/uzxa8aCFLZs4fPUeMiUbdFB"
    "YaH3dB9JhyOsZ7bAC433CI9cY1wtFc/3ruwiZMR0r4shzMvGHtetCh/UV9QjRhssK7wyZVgSYh3Cif9khGrptqXFKnBCx6s10wGj"
    "EaBbxGaMZU+85PgzyxlJYCamt7rzBX5tvkX/MmX9QuNH32kNIvLFTMBWP132iavQMBWWZSNmHFID31pn+buyHpjvWQ2m4Q2+oebq"
    "sjIwUoJ5Ej89ZS726eEVE/iDbNmB3seRBqEj7etI+9CgDYM0QnKzNO/EBFvDR95nCaKGz7S1EgrNFIViNyItt4Bno24D/GtDySJq"
    "40H/6ivYYIgORhVUyy3jdDqXsJXwVgw1tT04R7kYz5nDANcKuFakx6yDAJeLuAx29HPhHLv8A4iq+KUyODfsqIMtzKO84hijivIP"
    "FHZ2gJmDUMf9o4XlzbDNnRIh1+wumOqUkMcB0lNOj+S9ufm5fCC2qQ2/Y+jrNxo0NTcGuDTGY7Y5+mF/K8kiXIYE0OhGzjniciWs"
    "RpYiBjdDqvAz7SpSe2c3KF5gQ8cL0I0JrPXKVmeLp7qk/LndF5/77PUrLOnz4PG0Rb/rKg72Xnmb3KPmpCZqRPGpEXcVcdX9hfjA"
    "w5M8+uxT5wbU4pE9ovLWRhdP0z8nByIq1BgAbsKYUaTOmPYEDuph3owciUW/cTQwcTYT78ehragxExijjHRFomtcWqAkuj7tV0b8"
    "07SHhp9Vgz7TnJeKTJ8tDtoPMhR+SWSHAZMdtpgTK1Bkhz1N3tVaUYgR9TQsnzg+AmKa+xkRON+++qNzIUvVBQDLw23ufC1NTgoj"
    "ncZiIKfmSXbEYeCrXO0jNa+yrXmVSfMC4JcOhA6jjYNYMrME8FKr4E0QhOeyWzcmtJbWzbGS5OQLOIvaik65FWgEwT9hlUPxEtya"
    "GCwW1OPIs2BWXbORMexeZq39unKLhaWELjONvnom5CbWdMbylIDXMP9VDIbrrJZ7ZFHq9HK/NVwhCnxObL9juVDd3l3+O3dvYma8"
    "iLN0jEsdCq8zBAyqYKORJTy2oeX1sa5JxFiR2ab0O/XBhIHL/XRGyXV1Ui3mji7GD+vF2GG9mHRYA2nOe8iyUiY9f0sdmOqEDLdZ"
    "LIqz/GIl6JjvWbei2I23xDwdO7K3tHkam7N+SPsSj8wpvNuivxE5CRYHuJRZ0VJfgc5jyhTIElgxRxXh71bFJKOgSSZBIlAbhmrm"
    "l9VtJnlAn3aklTzHcu8LpMRYgnu0G4rjDpZCjOl6y18cid+Li/xboci/NbseIBcHiiC47T13dFQVZ+4JHRmITNUV/PIXUUEDY4h4"
    "YFjhcTRxVylKU9uEa0ucpaQzbCmJBQ322t70oggA2eHDkyBE65VFAi2ySNpDXgnHGy59UsvW+GlRrSt32hvL6I4V6Q/Fyb3FoCfD"
    "yU2jR62QlwouxVR6OKO9mwBcQAi7l39z++dP3/45Mv8+yygFrK1fMQzjJic8kRwbiIL8ADYT8gULJ+RwKixNh331099/oMmq1S4P"
    "w8Du85fJkv3GK0ze5ex+ClMUhp4EnKWT+1tzBGMx4jg526sjJL7azZvdxoZSmB4JF1nNyImv/uzcpB3U66cZSEKxJsmv4clyTig0"
    "Et9F3cFIDubmnXRgMOZk+afp+RpPTGb/5iwjzMt5hTXrF8NoLKrPX7Si/ZSObhYozk1zcn524fc2hMsb37TkddCkHVKnS11WZwwn"
    "TM2Y0hKwLL4cgR4x11m19fbTLaotBFkAecoHbF54kueoCuhmTMNvqX94BrMz5Vk9QHZ32fF/3DMWeFFmIXKilVNoWzN2YGqyZHcu"
    "Ctk0qbqwMlCEEWl6TVv/22LhG0fPwsh+WjSQMDk4o5O5GZ/ME+4rzdB0n9+3CTJpSybDnfuKRY6ZvOlAm8i/85aBTMa7X8hoooMg"
    "qg7jN53SnIls6GczAx6v0RNwxKTezFGaGjrJACyknqVvtTr41FskOckno8uScPrfr4p+lhKtSN2SCUWShX8WAXQMXmHzzvKNtnm+"
    "b01EOGfDqKw3b1n2uARPbj+ODmBZessx6m0B9kJ6//LhFQFUUKkZ49kxGulaLR5dL2HOnMhaIGtqtYJG77stxCdyXIkKU8xonFoG"
    "XpF+OejiE8URBkgo3KJ4F5d3JGaZdcLtG+0qhdfH4+0bE+ZI79RSjdp4ZloV3ICD/NI7+wmkP9WuqlB6hy4LKV/aVYrYIfL4BMLJ"
    "iQPpx8TRu73Q0+uupzkODakpYksjozQRgBDWFoMf9EqFXmGmjp22MSt0LmF7Gzo8hfYKaEHfLUdfBwIoq0s0G1S8TyaGJY4BCDKF"
    "X687Ega1thHzVwrYsaHAjqMe7tUjKaYYACA5pu4cIQl4pKcKMIjIxv+rYEalplP9YdwfAbXdcFZofUQL+6V2LyEsVU22OmfoO19P"
    "q1eOXkcuV6TBT/oUD0+W3+GxDqVeLL0YPcAYOtB3tgoC12Wtpu0XLK0mYZVRE9sqwau34VLYM+oGag0bHciNAyYu3CyBHe1ZepFn"
    "G4NI5SlAYQ2G1z1oROpOPXdWRyIz4SXj7Iab0aKEBMvDXoU8vV5yott6i2hS7QUWzXRFhNo64uxmlGyI9svkEEjAZd54avfKS1b+"
    "r2uGZ4JVKU0vsaIPPtkii60cRfFSEqx2oURUiPODBRACpWql3OmgDXNOmZz87UafTsTTvdycv1nIzWnaBTytYubxIFzEcLhqgvn1"
    "TomK5RyI2wMptFlCHF+UmHCjlrY5+csRyrd252CVJn+/XS+l5vztZjd7T/kw2ehbOl4fJ2xZf/Yp3y/qYaUsoa88M+m3dXLi0b+U"
    "+cs4VJeYkhD3kkZ5lvNkAR61QOc2zFxNbD5EEMeua02AESaXMxoUJ5J+ITnIabrlf5WI5NAFrZAVkLnitmN5CrpxJyAztbSI+4Aa"
    "Tr26HKxYUf9uupnkLhTqurJJL0N5edstjsuVB2goQIUHWA/ZFaa/juxmGfakTnuS8WFYF0gK7TDuIzu0syJpayRLbkjQKIy/qbCJ"
    "vk3Z+BXqwTArqemvzRL1l+6tnt1bkL90YT3yn0IYA/7rbJW2TXzBjhH24Uxw7/yh8mFQg2DQ1TxinSxMakcMN9ioI9VEyWCIytbz"
    "7kOIo6ZuRU4SWgxT2FnxQp6CeCI26Is1SfJwWlOjLOgFsVlYGJ6zAoOL2ChiLYitEC5sZ2ezgOaUTaEtMsy2GD6A9VmkiGxa+XbK"
    "IjMvTeVOt4bMSHTpNnxBXOqA3shGX3Snl4F7Ka0EsRSoP1UYMid8QXqgxnJ9RZmI6e4DB+rU6UT7gR94U/JKHNbb62Zdcgu0rJdv"
    "0PSnu3oJN2TV+NBNvjS4YRqHXWx6GrsY/sEmVytJeNMkpPhhV0dWEoHPsIoWTvckN0Ydb0RL5M30xZL8LFJ7jZrE8mDML5lxVHb6"
    "5CAp3khcKny0ZmZGLV+aQdy6AchSAOne2qYfB2azfwy5G2UUc0e5bstqEFfyPB3SWPn5++rpByjrCdZTJk9LhUYhL2PBENtFk0DN"
    "v6/OBaK4ch6bZ4yupQevsKJracGnuCjJdco4aeW9mayas9VS7uB/Ptr90qOl7Xn/8GD50e7ZR2dmIZatTM9+6VEKBb7rYN3fwl2P"
    "zqY7nd7mTqfTpX96TfpE//Toww5ettMpVTK4nU+crS7x29CQ4tPXlx5aJAJ3qGbMQrDUa8O4UaZKPQgQftqr0jRqB0RVg+p62wP6"
    "g2Ugy4HLCpfEUm3UJt3Lb3Vpivb0XOSvXBPn3d2Ed/tcUaHJrVe20lvdjFmScULZakHq4QcZw1eMRY2gK5bE2iCm4awx2O8g44CH"
    "Z/OhCu1o9XsRJGOIhOZ8+VgnvdZgvkGji1VZZzIeQn5Dva378yQrqm+jnqen/Tl0kK+6Cqs+rHbQtznFFB3xsAzHbSRaJzanliIH"
    "psM5nvsF86sIXAYYmnnsA8ou0aC8EnUSO/BwqbClpqfSGNO4h7Qs6jH6UavweIIvIOkfW+ugVD6GNFV+w3jw6UkKOIFCmjsJSZzz"
    "A/KkP93NqMdCn5tOx9J1kqZu5o5u0tAcOABrQo+0S/5K6TEC8q5x+Ts7J8A/I79QRl7C3WhPfrjDbtIO2w5tkKfK+hkyM24R4Sa4"
    "GxcKfDItooIF9u8vQu0rb2UXhQyXb2PPXQTkjw5nBSpCjkl2MsbooafwMP71e9lmL83loLMwBWEBIemC1/1iRmYlm+A2MRXc2oOJ"
    "EOB/6SHTDm7CtHfwrMfjrftpKyOZFaWLcK5yH3H/EIIVTuWy6vtF6Qp0w0ZuUXcDiiKGQukfTqxU0LZX/sY3hiVJX21IX21IX/Et"
    "3PDFsOGLkYYPAG9pw0wSzhrpCYJT0fWc+h0jRS7/fMJ9dN3IsnIb5sAg2nkF4ejEHOUWbEpPS3EC2KH36BdEO2lLV8TCgG3hYEQM"
    "dbojM5m6ZWvI4xsJj1edxxVQpOOv+2srYYzdMTO+3nQHYQgH965AKX89D5TkQXn8RJpgStUcd/0xn4OCsnM+gSSz634TxvVydg3Q"
    "0ADxLriOTbJLWgcOc2JDrTSyy8tLQBccQ8EolMGDQoWBq1j4yu0My6AW8BYly2dPn1HHwGfiAxC+IF2a27Kb4h+zGrPkNKaaM0Us"
    "+QhopSBdOvjpAFv+z9mVaRxRGR1ZuJKByRKhbKcIBXGsQKZDxNVwm5dUm+fHtHmZQZN4ApDJb5z4LiLUeXmUKvh++vhJtPT06TPe"
    "CkLB/WIne2xnR528xY79TfWbwp9k9bSktdHJ5Ofxts7qFgYm+su6Osij3VhFhJ1/kiiipPfUvESHodaY3v6muxCsCTTlTECirXNm"
    "FJ5EesgepFatyTJJf7gOVqK7YzGzCfVuM4fFAOGs3tcTbJM1nHiiLL17l3JFa8Oeuo/2LlSHC8uQYTjYkp0cB10F9wq5zia2nNzR"
    "tTqKp+2Bd0eMd5ofo57MzGCf1J/xQymP33r5uew8/yKf+AHUlr7jw2x3Zov+xRP8EBjnpPYonwGvAJIaVBfqtK36W6okSAc8s8hn"
    "yQbvfhmzBUBAMVOWZ/LKwha92exJagwbfbis5TONAoiHe+0mxiFjsQLy3oz1lbfPRDDewRyLPRpQyamG2ZzquLeW3yrCW26fiz3Z"
    "NDaZOQ8LQQ7AHv72Qt486WWrZyjJrwNzA5tVj7ZpJF3g3bpO/36zXSKAvM4PkK34vUa2acl2jb6rUKoyKV+fiFTLbdGeaSYSTE3V"
    "vE0CL62Jttrz+AJt5bjgNyzXoCOaibxSZzOyNW3bNG1bciRJOh11+7ZGptQluTDmSsAd/SCJd+kixHsldtfB1rgQaGmtAHGsTVIM"
    "pdqRsgb1HH8YaAVXLad6HxJ5Op9dfrREovij3ZUvZfD103d/sPfSyzu73/8dyFJ3Pvnghb0nf7MD1pjdZ17e/d2Fnd33r4L+BBcu"
    "7156eUfIUcEbubP3w6u7N97YEV61nc8uPrP70p929l4HmvP7O7svPA3W1Z1iu9lst3ZgcSruCHZmFRvc2g40rkplB+zUaMDOKrjR"
    "YFWHLtBG/aAwoEqsMxwaZPP4cGiAa8sz/9/HF16B2/dvl3/0tws/BgJ8ZVrrFua+HfUVoZhhGbuXn8xn8mOLSHgmg18P+veXHcAl"
    "ARCT95YQg9lj15BkgE+3+4RKyZjvB5c/vvD8o8tpEr7g9L/ww48v/OTe//nglRWq4scXXnh0JSMu7I8vPPfxhReP/s8Hr64crEbK"
    "eLS7fcgfxC7/pyhZK9M7+sNddA9pPC0LqFno22lDTpBi2KOZsXzfzH8UZh5bQZ8sP7oxg9lBxczCe7synZ6l0w0kXuUiDEi6rb38"
    "dqud7ZFzjiWoHjnmsnRNJ2NoDdTk+7rbj2WaoElCqQnQoVrO4vDKt6x2z/I5e9dBalS2ZaNPi06jymS6RquUgUIdIECRdkj50/UH"
    "7L/FvNn9CvzuBJAtqL8G7NAiyF0GFetZicdxifqUYgYais6i3USCEiDuFT+MQOhV04/VTIwBdG8iHaToAbFYqU+kiuuPddzRQ/EP"
    "wz5jRRGcKVIDzSSjOwOiKaN/vSw3P+8xPpACLmKl5z2yF2atV+DA41dwSIOqGPHe0G9e9liNC8SXMpI2wlV2vMsXVrfaEDx0MKFq"
    "4QluodkyW7mjxygb6s4OHmqFsP51BCjpAnW+hb33QGSEqnGqJRgW+btUQlscb5NTBu9FtLWIfEaYAWr6LSkG0TfUdPIWXRRaHZSC"
    "nuFimdIXFAN+KbkCgBaoOtgmTvwgi9R8ZYOptnuyIV9UpWhtI5mZ5bpk29E8YM/wk9woLckybeTbn7z/vsraeVWZkpzQ4LfYanSV"
    "ABaXKNsnF2O6QzkbuF1xdrp4HzEdtNAdw+3wsuS12n2OkiTsvXtt74nnLLdZmNVFGs2dC5I5IPyF2Uz3cjhl7ysTQy4BwmXapsu0"
    "NmgeYmIK1RJPNvWNphYpyuVcOO2Q5UYoKdT30BfZr0a8QfBiEk39/e3NrDeXmkvNH8F/niLMEKgGZi64v8oJHp9iPSgKCAJPfwU3"
    "bPEfdNbdHonrDc02DBNOe43cd7BJzMxUZ3TNMvqnRySBy/zsl+20K2xW2Mak++aR2SOpr8zOp+6ePZS6Z/arqa/O3p368uzhO3+L"
    "unIKRuoich54MEoglN66SnB9fVkQNtynslf803UoV2vi3vxK6kj/8OzdExdz95DuCgtPqvhXZ7/KVac/UvfIa6xuZavqP75XvxKt"
    "GdUjM2wKHlZTcF5Nwa9gCh5KHpd/rVAWkS9s1jUwjcMsNF9M74ztnCNDh01XqxO0q3CKdv/51oOu2T6WxOHZQ/cdnr0nRf9zRVNf"
    "Sc3Pzd7zH9FuCMu2JzAJFP903UBAgZnDk3ZC83BqHnN75p79FbRicUL8g6bmuNFXYUPDV+DxQrdWCAJKfHMIR8ohz8ok+GCZk719"
    "nXnx87AE7Ox8DY4GWFvkC6Rtc1g/WIwkEySYHHHqgwIaa5b9gDicwbxMaRXD/M9lbSFjIRk/Yg6Vtc0bvL9MyU8/CTe/kaIfLJNB"
    "JmP8cqDJbvcKjTz7HCowHRFFO21iX0IGtIPqV9hItBFgLcssjDAfeDYdNkKu69Pev0EogkhWHww45lv3onkZ+x3QNuN6oCDYfL2A"
    "pNQwRZcTX5M+WWQJ+PgpEgUhJ1kscOQF14Svnkqjdj28kpmmSrCZjek1vmO+Ztj/1qt34g+NfmY63Q5DzNsZDEDXk+u4jYdHfr79"
    "xyufXfwh7vpmJ+26VKcxxt848ciMvp+L5Q4TvSAT9oDMzZ7WASyJNSKacpAW6wFU69iPl1WebZIkX5CArsg93mAhDJIudvKzyzRP"
    "TNB7kA80jSfVi2IvTK14XPgdzyucMaHDwBIgtZLfvUGWSyiXQFhSsksJn2eiaZbANWxHi/oDCkTsmFpxVZD+Rzku6GPenpf2DBFU"
    "E02bp55lgft5HWghjheJkHtBp1rlGQFmKZbin4jdfVMk/bCq1yPAImbkMalfn5PkLkNefYXveVaz10oH6QDA/LCFZnoSyrDuAEgK"
    "fD/D/ntZsLwGxNsCk8AagdrrPXMVXTgHnoPA/cliRNV2g9P13LLE2Kgh87mfV/yTRcegwMp9hxTeIozXkWmj9VxC7Z6uh3sQLAj+"
    "wy2ju5a7FDRtgxpQWoF2L9gMRMeHakvwIc6ckvEfK4pF7fSxnUfqLXhei5m8LA1cZDC64BPfDn8mp/fxLr0yaj5A0Y8VtQWbeAts"
    "o9GjXUQGrYg1J2NZBbYKaaRnsBlhrGLJIAmjxIl0MKo0rbUH4fsD5R3S8PdEapmWsXocRKaYg3XzaN5Da4mcxfyOjDHO7+gJL4Ea"
    "MQ6SrHL2jhnSDDUcdIy6jG2TsE4I359m+jCO5sZq0IxSJgVyqJ/HN4wkPLYIBK4EcDf+m1TyCSTfIh6FrofD+jAJ3Crb5/yc5yvS"
    "HxYLNumEHyKPqxxvx9rIypOg3iSKhBAXUsgbdXdt/vCEBd0zVE9aGQklttGzylpDZLUjcLB2dEAvynfUj85uEl/0hGUoSp2CVlmW"
    "0Ea9Vugj1SdRmGkskekRSFybllA8Aj2zuVAmKmFCwSY3hdxStM9l1fFENSAQWpDnfU1wzoBlAM0UoZxuONzR9K+5ZLFQy16o/rjJ"
    "Zb16JCCgSMKOWhcqBQ9NdwCK0vR+yokbbqgZlzp0/P1IvaZ5KsMRWa3ZUiJwGD2xtYYuDs5yTGmh9TYUbmrB0D2IDK2MIWiERE8I"
    "+6BHfH2edJDkM9vQXijrV0J7ICcsjpLwmsTcdrKHB6GxmqVXNvXm1dsoSluxNYOtlmlDPOd9gInQI1QhEmH79IGzLkYeT4WkVP6a"
    "jt9CnZCqjaiayazsPCWh0pHw5sir8ZwyQzuPJoU5RZ8rU9o+6xk39JxQ9PFnmHEmoWlepDt98vXWnRs5JjV2F+Fu3Vo48Ybu/Sal"
    "SdRUHzW7R/pCU5Bfuqazj7ntKvOMc5vFsQkpYphg3uY1nd+nkz3ET8Dp4L7FgWVLJJlV+yNM8sUQAkz9DDk34bUOkA2sEXo15RfQ"
    "QMw0ZtEwkCTgQ91aWB3Z6nwAr7Kt3CG/Ar28Rhui2YR46dFOY4KvWwRq0l9bmYmSgjW0m3LYdggcf5WEsbzyTvbQ5V5hBm5OEzmD"
    "zQwORpvRfk2MtOhFokGyg0aGEE/qQRh+lEhokMUAQqUO1ICypo66DSiEAJOnnkB6kyBN9LywBZ6kLZHdsx46b3suBZBV52nPvMfh"
    "XTtOgHsAKDzJvwu0xWDBBr+PACbiMcDeEFCSPk7sLJAL/eMtXjk4aAxAMASRtyI+bMEChAIcaDCUYyjc9qyu6SlsA4l6AITOBqTt"
    "BoKpzhjjpW7XfeK3KtvAI3YWOcAjf6lBt91HsxNH7hQB7jdDAfWxXgTHPatd9Aa42LJ8p+ZHmdS96XmFO6XGcfMDEuSXGmn2ytFp"
    "G3bP/a6LzJTFBZDkrqETEEt7Bi/LvcAQCRb6GThrAM8Z0ihiBcHHK7hXBoZm9BNs20Tt1DDF6ldTEIQQDhAwHECAF+HYHTgQH50p"
    "PTrQYFruj2rUjGCuunxhSk0l4OFlcgFZINhEHIV9zHDPJ0oeSuVAoQH30x4iUQFA///xEicOue4g+0W2vnBp7+3XSW5WT/XUU0Js"
    "yQaNIxQBYNrdjLW7Z7V7yDDY7exJO9FGVFv6PKna8M1JtckaQy4pnaTprxprfRmh6Ls/fp3CxV55S0O1r+9dvuXeBv+W24I+jygh"
    "YrbjC7XFq72VHwECpnVOZiXnlgBZjfrl6G4wHBV8uua6uPW0HK+qhTOhJXO4kjtaUXASaQ/rewZ62zNGGPv+cPHUEhZPLWHxMFGA"
    "LjRYCKHMulCzkCrDF1JFLfiKiIn7e5SroJnzUg0FypmZX2iFVFkVv0aQP/OydD1Xy1jsOvWjuTlIjLIj1c2OVNE7klVBhZmjl7b1"
    "S9sLGtoztvItylgXqbxhuSosaFRcS+/4VAV5sU+QNoWALmZbekOlqiO0RW37uF2XTNsaqkAAROf3Kb5MJ7/UTN0XVlXVVLacAwcI"
    "oMd3GIyezBCeMPat+dJyKUygmy2RWSgM9unHA7UJTL5QA7K5xvFEPj5uyEczrU2mdNoZ8HsY8KFpK2LBHgjUwUpLCKxpzhL2Enuj"
    "+jBF6WjD3Ormc079TvvP6fuOH3/o2DdSD9x35kSKiVKS7XWpvjetHpv26EbQepBznSL7rtpBVnprpZhUjj/7qYlVVfTZl66QOZGy"
    "hz1t8jb9zwe3hO/ifz74EKkU6Otv3r39h3fka8pYNZTN4/HLKSHZ/uTW08yx93xYMFmyn2Gr4jXmcDC1Y9YFf758hAKd7y4f8b8c"
    "DgR2ifxpwnuI8gu6grrD+yZ57GMJ7Ovyw8BfDvK8v7fyjKssz35vJVx8rfz9RYaSBFI6EitjF8tX++kWcG/ZbQyLjjhpbWrIKiid"
    "zNxQOD/w25X8yiT1CjXZpr8JTXYZfEx4i69Ce0g3XvFxrbUJ1r63Eai6InC+ZhyC3WRhFYkgANgv6hnEi6nJi2lhUceZbx1dPHCg"
    "IrDIpmA5a+0sovWaEq3nQxwuZzf9FmdnDcvq6rKAmhxYaE3T/O1vUiwTpFNoINgas22/U6gH2UKoF9fM1B56rx/rJA79xD4K/ktE"
    "iW5RMIYG54erkHpl0w4E3YgvSDoEkRAMDGNF4D6mreCTJva/5r3YvtLNHGhCy98TSGUHL7QAlVWSJDZmi82ShBnQO4lyvfy9e3NN"
    "Qc43c/yd2M2bJbPN7uyY78g+1/f4VqhmVuzg+dK9X5mbC4e1wwF1JStEc7DVT3MxvulFJT2jL9elF9ekF48NcuYe4OIj8UDAzG1k"
    "j9HveQw6f5CBZyQd6osfW5vyW2sz/EnJANm1POSgNSYZBq3FOlDl+RNpOHjy5OXiK+zmYlb5hSVsbtjpwOSx5MeGguLheutdFbEk"
    "oVVL0GMlyI3HlYZ7EMYvbYLGFedamwapdwZQ9vY6haHcja4bhOjxtCQO294kfPeASShjs0pv25syec4jfWSpgPWzqVlIi8RQAVsS"
    "lO/OOsIE0TEF7KvohgaZV7XPaoHjJUS+8U50Yb/ECbTdyKfVnkPBGQHzfxwvVwrrDQoh3JwlVoIHm034GTC+iJTuFCCVoXNhW8ye"
    "n/0eOgz/UgCSCTvcbzGqMwZcPWwN5QK8j1NEvxpQI4u9oIFYFvrYRBi++lho9PhTw40h3SIf7YlTBw7wH/ZksoBPAlk+0Iqhxg8L"
    "xR93iNwvXBZZSEJ2X7U8eqP6suhlEhp4HDs99BFDlhT2cwsiiUdbGckcHBrLvTYVHz3hIvEL2PqxreVgHVhfUZ9BRrOCcdyOv9ls"
    "MNK45S1K6N6HyIE4jm6tXpFe2tDSZ35Rq1NAavYLgpBHLCUpEKxUCGT+/2fvXdtcuapz0e/8Ci0t4Gnhkiyp1Wq1mnYHFl6JiVlw"
    "shwSn0U/WJdSS27dkNTqbsv9PFwSTrgdQiDkkJBNskmAwI6d/WTvs50Qwn/Jjg18On/hvGPM+6xZpVIvk30+HJzYrao5Z82aNS/j"
    "8o53SEm1bRX5rdgrUiTywFv1wuaNPwQUydVHZlfOqPHF352TcCTff5z5NoHWED+A70Kb3dXJzTOPeLc7lm99dUbkRPJP9YbHpatn"
    "Th7ZRV7W72AKMzZcL8j+rHdJZhkCjj9PXXsRxWKkCdijkJM+9QMcudB4eNnq0kJpyaxwu31lX0ueCbx31Z/W/nQ5rWjyGui0+MQI"
    "WtIzqUKKE0EPnGs0oeR8wioEW8sZFUluUtw1MxAMdHh+HNOvE94ibyrd8eWCCG/wWjlGjs21+cfNLi62xAx2DX7TSPPxwCq3HM6u"
    "iDcnycu8XkfWYT6bfgwD0t6DPMPBFaM9uKEmcEJdIyk4HSIkVGi3ziO7rkUgNEESCc+eJi6Zh5ORW7l6Pi6b6bT7EX8a5tcZ7KlU"
    "HUSylYeS7LHXHYiHSOA6muyVJIrseVkg8y1vrIwfD/IPzo2k1kinEDlP4RAR7CD4QnExhRpkeipzWhM9Df4dyNes3fwuaYiCGhMl"
    "oyS6+1NDumhzi6QkOcajBdok9FCllAjGEVjrFemIkH9/9VcwC/3w39/Cs/7RcJAQaZvRQlCggAeQqvP23/8AnXWfoFtlx+0b8mU+"
    "/ye/+txbKjTeoI2pdS8J0Atr5qizlkIab8u5Syslil0MqTrR41jT9UU1XVeIKjLzVSkprl/yfJ1lh4UZ+d5M22Ejch+y3j+zra4y"
    "2KikjSXsQ1xpo+iCzmZyJJLxYfVk/AyU5qx2tH1QCRmsGS1IKRpZUVA3ds/xwishoy5uT6Yi+ppkEUuKirW8XNq8OMQMfsR/Rx8f"
    "EhIsWkQrW6iJLWlaQa0Wztj0MTZ9MzYwrlhCSp9fbCVerM8v1rcGCKrfc9XT0ZMZGRBmH6yekvEBjBOam00MT2orYngsE829jnv2"
    "9PCAE37CmSr1ialqqWOJC5RmwNzpKetk9HLslNZDYwxfpAqQcM8OT/p7ei2TOxB5hMQAff4rcl3KbFoW06pSQeGcYEvBGwyA8Ip9"
    "SVCwqKf/lu7VWMkz/KHINw63M/9HQD9Foke6Jv7gDQzve0uyyLoPpqDO7IRVoKqx8L/omCX1gYcTXB6lH755oU+hLCLWhlcnHYHy"
    "SIT0MGfkLXnR4FnH8cwohMguSsFtupy1ED8yFNMZQ2jpbev+BxtVLVesbYUtsiaxtiOx30ACHNnUfE9bypUtnyynxv7pelocvpnO"
    "7DkyHW8wUNZTyVjNn8jPGP55jr743JsguPzlX39VpE1NBOX/MEkcRXSUqgp78KUdXuaS48012Y4k3KSH/piIeskVi8Jf/Pe3Pvv2"
    "P//gnS//i+qY2X6FJVxNJf78HyfQJ9GNx9aX+HiCOiNrU5SU7S7N6uxkdQrfxSqSlqTj2ekeDO8zbe8XM95/LekEmCknwE+SZESl"
    "Nn+A4KBwwvPwMeieus6aUivajtFU+3Jwd5c7+ULs5At3Jw/v42S5FrrUyPaddMjisSipimJf6iQcRGbLctxDiUHGnIdFLd1X5DiK"
    "kCSa2f6VtKJYbFLnXLonacb5NlxPkvqGaM2fl7BT/oie/kd/KTc9tKw3Q9P4d2TujpIwUJqjicbwf+U0e1ONgx2V9R0NN2VWwx8F"
    "KyZWvre9q689sg+ol2Prou3IWpNFMGbZV4vMNsrgVUYYPGZmGVC0zBAfClC0sSDZMZt+6hzrjL+Y7oHUQkV17sWnJK6I7H6E98FZ"
    "3idmo56wFiIgn9XCWObokvHcmg2ktPntOdqL9Fy0PiyizsmpVjJWxkHCyoj2CAkHjDyoMI+Trs9+6JtyNpjn4fbgly+R5R5z7i++"
    "/8sffJtTtyvoiT3zeLOU1E0PRop1Cw4anO4Dh+Tp1mjiSrfoLAHB8eRXcSkHs+j5VSiz7mhCoMXlotd+0ItgSCJtT2AO61WFOKxX"
    "07gLbf9GdjJkJp4WUIpXKRLV6kmspfMQfI3FWAdcxyg4c5UBBwsKOEBMPOPoGDpH4vvsbEsG5fMlmIN6w1TlTNw1b89GRUnX+xm8"
    "DzILANJIsoKLnSuq8+Knye0OPPe/+G8gI2GY25DFqFzlafN9MJvMiViqzQjDiF1qOCo+Qwy1w870PG7TOsGFk76ykXAZ2HgUL+9s"
    "CisYGZG4aN+zgRILkTBhqhqRbkkYOph2dEFmKzUjArTB1xqMK3qP1/ifn/8DIVlg1eBhvBYcXl3vubdhNs1rnRczJiAR8zclEo8m"
    "vzOVS6h5z+t8okWhYTPK7svCzaVGl59hxrcXudMHq4dzebdlXwgl1CeE1xpWDZom9GgkK+rLAfnEEtvUKdDhX8YjiygjOrAlYzpv"
    "lqeIcEHAOXY5biRt1axmvJm581E+T+bDKRljTnBVDN0UH+6UhG6g4kos4Iv4BiIbrFot005yuS0FmbP4y2C3ODeeakuOod6stYO5"
    "L07gIWa3LTkSj/6VURknJ88PkaUBjicWzTnn2r1rcmIb+fwqgE+4SuIT4JW7VjR4N5TozcYQnIr/tPVVEdgpiw8cl/2piR80sfH+"
    "9q5Xkvh20hUEnPypXKX8/qcCP658mq4FEIPqloYRkJrE60ONm2qAHg1/uy/JQM0ixMEnx1jM1ufxkzlmnnnlPRT1bSFLoVNkinLf"
    "4aX+dQtm851X6FlwlWFAWKrAR9hcJf0HlFMOdk9c+/1I/fWy0NMDvOIfionF+lEW5nxqsx9DQuuXMo+qnj37JxEEmWhoUH0ZFZ1M"
    "zQAzgL6H5iwx1DzD/41l9iBkiP0m+HbETUr8Cd4Rdr1F1+lJqin9uZ03mIe6eLslGeBeYtqWsgCQXMJe/FqHRKyBh6AZkH6u3qjw"
    "zhuU9KX4DF99pgiGlKLcDe5hEg48AEt6D6bXbm5dyNq02QjxtxhZ7t9B5RJuV/jq+GGJJ0lVJ8XAWQSfy6++/U09iiqJnppn2Rvk"
    "YDZbhYSuIIV+V/LnPxicu0feQ5rtYcmjB6skMT8Lg2nxLJumn1Y+nsJ8dljo+Dfpk/TMR/FKHcUdwdru9ODFZWoPpqhJPQDrzzvf"
    "5XwakRSkM0/+824BVNhT+cr/2+VIP79oc7GLcWd+wR9QbiFK2vIl/vtPVIa3H5CGR/YHLUa/+cvvUw4hzuf7DUukVm80HYZlhjkx"
    "rCm5wTHTsii6sUkoNUyB8HMLjnCVJNMAeDliqMos7GZro6AmIYm+/fPv/uLvv5U0E7DWIEs9U0S+RFZIrcbFgtJxFpTHDrfloXFa"
    "lKTfGENVgrNza4oPoYCIMNO3P/ddsN7T3+qsYZ+/6/LH3v4K1Jip0L5Ye/0sMJbP7Kk+nb7ynvduyDCHAB+Yf5FEjVjrMBNiSaFd"
    "ukXer/cikSSEyOmnJ0u9KbCUsKevU1ApVX44uo77ezU8ikNSb6kqptDq01ROVUOGeesqAxNeaavukm10NaSmOVD/VFyT7CUU4wqG"
    "nk9TkMUSt375479n4n9ODmCZcApURxZ7pkipyzjAVXz/i/7JhgD8bAGwKEsuCInGCDQHT3bRr1DpJHyFbLhJNJlhXbZxUvGJbEbw"
    "onJ8kpx9KRypPD6La9vASINc1nc+WDvAJKawxmff/qO/1b4UybQYVzTteZos4u4ynHyzu8KNe0zhj6HrUWy0v6uJJb9HHqxE7By5"
    "dH5k26nF34JmhzQFMIh9/muENLPsIIhHwpr4i7fe+dJXpFfoR2z5+Bv+rF81kXvC4YQrn/2cyecAezkE/C/8VHvFfkWmyy+a5EOB"
    "R0pHmvNMAsWBt4wso7iPpOL/9ctc3K3EIdYYWJ6V/Ject6KtdoGuzuN4EVDHQxrw1FNrp1tCJ3712e+/88f/zGd2SGvHvnb96QF4"
    "/oXjciVFjmBjsi3OxvSmPYG04LG9Hg2a2gxFBLcVGvEYoLK1v8au1oIVnZdZClJgysQFAEaVBJc3ReM9psTVhnfbINgArYmkcz/p"
    "kp/j0qx3UZ6Tq3oqvPKycNAn75UXbnl+NG97gZUan/jAU0XoPr/Zu0dV4fvQCWW4KZMvADYoTIC333qLvLGwb37pa7/6y/9MCFDj"
    "KFCGQifh25/Ygd3OLczbL33NzhEhTKL+I7TObtkwD+A1Kd3uvFnQKwlNRMoln6CxU7tGrCUEaRn1RYL0lxdaxh+J5ScCFelZKgG9"
    "yjj/p7T88JbvccaBMhviNPhr/vkTe8SsR70JEzNkxV/8+R9wwo1vkxv9s5/jkpQn5hc//mZyPGGelohfjhxgP7nde774ZV32lRQR"
    "jCbYrZhap0Vdn6xL5hvxyzkyzSPbgHtrXNBE2LHgvFa27jyC7jzSunOb081TCO3WRGUIvF7YIvA0X/Y4zyq4Kq9c3WzKG1xllZmD"
    "FLUcVeua4mxIzaKaSS1rKrUslT4uV1/i0+f3tEm6lDR1ArqFkZ1mxC3L+e/m+DVCMObLF78mhEidrVgYtRx7Z2a4mnmC0tepNolG"
    "JWE4NdKR/sW+j7AWLRm/0qy9EhESlHtFJKUlxfm9tjS6734W4r+QXhHf113uOTVLVurYiGLs1Fp/8+2v/w0lif/6m7/8ws/e+ewP"
    "iypr1Jk/cPfEwN0zhuHtoyhEGbUT8avSwfXLn38LTKdY4u/85d+6Irxu+5lXhBDPTimprEhhhjYze+N908G1UPs2qQcaYElcf8M8"
    "8gEJBZkf7I00ReTX9M28r0I+fevgG0lfugo/obwZlj/9NFOTVgeK+lie6Ur6bFRWMCvHaarnHOyF1knCjIlfdOO9vhM2h+T0wocl"
    "MLuZt8QJIbmlWBAq7WUYs5bzIqviZCQdCafYyN4vStvPZrNviNNZRbgKlWpkbRojS6V65T1+is7/83tv/8Vf0RD+GDP9nyx/pS2U"
    "O4nagz6xV7abJPztaSS25fDgpm5QqWM6ntocE0X/xeTXiYj6yXjJF1GHnft8jE5Onvsk5VKlWARB+0CFFb3D66/7FyVVjWE+7Tlt"
    "3ePGSia1+Egp3+C5H5zAbkgpiEgVJ8MivHfqJ9vGWaerbuVOUSIaDEfkO+mgXyq/erlH9uJLiq9GQC973EruNMFsCLmxIYIxSxIS"
    "oHZun33vRidsh0P+lWf2ejJpu8PoxAnPcV8mSaWZJllW//BH//6zb7Kh2dlWUQFvTb4Q8f5iMOkXPXIkiMDw8xZPHGAeJ1mW0MLg"
    "liVm2TArKoJh6St2dmqtISqrFE1nh9dLz2Jhd0Ai2PdorgHK/CyMFnl2ckwUf2ovvbn9pMPm6JlljpasVXJy/+Y02hCvmSpx2mFy"
    "NPWzXXXcV6sFqLXpoYPssHg4b+t+9kZ/RGEfpu44AfaehBV7biU1SphkZ2aBUWJB58BYWAghcNDNSpJMgLRh+V4mmrG69aQv7nCq"
    "unxWwe1mJH1qe1ndfom6bShV79Jt3q7noeyg/uZoMxyn9hj50EENI/q9MiR+/mFt3WIoZoKBb2QY+EaagY93RvazgZV+5PMB9jQf"
    "YCkHvxO/e6e3MiIuN5hmtl6yVu6cl6NpNjTByZD8pHNaJK1RZQb19jc2TUayD0mK9zM/MbZudhaBcpBu7/GQfuYyJutrtfRcbaeF"
    "J7ws6ILXDACvZh5KEPPa5Oneu7J/rBne7CiNV30mYrYojpTm+AQ5ppygSLJ2jK3wQao2jchOwokkBSpNhx9ecBo6PZ/0jeOxCSp0"
    "WkBsJr/Vx0bI/bvqLC94QvIqIjTvTK2qzslzHdE6ji7+A4JkiVYC/osoyFFlenumgnJMf6YnOvQ5GW9K8GY3Sv5YddyLCVnwMNSb"
    "VTWF6SLnoVKlRmQYWmUEbBSXVx1nNds6+UgOnBLzUhO7Xs0Ls8vVNooxGgzQ4lEeuYtSappYCARoj3LyqtHibwIBgD3H1tyIYnf6"
    "PE6xOUxNlBltBQaULhDRPQv+6MNBUfxezzj1x8DkLaxMZhb23UVMBh9jMJPYxSRgl9Dip5IJQ8D8tmeJPqe+RjPtTM8Bu8JQ5skf"
    "O+46zl0dSGxWcJ/m9uqU4cftYtkmRTvNyDY8y5VO2i6F0cRTP0pwYRFZnO5Yt6vJCjPd45tOBMIiwdjWnqX3cQWMhxsl5Jxr/N34"
    "LN6Om1SGSnqiAg+fpg35yuGiU4E0DprewzwACuhCSllpJFzgVwqIbrHw9m8hxoX5QLW1aevjnw57rFBRWfOwML3u7j4XKYLdm4Ug"
    "wuVZiLMSpEbPdJJTcpQ5JQv90aS+87w0y58S3IgpOtp1io4CU1SIcHibjCnqYxKCqk8RyWBAx3GW+6sjx0ziy6V41buj86Ly6RNE"
    "oj9ayhzMC8O8JLczgu3OcLj97rzNaYHkdv6SjeNzlG4ZJSFFLACvwwhnYy2xnQ5/TzL8I0nWK9ePA8BWxrCfSGzzZz9nVkoqSNtp"
    "2Br8GcUfqaUt3zetv597q0gvI0Ee7bRSCaMNdtSRalMs5yIDbqSD0K1vWk8HnytBXII7hoh/MvaIi27ftdoVtyxlIp515uO/ffEb"
    "//bFbxYoOu5z/zexkkUU9azjnEXgdSG5daHT4hbcJqoGx/OQ/8T2JYlX/RelIn8dFcUfFHH0P370q7/4In0lgg584aePKdL6//mX"
    "r6Q+lI263s5aYN5nkK7+LVH0+TCNB3kw6YbPgwP4R7aIiu1JJIYe9a/bQYIxytEiuA/YoKbFV2OaVE+7PvH4vkRsxw2yJ6q0tyK0"
    "a2RJuE4Hrvlh18+dmOfgMmKq4JMtU0wV/zHWDMcz71Vg55yojGe3kp/kxc4N5MCkm/TaErkF24YXTE1C9TUpEoubx8yRMFt8aDym"
    "GGkEmy8LzxX4j2LpDFjImaanoLya1stG80B60ksKQ9HDdnFyWSHoIQTpyjlBDqIHuCLCuV5CgDpxazBZCRIswrtyhWWO+HzmH/Jp"
    "Ux6f0B0ChF7w53osHa+by0DsmCImvHRCxy790DFZ7Fg96pYoMB5AHb6E6nozBgR10ZkuRzQdTyTfrnMHrz05eYX/RIbC+OW9924e"
    "lx/czq9LryQenWww1Bhf9Ho5GMN+AaVmFppak/b8VkXW55gOp+5HV19cJtlNzBPKJBjNTUuXaTPnkZOF8TFNgsvSY/l6HFpwUiQs"
    "uwJa0cRYxP1LuA/2HiPx5slzGuP3WMD9kNlmDBIVfPAPE8UwEEcPGBT6O/RyJdEmZR0ubX2ueuaDE524GOQr2Lfm10UiieCyeA6R"
    "csSL1c0nCQKOlJViLqgCS1MACWIfwB9+I0evUCF5o1gus55Qq8Mga92aiFuTKwvGiDKRZU65lnhXniofqOw3Ke+rtDnD+NdL0hPB"
    "OGxrWde2+iPSJ14bLYuhwZzVYcss6Z+mzpNX+HWeMIz4/KT43s2Dx48rMYcPELK2ePaKpHkCUcPphnI46kUeDfWv3+LQkluhePWY"
    "fQRkCu9//6MKbSo3Ff5zyH8STzNu3rs5fdS+MbRrA09hpDyd10ZhHBIKfEBocGSDHIKFdaBs28MobttpJ2Gcuw4Y5263u8Dp8YVl"
    "TxCRMqyd8z0jiCEeUJB4jqCcYd85yXUEvTA0qT5HRcgUAJtw+tMMlzPk6qIPpsirUYAqWEAaJCTKr/iGW/4nSGMGT4vHmi4ZE11Y"
    "BSUW+OOvidwCTA7wkxpLVfDR/A3TBPyTg/Sy5GOK/8vTV/t5n/sWY8N+kmxZKGQUNszpSzNxrItYpmV3YlQeD9XSmkZi9SFAzLAe"
    "AKnyh18I0UX+kd1/jIUYCJaZbvX3IkTK3/GY/4PILMHi5vfs5hUg5wfqpf0m032XRdz9xZ8S9lbkrCDcKOaY1eHvZJtJx/G5C0F/"
    "kuoudvR3nZmN0cQqox4mN7jPQnj6cCs6nyAa0Tn9uJE5NTKpxCEbem5LObcUn2kaiamgsOWgbiuZt4kxegkG1QVB6ZTNK7o3dWlw"
    "txCCFJYTsWeg/vN3ZQjJWuQMNSCbRk77QSoVSHgoTot32yHctUq9/Pe3vhzEQqg0OW9sfdC7RlKSrXiRAZBFpMgI7pDkbTNgJ2Nz"
    "xgk8EhnQIESAil5Jem1XbOxUboTYKKMvgeq/DZp3xTSlKcfU4oKcRs7OoZqdyOcdYSdr65MRaYMHWu+5hiEFNOQ3RI/Wvge9mvnC"
    "FjZfmNjv1EU+4HD1WoYOCU0MuR475+0N+3jERvmAVSdRDDGHoN9oPxKXwYf76PSmfQMLjkgRqUzvoopSFx7ZUo3QsJAffC6VDllW"
    "MmBxq8ePPnj1/vdflcvRecds0qIg2LnkX8RLh/8JyYj8NZFQ1hx183mpbsrXc0B0sFM/D9/LZ0pu5nZJOAQ11FYO8Uk/Juz3I5/q"
    "4HkRTm67kASEplxX9OLkIPOeoqnuF4iZ/jBbs1IL6FzURFc0wkSA2atUegqh5g7ijIz+RAQ1nIyKlSmiUGoh34xd+SYdoOGfPWlR"
    "PYgsBeryhxpTIxb0eJspWC5rYwIXS0oPHNgT5NJa7n0oHGdF8IkqOPiedOCLq1yTP6qUEZCKSTL038c2/jlix0qExgLiNEpEwfEs"
    "wIbEvNufZbzjiLGQzNuVtDqdWURe9jYx421ilOGD0bvGTOwaHblrrMSusQrtGitn15jZu8aU3dAyuXmGxdQ6Lrd+fkb8/w2fJknb"
    "uEq2LJVmDA+o+KsW7PwlZHPAcGAwpjwYK7zkgl9yrDo9ElvdTHtHfZ2MsB79E0W9IRRzWJcGJy8RSS20khf4v5OTjxLWFTGq2rQz"
    "JPflk5vokdMeURmEHJXX6gTCREPN979/KFARAJGQoqrMAwonsXm0BwY5qTmd+97MR/SYiJhM1fZgWkC7UcK5eV66dUrA1Yl/a1Le"
    "K88Yl3wDADKvjIIpdpsXpqvZJ5E9aW/TRZwZJZXDExGlQt8PnMG69bnVuqLPDTxCvasuQ3aNcxwhmrNZ90Dt7+sTfel4HbAlLbCj"
    "Y9mCZsKx6Kx9M40qd6sfdnKOVxA90e9xSQk7DCnG+clz5+IbMtyKdyC+pvNNvI4nX7i8xY9hBLs8vVTHCEoAwg1byJMH0WPXViAK"
    "l1Kd33q4UluN1vommX7Oz1TPu0TnoSUiogbvlgQ1+YV5f4wS2/I2j/fWagS6/kR8rPtJxpN053q3RASxlwnvOundV1FCYiucL8it"
    "TYSIiIaP+lZ4KKI5lit5iUwkuMK2m6lJtSDynSIeg78q2BOW/I6xihufylyWRTU7RIg1Z1nHHiB+nRellU5KfzAEjYptbYVa4H2Z"
    "nEHs+vjuXfAGR2YTKXmx0yixOU/GTr9sbzw4Foh7WIZSn+tQ6qk8RGgrOycnEjZxbP/Tj+D3Y5bhROvU8ZdYSo2BHee5AgMfpI3+"
    "SZEWRJHTGnjl8EURi9bZY1qMZ0FywVEy4omSDnh2KuBAgo6CnvpxEhDPJQRD8eIfn6dxoq7B1+z6tFJsg1H3RL/2B9eQlebPrCtC"
    "rn62DrNTF8H0+LZwqs2Is25WIUmVZpfs14txZy1o/nq8s9NViKwpgy/LgKR8QWgg1cjz077VhJgO/deK7c7rr6sYfuPdyoonWBB4"
    "LU82WXHgc3nrtA+5Vxe2UMWJTnVxoSwPsqovemu4jgbSgtFfPxmcmdYu6SdxhegIWtjwpiJ3krvlXPflpC156cxS4opmK2C/zwF6"
    "luQG5xWKpeJwRAo3Pq+Awx+/8G/ClRAtOgk/vYvu7FqNH/+GTaJNzcj+cz0KWITt64cK5ax5l35ooVa/avCPhmhfslzBnsDyh7LS"
    "WDRVdsviyaeSpxMsCW//658JPymsRYIZE/rzG29/7R90clHi/ldEVxSIxKlU7PqsGJtHJBqCT/Jnb7DTzgqaXuNDrJmS2mGiloP6"
    "+uvLtfw40T3qsZjVs0t8T10/VF1PA35NJ2XynXMkW/kKkRsRCcrrSEreQnLyFievLjQqjZ0zItZ3zVOuQfoMtZvA4J+p8ltvMbGR"
    "B9toKiaMa/CACtNs+onOuaOl2QvPLDGxONI3GSzI2erSToMlctVJK2XGfHMWC9knt68XB2cCa9G35Ww3u9B8zS8us5092JJd8rwz"
    "zwT6E3O9PbH0sZ9OuzHHfCqwSBCGZ7WNNJEnAs4HNdkIieLZNjaPIF4ZW+K8RxwlFxHRvRBGOLnpi883BAfE3LwIfhJkuwLEuIo+"
    "dWHkfCsJGSdlTD9hsJZT8+zWZ8ElTIHKtvVRkgzgWj1fakIF5xIESRw/gmqUPwlTivZm3C+jo3XXPotkbwary1TkheJ0QmSrOsdH"
    "GTu0m4vK6oONA9hvWebqcASTFI1w77r0wVbg1su4dYNb9DTuSPQhSiuyslgeT/DyY8oxbbg8CWKgpK4b/ffLtySdUWVrgDpBZtT8"
    "DrdYONx+HcypH1pr5lR0E7rqveQnZE5aMrd+4dvs6nHig1Q0rTTzekloYBRSFJFvhAOXOc2YiOM12CGHePTQ5bCliQGt3upmvztW"
    "av/vIBPzpyp78/nq+vT1+XzJ/15N6M9JiXIuf2KdXuB1cpvO+wMqaPHaSjshGKGnkhHaBqV4gJRE1htYl6YVWG3xb0rZApTHSNCm"
    "Vs4JnGrcuHQh22F7c7JwUB43rvf+Ebyo9ue/0r+FGxbwDU7j8XA860C5j1fEM3eJmJrHpKzsBdn0S5XXZrMJlmyNftaiyxMZMz+a"
    "Ikqen/PsHOqqfVU87VmAPejltQ+8FWk9CAOCWpflR+UWtNiblDI31HL5ispg4G58IIPKBXCKDF5w9ZEk/oRGGhXTc4rcnMyZhE4b"
    "JQgJAuVlCViKIMDDa7LK8oiZB0jgv8pbJ0digAkB9kSOhJsMsgIC7xWjRxklsJChZ3OZjMcpA++VTkSwyc5EEOxfsKTfxWChUC+D"
    "BZ2OirQwVpqz5amffNHBYS1tMu/Eh79HtLaIdOOvigiNHmaHuBbgcOif3KN7M5MGPrkdwszHhR5SuA9sfa/CzrcHix4mCgIutAU5"
    "6HAmzQXW9ivmJFfYziv4l5ZaVKfJNvcUX28fH45Ij/UTWNBcfUQveVR1bMd4WC+Cd4Tsh2EwIm4Jkev65EYvlUcM/VmkAEQYPSbe"
    "sD2drfba6m1KtFE8OTtj8JiyJYdza5SO925COVRuAjlUUDKhid8ENJJHT/aungk1i2Qqj3TiuVLpferHmd4/qMEET2bOx66IMpOm"
    "X6+kdxqOQOiVOOdXHk7CHF4bSmgicCcLqfKKK9LcNI4HSFuAPRD9w39vbB7Qa+HlEeW3o8MdFw+8D72SZF7z3sWiZETOvL1iDrZA"
    "k3zTAw6zxkpTmROkYuQ2o147KFDTq0wew6XOylr0iB59oyDAbtrP72Rm+1SkKOkFRI8miR4Zd8uLdo9+JwZkjEPRJmkc0ApfLVqG"
    "u6cnzHihtrVXQyWRPP0PnxzLbbPjyUeJDhtScVSEs0/+QDHaUDr3tMXV0L7zRAlBhmk8TLbXmU1kja8fQDvj0/3b//FD8WfkTxYm"
    "MFSf5hHpGrI/0iisO2Eh1zP6ISOLsufkR+SPxBKfyWS2EyJPD8+xxBOL2+bb78RLwd93b8h5yRxBh9PEYvO5Ob3xfexYt1dyqxOe"
    "OcozJWcYQfIo3ipTQ31EJyNepcbYri9zJMwfaciFXsfGR38j3+kR9t7ES11KA+ajD97Y4JpyzXrGV3Z4xjOBZ7BMo7L4+PwLyYC7"
    "eC6W8EeQ+rwUojfTCkyCkUmi6GWkRDbAnt/gt2L/u0cy3wasYKNl+x6C3u8NIu+FYHO/MRsPFY/MEpHwfrlGZDZM3pKC0L1tvWF9"
    "PbM3XAJPMF2QWUUCXXAQPDkeLnKQ6McnHi3u2ybw9O+psEahLhA5jzh+btxemC0tOa8oSkfvMZ3lx83mr570DZoDpOLKGHPxjA8t"
    "9wwFDHsMwRO+9+yTT33q2bNn3vtsVCxKbh++rwEfxU99ChoP/fuZBLJEuA+pQBu/n5E+d0mcxvE/NPZ+d5yIOqEjUDlz2yHY0Jke"
    "iLw/sTnN5jfuGjMJWqBEP2zHt3beambUVt7FMUSJcaUPfMwMLqM9aNHoCESrcWUO2MMcT1udYDyAbELKuOVKJPm0Ko+1sQLYnaTM"
    "riniPIzIiu76tK+rpFF61Z31b1y8HHlux1YQ/ViQf7wAgA5kSuQ1hq6/oLR/OPaIpQgkOJ8YmS85Soh7q4Vn8BtLjluFiiSzHwFk"
    "QhGpq34y3F2F0mMM7SryguhXhonYtg4TXaWLnGEfNqWnLBLP+f/19ltvvvOFP3z7r/4rkymSI0IQ2CzhsaF/33PeI+dTaVk4TxXj"
    "AR0ID/3lz3/29pf/qqivIkcorgr7Mol0jEUWKFjVlZO7dEIYxi3eGIBSf/7Xwixsman9DzC9nHgDRpQDv08ftZRea+VVOn0pRo2J"
    "SNiaVqnn4LbkhBN4wY6eoD01QTvETkN5wk9fnD7pYZ6eCSD/AOEA/Sc1xWYj2CjVBYKXnPK/9SXCL8g0DcIlJ//jefdCXJcDTVbM"
    "LCiUrog4/ej51bO2IcWlPRCaew9PBF8swihRl34wgWvUETwi6ePi0Gjcs+Z7mljzOz1BmErrQ82P16bU5lJzHjNECcerzIkVYVeD"
    "zA3wEDYqE605M3TI2QJAmMpYnO36zdL7wKfstj5kPkue3NqwH9HL35Zus8BaHIAg1QriyWRG4sb8Gp6+FmJsbm0nyt/9cwLJ+0OB"
    "QreSRikTa9jCqgymIt6OMkYFLDeUrsZswAgM3KPfSPpK/ynp67OTMU9eMClh9n6CQJWfwLm5KjBL0d+pL/MHGsksAhq8TO6GwFoB"
    "j9Nyvqflay+2R5o2amRxRWEHS23pTUMq95MEB90PBbjZ671I8MUXvwagdsC83k5/oC8lWNEb200V4I1eYB8Viqj8kYuP0LSWJF53"
    "6epchiZB0/s1Kx7jzwmSQh0gVoE3CvQLYekRxZvQ33AjvP0X/wmHFYnqZ+nQ+JnY5/fCH8wi2k/jhXdQnkbEXfjSvpsP5UlI2i9a"
    "n/I7dqczWdr1PiCnrOnSakv+FbNGX5vuUUIcWEHGFJ5Lu88KG89CbDwEXNU7z0hFmJvGOxGpye2eRlTCippAVFrp6gNQvwQ8zKRa"
    "t8zFEzfvfF9jI6WrZLAnfh6rGDjB0IuvsmBUK74K41ijMfn/gMCUrMxTTq+b8nj950k4t/CAX+/6tIZ0hG3Oh54GgZEjbGRATNIZ"
    "phDTsywpw0wpNM7qc04kxIK3t7Z++SQEKR0r1C07LB26jTxu7y3kTL3TorM98VYiiO8Fk6R4GgkfuR/WGzK1WQ+JNGUbHT68DNx3"
    "LeC+PmnNhr62wO7xBxfAvVtoD3RQ5ADQU5SMhM7Lv3MYzsapWai0Givj/ygr8F8y2EJxVFk6OxsdcsXlKDPE0wbxZMD2WRrYGs33"
    "BsBMIjTPirwSAHzymUZI42WsV0TaU3myAM4soMuRMoUIHDblcYIsctp0XO2qQ2DsDkm4HaGMvf56xxYst37f8UDpAINiMsgzjWBM"
    "a1yWvkW/MgFBjqLw+0QplV6ayJsIyCp3JRa4rWfhuiAKZESfFmd3EGZXYj+3xMjef7Aom9GDvIJslMjU/AJxzSua9lcjMj88pLQf"
    "p78ZE7wcW4EMZwZBFXSn978fQueKXPK0NZTE5iLnzL0pcZNw1gZEPVACXxX4UMRGe+/lqWxQ11a2hlBev368CsSH5IqOyAofTObB"
    "EStS5NYGe4gbLJfyZbFJfJeQXbRh/Oidf/zRO3/w9V+gJCQtiwJdBZu0d3vLvdcAKHoIQWKBD35OGd1vIzFuEm0txs58wYdrG0Tz"
    "xGYfWBELgLQnGbUBzkahLDCVzOwCGCXCDLGwSWGO88vlcO9J8Zc//P47/+mPfR7ZiMK/5iWpmcpaZxZxhFI6uFySItDq3YjztFbW"
    "GJYZW60Q3QMpgXaveNKFBAnD/UjZMEZwckPUgIipbB1d4HVOVW9RsLPmy5f90QzKwq++949vf5/NHV/5019866dMzkLfjeE0n3+T"
    "U90hLEuo2PZnLhBL3FLaDKOiygdDnIcC00BdYJPnWQnxQoPJijic8Z/KWin/1iCC4/wX3/qeGsQf2/zdEi8IRUr0ME9f9sSTroY3"
    "MtxJ/ybN/ywwujwedxxd6z3EcL77I3gMWX80W17oD1n0UVQiI7OZf+J5klKZqOT/y//8/L9wtoQvso6m6aiYQQnwKbLqAgz8JZVL"
    "qtSGRDud9UguFMZSFbIc7ANi7d/+8j95KK2U19btmpc/w0r116Nrq12Z4xtLhiGako0B38O6QCd6yemkZ4l2s7Ag4tC2IeHAl22d"
    "kWXLpAbR1OVNW6cRVmnsQdPo3NgcniyisaOcCHgFoiBka5wg6zFQEMjiSkEJL2DnAWKdsIGT2QKuEpp+1aKMhJDHRpVoW0YnhMQe"
    "U3AMtec0tEw2FCElRA2ru1rUYRVw254wCR/AYy8y0pDtIoSPgbT0Gh1nEGlFQOyKotR44yQ6abQJ6I1jOEdn7q35UaR9wUU4ptvA"
    "swytEmtlFJyTEpO4dU/dujkR35xAhvA7WhNAYHYYQz4iEZ8kbByqVgkyl19R1By6PA/IfACezRlxs6LgKHjl8N8Hvg+BHwDJ73Hg"
    "Bl6TBMc1GwE/sRaC0ZocC9LjsI66wuOAi1GXPQ7nJ3CG3lQQrBSTGdvq1QRIkBG9uJTaT1Wp9mO5zPCWtdPHeK0KwOa+uJmh1oRO"
    "//6wn0u5cHDoT2bkke+ZiKc7Y59FI+FEe24ryRYk5NmxlA/rMrfueZ+qWpVmLhw++YbdGxeVsqHyMC6s2pMVZP4t+fxmgVG05dH5"
    "YiTJ94Q/1bPysgVDGmAsbLuRUy+lnDo/vTyFtf8TD9756ud++a//4qZJJ5npne/+F6ZGYVPeV//9Z8KAxYnLCFfPGajBpuJrYxJp"
    "z0Qjvj+aIkfIXpchon9NWR7DTuA8dXWecur4G9bWTMQOrGquBHLutGjKveUW/SpR7JEllCynNhkE6alWNEGCrq94F2wx2uHsOdLq"
    "vMW8hr0BnPyrbI9/mlvfMsdZs0rOKHIMP0wY7ZNzJ8tBj9FPGKxd3sSgPpTap4fYvFSXxD7mdQrW83vyg7p8Q2bcQ470lFmS0VXj"
    "wpfMLPcuyYOlQZipUeMQCa0259LA9A2L3ZUcS+KbXlVWenhBHESr7osuT0kgiSMzFv5nNpd/g5l82oFHvAsTE+98yZIR+yxWts+C"
    "z95xv5g9DIWEnzLVceGs50x3gyDLNU4Hf3i+JBdNRv6omxA1sZdfXm6UGQqsXJXOxvlD9S3/TCujaVsmvUxyQfPI0xBs347xhTMx"
    "QD8TkXvMD5rdxVA/3rA76ryDxl1o2hpKFnkNkNQya9TFXNjd95JwvWR6ZAKJiAo8S76ZMDB+NY2zIdVi8faXvvyr7/wNcYhajnzy"
    "WVHeju9Z6qW9aHmAA04yGbfpkhIxPPTP0gZajHbfp4T69Q53XxhEhSy6y9ivIWmmDyaJ6WwX65bkew2S75UZixZAVPUcYmveJjnJ"
    "SMYrOGDVSZCzfNIhMXJjWU/X7I8GsYDKjZvXEG0DNdqIXkVMe+66lEz2cz9n4e3naEEE2WJayURhQBhTPpTvJ3nn8CD+xjI73S7P"
    "s/R/A7MyhrX5Ina+aYVC7xGZQ6hI42TXDgJhaacvzrvGvb2h/uR0vgi2DNjIpp3SuzMFVNZVsvi8/ea/Ih9ZMVMan3QWF04k6yTX"
    "Wtt6mvCx+ucMwuOpuNZ5FbYhfRy8CCYe1hSskvwfNYjXaYPIZzf+q+x84kdvNlJ/EhlqqfR0b2b7Y24powt14DQjrUoWmor953Ce"
    "F4qyIYXaA23WTuOm7AO8CypEkAcY80Yz4jE5FYO15QXsDrMJkTush1r3WjaJIT/N7LcZzwcff6Ho1aavlLe6MM79iqL/v1w06fDO"
    "HGV368YpTytnrYx9+/k4l/4fTEGxcqZQUruwDyMPPzWZkUVB0iZYsf7ImXmeNHm3hbHkudrpK+/d4I/btz/7FY8TUxIAsguCk2lp"
    "bZEo8h31z6QQjlJhn2zvUbBPNWc3inTGsjWdXrVtbPzDk7WwEZJ/UP55ZicHwUn98PShj4V7mMTCPdyChYNhghoCqE2/qfFBugta"
    "vTLh0rd6J7d/afvtjQ0Vi1WYS+3Z1i9uDT4XsL0uhYnBNraKrNazEhu5h9wTkfI9kl3IB16Bz6vQA6xYTsNX3FxuAXg159Zcy8ya"
    "NvKGEdfyhgeK3tbmU2Ckg/quDZTGGb2WCdHuJWf6VprRHGvefP07fXUODkT04Cp6dLrrp36kP7W1O0bKRmpnxUq+WIEXTI7Xy9rM"
    "PLzLpb+z+s94HNhGfFj3QzJF37vXdREH3cSqHdNoilNyTgtvnkGqG4YRrH3g9jrka4wsKzUWJcrcFdZdfPtfvyozuUsl9HtyD1ZQ"
    "gvUdkLFrB5X68H8JMjalD7kBBWsNij1LCl53WZQ2djFjXYonMVBRiWmfXi05v6ZI1ovkk4CI6zulW5mk8sxEYXC93prqPVWPmYw5"
    "dYWBT0M/xwoB2ZLzhoiehKdrQTRPFD0jc8d/jK8KOFt8jXncJyKnhbOljwgKnIequvjOP3/77c9/5xff+hHpcH/3j7/4b/+gRBON"
    "b3pgKI+/8FPLzioAAkVikoTphUKBl3ZJGWFAt4sukNQn5KRXzMDLTjvjm+XI2fAePLWWfukkeUq+FXr1wJX2XwVb6GjVXos5n52i"
    "xm3+SdGDqNGAZfjhdOJbb9w+wsiQmPNWO+P9bg0DVs4vf/4NhqSp6JB0WtK1nS1e9Uc5k1slZ/BCY5QPF7jKlSdLCOS6IBY+rADL"
    "UiZflH8w83e57oma/tB3FxxoyxAKtrm8Swrm2mxjwFsXE5tD6JvZ3YaQfjmBwYAYVNBznlRCQFJfAsSKwvDUjR4aSf+lk9XwSRdC"
    "FfB/T2iF0v+dbRWvR/k+x6wwAyL3JegA8jx56UndosZ7CcKCOit5L3iJjXRZWEAnSSn1m/WNmLycQEmoC8Jd8ml5HdpYV0i1zyBG"
    "5ot/UiAMCoT0Wamt7/AZ9rBkpM1teeQECdvuU5JiGuUT8wn3GpyeHi7pCfHyAb++sMYcIrs3bWUojKRyrzduhQWZqK0eAZxaM2RC"
    "H7ZxiFMLaJygLfk97JKPsFUCZcj/qjBWBBcnrHTdI4RIny7s0SOq0UOmoEglvpmerCTx5p7Kd6VYLl5//VXRVolpoF7Fk87JXVna"
    "6D/xDmBGjSejle7x7XuJ/DIP5w2eJhhlpuI7ZDPBWKWZBib6PTkG9N55cOHXdhLcy771Y2z/mNzwjxi0JqNVumuN7s7W6RjNbItd"
    "IGmlneMSSea+z5iuL/HfKqbIjdAhl4ZFLyn9ltIxxfkfyJEEhNiPsbXH17FAAvzyv/8PQo4l4n3Iv3GWjJUmkWs1Y5JcRziT15Cx"
    "iv742PJckHGW7DNR3bpVxR7HnylZJHehDAudOZGcrrF9xhViikRVOdWIvhcCPH7RY0FeC5GF2XnpjyLNhuJFmSy1NzH/ubgO5F1/"
    "6cb60g/tH69ZP9C1CRPX8uuLP+2trePmKxU9pQ2YSAoUmeCnz6lBuVd8WLS+5xUlqJN4Aa08/e92py5UqmZ31v6eKiwnLr2xuPDR"
    "G+/Cp///2fxrns23ettSf0gWI53vDgfSJD55YSGwcvGiA1wfrIJ9+DmKxEaCs6F4vLUVEr3QyPFvn2OrzdhVe4ImWlC2xNjbYwk7"
    "NTRuoyno3SIqBYb1TpERdz6b0S0Rbh3n2b1j6yzBBJcpxrzUFMfiDg3Bw1qdJ35vtRiDZ4Z28SUljeS/n5Cpqfgq/h/W8OJF8cwY"
    "UqYlp9aTItGULpMlKPZcttsZh1q9dOsQiVTy/fGVE2xOclA+PDe8VRhX+aE+fPMCcb/PiEq6hCMMeuliT65+PnlKx5+kT/fBZ8Fp"
    "NpqvnntPofBBFhAKMESAmoP+XA5jQOILID1bAn04Oh9Nn2tTk4L+UUwkmjdn4gLPCTWlzjbl8nm5e96+X21Vj6ofOqafkMtg5bhf"
    "fVir1mp8ZdEZIY72fq1ZO6yJMkNO0LI473b26gcHkfr/SrVR4vuCmytUoCUK8HwK3a+L+11OppXRgChQJtJdRAwny9VkQzRl2/cf"
    "Hj5sPWzpC+V6+37rQ62HR9al/fb9Zr3ZbH5EvkAPH6h9f//hg4et561LZShB4nHN/ahePYxqjTqept+by4xBApwsdCDKSN+z0wOV"
    "8qp9v/H8hw4fPhAFF7NzItlE9+sPjhriIiMH7zcePNhviU/BLuL2/ec/fHB4cGiuWH2o7x9ErUP6v0pD9QG8TRxgXahTrDUXq0b0"
    "T6XBA4w5se4s9sT0EBfq+grPELrY6yDpRfAqBri2X2vUmvgtJosqxr+oGKXJUBfN2PKzxMfXHeCf5kbduyMnARUYmG7TRxWX0JcH"
    "Rw8efIQm84RIKp0yZZ4o9FWTV+UscHtpbtDj7lebCMWkSbOgj5osOuwvvCG6ZU5MXnqIZmnjWJnM9/Yb1fl1VG+ur6JGE39iIx0t"
    "yUTZBit7/5j+hY5N5pT0qdybjS8n02W73qSvB4pLIryE4jpYlArqWX3K3eBWo5w17UbLr3IslY1atboeHndB13vO3NXODOgRFbY3"
    "uAOcG23EoRZq+/PrZ2uYXfLpS1D7i9vlNVnd8F+EpsULkLyAJeVy3FnQ7+XxfCbymbaxnXVoxzimyYHElldtwewthqrQbi+ZKxBF"
    "N1b/7u8PeoNWfHAke3d/MBjIGkJT3HAXBp3JaHzTHk2H6MFKFqgsRhvO8dmuYQz1ENDfg3EMolWsM1kUDIcb86o1DJ94S9JXQwND"
    "cwcGBuzEZSZKq8+v1UPPuxv1WUdTWqFlethxByf6tMymiHaPmY2PX0XGwdHgpsxnM54tL4Ovut00/d3HTDlWtAnoHP2Ui2LR6Y8u"
    "l1yYO38gv5PziUJfVa4+es/lbIxYX38dWl+A85CBCZZoZK9AJRmX8asXY/SuFkg1rN+6LfYAl91xE5hqcneQ7+B2z13tpnEcxKNQ"
    "W2oNBhtTN+XM4VXcd9vc2un7B/X+0VHXfYC8aDVF5gk519zvZZVBsnal8ze8b9qQX7BM/Kc8Q616yCuyCb6fOQSskdKvsYGI0hut"
    "btqVBu5SmN2GtwrsEO3as2BwU5NIrIrUqaAmM89i+hc20oVYqG2xSR1jqynLN6umbC7owtVy47QVWBE09Vtm6tM+5g+T7DVycyBb"
    "Z0a37RWOlNVdsU9ciYYRVB+eyygJ22F3I9c2cR+iJJosdyETX6DgApAzZ+kTBiRlh7A+KTaIwBP9vfCYa+qL8RipnWHk5wEWs4sm"
    "VL9zs9REKtRygf9l70HL+NwdbLkPVqvvC30gFtXybAvOvnNofR3v4Xpzpq9QU9+z3tIfkCaK09gBbqWPotja6pUDb3NL2ULNnKG9"
    "kWYVNR/e1ALdfsJuJHEeIa8NJZ442wT2Uacqwn1oIPsbmjR1flGeovXEfu31xWxXdDzSIF+Xl8MO1Cj7hJIPWcHydiN3mgOzUg6S"
    "Dwl/aSWFmnUtDylOr4VnDTdmvGtbjxL6PnomkqBSw4DToNOWE3sLPrx50NepO+ucpBeaKXod8BJzNhkxr8zQbHJIUrWkIKXWLu6X"
    "1d6D/ZH/xsuHtiiVgJNqqi4fyg4nj2Uz2cMHanhE+b/87DZtMWIFeLLN+VKcXeknrClZcWUqf8KFZ/aSkpNv7r5n2fstZpNosbfx"
    "9sTgAIiyq4k4sMT3adefbVjSaJ2k0aYnpykJr5m6l+Q9gJzJlhRYuXfPkXtjw4vHerC6W6gQoewmcGLLc0GKrNb6MlWn1yuvplIU"
    "syoPYBKwTy6eo3JO0u/0fV0v4ao8TNyBUhKpfabSw1jeGIwWy1WZTWIbvSyXYL5B+KnojGkWnOs7igCe9GsdIHlPqWZ4t5VHXur8"
    "4xdoM9c3jt7VcDTd7CKxivoFfsombYWIw9E63FMOyvDeoUdlu+Lm7OKgGWLDQTXY2XabuUWH7DTcpA2PU69yrX1ZLObwu9SdPX3r"
    "y6Qc5GnPV3JantmkT6Phxp3ntH3sIlKmSrZqNJZDJffY45F/ELbJP/55TG/XcAQv3QN5OIS39m5nkdha865LSxxv7jB2rgSLDuD7"
    "rcorIWw06eV80e7dkpb1syabjPFVh4pzngRVBNHe3Ox12PrmuSbiodnW6q08Sv3Wnc4+TCvpEnRgKO2tnF4AClLaLuIe4lS4Aujy"
    "VpU0RaxQ9RMPFGejKgFjXermwwUGAISEO63eiDaIetoxql+7Eqf1Q6wp0d+VI0A5a/ZyAZt8e04wKXxnW1RLfJ5EozlEOPEq4+nF"
    "JkNW7Mc9kEKwVH1JHgb6AOKO/lkWuX3a+9wN7gDkv419+PCcwGRksdgqVKgMppvd1x605OuyOgyq/FheO2LBsDKwHMKiemEJ8pxJ"
    "TC8m1knkedKyTHiNxGo5OjrKVqr87ifMkm4XKsuJVLIa9gYrEp2NvA4a2+r78naLTPwlWynnKQVOlEkbKItx/Pt7ouQ8qpZK5mZZ"
    "eH9YKyjInYVvinfR5eRG0b9clPeVuTiGx62Ms19N7fvdF2faIFVv3W0D2iaaiJ0tZR1wDwq0GZzHO+onjqhv5lyt6T6typtichPj"
    "rznvyU9sGVubQT06pCqbHTT0fYW7qWQeBUapTdo8sEohTCRUzN62VFHeg5NF3e0L5aiLaZuXZWpAgirgj6r8j5Ez7DchgMMmpzVQ"
    "bwGWHoUmcPjk0dRdJT2gsrPNoBFW0LWM11Qy3i52Q9FJbLjdne0gUvOST2j4SlSmdMrPxFGycWSX5VVnvvN4JdVVagan4dVcCH3k"
    "3YcFuHaceBYXghN805mOJuI4WV5BU8rcTgp44aFdHxfdBnChUKk3luGavwEAwGAByMWywA/bVN+nTddVa1/kv+i1X95rVt8HLJlb"
    "kZ66mm2rWRZV5YCD3rdQmW1CvpMcjh9hOG+Z78fNTWebdIFyuyOpVnXaIzmonioIqVLWG7TeLSlaNb9apQgeqkaZGm13pjdXEHpi"
    "VW16vcllE7fMFY2nMZHjuYSd2lg6ddJ+I+WaYX9XR8R+PaD5BLZp4R7P7aLY1dCqZBaoyr2Lm2PhnXitzGnT2nV+M+xc8TnQB5uE"
    "AaeWsl/6vgynmQLbuPKMljjWyf28Sbp8zXYw6PTj8uU8z47CjVUGi9mkvLA2FHFhxwbGfgPjHA1YG4zsxbataY/kKHdrko/fWrMs"
    "qypRE30HvxoE5bvKd6KJThmRXtbLk3U714ZuvYKok2NfLidfAQuvgxzN3RhlSdMS1h1QnOlJAlJFHGOr+JglENc4cn9Q7x01evWj"
    "Y6lflUVEhZC7rE9KDynPCrVKM3zK6FVShq5BuSM3QZnuDufe+Soxxsi5TZUr9fpyS6V2Z7BiK02eYXHEUqViWhJcUnaT5mbr62P/"
    "KlSOkt0ClmopBiow0NTf5KK2Z4h447QZwhrNXuWo6a4M6oxdpXKYqFMr3aac6fJ+5ZDnG2uqADzt9hESOkigdjOtNk4ncvYlvxdv"
    "pNXjhTx8xCadCl0QeKjQ7FYztrqbhjeaUicjcXBtKeWs1PNFPisWa3RKEa/f3SIoDSd9Aa0M4ITUANTStExELiykl9b1lMrXye0g"
    "k+XhwR1n6KGJ4lOm7h9vsj+uOIcgZy76Ut8kY4jt4+OpYru5c0mNtgWPH7DorTN0FmnNqHpuHFWzohzDntim/cV2WQlvTJVLdUHe"
    "gNLsa7oUJXkMtbWvS91BqDbquVFz9m1bjmh4svGsA09hd3bsZ54VWj9zaT1a3BY9n06uIiZ9Uc1UZTPaiLbffF+4oZnb0Ew15L64"
    "1+7TSNr8WGyRy026mzA0DoknmJdr1N+nGkYzxrjOV5hyI5fn2LYF8TLbtqP5fic2aWB6J32eWeA32hHmAP/TV40CF2dbHGlUlFYB"
    "zwrfosvyyWqIDeZ8eJy2TGyhkQQuIVgkRala55aMQu5ZOe8RWrhQOdyuoouidGwHzur9g8BlYKLpEA8Uv63M+rPVMgiXpOHfN/oh"
    "H6oNpWKIbeMcpPn2LsJ2KPsKyAQzdjOJnkcyehARnWX4CVZ58ZzKlprmst7ikU43d2Z7AYPzUr8dJJuztB1YF0LEa9D9c3ezYcIt"
    "rp/F3FFZw60KUqD/WYoVIQ3KRbTC/9/+XKKPJDtk4Vl9yCondMhjfN0dZiwtJmoEWELYCksSbaiO5XMeJhGuMk3F+nxjYQZs13lw"
    "t/MMrU3TFHltbGdMwO8AyLzyXAp7W6p8moE+88wZjqJYT1MUQcu9sW3T+S3SfbLH3EEEugPYSfjp6IHDuuWbbzL2f9/F/ktwj0jk"
    "x8APg5Plf5fpgux+9ybtCOTb57NcCL7BgmUK4wRouSZEMa9kiwzFtwHX/vyzyjECnADhpY0lKNsobjolNJ5JIx2rAehUqtPMdo67"
    "W0wrhLhiRcv+bMJliui81R0NavQOHBVhDZnwB9Od5xANmRew6brd1PgUup5nNOl542JsVMxlHk41MoPC2EWXia+RE12I2hX+oOnH"
    "EFuxIfcsHaQMA+eth9TSBVEzxOVmQN9TVgvqRs8FU0hR7XA/C0LB9RIbbwLfkD7U5I6HgPR0U9qLztoyqzMBwKI/HlBfTBq6nnvO"
    "iE2e4Ni9u0OZmy6Umehn1UhV9Y3dByo0Qql+BPncApPcBhbWHWKVDCRdNY4AV/1iiWCvg1Q5E9V4SYb3fNbr9Dle9aHc7EsGm+su"
    "m41rZFItYOtOV0HFnsG9TB5+VguF3V29En/vY2L7YzOWiQ73x9h685xyR81E9F7IbWMO7f36DmY3eWqKDvVXu766rNc3L5rTyZ1p"
    "B0gxqAQ1G358hSZ7ukCkhluwaG7sXonzU30d3vDc0jQo8jbv3tbXUwX6HiyeYoIIEs0PIzdkWVC8CPNTYkbk3RQbcztuRz2gMB7l"
    "stMKEVtUIQBXAG2cLlDe+QOFgePB9afi24zQXm86gW8UVGeAWM5N0g0TkLRtvcmhG3HlcjdeXcXUID8Y5oreHn2BQrlAS01LvvaZ"
    "qZZiIw3XuRNefRelNxwdQgOU2/5NhUU0w+6L1GmEdTljMdviuKinuy6psQrx+3GLxna0mHGGraNqPxbIa0mDF0B2VzOF5FQ1TXQA"
    "7W4SR7V1Ex4vxFhu+N9lTDA0gECI67jvlDEKX0sKCO7tyoWKT65ZjhQJLKl6ZdebVGHYKcaW2cAG5UQueSqffjRLFxyO5cS1QPWz"
    "BtuF3guBZEvA5J0FsSprl3oP7kNjA7/vJhGAaZyITkG5BNRdsigPVhs7GFIL3uPOHAwY6o+kUAnEpfVBD3aMHUAvANrojKUKMMGS"
    "GseqVd6eE2E9EoPuC1gQBq16BEp1RqNpOltBAH6k/k6Fvwd2zYCuIhrpzZeb4KGsbzOs0gFI7VsdguU4x+Pkvsvf1VYGGqwMUEsL"
    "dkHR90hXf+LcyqxY2jFWTry5gwDvrPGqbmuVNzjFV1pd2VW2tpxs0pFTdf3Q0WqT8wC2VQgrrDZDidCPgC/TMtrVLKNdzfRkVsaw"
    "ZJjfRRkQyWV+QirTh4s1xYAtCuAUTIvO1TsWkQDm/iC2RckzHKUr/CkLlRiXDEqAzwgVIeXYmBphVZB5eUpPoYBbtno9xLN5SXvX"
    "m9UkvBwvXuDAU3OC0mvkM3RaziJZaTsupGCDiBoSRES1C5Vh/85afFOE5RaeFlgoRRLuzmiVGztonTLbghmzZb/S1sCx9GC/oH+T"
    "daDEiwW5MKJEKRESuR4tRyQBZYVcJOIMVRu8e6TtMboQcbIEwIni/jKea1N/eOXoyDPLTE0oUQQ9JEE7Nlqn0TLB+9Vj27UuGXfU"
    "0jlwNTn9mmNCFNFzcpw/Aa1sG7DUYMEyPRgpe4ItFoMNF3IxB5NsNR+n0PaIt2UU1QMikgs53xTDjztz1PSoJ/qvnGCyhIpcqmnx"
    "ud2GSNC9GGFT7hGYD2FFcJBfTrquw5v/B4f3b0zi/qhT2LOwAa0q8S9tBEvTazMS3UA7ptap0vjWw8KzBbpBwDXViIYs1PabViOK"
    "6mmf5ekULidSHzO4nHS4lxcHJc1L5DNkxwDJeKEOMeTB71C91UrvEA1DdodcgFggCrTueOWV/x3Pm0eWFT3yMPLeq1kwjxy4GT9Q"
    "TQ9M3QHP2xKTZTzgLpwz4q9MFnDb4ejJWOY1D1kPOfAQCUJyZHoZ74U8IhkJCrSa3w9v9Zr6wNbWPGumRVjRtAgrqmnKJX3k4Hyp"
    "1kLzhQjH0hxwrVbu+WLhkyInCtcbKVGBuQscrc9SuA3ZALvpyC5U2rgcL6FZo2oJdibbUKtnSNCOF5wljrezqoKok9bpqo6v3Lgn"
    "vQHJ27jTlTsc+ivBwD6IF0vItv3LXtyHoMw7dkH8xjez43XEoltGDmTe+TWOEqDwiHHQkcYiRwZGGyWxsRF7VSLhwIuMZB2JAzlK"
    "nH1JHzkYFMl4OQVpAJ8o90aTOXJpdwi3IdC0kRdnGfm2pSgDHU+Hl3hgbbJMj0ei3uBK+TPoT2p3PHy2qS3mTwJAJb+dhfpXT3Fi"
    "kgw0vqvfZBklIo2DZrNKEsccmdNOeA4FjDtRyvItBktY5GGS1DNFBtRhy6LYJinKH5SOQ1+kWQUTYA5kreBkC3bCJQXc77YOuxYV"
    "TmqHWhk9SuCFZSsZMq31aRKDz01ac+CCMtsv06Bygcs0fGlQuUS7xONGbacgoeoH78uCMuMpKRWtbyFfwExzcQFTsbXMDDpJqVjm"
    "46CRMQGV7F/BtrwVVj3rQvnvlq2g1KfiW6QGKyN0EiG4Kqhf2iLUrdmFfCIrMOb1ZhcMn9xPDRZQ1S2YSYplxCMabMSdwwGQAPb3"
    "56eFplUFDLVmrwlOpGNjCVW9mtpvQuEhgdewH89BG5HTuoliqpZu607PrAAn1usbB+G7fPMwrWpdRFXlPRtzbmdq28ixvzmyiloZ"
    "UWhaRMFh5fMB9Snbb74oC2PikxR/ubEZghAYbMT1ai06bDIpcdIudDcEEb8AQ4gcBlW6yvChgDq7XQnW7SawH8fptkFRYxdUiNZL"
    "bMNlGGForFXGmSX3hPNFp3scVnL1A7Kto4EYFdkv202hSwk4bP+1kxWhdAPQW+bV8pXnYAv4iMEWymlNEEBuEfPc2ewEl00zV1rk"
    "2aX8LEiZobIO/4rb5xwOUEo2NWWlMpOJDq6BqW+pFhweKXRsAeibDKemB+a2RIc1xPGMLC0ajyT9zL4fwv4KfcQExLtYjdMs0erp"
    "EPKHOzk4/NCmnZgUrKcOdieQ0JBRCzyag+FqX1sM+cnw0T1VdLpoBS65XXG8pvJylZc+UVcg3pHAtL29D66w5xlUrhlcLR+1OgiZ"
    "OHI7tXKYFHW26llYACv0zd5J9CQWW1AjwJfm0KbKKc0eK3drUXt35q5CRsHjpxMXPcKnoEZgnaU1ylOw9LSwxG170NSuFRp324Om"
    "K6TQe6bIlNlNUR5iE5F7cHCcEIWtwpfzFBoww1Ypb8uvb51/qG8fkx5Bu1Xs0ppEjmPZYcnWdhrxIRGWOdCOTl0954dX2KsgiR97"
    "lKTNSSG7MuNF7g8OB61Bq9bYNnnTqNqvab3TszXWQO6oTU2E6uypyCNGscS0TVEt5NuIJyH/VxokwRtR/koe+tRb1Ql6/eARjrAX"
    "T47Wj6isosDFC0+xC0HpUoUFFSCfRVlvP8qnB3dIWbYbj5uJ+ALPKFgQspJ1aFcdRJDXsL02LH4qtmM/+4F7wB+NxmQy60EfXzcq"
    "+5X9wuuFj73wUuFFJDiEWIdfw9Vqvmw/+6xVFOnuJ4UPPPsbGFMInVilc5oDAC3+xvJyTtavZWFvb085V4Y3cyTNE+HoJRyj2Nf2"
    "oEqRCVn4xxfIqCE+TQn3sa+h7mT2GrmRY/4EfMuqKL4WFJQ9skqSwlZYFADARfXS5gORpImIhNktavOOytHB5fLqqizAX+VrNIwN"
    "F6gi++pN8Opr7tXlRXzl1+drXm0tHxGKk1equD6OO/xJncL2zHFbNrwM96v4n31VbpiB8liO82FH+I35MkvpKY3Z90JNOvf9homA"
    "IVSJr2c9L62idTdcnW8JQovkE4WbT+mNmPOJW9YZnrgXfmB3fOn1scuHx5Ry7jjX6ZRfIFrXvQpt74ZtJ+7l4WUsZ5g/ALSputfU"
    "Yep+6s6KLJFedTi1Rx33Es1+o66Fb4Q+hX3b/+72Pd6uZM1bmFjEzsAppTacYyqCOAK5s2zOk/oBMjFS1h0z77Fgxv32IY+6XCPl"
    "lYQO1g+ONelE26GgKB0bC0PbMzhQvh7BDFEOmW8rtYNluMhqNKGnqxSa7d5ld9QDove1ERJvVRpRoRrBgBkVaqVjmwujnSDHULeX"
    "cyvrj3WlpEfrcjVCjnXaRisKPrhhLzddvtGQwtsKo388MBA8FczmtPHYnW4rk3JV63j4BeHWjttiH7U89sWXKRU+UKBY8Em3XNu4"
    "KpRbjos0vCLh9hqicCtX4ZZ8eDVX6VqVikP6gDoWwHmwpOHKHRhACB4bD3MBBdBRCW8rQhXz/IziMPIkCnW57DTsWHWG5YONDQtI"
    "vMcBvQbBactESbuxkLUStU+GerZ7nXPqlduKNitaBkbRrHXIRcoGZx1xgWuv2dfE8Za4gnq3FWHvw1sJb9zmTjGsTiOX882djIiq"
    "EY+DYJYOz5YLzqtv0Cubu0FawAQV0/63Ef9pi2va2b7xgZisJJSFkrAJhzTMsWa1L36OdUg//NVHd+p8Jzyj6rLMfkaZfVmmkVGm"
    "Ics0M8o0yZGicOVy4SSQPqzIwNBOWd88WLxokExpqhCvArfQfqVRrbfq8T779FVBAjWFW6MBEDc2jiSmp7V91dMxWVZX+KiReYKt"
    "KOjI6i5MYR2gNs83vjdPleS7smR6KVlCjE+4DN0zpepZxeqiHHTfjGeKu6LkaDqYZRSVt0VZh4fWKTa7UCUy2uKbotx6lPVQcVeU"
    "JMxARlF5m6gRMOeV2pQ+7+fYkrNLHXCp5pZSNPfn11iKKvpBbPwZqxKl9/OV3helcRbmKs6H4fzG6ouIxMjoyg1O5TyF6VRm25jc"
    "uAIsDizJ6Yi6QBSCLEL2hU1q/hFu+FNPyEL/qbONi5k2d+ufIvOHW0CSM+giifv23X3/7r59t+Hfbdh3E092nnvk3z2y7tb9XtXt"
    "XhGy17m7zzggJQszB7OjQdbcABtTlMVmt6wYZadAyakeKiA/GQnmm4SaKir4ArzrtEgpc1thi4oIlBMGlWBICA8MbZ8DF+orLqnp"
    "4t00N2h7826KS6oAb2peCXlNFeFEoE4BvqJuYyvz6vMVdZs2MO++uKQK8LbllZDXUMRmbfIpnUTiVrsEtAChj4HNbg2xwbYfSNGF"
    "b5SSeH5Pyy9F3mVLHbfuJVVn/2biqrxAojmIqo16Tf/aI+ZPMvGtdFJXeduWRo3ubV9Vmrd9Tevd9kWjddtXhc7tCL1SuXaukWpt"
    "X7CUYBKPjQZpQ8qkhYx1uNkigbdyjPqRgiuLX/4nF1fJCBqR2+0ijtSL9kecZxYGMe/SGj12r6xmkTQnRGYeRFqLiDRkIhKDJ0dL"
    "fJdI2fWUVa0sr/u/pR4UScdH2eiyEYmGdMslrDzO0L/1gJPsLSfTdrW9FEZtma8nr6Q3qEqUSE9X37HgqFib5c101bluFz9QPJbm"
    "YpCsdMZQ1cM1bnau8Vr+GkJ527H8Dj2yZeb0WsfSFoSkvuNLafv0W5IHTf5HW4fIDu/Hkzt3T7XhL9yOWH+7Pl2YznStD6IAyUyd"
    "8/i5Ld1h3d9r096mn/69kqbf/G+XNAu/W+9oTMM7rBVz3Lxbw3KXbiSOy6fvjLF37zgati3cfJpxPD1fDbd9lmpWi1vGxGuKs21n"
    "tPZujRNLFPl3Mi1G5K+jhIz8NbQIkr+KEVB2mXUkvuQvL8//HXYyKQ3tUINkpfzFLUnqTpV2XacJ18a7tXf5fpGMLrFrZCNU33bx"
    "BZKFilHxcXw+iwu/+0Lhk5RAGGDTwkuQAq0b+PPRDBCkx6hW+OgnnJ8PPvrb4tJvjRYdGMPFZfx++bLwm7BMjnqigY/Fo8XNrBgt"
    "b5YwPpYvRxF1Ah9tMSK3GOnr7eJH49WHAdhCsx/Db9R60MFcJvSs+j2b4mzvUPsfiV/tfPJSdELcvRxxM6zQRfovNL4QqCMy0QlX"
    "NI+DwBeyz+hkTEtTsnYiOo+utfnaMZnJsKHs458a/6i378dd/NM6FmYvFbEnf9YZOXE4IPeRiEwFL9qgHtN9wDtQOcZv+iVxFffj"
    "Bv6p6gtooN/EP/S0AR5da+GfLv/ALepHo3ksdcL2/eYh/qHWAC5v3z9s4J8efgmgk1VZIhipQd1ddhDdb+43m/xqwHnfrzU7+43O"
    "sTSYoSe9QS8+PJY6Ju4ftKr75FWGVguez3oLfG/HyqqHV6ni3eJjpfSixH7zqEONk4aJ5o4OD6vNY207Q2fiwT43IVXQ9v1OrVmv"
    "0hWo3NSBerPePFYmTaoQ1+P6sdLI2/e7R7Vejd4Zai5GoLffifvHypCHLvXjI+6S0ILxvv16q390LNRu9LB1VOvWj7W5sX2/Nxh0"
    "uIbUy1EmPmwc0Rcigwj1EP905E/RqQb+oS9O5GTiymCASaKv0Czpx81WR11x3lQ7gWsiH7rAQlcj+qdSbZQiBu4UCHnm36JZ1l9Y"
    "HxU6BEu/7iX6ttY0XZXnc3y/uIPP2ZNXAJW3viiX6Q+sD0BX1vBS2INM1zqXfRr46sFRs3kkr8GtcY6B6nVanWpDXiOigfb9+kFz"
    "n8eFLsXXPVoRYtIlF2UfTGfemqRLcklWu9W4VldLstqqdqp9vSRrtVqz1jNLsnaAj1w3S7LWqlfrHbUkca+5v28tyVpcP9yv2Uuy"
    "3tk/aNTlkoz3Maeqakn2Gr1Bv2uWZGvQqfKM4iXZqrYGRwNrSerK1pLU7yKW5H6r2x+05JKsd7utZksvSf7+jf2o1mpEtWoDOLyD"
    "klmfB4N+66ip1qduR65PrnvQRN2jqN5ooS5PILVYD/v9/UFPL9bBwVFc7VqLVSL0DyLsAlGtpqrrlTvodgf1hlq58aCB/5mVK2rv"
    "H0XNFv2f7LdaxYPWYe2wplZx57DVHXTMKua6teZhVEP9+kFV1VZrutfo4s31mq7X+/txbK1prr/fiOrodX2fHl4v2Qu8eRjjK+kF"
    "rruuFrjfd4RW24u91q91qgN7sR/0Gh3+oHqx6+WfudjNgtYzOH1BVxv1WtVZ0JiHncOGvaD1N9ULetDrHHQO3AWtx89a0M04Puwe"
    "ugtav4RZ0Ef7PVNVLuhWE4aNnpY2GDDaJsDosXSTAo2h/t5vV/b1j0a7XmksbXyFi4Oo1yNMu33MYAsG4ZU5OMBAolTjwINKuMWa"
    "VAwEUVZTEjLhlsOsqQF/UWk2RElsRRNOiUt/TvrtI/GnJ2Hw3etxmxKb8d/kXpR5NZVRVLkhhH1SXa7L4PRCw9/tay1daB+F9jna"
    "2C8EB07KPrq1/YODHO03yUfVK3/iEy9tXP8fz0C+99vPv5y4h7ko6n3kYbJef8D33v7Kn/7iWz9N3OYpygV+9b1/fPv7/5AowPOV"
    "C6D621/4eqIAT14u8HuUzcS/TfOY7z5Pszdxm+d06fYDmyCk9Xa4moxh1ezfRPd5uttE3hoGQ/eTWGf4Do89N4IAgZL3J8Fjqsyg"
    "wlkzmZFsja4g8BfqwQjzt5/guhA5tSNOkB6JjDNs4KVUihsHbqqgWJKNL9up5ic5FnGNnUnXy9xNB0PpFojQyigFE2rQtcfCuozF"
    "tyDc+wNqRl5TKGz1k6zVPSADeCjti6/CuiuvWmFey7mbGRI/QY5hgqhxCJCO5SSG4jpOrKBk8AN3BlP43Qa4PDRvgfWO5E7LRfth"
    "e/jrfmiLHRZjeEec1AaWiR+xG23tYZ2lPJ+JOlJiaWUy+B1g5830nIP1ZNLj9Egr8/7+yDAOIZS12uKlyJESJxz2QEdTMt781k5J"
    "nxHWLTooQ7NkHVXQxCQ0dEwCWiKSrdkVUHSiOIXWJlsMBatomTEYHaEi4Eyr4c5Lh5cxSCHdSS006l6D54ypTM2uYfUnOZ1E5bsM"
    "ZqXfmZ57WwvERn2baTIMtF6mDqIlEw6FUfVcAtd0DhVyp8vP6lABiX3VuybzerkXn4Bwk7mXznKSCTFuLEQkxI98srqZxye0kZ9F"
    "1gXEaGEHPkts9Em65Z3XXXIBe2SxNo+J/2CfuZOJXWyasUQEoDgEGV5hHYMi1kyC3lQUiD0iUBF7F9jxnFGhPs/ONnLhBFaL6smB"
    "tW0fWCEPt+NONx7vshuSdOjHd3bmc0s0WA9zxRdDEcgXdd1IsLoHoyHR3rY0rzrJayAPGdCBoEiZ5U+3Z53CVLFQIe7yjZXby6Yf"
    "TonVUVXHKyfW5dBLzMIZ04MhRC4jbO1ANphGTy8aPEpkYKfgGr/9Wgvt+5LQsZ+lgsTC5VUyxrx2wOGviQSVokJGjrJakJQcASKC"
    "Ulb9vlHBnYFPZCQB0Qx/aR1SKSJIuRshOcdFKC+YNGiH5WEHq1JIGZNTejsMK0rBzaheyt7ESon0OSE5wI7NM7ncGPy0EFxmqzuR"
    "SnPlCsGmcmeTsyoVKkgsZlMUWHdWPn2YdU9Tix0dbU9el911RFphnIibVw1Lfd/j+5RkUU55Hi/D0NWwSnTOzzf+bqjvZMRSHocQ"
    "UDQnCYCdpELUwQVMef5MgZE9kr/MIg21kgs2RSCv6jTuwDaGa9FRdX215SjMOEFdyb3hcplWhRGXVr5wKVarjb7N/KlfEWwA881O"
    "yXVUK0duIL2jRPj4Q+thz9ADZRWmkA0vL6eOmLDWhue+wdLleG4FP2qC8UJXlyHnW4h+vakBzlxVLaMSb9Rh6lvdThwCACZ7K7aL"
    "Xfp6nFzhg0EQ8N3pu/U1ChES7TQrqJ5Vb//8uuWvJWa7lSU+yYVxQAzj/vTnIbN6jraCEdzAYyfTOxt+V4XEpurdy2XALCL6ntGE"
    "AV5zH2jsEop0p5/ZhAbIL2OP7zRgpQnr4xbfgmNuiBEYKhRopV2YAU6nwk1yWYTmuGn8CblqZRbhuH+yWlwi6WCa1uzZmJxxUVZo"
    "uRvVGin2w8LOD1dbIuRYcDIs82b/cAbzarTqDROY69CacmLseRsSlQusC3gyi7xVEWYQS2NU508rIJKEJBK97SfzQFumBgr7sx7K"
    "tp/wCcYpDGivrBsVyT8Xc6xV5TMo+b3I/PaNvjtobVao4v4zlYS5yAq9yKih3jVEjlVjcqz73UcxaNM6y0Cidn0vT7p5GjyaGfr7"
    "y9E7NIN3mG/shNUSnP+wLI7muWmzHSW2tTXFgublD243Rjz1pftk+IHsqEiE8u6K4a1tFoNUKSkErZcdJdaCbCmgFlLlmvHEamI2"
    "17RbUppxBkMU2FGAsOtmnsih00acJqoJsTUmzUv2WWweBwPk2Fduvft3fZP+DuKQJfK7yc+2KA7W055y2CqkeYTiEkLGTnedEt8r"
    "uGMX18Thwj/8tSBUfEU5bW32zbCFOrzVl5Lqm90DIn+1+lAYeRYG2zuUtvN0O9NpvNhN9ndySrYClHvJg0OFQN5xhftrzz62xRuI"
    "VJVpXy78+jL2TtTH/LjDZBKVmaNYpWOXlwJimZeCJo1cZgJMmm3A0Sl1XVKvhCmuoT4HO7sCph6YBSvrMuVeK4iHZBKD7ZOMEjWY"
    "BN6ls1YtdWf4OHmaUtVENOsdVN3ScUoMbDLUR3m4gyOXkWQgsdKECWrjpjgOfJZbJ42BmJM0Psvh7Cqc5SAttQKf5CpFr8quUDPi"
    "BRkN2G4UHdXJaKAsDfvVgNbftLX+6m0g+0Cyq1tSFATY0RsyR8COU4tqRfutwNTy5paMx3yaETukx0QHLXvE6s6Ilesyg5Y1ZPU4"
    "VTUJdTCrtSPnnSr9ReeKtwz6hYHRedmkOsF2Ja/jMDEpEdbQjTvmDptC89DxkfBPawOt8gZqXCokytzvDxGvsnm6TIC+Z6Wwo3Sa"
    "YWFImjLmQ8OEX5ekfEwe5ZTJQ8CY76XEQxp5X4YeTunBnbSxdrTtEmiA3jC3wK98F808brV084HKtphi6w5bAaijUrHdZlhwEsuL"
    "rdL4SpX/UTDFJiJaZ7QUkhu1Sekg3RKFhGgix8rFAThWyR1mXkLlHzg6kuyoJ3Tve+ZO0YqdRYJYTha8yBIzapeepnw52TaspLW8"
    "U8pUGSd9XemOnztko5XPWXWTUmbVuutLTGYXF1lNVXfrOYRVlf/XsRUnramixXkob3QeDUY3/lTJs46NKLJYje1Ef7Sxw/o6XYVC"
    "vJM63jrXHu5r40Zi9/Au+Sakx8h0LJJb6nM2U6C3FdC1+BbrUc+NJu+VvPxRqmAwWe9TzFJuVyBGIghE+kcqXqQC85OXPjExR8JZ"
    "KthANwBRwHPcRsR/F0R7CRBYWeVxXSY/79YM3nrPTBiNGiI9u4BMpSOdwtuh7AystNMEJ+S7+1XUc2LkW1lSkmbKaZaEA8piq3Hu"
    "zI5JRIiUo3hn4PYoFc84mOtCq3/9kDvad+9LicvfZPUCFF8iROSb4KsVfDbHoe0gaZKmXFSOm46++ZHSD59utYcMzw7GbcnPB80Y"
    "Se/2AO83ZN+2LS+qjlM2WWBJCFm6Dabo/KedKD9JS/FtT+GnybxOT0Hig1Sjo5OmlQp3zmebjNyZviOM60ziVWerqCRX+JZz8cBL"
    "3Znm8XAXifqGtEQoIpBH1mNzcLg7jpNrVlUn/IIGLjbF9cvpghf0dJI0x2dY2na3v2P1lBy7zGG6XQYnXNDkbbuQVkQZTaloV2Sb"
    "Q5BlhX5vEhRSS2Zvscvhp3/Mi3K92fxmRDlHTFl5KYB/pgpThmmY0kysE9gzV9IIYpcVV3xCF1naa7fvt6tVBjUprLJEUJvoQ6rz"
    "z3qJJBJTar9Px1Bu6cdHlursog2bOR1zPIucb6xdYt7SDkraUlt9Gn+5sHJaTIGXiMAF8hx5hBTk3HqWBT7ngpsDK/ssyEhhhVlT"
    "b97VpUainHNIHaQvtQGiboeR+M/QZlCkCwUIJcuCCtpxMorRbS/hk2fuzUrqFDtc/xyywr6JBBvYFmDJfiI1fEs2XvBTwociMhyU"
    "YSDNg2iJkMgWoKluk7F7xWSRhgWcbySntmXcSD3/HQs0/oKhJHCwYOVwEokUYFW6EkuujF0jAQzLe7a7SvBWBQ9t48URA3VgGdMO"
    "ntJfc0fvjMC1eI8VrVVeixez4L7Ld8UuLR4Y9qGLpBM5h80QinV2+jQNL4eFkyU0kAwgY59shqMrElPVXsyVlUvi6DAzHgf5zOhV"
    "N7uI3FRHeJ3SdpvjMO0Zc76lahVhDJYgc0tWUryVxykcb3TQbvLb+46zmEBJuJkHBHJJY3kcpoETEt4uJkchPuSqIrTsDMFTDAEL"
    "NTv225Kzkudqw5yrt5ULGDuCayMwa21BI9OGGVYJt2mV6EwZTew08y+w7Ps7T+ILjPh4x0l8gQk03XkOX1DwxI4r8+IuU7W3E7J8"
    "fwexMc+n22rXDy2VXnYetd6ct8HkmqbzJTQXUIFyO6b60cNzAbWy3e9hmEW6Tx4NZvnjQ1DZdCPNIBxP8+tciXRk3SmgoF4KGNsG"
    "423nzI7fCw1u2xMDLZIiGF44aI+yDweFEtxz9/LUMD7L3ZLwDqWGffya99O7hoUEMePXuY3zlnUywzZkPujiuuLp13onXBi5tmXh"
    "kBpPJdcGDIE2zHwHcdcOwRY1kW6gX1Ax3PsH7wvAJcx5TGVZy82Ir6bTGTohm3fKaJB0QJGyiLxybNdBIg9LIM4Qh3l23nFOJGef"
    "64SvLN3cdbUMo3HKfOY2MgwzuJlq0U6xYIhaU4hY4fml7laWs9nuovDyqnw53fbSu2z3maPcFLz3LgN9YENqO/AQCTOzUX47eF+E"
    "f61p9aMugdDBGBl6DMey3BFc23RT3rpB/XdBXukuQdTopvA4yxKXU6+EniSiwGC82mq1bmVarHXukwA0WXZC4CrsMGQLZgqPDXgs"
    "3FWWsHhb7zX2AzbSIAmN3czoMpejiG2jpxR2BVTLoINM3KknDnpTYl+0IAzUaWj7SppSLO4qBSkNXYoibH12svo5eVY5bxoXzJBI"
    "ZIGgHimN2VfSZ5Aa5c42Wi/IvcxCcnfaWTuguCxzk/mAVfX5UL0ym3opd+hqgcWWlODaBNZewkfXLOrYsFEPF6UayGOYls52czRz"
    "6/p03d3ODCOuaqTSy3lmqtNHVUueT0r74BLAACxDkj8/2oDmtgNkCYFIQ1tmwUXCPM3VMCaRrL4lk118e7yzIT8xFto12t7kwJw6"
    "nf8PwsUmLJTUWeAphk8FTDLN7OCUPc6IsT9Q4yjbZDU3MR1MgXcfD6Kb7g1SMUmmkEJRZe//do1lfmqDTBxTil1gZ2ttUEdPgIzQ"
    "sG1xsI0gfKBg+Ma5v7/1Xr4McxSOD0qRvH1kF/XCDdmp6cuV6bs7VZJjJB+z2B55JMreQSbX1RLPMa5H7dBrHcgKqYqBmJUE31ZD"
    "Y210PqVK1Q0h7xMkZwcJ3pOENFK4EQrEalAgFj0BsMt+5yYsXdJ9IUD5ERa7eGrd2dYIqGfx8i4KgMJh2PCrVhDz08qGYoVwqS4I"
    "kfu4DVcjYFTTXzPok5+ShsfaAr6KlzmgVytbH3PEXmpWyf8hqTe/lcMB2ItURjt78iRkYX7XqZNA7lkZ4fc59iqg6fngrrsZLDLR"
    "XhaesdpaRj74q7sV39XNjcfyXOtPMSvpmavzPNCp9DnK60w01BaIATegpjuX6J5Ul4Uqk6k92QUtHUpm+RM6VAoM364mxtjjqgsd"
    "Ad0AGuvgQF8nh5y5bl/eiv3iwnfXzgQKMK2i4tUK1b1PuNqNJ6ALpW1gxN0622OaO8WqQA5aUKz53db0cQ6KAfkESJ82aUQ+UU7V"
    "TZfTAnA8UaW7SYY+JHDmO+Gv1DvbcNdWEAJgW4WZhnsyut4Df+YSlLCRFvphS3tfZE32MKtpoMNhDWKAMB2VCZj316pvl+PYDp/X"
    "y5dUypVqDfRcYZIX0BOvlvntSIFBzDVh+DGFVHBgeGwWO+I6LOK6umsPSQnpz9DxxKvc7XC6tdCVac7uVJJIg7hM9Spvqbt1697W"
    "wE7+t2T1tBMhFVIZRoJqa3rY0XpbyTVzW1tRxiLmbd5ZDTndbB56gVTSJKddWpuXSxoEQYXJ6+2cXlMFqTfV7l71YvmyQuk6/VJa"
    "APtOzogkZ8Qy7pmTp6r7xjcKw/0dVWdthgzEF1JzknjQ0yI8IHpwMyEq+U3K8Eji+dQhSgyH5K4vJXqdMEZRSeDbhzlivLoAgNJs"
    "SsS1bDnCde+zzCiCSL9kOqSsCdZOFt7sZYWuCf1MhpCK+S8IR5su8bYttSKOgFda8kl0gcMLdfyhM5qssSd86KJnWFcR/5nmsg+4"
    "VuI1mQaiyspKbr2bRTKV2SExA+K1WSBsVrY/aSZVHGq2B6MFCdbD0bhv08tV+W6lHy9Xd5HZWmIQRAMFs49ZOoK1KdVlaWgIs/nT"
    "PI55GHdgYqEeXmZoHdTk5XhD31IeGpKU0hJ+LBdzcCL04GlPLs6W595kRhk1PK0ghDpJQcPAtZBbYMZQsyCibMbYtbD3bsZoszCm"
    "jEd3EDQEhpc1V7iOKtebHKSCV8vN7sCSTE/5drd2Z9p5d1emvVfXQ3s1nlgAa/BTRJxmi35bdTDuQPgj5turuYHrTQ57OpecLM83"
    "gbDZLbyNYuVQAytiILc3DSN2jTvzZdxWf6TVN8Hjrfwbox9jgaKyuYW9XVLr7o4pHllRlHWCxmhLXFsYq63bgkuU9I0Afd6lHxnh"
    "hVeH1VLz0cIfeD2YrDIiLgI2eTvoQm/m69lFYXk5weUbj112O8Wo57y55UlQASk+rMl3mgpWA4XVcOPFi+dwUOQagiS/61OtVafT"
    "3jTOz34QjhZy2l60EQOUnNKy4arXETJdBXUMz2KWqHY5sQeeJ/JxSgqT0BdJYDy99leTtIQooY8XWHDumJC2iWYj7+rkYjG7okEK"
    "7Hhe0Xk8FcOZHljlVhiO6TgPVpGkrMkKOMp3fQZO+GAVBSkndF/AM+sLH3bDMmHDbJY7YcM2SG+4eWZd2gWbPZt3R8ZWYzAOCZal"
    "WmV/sCiATinoQWbF11CTNAUuihtH3BCeYGdScMnFAkFj9UDmC4sqTgMp/G3qTrkh6iW7o3b0mwV1Eo4aq1g3lXi/duAVzebpT4d1"
    "ZSeDWaBV+zEwUGyyIr4yJ8NUQLOc1mS/k+WMD/jwIFEHo8cZkVwIrlMof0aX6mHpOAwiA6lFqj63Zb/3mdzj9TanUrzeogHtppRp"
    "G4OG3HELu9BvW4HGtd7wWHLnVyWvvuzQc5WLKzmVj+qKxEqV8ghQuMooj/s2TZMpVK6GedAqieQSVHU52QSIjpLl+qtdH5EuxlF7"
    "nWk+gI0oW7lKUQrptofVCbpDcBZ1xoZ3bjC6hruNs5S7UK37yATaqfYO949T1SBrO0wJRtchx8AF8Sar+HNqNhuFmDH9sdr0mCOO"
    "cwiQBFl6VwBk0gVmkQmazHzJFALadSbHq4KOUV4Jp4tHVd1F7n05ZNyrp7KNyjrP9UdrTbGJK2nkahwmS/fJVtNTRRrStrE1blu2"
    "vb9x7alKGRbG2oLNqSbO1FY+VSwv4gss5h5MeQsVubDeeG4qkGnEi8W2xAL75vVYqa0GbZDEyzHq13OJH5xwwqF1tJDw2z1c+4Jc"
    "BE9jmun2dDUU8vzerI/TZ7uDknnBc7kthMvXf7aoXyEQZxi3GXJ62DN23HV2GG50MJt5tsds4sGceMB63Z+KzZzm0gWE/4iIOa7u"
    "+FFFkL/7ryzKJZfKQGDH6OkpD9zf9kBYFfp5u59sR/fUTygiGq3frdXspicXqzw6Pxe01eR9AY/jlBJVcVek2eQ/JRWhzTQIUvFO"
    "d5NqU0gUDRkStoNG0pSiukC36bbdF7HuBHuOI/Zy7rjvbKt0piKSctQxuCTV0+svVNmDAla/7ITjPZQooKpdtNIZr/xsNk6UA/fA"
    "XqVJ9GuAXZcPd5DrLjJWiVD0xGqGZwLfkQuK++3as+WamdGpTWQvRPWIfsYjxOGQ/gAAUJeTeJNgsG4GdNNUylXnUz91ui4BV0av"
    "KEfAVvr2kKg5Xe7oDLPsgRk+UDQL1WvWT7ENiAIZ4dFcYJgfXe5zxOVBWcvB6wPHLtL3JrWP7ftFXs5/NSDCeLwLtYEcqZSKmVwF"
    "U99VmBivwx1s8EmD/pQ8iVPPl2ZvEXVZqgLjMxUMTANEXp4n7qkpgJudxE2h3IhnD8MQId/4LQovNklWOleHyqXJTcGqHvfzYKGy"
    "orkTWQayhj7d0Rb6KNQ9SXbspJebLm1JY8d+O1ktuSX5iGSaxrp8Wm94vvEANFuTLLxLG6MZi+F5mtsjGfPApS/Hm7A32Zyano5y"
    "SFU754s4Trxu4BnJ1E53gyPJif3qrLvJPH2qBl6dJUvfRxYOSm2g6zYldRhntryGPr25axhXWKd3HlSznIHhoC/qYP6Q4vC8phcZ"
    "7paN1WrElf3FOWgvisV1Zuh7K5QPteHlQ7VCObbTafkB2YIR+9o2MtVDkSwpafyur/IhaRbX4Kg7X955I/F88qkPQDBP9w5BOY5j"
    "tuG0N+imBqVWDoLhqE7llOx9aVwjaT4Qt8XKopwfxJkSAGSIMq4F65RYqHVfhM/KuWnbwwJQl3TS9msBoLf9OjvyWJoFZz5IM8QL"
    "ZT0r03GiypFHPseUPrZ1pELNaSL3bp2SOl02BO/l0ok9ELcpkcb5OTOjOp8uMY/SHJAyd9LGOxjuqH9kSBUqR9N4F3J+XUdn4/21"
    "xSvaeawSkDZ5kjecTtVTp0bAY+2b7Xm3XyCYzz/wd9elktmNuWVKBfhr0H92Tiaxb16WulTIhx6TFZ4GLaSaMJaX5o7h3KqFBWVZ"
    "o4b0AmwcWO2nASjcIpRjIcyIpMs8HaDCbgrxXSH3q13ARiG1ZV5K86EWk/QcFNdMxJWCoKwmocihT0NNEIrSAUwebyWutw3MuhHe"
    "yn2NTd9lK0FQuzVF+IXSWKXgqN62f2/LxmLtounHINzREhdhARAa9QSu3Q43CcaD5/eiq0hqfjgiI1ZxFg5QU50trhcAboV3Lmdr"
    "CqO+/bmAxirpRKWqRHaMIJfZCYmZEZOzb/VsF7CwqpITHSz7vNwmo0qeEi9Tr6qNYYrMD2J8xIoPY4h1qSU4wVI2I1mCEkVbzcKF"
    "Zv1aXozmaUuKiwzyY4pljUlKd4aj5SqsFHuTiApaqnczpHrXWsE8HotrN4Q187B0RF1zluSWlY1am8MPK3v2nCWrWnQ19ZZdxvYN"
    "y2s7M22ztMl+48X66UwMwkdRNQ3uSmnteUt2lIuq9ruw2pXcD2XUrCnnL8VUeIWsAHPQTruN2Aa3QWUcI0HLeo8xrwQd7nJQXQ+9"
    "aJedZUe77aeUtUwzRt462FneslrZTRzKhwhVT8DqcALQQtUTKuwtIUgxdy/yZoBzwIPV41z5qz5zOVrN1jkwNyp3tZ0Bs7qVm35X"
    "Fv9GiMVf9HGHzaVeTZD4syS5mgGm7L8r79TMuyVKsvwZymdePiDAj/EUMhTIygzqAu5aOVXYge8LCUQwejndaVU3XHCQybEZRpIc"
    "u3QJPBA2f5oYUUPxuUIIeKXWCmd8wM2NlbuimjpaUYvSZ6aGxw77i5TEtKlVuqkM5RlVfDaHZKrhHWJ6PZaHxOmeVk9m3tm9oqYK"
    "23GoRJC9FVJP+29aYYG8cyB2nEO1NzjHNr3cOIdswcCJACYY2Fi7UAZb1YjKNWipE0GPA8qSYf+JMC+ceUwfy1U854jINEeNm5F5"
    "tyMqqDF1RfI1+VzCqdkhO678YTPHqJAeqpmgmUzbMMOJRfKwBCpSjqTIEQKfpefESc8PRK8RVP4CWOk+smWNxssKx7t6oAv73h1D"
    "fIQUIFJbe6Sxif6P6SXPGCEZpd6k63PfnGlTAKQNS7BVFf+vG/W62BYgnFHIPh+i2CddR4CP6EBFhzobzMV4FZQvU3oj6qfczGiW"
    "3d4k9ESc6yQS1M0RpciEiiboJRHdzAhpEexCIhl/LDQw6uC/kKzixajXxt3LcWdBv4EwGBLFTNACoydjQMIV9YIkQHRDwpsiwIRA"
    "XbZjxlhJV2unOa6qNMdSgFAsmEI3kcZdX9+umszICWOpyGQ77nTx8iGJ0cl060RXCnh6TcLw6PC0kKvm1TdWBtxDcbO/AK5ygscA"
    "VDAkBwG5CfzBSxZK7NdHQcRUrd4QkCk0QVzA5+wHS/00dv/og9yGmqzWJQoLsxWEu2YcjpoZr1ttyNfdhMNf6QTUyUzPhzMKr19a"
    "vzZgQR11R2OSaqSF34hEMmEY2+KT+7mMn9T9PEDYga9McBag5aKXh6VU47Rsh62oTvvKVe6cm2kNpIEhvFJyDtjJEJHJaHixg1Pa"
    "X2+2dTxISqSeUdkxm5CsNd0VdSTqFUYTZfQ4tBx0/Pes+yo+T3kwgpsMr9MZTZ1whMFgEGAytMZs2lm6+PyDpoXPx102hSpJQoAg"
    "bGCEheTITHl2qBsjm6CNw3cytnX6kDpcGf42UQB40G1C/st7QsC3U9vNUqstEUQa71WOGm6NJaSymF9wu1JRTzxP1MbJOs3R23Iz"
    "0V0a3OVMPNvvas0K5QIrWwsKDbIY+KXqlaYp547jcjia4ORz27ZUJPH9nTbNXXEzkWmvPLNftEa1ww+HQlhe3e3R9SP/0awwlnPr"
    "fSQMlwrqgx+iLbmPBDPXCnFDSub9y0W5VpI/lPZZimy5LLuk4UjMLCbfwikke9nGGQjiRT8CLzmTD5nZ87yQs5pOJkvSUkS67J2H"
    "I99LMiOk6FWg960DHXJlJXsUe4PVbD3RbAGWkqGsKgKPTH2KG3Kq76dUtyaXqJNj/dLOaKYV9R846znIy8tMUV6QIIWIL1Kk75gd"
    "5zO7g2a7ydFJLcH79WnD2T5G5i3KM0gAI+aBKIgM89oEYxld5CJLbXg5X2C/Un0bLK86c//TARif49NJFZunqtKzS3ebBQgPNbFC"
    "5ekz+6XMLqWOdFr2UVYDEqSosrxIVKxqJdMWJ7PYpFo2fQ45eZCPpkOoLqtjqZeW4zWaXkrlxE2RWp5Z79lIe0+WPp0OSxnUfQll"
    "0IM4RklhAwOAyxV6sx3eebsRgbR5K/GeOh2R/RXJ9/wXMsn4qC/kwXuXe5NIsKv7U8vuDxMGR5I4OOIMRzzXKc1RSWdioDPw3mgy"
    "n4GnD1Z0b4f8/T3R/jyqlkrJlcw7iLJyhxh6s+a8k3SJZbuq1REn01J5JXItWS2Mpv7rOsy2CZXTud3uxgPBQbbbKhG5nmC3wvdC"
    "PUSY9uNzmxM0AmNoZ69+cBCp/4cBueSyhlrbqBCN8G6tRB6p0GLbYo/1Xu4p+11tuv3m6MT1Zstnrgc+8/JqBN0ClpEFehSZn0Mi"
    "st2pPbn3RxlyQrADILINbB6speNftMtskt9fBpUrlwgrGjxL86YHKHkuC5l9STosao3dloyY8ME92OyTqXZL+1VTWMjrYqQqw/+3"
    "sSvqQRAEwu/9CufW1sMVy7ae1D/Seqihq5bVVB5a6793BwoXYvnEEFBkHN/HdyceGqpmlY/BWdz2G/ERVxyzYk/0cyWhR+1IKevO"
    "0yxk1taq2L98BbDXSdCpUxY1xV5IhaEX6JHUnYxMHlUTx8xgGj+CnuiAYRUQgHWwlAXbaztGfd/gu7ugb9Fn2M5uSC0wlNwaPiEj"
    "Hx/LjUbdcD+ZOgRpb+c+YLMB/uEEaLuHqVZMM9e85Jr0TQ7Q4EEkhNetb9GMYYTHh7QxbpI5H7RxQmQbsw6uto1bjZeo6BK0lupm"
    "RCjS+ptFAhdVPbq/Rb1Tof1j+SwVRFcwPd7lExMMBInOMotpCsV5KjBPlbpScWqraz77AJtnlSE="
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
    n.onclick=e=>{e.preventDefault();window.focus();showLog();n.close()};return;
  }
  items.forEach(i=>{const x=i.x;
    const n=new Notification((x.while_stopped?"[停止中の変更] ":"")+(i.kind==="inc"?"受信中: ":"")+(x.repl?"【差し替え"+x.repl+"回目】":"")+nfc(x.title),{body:bodyOf(x),tag:i.tag,renotify:i.re,requireInteraction:!!S.ui.sticky,silent:!!S.ui.sound||!i.sound});
    n.onclick=e=>{e.preventDefault();window.focus();if(x.group!=null){selectGroup(x.root,x.group);if(S.ui.click==="both"&&S.ui.os_open)openOS(x.root,x.group)}else showLog();n.close()};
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
  if("Notification" in window&&Notification.permission==="granted"){const n=new Notification("PADDOCK SCOUT テスト通知",{body:"この通知が見えていれば設定OKです",tag:"sw-test",silent:!!S.ui.sound});n.onclick=()=>{window.focus();n.close()}}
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
