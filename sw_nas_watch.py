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
    "ynAXEPCVudib+1dbm/xx+emtf0XtImgBB1lAgTkAWkCtoIC8K/FlRkTnC7WekpAxkyCX5TmRiyRdPeFsUWPhz+GApbppUgI385YG"
    "mKVhE3b5WGFEJJQafWYmMzlHYkoygnl5p9eKus3tXutxxrxH0G8djYbEvkchJeSNMbMP6IAiF6XrpCMZNjavpf77cCUP/Rc9/z3k"
    "y+huTfzbQ+R3hmaZPdKvHN6Ci/rbdKTF3aDxIPN3RqS9IRKJFNFQPQxJWK3U1xaWFuoVX/Bx0FOAyYfW4R7mo1ERZ2Qv2a9AE4Vm"
    "WVXcHi6YX7o63JWXpRXeHi6U3NZFBd6lXUoiYJKmJIUu5VaS7G0Y38bC7WvsSfsAYJxTCjwMaKEVC9guPfataRXyw3xlyJfAq0io"
    "yVJ9U2k23PuSxxMQz+JeNw8Y+jCARmIqmijNtT3JVw555h2u3xjPiF+zfHtIxrOzj/rTVs5tVqmVPTo+fn9caMTwRkLNBmzUc7ej"
    "5TdxqOpxkiWcYQIbKzsu+ibckKA7g30GhZ64y3ie/Cfmd+tLS2u7a8Awm19E8vAaUAwqE+uM3t5+eP3y1Ufb164/eXT//p2N7Zt3"
    "7l+5fGf71v37t7e31ysjeXBn8CE+tSgTkCyiozMcEucI+K+M4NUHJIINucUiNAZsBIrFZEeoIgs84k5wQ4WKTN4nbcvG9asPrz/a"
    "fvveo+sP713Gp67d3753/9H2443r2/cfbj+7/3j76dt37mxfub594+2H16+1gn4TL4rEzQ8oFUdUejIsnqodWyzVji1K7Rj1D3x9"
    "7OUDy2s1E1gu1XHSMXNiGsUyjtskWWFQqPDiRQ1XCSqXIok5dC+PBtpNe8aoIoyYhHOim90VoG6sycTLNVJx5NWudtpI8nnIP6d3"
    "iipZ+y1SzRRLMIoic7N1l5vN6CfriwSvGv8cvCopbXs06DyUtL+u3b/LGtc8yzEtmtnOGaphnbRcm9c8SqlcdFVhbkkTUom3e9sg"
    "3ZLWGK24z/YxMo7gjPMWPsRZVUWCGM83OARrFERj+HqiRuyHOZUeQU3GvY8A7LFxGHdbJUSN8bG4mORby6IlZiBLnr5++0aWJy1h"
    "5lRZWMOq2rJVvFxb8RSUrgazzVRVPaHTJ0RUTl1FCz2khZ7QQrfxb2F+PWWRR7zIs1MXOYktxUWevWGRE/TPlEXOcqkcJph/pOaT"
    "xTZWK5Ytc4J35JTchAK8nipmLQCzBm+HzWALYwDpCiReknHK3oq+bw95oGhTvskaopSfbyq3CRMvaNqbygkcGXaItnxT9kO1GQvK"
    "ri+7zOpqmUntlXZfuZyV7fQZVogUVpt3uqTcrrpSlmqBbAYaYT0sl7VFUaPVInmZMujBECtaL1fpDrMkMs/FkPhZ+6kYtg3hOwLC"
    "k5gPuEMpQbapu1n5YBqyRxqdfORKjoqZuANnGsSniECLOZAca+uNTISFcD4Qce8zZ+MpLoGn0LGMpxeF1jro7l27en2mkGD4jC9W"
    "3x4oVJ4yte+E2u4/6pH9k7iU1vviaMj6LXPTvzHwn41aWb95Y9B6NrIOdNy2aSPh+Qyzc4OuwlffeLp95f79R8fHR1myB3MZ6Nse"
    "njQqB9Siik9hD7g58Z93W8wTtC5BTJth0o8PPw2z59XK9jaSfoEp9j8atJ53qwM4+lJlnCspS+QtqpYPy8cP72wEnbT7/EEn7ewj"
    "t2PS5R2NBGZ016NQ02qFilcAiSEbgiEAkSaP0wrlG+tAHKUp4hvgL4OBOOyyRLd82Jcfpi5wU562HqVOBWBX5S1ThX8Ytp62Kw8u"
    "X7t2/+rtczcvP7peafQDc2cDf+/gnrlx9f7jR5DI+vTeT370x5/9+38Qb3z2+9/+yT//W5TEOrh27v69O88qzc4Qp+M5vTA/Equ7"
    "dTQRU5+Rj6cx7RwJQyyytM0ztmtl0jjaD7LnCSbowf0NfPU5jOTYD42jCluPoBYlTgLfJLTZUAzs+Q+H1LHKe/MbT+cf0cxUGh8N"
    "Jv5O0jts5ER4UE4m890s4kzM+8M2zdnlHSwz+kKaRMTsy33b5FThcJjqYz9TpBtfeHKVAVaW0y0O23KxQWh4JFwTqlUsJCR1omqr"
    "dNLtA8itZitFOgedMDsX9dkKp1UjXYAMpqoOACtMcuPJ5WM1lshDw7XsBry7SKsD+RBDfDQRn5LPswUaoaoOBqfDnXmbEdGo5doS"
    "KSYCYbppVXhtVyTN0os3DchKVxX8oKBkFXGvIjQXOKv35EumiKwWy/zWo0cPzlXm1Hc1AUwnoi/XwX3FXRw2jx++rY8ffwcs2aUj"
    "a9g2eCarQRvZ7zxwlul+J4LSsFq5d+OqSu+bL4th9DuwSvQV2C1nBJYjSB2MNrD4cPrSznw7C/arleFBfLBQmQssS6c828WCAos8"
    "DDTcmDaL4UND+yNO5cN85X5hbeoZsi0Z75Xy15WKXIVxa7NyBav/Nv1zl/65Sf88ulLZ4tVAWI3w0xN4w+kl+IMtLrNFUDJAQPD2"
    "0vN824eJRXa4mrXh453cCMcBlE/r9Rr5pHoNOaRgwuYqmE0y0Mj524lpqvSQY4RIkYvVv+hXalgiBk9tqM4BajstlWuUjCr4Sj1Y"
    "0sO9Q6msMBu3wBkh4Apfa1Tm1M27AGzDsZ6/vUFieI9uW8b44JSPUfYFeUf1Gs4HCf2W/eAQ99wtSrsomgFy8RxK5fpc5TyGghEE"
    "qHIeGm/ujF0wbd3v2m3lFC77nXG15lOtWOoHVe88mj1vFmW8vlprc8HdKCGEU3zkiz//xme/9Xto4vrSas19eh6g6HOVz77+NVlg"
    "bXU5X4LeQZnPv/P6Z9/6JhdzHvMb9Pzb/5kemrZfYceSwG619SIhFjj9krfF5zAN9s1fo5vUVFq1v7Za01PTjtUQZnohZmZcQUXF"
    "N26OWkx+5VBi40Nb2KoKKwpu00agjYFsNM1wHTIqBIBgU1S4sAvch6sIzbkKSlTN5kJvq6XWPH5M9MhX6zXsGMgedZLw6Vfd+bVo"
    "fl1cXsGl+bVatx5dqMPyRKgPEw+0dRjxirzbGZj98iKyl4VD/+T+HjK6edXo9OXppUgXnwWEUeCQy9uGXuLZRNM58gJG6lLYS85v"
    "fvrv/vv8p3/yzU+/+Zfzn37zx1vn+5iTSzdHwFQ3ahr+2Uip8TgfPwouLQagL/jBZ1lV3KfmkQI/k3MU9rmjYJWjhas4coldqVY+"
    "7FT8oxhKH8iYDci+w4Bds16SxbhCbE4F/P7TTDFqYZ9hOKCtqPIg+S841gPn+g5+re/gR3seqTrx4xL/IBJmBjaK3bM0YMsyWLPz"
    "FRGGaH421ZqhvELRuljlUCsojb+vpElMCen+FX/wFK44mxHgtPCPJ4x0cpxDPeCKDKsq5Ai9DImeUtutdkhlxrlPP/6nczZNfTu2"
    "18jmwsKChGTF7a2FITEhVbH603n2LNrc0l0S2PkaBAwRutzPVBwY0Vx93TLNb+L3FilJ0KE5HBzoLRlaSEzlmNh2jMUA+vAnf/zF"
    "d/8GNIZ/nXz8PToqIvOAxhc1mTEQ/Tr5+FXFIohJf/oE6XMZ1GagOleNtA1mHhi9cRsnD3SxIMZOGEffQN7LAxIOCHpOAzWnsZ7T"
    "TCBFE3Y9WczwR6uxcL1ZU3dx1ZZ31tVvLMB6A+uA7i8M2XOBAF/sX5bYLBuvPm3hIQ4tTVPceRn2actgj4WDnaSTQtMredBwiHNw"
    "lAbS2apdUnbhAP4UwSM8JTxLWimwH+yHYGh4k2rKCdca5B4kFawUuK4LD62qsTpRZkm2LLUoeaRIgzxIJJZQZZe4h4p+kAw6XfKv"
    "xaz4umZi0il1BGRyYdtnyHNhuaoKCkeqKZk/Wr8WjIMuAR5BOV+tdJPBYcVAHUlXAfKXa4PrbYD2GJ5VlIXiQO6zh60qtktAch+U"
    "m+QAVb2SQELtxHq3Ybl2+63zv15tN77aO6r7S5PN7a/Of3W4sDWHKLN2o9c5/OrwK5vz2wtbbVxUudDixDvWV7iLIxMr//iLv/or"
    "u4h+0HYLf+/rxVJcYpl/0bc++x//sJUrRLfx6lbx3bZ3PjTk4kOHXAjaiZDSPo+qPEdm3OxLakWQGN3IsLDNKfHr+UE5T9IosAZC"
    "gkFMCSUwlmudX5S7Sp+l2WZ9C6IutPz079IWGM+4NVfN38Y8bi7Twx779u435ui336O/K1sTPF3dYmlNPD+k+6tbPpe7IMutbeEA"
    "URLHixHJSXpQXmbOoIw24YPQ2xLpmmdjDo0hs20/TUaDId0ZqlvDHkJt6A5idbLnfIuvPBPJKSmYxR5VZaFj+CyQAznnGxaVHx9v"
    "bnlM1watSwNSZHuFpUkWJ7g9VuXXi6+AKYXWQm0gMPmK3A1A7gbrAG6K1nFhTqt9DeNNJcW9/jnyr1ElDlt9iwJvDraah0pFvM/Y"
    "3odqU401G7PPPAEVoL/ryAcyO0vn0/4W+denh9W+JjeHLazLvgEInp0dM+NwSNoWH3ns++oHjnhwoRg0lDlcoBVm8SxfHWIdLlS9"
    "f/nR1//lR7/1Lz/653/50f/c/OrWySf/7ON8+fy738MO+eLVX37+d//w+fd+8LN//Qeffe/72CDE29CqFYtzvbU28URDx4K+gVW3"
    "Wix8hFn5PVB9Du1DVQ4yjy9lQsUQheKYHChWmCKTxdcutRbbIXZGA5EMHfeuPiMaIc9kl0gheXmt1wj7XG4lOYADNYPYBLQUxq1L"
    "Y3vCOvjGllwS+9RA8kG43qFEqJiE8ewsxn9Mid7n5sgPqbV/CR/Z/8riJcZl/CiQHYWrLlZ+Q61Wfyh+8Tr0eU035Nr2e1Ej8l9G"
    "jQRMYKPjD3uNrn8HHulqjtUua/X8njnrHgTuuc87ExtE8r6xzRGxMudldImcgNJNugS5gJKPLA5gPGkYOuB6Njtbeg/hd0etWwoo"
    "V4w0mRt6pqaeqEnk6SY9z7BHk+gOeYfWLM0dXKfYYtHh9SkZmyN4R4wCDAFOCBoDxBCE8lChpuP3bXLul5Nc80EHrMdkzW+km6nm"
    "aLYs/92Hg7OPEYsFYpAUSbKGSi7HiHsvnCl56MRX23RNa7OmFTab4j0rsHVkU86gzceLHc9wDrIbk2VCoaK/C4fgzpQwzgrRGyj9"
    "jOUFD7L58pwst/+Veq2mfvRwjkjLK+qLGxfV/zXqwUW5OD8MlXQAGQkpwbx5CI709/iYmzmPf2P8eCq0NIb87zhqiYA3QyBOwhiR"
    "vaIJOjuUpug5BcI51W5WHNhKAj4fuBfqkeg85d20BkVeqTLWsMgO3h2QXEDu2mYI/cAtO1eZZ5E4cFrg3hZf92zFTGobkDKTZ0qd"
    "/bzG9DLAaiEiNIPl22vP1Bpy16ID3Hp1Ehi1OtuOqztDwoGWRkeYwqTcnXYOPtA8C3iqRnWzNr+y9dWedwxlRLU9A30E3Re327gP"
    "PUbba3sf+KO+XQmzQb8BkePkkx99+vVvfPrxNz/9+A+35nD7A78npM6HQf/6eFC1v9xen0GVH8xlnblRH/8iZOAMZQFJC75Q3kDL"
    "6mjv8SJaCG5Ft396g6a9gd7i3/P+c6688evH4KyGW9704i0qgENv6/gt77yZ0OdZIdrH4uUk4yd0CDKek3AWTAlsJRGdoo/oXmsu"
    "oTQpLvlsz3UaXXWrK291DcXorbdI5TggbVXvK6u1uYEIpRIY6D3NdnpICclsn09cn89MH2FvVZnRIy7PJ5bOCihuDeyX5+hdqv/c"
    "HFcQ0Z0lfWd5y3px99SvGlQQeVafY6BQQ1JJHEQtz2UtCCyZneWP/toK5yI9KrRGQoFopAvLz6AaqcGL1jmbZCSj14+GiHvB+aGF"
    "lf2MNr+jQmOdntCAkbYMqZ0iKhNcarm6QVlSaPYqc1y4Tf+wRhA1VACSIa7NCup3y9SnpDe1NJvUR1epOefqY/FlWl+SI9QSncmE"
    "JrkQjgjSa404Ich5kt7zdSPYTKB/aIs/uCN85ARnBBmeCg3b1S70EJWI4AXRLbKekvMOmYmrcuG2s/VOQxafq6/VvHa3VYmA/Vpp"
    "4KIH0wMLrWCkQo6xPYII0/Xp8MYLPiRV8DKQMRuqurzWkzJvVzvzhEvIuwoW9TBqmEdcDyEGDbpZw2ymS6L9WhOBo8+3JYZsngt4"
    "dCaeR/3il/wI28KVaPNoyGtA+Uq3WeqlgHtwZvt72z24C7Yr9K+6gS63RcfFjX6StSv4h36CbQqGl2pk4MYTWBJftsme+FK9i6jV"
    "LkqLvzTiPH77fc2NboriPlfoy/FV5bHF91jVpZfZo6F1zOz3GTuXjmyyG+qO4OBh5M9C2+QlPiWv6HPqkj8JC+C4P/2L/Blqqfwi"
    "N7f864XvoOqDUAy9ZDbj1iUc73LMIbB06emMngVUtEe+FP7LLuxTcD6UBtbPfv9bn/2vb3/+w6+TJ2z3ZUPaWnHj5NWPK75sR6Ny"
    "8vrvTz75Q5wsP/nhX1d8GvlG5fPv/YW0zPo9vvHFd/7pp3/6gy/+2+uf/NPXcA+fRaEf/eHP/vR38ZmT17/9kx/+zsmrb+AJD49q"
    "whff/QeYxV9GMC/96tLaTm93DZP2q50Lazu7HbpaWu4tXbxIV7s7O7uLy3y1fGFxZ1Xcu7i41KWrxV5veWeXrtbqa11Ry+7aBcRc"
    "cn1LwerSSgUqUoCn4uBByMfwXL8vpiYdkVt2VQYrbVgx2zes690kgokY6h1yXhIlr99pdQJhZ4cmqSJTx/GzJ9fvPb6unzKDXhGG"
    "fK73/p0795+2nh4fw8A9g+xKshy+ESUHFX9GRVK/DIMDUwt+oJIoHGYVMhlVWM1Wacu/DfFEhVpHh4/1m/yrQp7X5uk95+k96ykp"
    "ck3H8AMfJSlBtf6FHoEdc3nt8jN7PMCeOeOBHl9rWd2Evu5oosbq6n3z4stuElnPoqR/H+SFU1YwIg94I5EETmH5dCI7ZD9BLM9d"
    "+CyoZvGNjeCFilnHhMeE16SwfobPIRsNFQ0Rtx/CWYGsOWKSb19/ql7eUdFysm2o+u2eeki/4NGlcQJwDvcOdUO5LHnswHNHv4Gj"
    "4HFM5dQdMf9okYNCgPhTBS80GDxRbjuygy9GYaa/onx61AdyHQOOzbCbwj8XzhGXqrIIq1QoNJPORHVPgzOreRgiqW2LitjfmQRA"
    "glf7Rt6bm1Pf1gcuPhZzjk9BCPe4Uf2+Of/jwAR7XF4YASEU3gjXx8K/iezaQXXPNN7f49aAoE/oRH5nBB2DCT0nMQA4kzD4He2Z"
    "5UAvqaWAFu4tiJb7jiPEOyOAeo5a5V4Wdm3k3SNrmFDciujXM3LsvLS3sNFeSLFQhAM5dx66B06pCzcTHkNQdRSbncU/C0ScxV/g"
    "KbA3NSDCMi72HMPSls960D4NFbVnyq9KN0gfpLp/D+mFtUESr6rThqsi1Tg3ba5yTKwZ/WTKRHK219gTRMuKAcxZrqjy5hShTYL8"
    "3N+tom5PhZxmWueQmpTH0vVWphwmOoZzb0YVTed0ol1dfcRdwWvPWZKNdMMRAcmIj7JfnrLhzrEVy/KtMq/wIy15PAusIzlsP6SM"
    "cLEwx5vmNGyWHEqK3GMzYG8PrdFXOy8W42a4/Iy4fFomNLW8UjCFnkxQOBvrIYudIfV4OMOeJyxKctypqszW51IMEKtyj9TQPaAY"
    "VnGPhOYmR3jTnkeMT6Emo+UteV/oeguVSGGDtJiBtAJ+GNqjktrc/Z48KSyVB5gpoWig8aPIeKn8yrugZKQFQ3GhaSL9kXaQR+Kz"
    "zLh+MTebEqJGtTqnFUB3B6SyeFSrNfh/FW/ePKP3nWceOSEEKyIs71LNDIfUL4Sar0tYN6cXEXR4yULMSySeS0W+Iu2sHulM7QSG"
    "1Y1G2NbcIyiaXjZsZddj9nRQgwVt19FLBDZ3sgb1YiL4/Q47+8izVhX1DGky0Fp9UZlgSgL9omRLgrJ3Xsp3mAOxXmEehN+wjmYO"
    "kWPug/IymEO6rOI0FVRlD67QgPGRFTM6QLHwh7IVkmEy7VCcUmnb9+A/w/ZlgmNsmpXHNCS2N1AmJG7ehazDeEnAF9BZrtc8lbNR"
    "0zjb4F11dp0izFgVodhppBHGL9488haPdsHEogznTxlQU1VvBxfsMYPkfsMibUQU5phCqI+KF5Aj1LPJTugYWZKWem8ubMoXEihc"
    "q/oafLJY6lBkz0QsHnXI6+FltCk8MH7tpdLeQgfCxEC/S0EOlN1yQqlT1cphxk52RvECH2q9nT5lbJI8kxGBEOoLHsrYUyeWQMm5"
    "kar35bcD7lJMquNf7dTx/xAi7rHP2MwML6NrWHaWc8ZQ5gBp64etekNwP+f0LXvV9agPdL9s4b0T6UTfkvfJ0DNdeVasPCNT4Vmr"
    "3+u6B7IYKj6RaZwo8zEbRNYXJcEBa6DdYV1rBoC9wpYzpPoUpAOWbUhiLENPu51cqueeTbEp4AOm0QfSD0L4QGA/yl7oIUqZueLR"
    "SLc47589QCl0ZbyWwIiaxeSMlPnWvX6O/bG1kljmzMyzk9u86+3WtJVPrnGSSUQgScRpRy+rQFOlDMmTj8hsOD5Mm7E8PzUvgld3"
    "DjOKlKkhOGaPxRAYQYRliIigvIGA1AayUTS4+f5LqeTUGWaVWkt0E2D8jEy9Xl9YyTcJey9EgR3vfAdYyC9b3Uu1Nv7Sf19ZWJnr"
    "4p9Gt9G5tArLBu75KAowLNQo6p64RIpa57nrnolGBpqhp5S7QGs+73G8YTOuwp34I6ylziA8z9FR4NmYZQ6EENai2eVLugXRY51+"
    "4y9TsA0cFLQU/D3+R4hi/EQKZTU6voT0JuAfthmFbTvs4QF/QHzHv9qnAP89EvWhQ3lGcgguBbPJRx0dzs5hbCkC9qT+wPMPulWz"
    "n1V17wyqMwQIRRtj2xFiehSa4ogm2xBNtqeJJjR2CzL0oXVJhT4cdAhaFa0nWUiuiicD2vgbQi31ZCC3sg2Kc7WfY2E59FpEDun5"
    "wCjutxGr3aXgdTWSlAgUK5rL3wErECDQpVoJoJCLLepuuTWzEapD8yqnQish1R0O9/L8HXLAnBDOVLF+NAI+RdCV0Veu96vF+r3y"
    "F4V/+Bsbh72zJ9dZxn9naOnRhXdUcFq3MtXusaaB15xUOfC8FwmIZD0UkcASS6nTxGHL/QVVFeIBqgSGMclojXMTpLqhXdWXLX7o"
    "0+IhYU4eHuW93zkE3yfFWtIgcEOFKoHS93ajZBjYSzYvDJOblFyMsqx2KffXKGSJvwu1IHv7yw+Jgaj74ku0cfPfsSzP15nzw5m9"
    "gaONJFEeKV+6A3hin4MMIdbvcEGtAozMDM6oZwNeGMwd3iZG2n/K//LQWEmU+65gIo6LWB0XsYBmJH3YfkCnVCrleJofSjCrnstd"
    "5Osb8rSEEzNJJqqW5+EuYYKgC9nwUs7Zur6IosVegsRc7jPELXWJ9lKuR7KgDqHUjmvPGToUQ2fudBCk3h2RMzhTLqN9gkLkPtE5"
    "4JQP7FOZPap50CT5uNwXRmEOQhrSBPKFsuHLn41NcQG2mEcuY6WInCrh2wi6Z0gO9+doRjH5pOfmTikVgRmq+T1Hj7ZeXwmQ4VzK"
    "KFofyr0zmrTAqDxkxf6MElE8epuJsaHrPMMp73hxUzZGOWUdH98KcvPkO5ncnw40OIrVD7WqtOm/0CwQQq2QVEq5ohLKFDEJ1Iwy"
    "anHVEPt3mdhHEbmf0Rkz7BDU5dA2vT7gCUWkyDy1wlYNWS1vV361otxwPP+WdAxY6MQdIfvwJLOai44ca2Kf5ZxHHpDDiAwdApkh"
    "Y5lCFKe1TXuF1o20gITw6fRY0xupNLjnppc+3Aap4fKy4nx54y0dRViEs7PWsuI760vBCufPELwK3yMcaiUv3RqweWiz0qMTviLM"
    "AdviR7K7C6jroLJlS/XUOsr7lFBOcZnegmttmU8335WH8BGHCwb+GOF/gNQBeOiQ9BcESMiWWX+I0a5iCosswLW+v7xSswnbHYew"
    "QQjQSocDIGhwsjr+6EvYhMQtjyESmY5B0Qp/1/TQ4zTuCFiNdPmdqrrlEZSfWQIW16eLZmw1I6sxInjwi5x5SUKhdyo//fP/+Pmf"
    "/BtYkz79+M8qRHmqWhmmZY0cIfB0MyqbsEPLLbgddXaCCF/ZIlcmIYJ88CsfWINxjTgaWvtNxdZgzCW4W01IT0rjdHxMCkZ47eQ3"
    "Kxrni4TrlghO8yOdnpTj+s0BRbzRfhCaALk+eblWsYDChTEvIbVe/LLFpFeztZrwolhPHuNNVe4RMZVxiTjqzolVgbrtBxBFUvhb"
    "k1aevCX6gKDNeFPZnTMWcyO0hnTWCbs0IfOHOq4mYh1IanwVWbulZmzJ7DGq026KLjRX+ck///eTV3/z2X/6rc9h+fOPOHoy0nLk"
    "stBiJCAxCfrMi7ONdap/UNgTxyWQKwGWAT3IwoxX2jlaaYkedmIBRPjoj/+UDJcNKqtWt2fWypzpwnL7g1/BkvygwaY67EOijTsi"
    "EjYNwLakgTp9CIBlBtrLEWljYKM59IdY74RXJG/S+mDFtgreCMQRiJATUguCO4KrPGw76OsRcqulzCdcE3Ce4InkRt8VZ7b/1qjK"
    "MKyS21KsZmRP2pFx+RzDxbMwCRgbRqgFvEICV/heu7L5kx/+3mff+wFGR8/JlhzaajhtIBuqRML+sG0EVPybz/7xb05effvz7/74"
    "5NXXK3PiAdw8vvsncDo/+fgPzGyJuZLzDkKViHEWK+1LDrG8MiNMWXImBDOnxrhLg/PGMU5sbqpdxTmfiHM+Uacff1ZUyfxG9pwP"
    "ItxMhtsIiIYC/143/5bX4Mnr6MmbWOTpKgm+nBwegn81ZItdVbbr8gjIXzLC4vhY3jwIdvbCzH4EkqBSsFCrNHw3msZ2SCx5m0E3"
    "wLQappmNVmZAJRVEe6h1/kw49PIUMRyye44EvqCjaG4BgWrg9SXasFHpdakcB3bcHwK+SARhga/Ut28CFAFHYVeArVWGTBm7iJHD"
    "akCw7qEM/YB/60IfRYkyMaDlZf5utR7MU0hp6KnnFM1PYb0hAEc7+4NHiV16ASFzKIzW1hfP9oaqfy6h3FskxFDMSI9eVj9its8h"
    "uJrGlUqxfpYD+/gHclhzBfjqCvYuHFTT6oXlGmLy0Bzo16rLF5dxif+WGF0GKdTX1uhpfZWeIuXsRVyv4LHUF9wc2voC4t5pHm8O"
    "CyeY1oLjDcM68AbDqAqmklZATnCYnS2TG4ROQr98E2maqCH+nmvKJm2Hok/4dmCicHjzw5hR+fTbv3/u82/93Rf/7uNzrEEwsgid"
    "D5XGC7Jy+BcNM/tCWJ9t5R7bz0b81jawZDuRdgWET26lCo52ruJJUnUYWjoOat8RjVU11zD6akEz9d5AblChlXIOWF6hw+yBPmfN"
    "NuOdoxnzXJ2P5ISpyTq6VpXuMCev/+Lkkz8++eSv4Gxz8vrH9O8n/4H//a2TV39+8upvEVxw8vp/nHzyX05e/ye6+fofTz75cyrw"
    "6m9+9vovfvbXf3jy6i9PXv3Fyevfon9f/ebJa/jyfO1nH//xF9//zyevfvCz7/89KvnsX/8TqPXJq/918uq7J6+/WfFXTVA0aS+4"
    "8VOYDFC4ch6DvZgEaQXlEaNFg+ffZEXXl6pP8yyOTso51A5DHPwnn3yNR+XroqOKr6icvPomDYzs/e/+9M/ggoTx+DMemN89efV3"
    "P/3BX3/2N398/zYP7ncq+syHHhZuL/q4cQjkhFRd6mThVZk7RwJD6Znrx+yaJvzgv372+3978uqP+PvcEDUNCCXh6cFJ+uPPvvZ7"
    "X/zh9xFZUvGXMTeWUV6nshfKxyM6aiA48FEDwGNXEcllcM71lYGtRFRW1rqa0FjiP5J8b2hhWPxSUjAbM4T9cc/1idLKIlJsCnVX"
    "e4GhCcj5HAdYuSpCq3kDwEH4+e4gwOt5EFd7sdJw8nhPpNaUJUNjaLZ1l9s6KoBLIfKZ3nh/JMTf3H58Z5DTBCn7tHvscQJ2JSTH"
    "Umpnebb5/qitYDg0r0wfK4J+OJAZH1U/4M6LgWzzkL91dJ30j6xjnsyKcZf3BD8x+cAXQdH+EfBFhN8uj00ooJklfohoD8HaYgqr"
    "2+ybau3xGe6mVICYblk6D/I4MLYT6QtnTzplwhgOATqh517Vf7bKWYl3A9lBcivJtFdXbO2AbSLIlpG5xFBG/NaRZaGulZS5J41p"
    "av0R92bWH1S6vPrEwEKuvUYoLrK3UDvJczjt2OqUG0KxjpuBddx81NcogGkHfk4dERIiR0qtLKV+zMSW4SPh5BNQif9y8slfnnzy"
    "8cnrb/zsW6Bev8/04W+/+O5//OmffevBVaZbRDD44veYlnxH0Ax7rjOLRZVVf3zyybeo6td/e/IJzpxP6AJ1lH/yL8XJgzA3QTAR"
    "7Pbp175x8vHvImohgn9Weu78uRvkrpKeQyXyrY9/DzXwgfb3XMO3md6htn9P5O/Vb4LeSTfUV/9w8uqHJIH8z//6s+//mL5LHfqD"
    "k9eo5/snr1/h0yCgn/3wh9QMqvCPBL1m+njB6qucVH/K4P2mRXG/Q6oHv07aap7KUAYlmEwEKtmi9isJIxFLwMFcR/IF/1bA8czW"
    "cKcEdEOB6jFdUBRf5uibAHmyDpUNpY+HxaNDMUEkVIA0vodnY299reTRMzw6xCPzYSws58PQ9AEq1CflUdYwn4NOSVfvH+rrZxPV"
    "8jx38paE+eoSDG26X33a/uDkNZiQb9NCef0N4eGr+IfvnLz6nX/50fd/RbsIn7x+/flf/wd69vq3RQnMs+1ATOuV5uZPmYOhlfX5"
    "X/0pFshP/9s/fvY7f8T1fh+cCq9mLE8c1L8NJ2H9Pcz5ycevP2BoqDc2q9I4Q9PFXiLmSB3SuQ7Q9zybCVQ0g+wY7KwqCbDE+qzC"
    "ii6BYWHjISQpCSmInfe/WXuvXce1LUvwX+qtwARIiT6BeqD3opFoG/1A771nIf+9V5zOPHlvJuql0REIxd7YkjbFZeaYY4w51/D3"
    "LvKPmOvf/lN9+f+kufxF+/5Dn5Q/kfC/BFbQ+Okv5uG/BtT8z96W/8dV/eNG28X/zN/+u3z77xaLP7rv38ziX/LY8dcDEJHB478i"
    "/1BE+Odq/q//8ddxA/kCrv9PFy3w6n//CtA6AKr8338TGeCC/kYK/025yv9DtfonQ+1/TvZ/+5f/Pf0RzI78T2ePNJ7A5eV/fe7/"
    "+S//53f952vj6r+Zgf/+zL8w3t/a2X/Pe/4hQQEg4i/w9A8w6D8B2F9uqT8B8t+ViP8KhPL/I/L5a2b8cwbX/uUS/gdj67/9C5pj"
    "//Nf/uMtp79OQfx/3zD/6/n/4CT+uxXgXxWt/ykc/vOv/Zd/Vpn/9z+F7P9Yun+HoD9w9g/vm/83hPB3kVEOCnz/6jH3r//jj9T6"
    "r3UPngZP4HDqPy1YwNmZtceazoloUjky4M/n61aCW4KvlD/fcuBvCP7neauXdfBFSyKdYHsO9t7fWR6xmYeig0XSz7O8DsLz5i2Z"
    "Xz6f5LiAhsp5VWnCpAPDRa3aGggyh4voqgbuMZNTh55RGdH4nd3DslTmrErHbmffno3T0VlBDRP7vC+xPa9F2FQNDttJdt3+mLya"
    "PvYizyl8hcnhfQTv/fL32dd5j65bk+6Ww9rhgir2HIVJXPbNbzXvYWUwNPvmsO9z8IX8YxRe8s9tCk9L9e9pEi7XoMMh6Ii4bhcG"
    "//1sMY1nebIajpsm6PY0rjQVrjLtQn0J3x9cfCR5rJWxVJhYsY3T7mPxoyuI+3Hidq3s+jwftlq8mrVMo/OuRnWzC11rZ9gavjTl"
    "krMY15HV3/EmknjqObzcBNM2cnK2lXATMnkYlfykaeqiczHYGB+jhoEnEad9yzH9IGjNz3ceh0E9fz0qC69R+9jQR1fhDy9qxXPf"
    "DA0xXjkqEmKqjx18EUD7+cfrPYf+770jXg8jiHCZ32IJuRfGXMJnojoW8mqvfrvsd+ZIbOAjGVZlEXeigy5FhPp4VpODj/s7daM2"
    "tgBHk+09Z/vNfilAv4x3qc3x8GUT53czTPLM0yb0NIyX5VJQIa9R0XxNVUsJpjjLwmOcr5CVBFIx7LLWZnZ0xG/7NkRanj6VsVlN"
    "CqWP2JR7cNF8xPsDPGtIwXruJukFNtE84XueLfimYTJFJxxfN/TdgBejcgplbwp4bO7IB40PAirmWCjpuM2QTUhY/hUSjN7a8634"
    "OaS+Sn90glfhygT8rCmVhnkQp6+LRHoL+aXS+SXGd6kM5RIyr5r9SRxuQQnqCjSChfv6lYZiIh94nlg3hkaeaKw+dfy7jXw61T04"
    "4U2hx1KMX1FaF5/gV6B1WrN8GyrirTg4oynJ2/cpvdittDusgQgH9NVXCzFcEI99bRepiUtT2apxWBtv0kbHrksQHM4VROenxk4u"
    "GvaHZlp0CeNPEN1UiDckaKTfjLd2469frPMjn6k44TkvIh/1As4zHsve1i9qvghWMNGDLSZ2Phxr33E01DUVOtPMcuLGSs7Cm/t0"
    "+OeeQIj80P5hDh84ePJbvXH57s7kDMPP+v5kOzreDGHOLkxTjUMxRSE1nwV++0VYdtHbFyoYiTON7v3r1uZmSRz/x/JWasiNtQWv"
    "szqCCjEPn7QLif006Bl7erTZZHRYZLYploFBbiSU8xKjaYGfbyrHfq+isJOZj+jX5VWio6YTnI6nM2N9xiWsRy3+4SMNyqPC9YQf"
    "y7KhNthvcX/lSYmCFZnB3VHT6DOG1mDBYWE1BUy7+LI1nyxQTJ1a8RcdkbdV5HMnmSrdhWnWEGbzIRvkd0dh4inQpzaa9tP5D+z7"
    "4am/06fKbC9H8Xd7VDMKoy1YvC283xt4v9bLcVwmUappSI6Zud7Cbsu63K4lfdQFeBmTjtlcElaLPC/Fe4GsH2k4SeM3c5bOHIWV"
    "PCx1JseSHl/00IXeAz1ajeOFCxOthoBRUYuuTFIJMZSB9pbns73J0vGs+FPlQijlZlmRn3hrdzTGH/jd/MSHhLAAIb+HrsroTRVQ"
    "WsG5/YbU2Mr1OBt/DlxIQkMQIJLQD4FnxMivg5CUfOeTXmrDWdvAcFZIb2sQUW+IpcvYEJjUpC4qjVqm52xLafPDN9KVazg9IUny"
    "0NQNWGHYql6sJwfNOoPbv+wZN/Pzy6q+b/TQqHAOLVf25uxBirP/yHCauVnMlUt0ecxiYzhzWJMMU5Mno8OcFd9F1VSJjDB9vatL"
    "Gid8yQ5OfFtk20N0SX7a5LA8V7vFC5ZphLzKV5Eb8gGv00Os47vWoydIj+Yuz3r+xRwCCuZ0uiWXFXmjPzXMW5z1D4ndKgkzMAqq"
    "6FdD+BRt5V6NfJ3fxSFyHpNYrIoKZ5HT/KuhqL3gmg5ucnrP0YgJsdWrDhG9IIPKHxwnU5bOjIjsEJJG7DacumEr1MyEs2Wn07hK"
    "eACbkm7aZYrnWfgm+TneTWqnXhgZwuAerXWuROqAspeeUDCrw907+8gp45NJ6XkuRK1wtIMTs5lEquSMLl4lG+zl20Ye5g2ihDly"
    "kEd77xmqZIYhK/+wYKdEl1+soB/1Tn/6b1/1+oCnr0xFD8LlqHIjmQitcFvwpHz98qMl/Pd89ecUliJ5bRo62I05l0kxL14ytNuo"
    "zaVU3AoGwVcINTGj+3x6oUX/kzUE4Ad5ogT1hoZM/Y7qwLHyBIljFexsg16UCk3vBFzWvAUFBKbzMw9TyQqv+7xPj/nw8Rz3DJUT"
    "J7i/fuU7fSljsPxZB0vdNal9e1GUHbe3CsrYPnFk5r8CgZLXmsgrO0KWSv6M7wgxr4SMQrndArEoo9XHEXNpM4hNZeNDlq/sowaj"
    "T+gWEWwVUmofQ/1xzhq3OzN/f+nnYynSo/lEAgukzdm9HRkfSv8wQuQlX7Qi+vh3iF7z9rMY6Qwh/kWVuYuzl4ChyKnHFdbouxnu"
    "TK1fTClYsX1+nbhoCGMVw4Wfz0V/qmqf6NFdT3yuKz/DdUm0GKaLnNrsEpoWLNMxP6see5IS2O3nZWTTp6OyzkIUpW+XqEnh0QfH"
    "o0sG6TLzMhqlRQlCydi899NIt5WC+OMpxe8wIyvzBgp+cVhZ1zE714O53zHY0F7xgRwveobXV3gFPa/5LUmvYrMMkuAczhmV7EWN"
    "UPfq/I3wej9/9pn1cLI0pvQ9t9NQLeoDTjxitIKNn2oQtGVaxdQvkJ29rX1HBoAi8J6xpuf6cY8HzqyYuhcyyunqdCfjRxUS+mz3"
    "jgHm8Rm560SXXZCXXVHIGKezknRGqaW29Ap7e//Q2bcX2moFAPShiVttGeVbf36DImrdpzCZ81u2rp7ZVKt64/f5uEx0R9RBuYtq"
    "N34MIRdL0aaXtzWHNYF8Bqyf8u3tTHsUkMPndZyRAXXP167o085uUckCcnEG223vK1y+wSX7dNX4tD3wVghu48ZkX0RI31t5KSmL"
    "2ejQz2ZeBIeS9mfvKrvkIkMmKAbCqfZ+oD6HhwTazQPOf0BYW3BsHl+WRq5mTl6P0kvYnPqO2Z52DT6XA63LGdIpkXTdJuXld+C6"
    "cFEZ5WfDv/qn5tx1R15J5Dx7p7x6j/h1FOEW4d/4rdsopVoTjyHmev/w1MrXQXTx4+wzHSkL4k6N/Awz88SLkb2JcR+dMQERLfuN"
    "Lk6Uwpv3hjyTg9IFMNXi5Vlzc8nlObZWtfbuGPQwd4CB4BBjm/0T/bKAi6bJmLLX+ctNacFnKv3SABeGTaH/hNh1Kj00pQp7Xci1"
    "vKZKy/rgwZE5Dz+S5fnm61SOoWxWa9ejnHKeg43OV8XBzHjbFp4DBDpl+NzNlJq7UK2JpoDxM7FwzZs+D4ngMWKE7DvQHD/J85ho"
    "4T7I7T4JfHpbIC34GAF8Lr+5cc/gYkzIi+cfdfeHhsqfzBGp7gVm+aMTF6MLv2WfUVp1QJKQW9bnLlt7kHAD/v1U/2UV3JLhUfh+"
    "b7bCvIj3Yqbfwnfl+DkMAvwjn11bj9EzOZJ9dCiM4AFRv4PI9uke2dkLG6UfFANbzrWYtiOehMe+f6Yoca8Iz8hF9iEchBM6IDF2"
    "rniOcBPPdNEY2z/2BonygsoUnRtqP6agVCNmP2/8PMw+7nVCi50Nnq4FOI/RY7kqKBIsA2/caX+RymzEfaj9mJ6AVD/LFkqeJfwZ"
    "dSrV1jcTMJIv8sPboxdIfkm4cxxRczd59myeqU7fN67XCy7aHXsntz/YkPvxbk4VGDZvfj9evFHk4M3f19tBqBbwwXY0Nh1ft7Kg"
    "+hMjFSL3VRsyeMLEdIhXw2g8/ukjEL0u+EZIJnYdUkxjr/VQla9tvD10+dzUu9c+GG9mNGJpfoD5QhiTVVDk4mDJ0loUBUdX9Fu0"
    "1J+m3ILncbFW7vY47vc9uqcSIGdqUzW9RoqwvZ4FQn2kY5fFkK1sXCqb5qmcMljWVUSvy5K8ep/e/BS3pZzdKuvOxtHvVEOuuDAL"
    "yXbXdqjYe0ahcmGut/SoXlRC07CmT7b+Knyr2HPwF92k6RBrDysKTjzOfgsvhVjPpha3lphiEPhpOtV4/FiNb6ULnBegGDfQ7/vk"
    "V4iOmPS1Ub+LIK2SD3QHdRCMuaesjEPdfIoao+S9vAcR39wHvzQLYphlPiNdsUz88HX1dZIVM+HeD+7sWpPt0L4CsAdlPTKvZJNQ"
    "KJXHkYiDdfUb5Stn2VCvbaxK8SY4YHJVSC7krBIkITJepdRJv6hMKW0qKmts77vSuflQYWsPcxzJ4EA+9C4fxmLbch2VamTADEav"
    "TEjV2pfGjKf1OK9NzkObZ3OEjkXhN/mNI/5VNfqIEa5RUyab2RUW+wp5jIEa9cMEF4Gp5QRhcrYwjmhfXyixer931Vf5Xla1rX8+"
    "OiUxgRkUumuP7D4J81c8VNXGxEqW+R47Kn2exscOmWJPF+erfuFc/0Yz8YgLbXgflrUjmvURiq9/ndR14LClvLcE/00obuRxcgRO"
    "Okx0myT0U55Op2lfg6weWqqqpMxli/Sl0h/K9q/DI/e84+VBpKig4e5gltrfdefSOWN0hYAwIUpd3eIQkdqO22CijxH0rGxv0ISY"
    "1axN0Kv6uRxDmwRg0SsUrn6pMp+0ppBteKwZGtxXc2IqA2jD0Gqw/q7NxvvcVQsoJN7yOLZRR1jNK7t4/5as4aEs1SAbAE54HdJo"
    "OcbQCeO5AmxMPSTKk+s09tBvnD293tBC5YZJ9/mzXh/dbYE55i2+qTmu5k7NGZ1QHEXge4Z+OZiUvr28N1MK3wlS0gWmQO28nSUP"
    "I9D9q+93Pl1s2H3OibxHEiBe8kleZHZe+zGjLOXsaTgGn8yW/PKLNhj0W1ASf/fT65wLmaiEaod2ef9+Xq8kDPwjJMJoFUI/CL2X"
    "P1yZUTxG8g3eQ1w7uaySIStujOCeNQraUbtMQyUP/h7LxHv1FNi/Hv4360NA5O7LVRWH5U65MAT1l6+9NJPHcJbvj/Fig0FWAIAV"
    "bKPeJbhACXdCwh+7AJTS1nRbuQ8dtEZBsEkujQgW0FSx/OiNHDylaYZeKxcZxc9G64mJzFZObzu0EFbIexTzPcu+xeZ7INvpkb+E"
    "EBVKLBE7WwOMw+uAIf794iCz/0r1pPb3Xh7QCYXaUYAdDYWq4bPd+60MnfquZLHTnuU7MAq8LbBcLRh6YYfIeIQv1G0gIPV0N/N5"
    "uumGhQat5u0uxa88IDhEn751gbuVcliaeCHwjcL4u2M/r9HTTA6suJ5haw1M16/cIJff+fTT+EtYT9dgFgBK7JZf4bKTE2umOYXz"
    "jGtz4ZrkEkqUEvXFbB7H3LX+TM0dI8MYidTP/Xznd0T5NMi+O8LBAqM6NyIDq9NNlP531l1QgW2Ob5H2xzo3Ut+2yFeX8EjoJkjP"
    "danGJ3L0KbPTEGSQuaAFTnqrkt1+XcAwBPzPNe7s9XIikELwqcTUWCbSnwiD2o6ZrtS5GnaWJbUovFIa2c0ZailEQLrAPXSJibKl"
    "942y7NcldZ8ygubd3ArkmtG1UerDbZtTCrsNfcSHAYyTv5rWZQ4weYTOfCdC+BK1UqiGNKz9gf0Gr+EgbmobP25E7EfMncuuesQX"
    "j6ZqzvWHws8fRX0oX7/wyfggn+p211xvfUVp8y4QNMMmJWV1A+wLzsVoEU+scy18iz1U3FdFQg228NRu191NyyDjk6xEmO1ff61G"
    "WD9z52lTxSQ68jam/aRNkYmAj/y7ljnxxTx/+S7PVFXkvi9SQE5qt++tfsI2h3VPm8OLTSGv3gVwZw/fj2QJyvQWHHeSvhru9dJW"
    "U69Fgx5cBUqKcIAYeOEOVPSQDsOFcdHVy0o/0beujTmKPsUHUS/DpS87pGtXMnR7AmGTzdjgHPAIsuxQZC6Pm/24DozQ5kWBZ0qx"
    "kXES65BF+DBXqDiA3ulsMqhH8V5HtMWCEJC8BvdjLyPP372hPyd0phBcVN5xaFLQxzE8ipcMClgW6D4TFszu7QMP18ydIJbbvbQe"
    "DUhLC8QHTCbkn1r4isChePT3O7QR9kTf6HHnsVPhRzzfFvUEhVx/P3KBpp4e1sbXkvBd/IIgUve72CiicVYT0bqqn+aA4r2WuRB8"
    "wbu3r9RD7B5979kZDKrbnsOVRIcHOXy9EmLFeXWT6a2CpPwYGeD+fZQKHbph8GjsvPnPT9xQLnqRv2dZR2E0eoAc5K0vxBbAOWE2"
    "3oznieUoK9eiHFqOsp/UkpY/GEe3qYu9ezCwv+dCKo6C0kjxLN89+Y36Em+E+7oZQWU/69yupaeIcww9J0MnxeUXahVvetA7beoZ"
    "wq/iXAfLvCdRbTG8UgkqLXKN6V6aow3E+UlZGNW1OB+UXQ9IYk17Dksm1nlT6tSZ1oo6ynRuBrgarHJyHm8igZiCivEBqLrdTdiT"
    "5xf98NFyXF2GnyGQIMiwWw3dF5a9FRs5q25bhwFktTt+cSdv/XQOlrT7yw0qaQhRR75XiPodQqYtNqGZkSb0L9ImAGlC8GzZSCvJ"
    "exQWdioLutKjxxCL7uNZQQxJP1il0fy8Hz5VnusFkNT9kTw2bHlWZ5Y3D+BpWXh0144tpPFD5XdJUz5Ww8cYiYsX0Is0VhkYZ6yu"
    "8HOvsUQUQd9Z088l4Wx9sNyyqWS9I+yNE1RJvXbZIN4M4YnqnmHgNZzJOZbz7pIB3Espl/yX3YAz0zsZfP/SzEoOaHGn9PxtOKt6"
    "a/aH5aK1eo0AS+TnQc9mIduMSuHN0XwUi93LRhABp7AXGMAFltSaofgo+8lXqGGkmXRnsLyPVW/IT29C1vY2GpzczFgurfkN75Br"
    "zfiVlzKigYCtSHOcFSrxXByjTXY9BkPTODjWcr946YRR5lmzvO8U97IgiJsTj8b3NdVcPCGdu1JpzKvp+/NZKmRF3KevqCIOR43V"
    "R2M7lHd9+yKrrczWWMSGC3j+bK/fUHkL9WofTXDAzbjgwRtnGugo5pp77b0DYJe1L0Mbde7L+prnA5plDfD3x34HsznQv6csRs3Z"
    "V5wDFIIXQRCl19w5b7bK7CUjcFKp+p2u8AHc8I9qLv1Dnqgq9M+KScG2eLO7Kss79kfbG/SUymKQCzOOn3XPfvQ7vd2h5FlM7jAo"
    "kVRuz6wfxggikWvsE4wwOG9ULEZJWj7nR5wa0n3zUI2MaKVzgAwTXaz/vLVtc+6M3r7x6CEfy6EkTp0KW0IEkHmMQJsQk3NMQkGu"
    "JrEVX0AnGrJUb5OsVz1cNcYlPJKLKkxHk7MR8DtNI7mt/9XvN3SKrVzetopn7bJ5uBLLoukopc4x9osVOP4rouzPB31GqYDhMru2"
    "URlMV/9Xk5l3+KWrtNuvD5dJdiAfQ9HcHqnsNHgOa/lK521bZPRcKxW8/0HwRyuU/OccT0ALxToUn10MdK05vPycNtqp7eeTWATI"
    "R5o2SBAo5tdwz/ghtY8X021w//7F/CCbHVaxKQoq9VBOTSBoQezp0qHOMQzxc96+8Wh0UIYYZvOIqqpDHXZNCHmUoYN03r+lo1ff"
    "Y+7yN9YmPRLfB2Lc7i/fNF4OUfMjKI5BnJSYkz+uP76TIrLL+unp2IulOMM62Eq96j7Rusbb/rHZL3prod4xjE7bin7e6JNKQBuB"
    "CimLiFuhXmUWwt2yH3phJhc7yEK7vP1XWbZ+zu0Eta/kEiLIxkvc06B+ehwp393GbIqErpZQvYdXxjR6UmyTY02AgR2UZSBy4/h4"
    "PhZmHzuW6w8IZYMSeKTFh6a50Veq5p3Sqy/LtOpOgIZ6T3sCk7+nuMYpNt8nDEiQxWk1SP3hHCwaXYwrECAEMsuEjyYS9QJcp4fc"
    "7coq+jGTIeQHwUbzHv5FewoOIOkQIRAwywKVBbBRm5NtkJ5OcrAnPYayfFGLBpm/Poa9YV+fqRkw55lpdowEYem6Kc8hX+615SOa"
    "IAlnl19LMYEtPVmh6XY3eKd+HMQux4y7NlzwoSDUMsfO2zJO7xCjNwCm4e4ZkPen2nwTA8/61TCw/oYQruED+sZH3ukL3+eME7H0"
    "1DRpHE5uilajaq/kaKWMUYeTWIuYj8ks8IVX2Du43Av9gXVXJDopSguIHmhph0/ta0afWCh3dab4Gp1JN4aPrvnOC1qpLEnykqXz"
    "n3eKdYj57hHtn+Xa3/CB3TAch+HAE2Eo5LoSGiBrg1AwHthCz1rENtqB6k1MjftBQhrhhfHkT0vyQScoR44KblAiHFHl3XVoHor+"
    "yOGm4zG60SKjEyXDdY2UlS0A/XsdsXZ40Lyii3F74m4XDQ8t9HN8NjjtSHnu7/CQwYf4+m7s3NjJbqa5V5EGFJQsRoeLr5N9r7He"
    "MLrAShcY8GOVW4fBIcfNAwPIsXuA4vsAeWNjkVQsT9jPFkI5w4JnqF3KNZ/OgrrTJ46UwsqNvxF55JA2K+ZTCCQPV3mBj9csqM/L"
    "fkh6hwclfCGi+62AA+F1IkTQeOXsRnb8Tlx3JQ9chYGxgKWKlEKs/es5veA3AVsp/hALLRNcJS/aZ+jNfSCH8DaTQKnFCYDH8kk9"
    "1Qt96wrjimy3TlENeCSwPPisFEyVUsR3DYOSVPgjrlwSQA82fqPw8r2GKKcLRoQofqWcdNgFyCOzovGnC+qLRbrSmGPZlOOJ8V61"
    "7726Pw1TQpuIpQd9DcOHhq6HWSl2jr2Za4FWaB7JQC1LNL/c6G2szpr8Oa6blFy6ljFUAwI575U/VsTilwvr0GmzDJqXEuAiiKon"
    "aBowzt73MTH+lxAXDjlrl7G4QQdp75o4fnzui7cDM3cjHLKIw7hGrwD5ZEqrWQXY/xoV589sGksnAqWkFq9Qs1azXmIyBbUf9UWm"
    "wy5L2KPPnhEibcjGryEY1QnbeXfEPjp2vt4FOBk0nTvNpON+sAjxncro98GzRDKZsWF9N9/aQlaT6+nKB6LVMQs0sIy7Tp4CCIzl"
    "hrGBQHHgwD7J9acp6Ypp0OLwiqVg7MFNWomp8mib1lYPbhgh7YITFhtNJYFeVq9aJO7lpI/UD/R/ooo2B7AEiBxvg8SgzhPWi8nW"
    "XX1thj/3XxMQitnbuHy1ScWKF2fCH/w9SQA4n0h2aV4QHv0ivfMWNTpmFllW7HgDEA6werQ0EgS7WobO2C1v2/4RxYz/IPAHe3qW"
    "e981IgRsSMxqrop1t2C2AL0ujRgmpKcp4GbxdnNFhDOQ33pX1x7kCqNoHn1hyXVY4SA+ZZunZOzcqoI516j09V9V2w+9XYOTF+Vw"
    "Ao6YD9f97n6y8nj05YFALiMwlQyGw7iMAMkaJmESL8SYAUTsXD+6uzNu6VqaCkMg5E0cCyHOETGe+fR69GOi2TO/LC8+K2ud+4xY"
    "angIquXhPV1dC4XuqUmNK7yPI7lA777Pw+43J2eP50SRlTOQROZLwEYnjOQAb/oFJiHJyAB3QOxGRcjA0GEVxGYUi7jggfpqm877"
    "OaJJ4llxiZlv+MyqfKus+ymDdLZAJJ4qdLmvHqehx54lqNbnOVJ7JaH7KOy0SmQR1w1MhEWSZroMCOz9zWFuERFd+qzGt3c0hopm"
    "rlOwZIS8YFEDm4Cx+9VHImhNGg9WqRQGsJIDfYJxiQaAGjGk2Ek/kMn31IFg7kBx1YcuWJheT54QgUx1rSCrVjciZ/4UjEPSwSBJ"
    "Soc+VEhRLfb43Y5PjRJXocAXSRDcl9R/NUR/z5/plOL8e6qEEkT4Sr4UyfE9JxYSsA3pLhLlKSCkntigesArRDgZuHQA9qdxOVZO"
    "Xfjd6sv0mU29S1+KgxIvtzYDc1r5xom+D8gTtgR/gNktt76itGY9M3lfR86CSo8/h5NIiH8m7zRgJ8cVAT09mYDC4E7xxYVE9Agj"
    "r2B2aXIFkGg2ox9kuH1Z67uxxH1ynQ+BTSkNHBSJC0DhPDfttL6ndA+S5DtK/Fc37Y6qs0ULgY5P4vAOxIfxRMyhrVRLdXQheWVA"
    "N5sRRGWI3/MSnyN+/yZ1zHFmqpyHc8bbLFG+HEcRU7X5cmM/qVKn3FMZu9qjEV7VMN2tUO606G7HlameAdKE9JSjy90eWLAUDhH7"
    "fpRV4BG8ybkd+qkwnCjE9EoIoOaFbCsTuM/WwPJ0SYl76jPoPC2a4q13Ak1FLzAHXm5ScRggGgw1+mqxmt6lYJcllPZMm4IeFYQi"
    "pUdwu+VVvAF1XK9N3PkRLWpbhvTJHnM+GvT0TX34cNFJ+afVPya/OfrVCsfcykUKfX6mqoQcTdIM9VXK3yCadR4L2k0/GsF8uLrN"
    "HA7mcO59akCIIV+oRr9Hj6iqCgXX0L0Au48A1fj6sO9XgPgjU8TsJvoEJOCt5GRVcQaabccJ3VRkh1FZQIM5xpw2oIZZAZeOr4du"
    "2U/Ql/hm88wkrA1OnvSwWTPE+GiA8hQCeYWT/LIXd4DXGDRpSaU2ZZ/wDQj6HjUfEBw/x3I38DsLFpTmFvOcyzJXgTvIz4VTSbeK"
    "v6FnJLxA0QcLD7pMHYF/iwEaU34b7UuevwDgbOQ3ofACmP+MUPl+oyyPbQK29tRAWuFW3+JXdr7QqekKresw0BG4R4pYk945oMoV"
    "UozhsEZXMAuygbnFVpfvsLyj5ct7RJP/9M5GOUszHdv79kIF3j+NXwWfGgb6zOq9PqUCJiBM78hXFtg2T6eyeCl8PxuyjlGddjJc"
    "DHigtTnFK0BYb2u2nwZOntrrm+2aWi15k9We6v6FvKe+aJDJ+DYl7Oap6qgNdK35kj5JZNmjYK2ytlnsppr1+O5KlQKGhfXJjeIy"
    "wm8bErujkh815RX+OESY/O7ZcRykfLhO7KGT2D2+3a5BIR2uZ9fZQTr6Gy+890dYkoHsKoHVjJTylTFVvhfJtNurGgGj2qY4mA+A"
    "SKdZlE/1R9GhedngsYmz0qs60wEIWHfhcDfOofACtEAYFPuVbw6QzNlhMCREAy9nAkO7jqJ+d+8b5R5mmQ3Dr9t+59LZYMsG/ZlL"
    "gPtzIdp65EnUrGRMsreRmAX2JgBxvVTY6ZdvI+uag0xo8dJ2J24It/2Plm7444PBOwZrUDFC3hvQLMf8hc5eIln0lOtafaVZWr/3"
    "ttEGSsZ9YZgD+mTUJASPzHaCI2Tv2UIRCIstWk1wT8zQBa2PYum27N0ZMu2gWZFpCd5ZRTHRJ5JJ2VxtagEnH6zI1zIVu1DOAQ0E"
    "RboFaS8z5PQXBrs68L9pWdHxItAxQUr9jJ+EskDGCfjYEJiJgT+nhwID5PYU5lqJXEEjcHogWQ6fvQ1BUjAHtCyosMXSsA9uptVR"
    "SgsodZ6nboM0pDtArJYcIoEDL1cWAoPfBSwcawt8YvBcwZy67XQdXHgQmLYlUfurhBMFwEoEKKkDC4+A5+Njv1hfHcnUJsjsqL04"
    "yAa6QO9dOKLfc9K2NMj5Xwd/g7x1KDCXDTdiSqphoXKYpMB4D06Pi78apUzoBVwW5wzvOPi1d2DB9fyceBCjFLLJ8yu+wyrIY1Z7"
    "p9xHNW0A/nMyBPWxPxjQTFlBZz25Qa/bJHPNws3YVC1giRCcxygV2GgfMIEmyLG8Dcewor4/ynVM6bKc1JaQSv2dfq/UXJR5D149"
    "CdMpmhxNYKIF90woAG7FA0R9P2FYKAQ21NfLsqYOJGVDMy27JTezd0Wa2slLldY2rUqbxnrxXhOvFJFJEp/2ZpNpiMjnmCH5tnml"
    "j75oSbLVQgE8eUhRmB8kW9GlnaG9jzBNmnticHEgl0bvYY37eSA+6YdH0si7vezBSvqT0Nt734hiOO3xWiJQKRwdHck210mSYGpl"
    "dC4F6naB8aAoEH963/+JaR3jYC8Bv2KVY3Px9rt6eyeMrpoAQ1B5BLB1QiQwOOZTsqmHLO2AVyHUj4P+2vPM3/I0uxbcsLff0Ihv"
    "DALvPCBLQegVVZUbe65Z+eZDdFAXDsy4ai78ciyuvYCOXfl15MC+A6NH45JjUpkRS2zWYT0ktotOm7jk8MBQ9U4WXP9sBKxaw6J7"
    "GfoSv5u/tzfwR3e94te2GsAHfq8l2ux1XovjV9Q/xuLf4eppGbV5aBEkL3iEUfn2QCZ8FP72bsbT9bMLp4c+ywj2iJQi7prjIlAa"
    "yKohj8Fa4iBEb6H5GuwYbHj94MYU23c9L7Eiy9XJL4q7Myi/kVWE1ayNlqaUi0cADVl7A7ZtTGVoetHECwQtmG7R/CjyyX1PD0rj"
    "7+H6Co35SJsOH1aBditqw9KKA5EJGnwqHtYs+kSviEi/MWCC4XJlMjsRfsHX6aTAQN1St0MBnjwm+PW66OVMLXX2Ryu1Wnf3qVMm"
    "hE49JN/movWt/P0tTXq6XvaMUigM3/PMJ6lmCRwBrJAfdizw7U3/1sPxJhDxGBJ+LyFIq+QWXNyv99DfkVHqPgBOfZfrxRXmIH+E"
    "+ssCT2ilcs5xj7MDSuLCGqFINqbe5jPQK3D1QoQej48FDzB70xpkAOcumVyxM1r9cm9SI4shjjVNLyyqC1Sdeh5+Lh3zqB+QvghZ"
    "gMnHnOJXyjBY+AsagxT7eIcgUtMcGTOPrTnyDm8sT09HssGVOUE8dJHBkmJUfgQSUD1eBLAsFagL3FO39XrR3yT8NeoGSJ1b84Be"
    "ddv5wVTHu5yAK6HX+4oprxBN9Gx/PqGZxepzKVGOjAZ1Y3OWqMBl75z2OZalutDaBZQ0CTACZnAZkSFGqgMgpdT65tNFWjTweNrs"
    "GlXcP7HwrK0rUheGHvXNPyT54qdh4j96duRIBQFKICkkHUkhmuCy6f2ELx6TcWD5yO6V2ODyBv79BwKWxYWv3pkUzTEt7QkwPfx+"
    "Svz7sJtRnoRkS/BMeGanEZVfZKzGqb9nKP2Pl/rTXK+mXzlxB6xU73b3N1H5KLvycuAJhCul5qZcjbmwrkMGrcbw5TYpcFaJvbJu"
    "aogDly8L9kc0RbJhxiLTO38ERW9yfBJUBUPhsIe3OpgG0pjQk23Yo4hlqZv5a5AOqiApgojT9l2r6Z8CC+breoC5xblQUf7XX+dD"
    "gNaifzpy/P9TrtEPf5drvOg8qNIXGhQkfZEovuHl1ZW14jJg8ZMX58W60WsRD4zs7q6Jv83HyhhBY2gb9El1ke3jkhtIr8NPpTsw"
    "LhybOoj1BAw5G9LDb2B1dUhvzSNhdSKn/ZKq71YqMNZrUMl8r/AEXier2M0CbQ6nNb4Cw9WMEOQcjliXUOZmTucURt/AqNq9+EH5"
    "qjNLsG/mc8mXblGHDVQNMM9ZfXm2zX7duecdJQoqmW7AWqn9VDvjluqqLd0/Hb/qNcZsTWJNf+F5gTMA1qpZjpEYW6jB+II7JawP"
    "ywADhV2zLMMyKju6QiloojSPJ3hwGNWZ5HfgGUJlxZ7aRYsiZV6bVkCLk78vA/Aawpo/IHfiAAplbJvlHfabQ3NPK/34jHzI/3Rr"
    "JXwF+BBBwxTGIGk2iQXgeKDOm9GwbCWy+Zcd+tyiOATHdbb35arJ0ectqfoJpDCXjX7CzIxMOL5tteMhPhIUNqz8V/1ejavkFFvU"
    "Gc2JGTqMmGhipWwAt3UGKZsoWiYHBpcDrg3O/q7i8vsayMAqJ+1KnB+UsZ3mpl/W7D34XyWIt7kRcAYc8ROr3udCZ+BlJc0hePoL"
    "IXb7YN7I151hlJoge1qvPtGBpmn6LiN4csJkE6BaRVDqwdTeBY5Qz1ara1O40EoqXz/XHaSf/RSkxCF53Llu3Na0ouoqSQGELcNU"
    "SieVsfVhXI6p6yaO1A9od6JsrAHHQGQ8VA5XxBU9BwSmVTzYOXC3wdT5CAIvXPbN1CoDqon8r1Hmad8KfYuopAJSxgHJCdIXfFDY"
    "k3bvjsDNj0zgLPCHt8rvAK5SJgMlNgKEFOjlSy4rxPxeaqMdtD9PJk17yK7MovdzGoYGxlyHJb+UGb6rmVm9++uyLe/Yhpap9sRw"
    "2ld+iGgiADC6dnZF2Y1Tal4pxe9dropT2oiH1V/n9fG9Z958MdNSN3E75AgiL9yLVz3BbaU0U3yeFaVWanXa9/lzf4Egk8BayLcJ"
    "+f5asK5+aGf8ovAuKaBY42QAmfNTKy90byRXiwr6GDbQl/hvwikHtpq3LtqgsiCyRDBoc2C8NuHJ2xeQf5fEum/k5xb3tBErxmxx"
    "ljv8VPBYASGoCfh0GALA2CLZFm94Dhnd3DTaESwLtSvwxJpAt9Jvial97I6MszdPGL+zpBKX7wQrsjUFL7oxD2wRbGT32Bno6tc3"
    "eUNHvfiX5QCR8j0l8Ioc8JfB3haqUcnLttXq24zgDrfAjEFkFKjh+9Shy7ve2Ili3RYwVxa2IQsEXRI6Rg7KCqc/O4UpJR7LtBo/"
    "ZB5sQfCicr0rmXoEtVmO+4X9isSoixJYiKRfoJxOUyM99ECrAOM7HD/ZbH4vtjSdDSiG6mR12Iv0sZMcWo1OYVC1kWxKwHE7avqM"
    "jvwq888Wzx2AHdTAPnphOJ/QQP6fa/CzcklBfyCSisP4B2Ky1GfAnjIABpvFoSB0io683tgc1DKPtB8B1NLV8w6AucFRQG63FAZW"
    "C65AXwc4WecA5Pi2MGjPid9f6/PsQWLj+wEwQhZtQdH6lbLkYKR9jtpRdjAdEfohNmTPHFV/2PQzStEb4pMFWPNQfABMIsefEZ4E"
    "DQTptwalkiU/r0xiJBO8f0+yRyit7Qgpalh0VYLfQEapsMaIq8a8SwaA3sf2gW2Jd6jiDZseCfEM+VtluoyiFlW5bXxl1krLGpt8"
    "3sPnze/nx9j370buDW36gEc9AOSbpwnsfcib7bNkLg6Q+bwTpSuk4cY0GGoFnCK3voFd0c+xNzDoSxMrRH5OEY8D77wMjb8B3SZq"
    "5wDG6W81O/s3/CWNkQMWBZhw3F8c1GUOpQugfkdcj4n3ObIAKeEMco6NHuNQAQSg4AbPCYGtzvCR6dd5gJ1aQRkjcOVQGTz5kPhw"
    "2NrZcwWqVaWeCPOqaF0BlClyt6S/bdkDZxYAUgVMcRxF7ySaGDkEciUTVLLH4nqGg+ori29imIrRaqNOzanqr2H9dpyLGM4WK0u/"
    "6Pngf6S378PUhCtCHg4370rkiQmjvs9WyIOuxuQiv4BaK/aRYOewdMjMADgiv6iMhly3hiEpvuwfjp6G66XMhck1+FJTRXHMGYmg"
    "axyoon3NQ0G2ZbUrP4ywIr7o4Hew8F2UtyZCu7GEMZhMrgjDc7JrgbKi2faRWh7tVza5CE+IrXkpMASksUQeuN5YgXFxwOJTpf1Y"
    "w2pQA7M64e/dYSlUfEuUVVPk+rUYkJaJMqUUvY+xyazspC1N0U0h/asi1hPJ3995oYDmwW08z76PEvwgsKH1EjK+af+F/2wI1C8x"
    "pJyYJIGjirzcSk04nsNudcXILPBYVXJVaZA4ifZXOJsTlBZWYxMCB+MBAauvdeql7nOysewof7YMr8T4G6Gk9mHtl9GkfpgIFcUy"
    "gBkG8QO0q85WFv4MO+l+6q2Hs7h1WxpwPLBhflrCpT5C+fod8C3/YfrLDee54vlgk1KPpcaWHGQkv2Uuhw5MoC7AdQ347dtT1l9c"
    "Crx6j+ZQzQEXfRN4NpsbJ3u+wGb02ambEWsFcOXPRtzyk2wre7yvmAByp4kFy9S3RmUrjf8zcR9RNZbpE6drAh2Uxysftn2LU+GK"
    "mgtqTkmQP+JMDqDgBHG/dk4AJlS/CpFQa9AV5819fgw8FbjKch7M6/c23E4tNQ+lABezHSzZGUEMa3paE0hpE/Ks88MYe/qTdgKW"
    "BXtnXzslgdMPMbRq8Hr0xTZAFv8wsji7pnRGnBGSj1dPL/O1GKmyjnNZMQEWJ4zYU4kfIj8+WOIYe7H++K1fSwjfCCVwJSsCE4ra"
    "c3wycxoPLCS73l1HPQEUe06rVt5w+d3KrLYDHaoxbnyGSnILNyrx8HkRS2BuJkfLp+je7s2y0ul4A5ftVrLyL5duLmxR20TKctpJ"
    "OfeSxc0aPZXLmFITlauUA1CmmFN5Fawg7X8e7+2UYDjnk/wl5mbAr0vsvfhMm+W5zFeNNeoxL0yIi2hOv2/L5S6KbsAukjTie2kM"
    "4rpvPfV+2Jjq71AVR6Wv6XpuQ7cCvhpTrT3/tA41LefVkDXPUnLGwK4UaOCKnAplM3nPmHOALZZYWuR8Yb6esdfE3kdyFhjuxDOM"
    "FG003azfIOtWEYW9i5VhfZb9wuVL0BxRAgWs7P588UXyvbOGRWDn0UHvtd1PkQ9mr6VvjRkwMtjEz2u2KJF9H5N3hzniAVRo/1hd"
    "7fnG604wuFxV/mBMGCo0qfEPxLfDNqiJ+mV0TAbl0LxEmsEoJGBnr8beTtxtFBn2uzVvq+PyRwMfCKiMub2+fexeb+K3DkTMCzm5"
    "P2GprQ/qVyjSMEgA2MWzrtRavsKrL0GXAvB655yaXBxjG6xrB1gQv/Mz1Ec42D/hYUr7M212oprin1U8yAHHPnK1UgnPf19LCjy9"
    "YJ8f/bEzP5jp/lZu/PJffjrcWYhHOmdrjnjUJTV37YYl9HqRzIybcvuzzZxJLhv94jog4ACQw1zz6AiBeINgm0op/dt44r2JBOuR"
    "mkxlXvNAYpkC1ALUu0VjRE2WWB65lxRBkUfvj9kWtCgujWbeZLIye0HndqM83Is082t5OCFI+ibnDLQ0hZInPsglVUPviAJjrD7j"
    "P3ElqT8PdEaIMHlenaqLKmeVnNfOVvR6nGdxi4RWk+c7/8wR2jIO+/EIR+2eP0Aq+2n6Q5A4I5B7T30vqvylmpZ6Xn3HnQJYH2ut"
    "0I90MV47iHnHPLrNCtvC7p2dGCMmMwUzQBcttwE6QvI3SMLGq78ntMGRn4EB/pNiRqdB4b4GylOmV1Bv++0RWlkoWNFckGBAxhF+"
    "mikQ2s3eN5GtBlA3wFSMW72jL4SLMH3uxSMsP26okBbUU4DpKSCcnCNJyg7eBnH+az9OYUYlZ5yJOfLmgOfmAGV+0/sFId74qXDt"
    "tWZLixRly4SspoRs0ZMiXjRD/AakAL5JvvB6W5lP1YCn/PhtsPjYj949C9vfU4tyHtsrE1Xv2QtShxUvJBI0mUdX2iedsi+5WFyE"
    "rgrJUSffW84iFG6Kdnh6TgjK8JYq9gLGVr9184xfYMpXMQ+/szfoJZCAngXa/tVQYXolWS3t8YtigCA48tpv5jfb5arzBAh4d1wb"
    "CP6KDYo9wOfKOn0Fxp1y0gRXFpY76SjBo1ZQjB+nIgANRSOPScHIynA1wlJGtJ4ZAFwA/wXd8L/huXxCuFGM1hYUAyUSQFQcgUgP"
    "Et03O71Qe3+u5ojOPWrj0ZTadcX7/qjPiApdMbLxy6E3IhFfL4Ve0o/IvnYowUBJ6Z8FytjcSQgUqrTKBnLpsC7tXeSjfr8FLrkw"
    "zUPpAWSJ4y4aTrzyzP0rQZ8RClEuRWEFyWGfpwhAEZWztNcLO0AlBltbvEkK2xkVFTYmP46YgJMRZLxhL8pxCOpgUYFlX1D1kyZw"
    "Irh80Un+c1Pc5WZ4kD/wWkcpaQMkPAlQZyuvbraZSbdjYW9B9Xu/gg1DGdKqDP3yE0mS2KrR2BPdu+K+79YdEQQpxfN6BkOx3RK1"
    "hUkhShfa84YiUCehBsKylMSpHsbRY8YYs35sbQuB69qZcWoBAf+OeYgz6RG5KkEbp/DnfgEqUlmdtCu2B6msBtxzpA4KoPsbsUuA"
    "U9huZIQwBJzZxtoI8H5UBKiTIzYlROzTgFDgJfgCTzsgr9rTv0EPzzFUWVUQQlMMuawoGNZ2WD4RLH/bTwfdpJNTA770gYMdykeM"
    "YY1zrBDJO4NTdRMHIjVDrz8k2btAwoZqGfTTGBnIPUuDqnit7XIf86tSZ43d9IFzZaxKGSTv4oCF/DmUNF3VYVRi77lUgaQVLZdf"
    "fzm748EWVEA8KMMIr4+gCUmD9aAk3AeGIUM5J551B4O1Yxtgj+2kyCo/LZT6svX0ZdAGbdg2wVMalNdj7XUgE+DlRrcq55+vjR+m"
    "47kORPgK0EeAgbyEE1QrE6SwQAjVj24JioA6HWzB/w9r57HsKJoF4QdiAQIEaIn33gl2EghvBAj79HNu7SZilrPoiI6q6qi+Eub8"
    "eTK/vGMlCz92eMueLg/ucU6gVv51yV90XCuy/Swv7Ul+Q40BR4NiHPvGfQI26WTJiFr0mav0j1WlSpQgOG3VQFUoAvi1pa5dhW1F"
    "ddVtXRohCRjCMYC564yLR5vEiSU/5MQzyWdz+nm8AjZDQJHUsEkhu2a5xUvN9ah/l0EMJW8qdXoiZx6GtZtvdQphn7wXe20rT/I9"
    "rHoNu7aVVOY7nfKfj1xA9LRjg7O6xNvCYpj/Q43BZqXcF1Ps/dmHD9wpgQxnPSnJJNWuyY8NM52wfpTWUjVOSDNsyHw2V6k6pVf5"
    "LvbWruex/dUhPL9AhjsGEVFTB+JOFu9bbIGRbpJ/4jNn7p2d7DHEB7JLu+QSV+q3wRWXJpMPsIleLOa//Z5QtqJTQApHSQppHAX0"
    "wnNkK+yJiUxyZDYm0+fEovnhoyhio9zhsaBRz7b1LQ0VgioPdRutjkzsNAUxn++54jZ/nw9+upVFbk6FUT0csJGw+kRApMbdPhCH"
    "gHVuTE0QZFA4IsoomNCvx2iNt7rdOXXTTMQm7XvfCKnx8nKdhC3kYJcKfzIOzWT5VlQOzf99OBe+qy3nSYLp7pL4ghDZt3DQPWjc"
    "wZEuSLFH/d2XtADyP4qte+6JVjmBMlZykSHK+v6Tl8pYz1TwpHDTW2ZsQ8sffHrJmhWe62uQg1sMj4jyZWIi97vKuvRXrbJuETcG"
    "VHDgW1nd5bPF11ni9pdOKRiNjktoRzXDn7xna8Ppo01EV9t+3d5FCSGUIIDXdV5zJnsAlWYHSTcD+alRXFmEBEbIFNxyz32nc5xZ"
    "aXCBOATIvZ12DfdcGsHbWEykpJp1flmRJuLvVUIkN2JGwXZ6WL9dZJvVUxiAxIAd6FGUl+ZxqnYjIej4+iwi9p4lc+kW45ngcM7o"
    "aW3G0lR1SaV8jU7scXM+RSn2fWt7Z0ohvAsimfyYEkllfOnb2FbTIDY08m5vo9lZXknaRvrNGM0VwuPp5IVwZ+l0tLz7+hyktLHj"
    "os8eS5UCnsH2efVLkg9h+jhv8o0QtnCyYYezX7BjSgkmiPKzUTUMBmgd1+l8tOuQ2etMwpS5SUntQlSLedmX2Ri+MEL80Pq6nEVW"
    "G/CjspwcYtAN37JJvDv42IB1wE2kKrqDtZptFve9eKHPzZMJ+AnVn2aJTl1JER7CWCIEfKCwl7+sR4DANYMzQixMnMdru+VraM2J"
    "64bK0mfdjV8rDzgmmRocwG/JR4VDJ+rAAmO7fvj121WF8T0Iozes4zAY36qwoLktmC9n8JOOoH/qRgKQhtdOuuzswy8BqYP5cvpH"
    "cM5sdNmoki9XJGhifu61Xo4DF/9Yopyq1C+PL26Uun3+8vJeVOXWIJdi7QhTK+tKqDuMQQQbSdUHwBcC+UBx8NPlMAXOGLXtIy09"
    "TP3+sUxsanCctbfyubjIzL3rNfVu2f3FJsiskAP/qZWnpbsgAlD0Bx7u78fFSIcA0mSfNmoWkqw6ac+gzj1Oj2T7++hhQ97UZCoe"
    "71a85Tvf+8kZpCi15knlLl4rSRg4rcNjht/GqbpsQj1IMJYXtEBhxM/2XpzYh+8W5NysbFSlZaMc0lWu+GxexzOEbShEngVyZ/DB"
    "p8Jdi8Ah7fKqOoex8Ri4bi3XCudnd+GEEANkQ6E/0Q/a9GRauOBFkn+qFrF8G22vs5bbOdTkQBZ4EZIDbzjLRZEnEsHgNMwGqe82"
    "r0t8DPyzeoCyPukrH/pKpfblG30/zut03YF4z6NxvHkGmCd0ZDnt3FbEGEb0KbWFB6MwUFkgdszGQoSKxkG8RIvQpMFt+wp8C01R"
    "htR2bYRSfiAaClMwZr0jVhAlM4UcqoiztQh7wRIEx7VV1akGNVF7iF8yWG/egT6XkuK76NnCPFuSU2EFqawjqHf7+XCsotBKZrIP"
    "d/8edzCbDQzyObzkaGHGfi2+4Va/2LT2+r5ObGuDRnYwEb6kr7v9Y/jSS/PLZh6PNxhryA/cZ2QP4UYsMvSSAGnU14OZ0nlI+l5p"
    "E6O0eJgOPA5+OZycU9ghvWX5tV/kre+jSGv9v3AOt45GRL6ej402nJephJG/0uzCP8qhmjI/ttfb3k2fPoiuo8+fIDTfEE7lKsg5"
    "QYrUh33P1Ryg4RNKvRcY6lZtBeFaAIsxnMJXbDKLi1TcHttw95qgdX2qGBW3ARNVmHScUo/w39QlAdwcgRbDIB+yne8K/Lff8/TH"
    "YkkG4UV3Xt91TOODDZ7AUW+zQsBBKMGb6s6GjG4IBvxIUvazutkvtLALjAleorwZN6Zq3kdf6ci3k/DEsef7J1yewKLYDZpTyb6C"
    "9MhiGgAdydVFAYEy2m+IqPmKiUFK49nFxBVbICKIVXn/KA9KAYPKFzMHQ3r1GNaWa4AYkL//xosGnqO4htcyUd1TDgWr2wcicsgJ"
    "HXRScysxeUdesJR+lc0IKVaZ+2rg9vIWYrhby6gJodBfEntvBhct8UNkeo7irT5atydZgddMPMhf4R8rO4i7s7+jylLAk2zgvNTm"
    "rA1CES91MHk08PycF5S8c7WgkGMYcOD2WvM0oumRLHcpTfelcdMxWtrl/kyN1PSeNKewk4lV7RSAD9Iwxe8TJsbtcNkl/OhzvWWM"
    "2cApwUixqa3ZD5i5tSztR9KFlWEfMKRJnddLvAC6MUUQhQDbfPp0j6Ut+bD8dkIHIQT7AUatTQrbTp5PbIvvp2vOaqKJVf1acpxV"
    "IYSybXa1m9/653cKlzX3zMD6MQDACFYSfRa72fdGRnyYXCXK+/vBVLXS32LmwsejuZlP3mMFN949E/C2NAw8jo3XOBzTSyr2XutR"
    "2i7D7y48Vm8LF9DAF8KFz8SzniioTcqt9zPORrTPVVYKTpyBtPJYir/lUXUG2sOD1qHpLmH1MLQATUE6/bHljgMrqDvYmW4SBDLm"
    "UfS5D6RInfWB1u23CoFc8tUCMha8T8uRbVCxkgdhIu6oCQ3RW7zqhq+mkYqtvsDxWWmhcHn1zQsaGcwl9s91y4WXYu37PehkAsHH"
    "JGmcS9MQVVC+FRVT52riCwC7iGPrZSJF71DYUWfI+MknAQshDDNVpDm9B3hkSdYJkYj7+j1lW4iv7TkGsuvhAo+gQ4cs/I1L3izZ"
    "LKM0rNmHf53WyhlVptAjEa6Pe1M+t/6Z4c/QelZAJDBugQayBCSkcqtw9UrVih3cncbvSnP3xpz7in+8mnchCd9nTTXW8Giy6SUi"
    "4RB3BQC+yA4p9WekQK/GzSBIXPn688KZDp6Hmgq4ITpb8OpeAKdiAzyS6Q4MvoZodb4gI8rdiUFmeRB1AzbqFGDnHFXHZQuMTHLW"
    "d5/RFZLTtOGYKvO1mUzszo65Ce//ayLhzBJ+kRq8dsZ20uD0r8EAiggvXjK2BgiPo6omGcsT9AXLQCWNSMIf7skbXusb0NU6Uz4m"
    "TzQl8V3pfHH+uCw/01y6w9UVyUx8U8c9DX8kcNBKRX7W8jZKtVgC8SXin5p95w2EZryPh4VDW55aKHkns/BV4UOQtuqjMSxqInrg"
    "NtArtv3mficnufczAvgCmZ3BoHpo7s8F/8W7QJ2cJxE4afgc6wC0zgT8E26tj3cmSkVnsFeg7iB89tHi6ygHODDG3Ghi6z9Hhuyg"
    "JJQayMF9lN63RFdMMN2nLOktWRQD/hC5P0SbXKb2vcaaiKqhSJzTpwAZB1Z6Ln5ImMNZz7je7UUs7VbuF7vvMtrErAR8R2J0QbeP"
    "ZD1Xlm84tb6rI4J/saXoUcFDlewUfiTTumAn/SgmF8YTLuhi5ZnGbwZESiXyn2fZgv5lDZ/1oLCcQmS9vl1edWqvBWAeMG/IB+w6"
    "OVokLJJr1W6wxoRdiHLEnnyReSHn+vB23l3E3sB6F58MfE6en2yfPTYSsO5Ubl5aazyId6FKbfJLZPBSnhuQArtpWsFueFp83w7w"
    "pmq7DjIcg/h9dfaXr7Wk6cQyNF3subtMB4bfUdgRQ87DghG+GXcTB8T0u9duCNTickF0o56ZBumTosw38BjzVfWcQ1D5oHr8HVEH"
    "nL0zPjHUEC1+BgGYiU03aX5ceYkAe00JyXHE6tt7Im09c+ifaKpmxQQESOkAfaNm2It/7/dPWW4CLAIjHs4d0RzpuKazYJSh0+hF"
    "27+n2t1AyFJ3dFVYAYVQ4B3skzZT9q4Tf4fm4kcRTWjH8Q4gZJk0pCohD9dQKUFMJSRoLmHPERl85PpuBLno70I3G/ooizVF0jMm"
    "inKi9jfGXrHEIsm1mk+u2X7Ga6F38JojX7t88eDlRdsN6IrgCkQ9VfkQQV0ctGCeXOkEBwAl3z9ZAP8TI38hdzpj/MixlY5/p4M3"
    "McgccSn13kWHHhaFguRagj18iCREQ+502QzBqEH9WCMV0BpGl/uTcHbFDNpPBCMm9SVBwBAjsgFWYsiSgAkNRIAhhLXyax7vAmxh"
    "KDAZJX2/1Jvh5/eLo0zEY+AFtjuPhjLgfa+v0iOcyyn98YDiKtN4hE0kQEjngJj03h8zzTfaz2ONbZJCYYq3hO9vBiO8LuRpikQ/"
    "FxxPkBjQUUphYgR1ZBUR4i5z7PWZwnPVd3dR7YLl5YGG0U/ym4+N3NC0Zgcn2fZRKiBELpYCVAb2PE7BHolZ94ECAyqPvkdPu6hh"
    "QUlLDGbRmHbpcDAX/O5jkc8Jhm2LT95PJe7wkGeiVfXZ6QUkJVoHw6zJ2X861hu/GM+ru/D95sge59OXcxl/Z+lQ2Dv8gYgMYz7a"
    "LAq/4YsPZsmiKOdbizFfEiyZqi1gCwzbtw8COTuA6JX9UW53lH/3BKkpWRvfVaduxCUqKmDTJmVJEmWit5DeRj1UxhETMs1Xtydz"
    "xK+t9HtAjoDks1f9/hA0zmB6CPdMeHufYTy+rAZAGeCuwRwSAGAPGAN6RjLgiQ/KAlB50jgLGMtOxJue07oqx/4HjEE4Wl+3A5X3"
    "V1ulmhH8UnmUTClmNYnC6nTqm+OrcrArU0G4isEEenylBLYYz3IM7q6BIBT9W2Uisoqm+zv/XD9Xl0SzYMMsNccp/mJgBXceeCcq"
    "Lz/mQX5LN3pjvKGhEXsGCo2T+gkfHYl/9BP4bTWiFVuw+xpi2zXxT/McCTuP1OOrxDxgDP6p5sDBuuf2kR+rQlgP+FfkmJaHoarH"
    "S1tK8GvqrPqbf4q/AuXQAjOV5341ktFh6BpqmyOBNvvHv4JpcwPJ7qtZqgixg8m44LpZn695mrQm3rv9NPhGavVnuPm6EKxglI1k"
    "T+PKEpQIHaYqEjfSjbsDW7H+rlRXO/01EqStmdpDs/n65FseX3B7/pb+yf30sZCk98+bwF+/fgDPQt710u1QOah5icwKdtmEGYfT"
    "l9o6Vi7Y39gG8QdMKO1id+h03aeDjEKQskn+s7YsU7WZKoV9LQPQxsYoeFYoISU79HF78CEDh97b3P+mw5kXuLyLJ1BmAxlWT5Zw"
    "NXsNowGELhNEVKO3jo309UjWqiHMR6MKsBPxHNBe3jAynbk8JhswG1f224VarTJHMSFY55Q3eHl3m/qoklWuFX14/ur9zlvrfGou"
    "LLSipK91WZV/xwfSWg6IGa2Zf9z2S7+M9B3qF0b6WIt5vL0DLXGI8Dw4mzfrtACc68uzA1qdOcYcY5axCe+IXeFTeJgCdmvAR/j/"
    "az9EpxVkVb/vrXsfd/euwWgypLi/iV8LLjNr/JpBF4DxQGRfPlgc1rBXTX6/vFGFU90YhO4vOp0OnL/OArgZCdP9qglfQQ9OiKl5"
    "OaQ2x1brYiIi0jH1sluO9TqeG1ghiqnCOx+rO5FFIAcuS9IlpKaSpG0tbW9UsCKL+h2PvtNb+KzR/INkFV/F5dh6AqiNb0fCJe34"
    "PeIkDN0mjN4u7l7hoOho3MZfnQJWDxYE3vdRwk3zoBEIHucEPaZjcgLxEDbs94+NPJAbPIoBZsuG1tAVW08Y4uukaJ+9cRPgv6S7"
    "O9uMdGr3AR5YS4z4e/wZcblx/Zzv2tkiGxAcRRQIJvlvkA6WmVEqGmDzKoxv73en6QZMOVcwVoqIDQX/a1IqudZbcD07OEOvFULC"
    "WJK+P3METue7BrnkqTBV2oVdY8ZDKqZci3cFe/rwV4N5jhMspLV1lWj51zO0+Zb6PT6KxbxTbHvw9cSHclfESuARD7r847Nycu3/"
    "8DrGlnZ/PwRPFtyPG00+HEXQNQvzUEFBEG6+YlzbyDSBQ3mOTW1fRVhUwHpuapwmYUlAT3n4xiS/ymUDJtJbbhayz+S4fO19RfkO"
    "zCRVvgvYj2VPAjRbDg6y9+s57aebZfhaGK3IK4GAdPQqltyrOwmfDwiL1YkXmLhUSijTDSw46Yv3ZgA6Ttmj/QmaedzWG3PBcUi+"
    "Zix5IBvwq0KTNo7hyS718baEGFFlNgZaiMJ/cAa1GwXZ5+Q2ORF42N+8yzJpeoc/kh2oB9NNo2fsVxZzuAuZ3WUJ63W02RXYlH4u"
    "tB98+hOWsbs0ThGA3CCd6aI/pNL7LfdAwhOwpq5eQhHg+jrTKkqlHI3u+yC/V6aN2TOFV94JzmhgDFcInOjOm99DeZNjBcDYST/b"
    "wx1fiCO5QvZruknWOrwlwEYzzGIyhZV5L+CgLAOAZgrz+dz43SfeEIR2u2D1/NA9febB9J/8Q2X2FliuIiIA7/kMVvaS3iigDunb"
    "gs56/6hXpChAuZDSUZk72rP0651uCCQkUCetbtsLGUy8q39DwjWf/cVc5+eyXpDD76bsfW4Fuq3O0Sz4O7VKKIK6N+pHRjeac/nb"
    "92EVoOwQFxd0dPMS73tU5PXdDHli6X5b/uAyDnNeKuBmJ77UP8X2/VI5wB4KBF2Jx5U6+OD8Ds//CVaV6eEtd9nKp0Pw08KN8aKB"
    "A7beVgjlbbxGgAH1ba19/ngQyqNAggn/+kaDFtu8GPF6zhix0jnytB+9hrGzBF7wXaiZbF/yQyHfXi51kIIV6L7LgR82Xy3sEFCC"
    "+tYOkwJ3fOLx6+XBXhrscU5e+y8aELrv14d1sXenTo288VwPXkuuoneg5ZB5/YIgPDp5Bnnhb+sr/gCBPLgiCxg+6pbTeKQ/7jT8"
    "FYVRG9iAeuvbCBBZTCxlpp9iCTkEXkly/r78LCwsxk2ZN1o4EIR+dZ+FIObbz6ZeDAnxuYvqqU+X3mxnWz8F4bwBJfmw0H4/Sn+7"
    "QrRjdQp7664DIC5ZIyGPjFnz596ddXRd+BqhKcIjO/+ZaIXAWSz4EOu3tOxaZxmjhWxQj31wA9psfgaoGy/ZIyGyalLZSAd99Wvy"
    "JSwGSG+/ZPhCz7vzcx57Qr8fc5nhAMSINNJw/Ea5GdMO+amCwErrDf607S336IvATxL95UN0s+3C//lWcF88qbAvBFE7xFm9i/pN"
    "63Xe+oJ2IBsF/JWn+1hWHy0+BAM/3JOxI6A8A+UNf6zztlXzBvtHEnsw9CJyF/OYDEIBDEnHJl4t9lXwiBzvZqcPB6ZuXpiws5nv"
    "2D3+3jwIjJ935vf8aywg6OXGTI/tjU8zhTh3xDw2KWvH3Li7yvhB48cbMMsa6LP48chMgURYVZe8uM3O7yJqQIhVWXjH/rqU/c74"
    "Q/hsGW2JN2KcHYcInhKdKhAQvmqUuE8JF9xYUaWsIR7pHKWVD/7MH8gJK3HrRTyY8QWWwjmVXlgv6vIphFqf/rwwE/Iejd8dUOL7"
    "+6xaewuu9fr3Aq/t359/fuGbQ4rnr7tdKCbdCtyirjkslOpVnsEpn4slw32+rivnoPdN3t5CswQoDYJyAHrxq+s5wgooADqyOg+l"
    "DGC6qse+o2OYgAyWUCcJCVWT/CWJq3AfjVJug2vg35C4faXpE9c5jl7dRs8X0eAD1r/AfyvyCfbjHUhITcykwI05oP371hayN3wl"
    "oFAAAvpZBF92xjy9Z8OpVzGWYXd+rGE8qA3IMBvpuZrmx7yn2d1tMiOtit/rezpHZvBh0GPWRAmppQn+pUvpkC6vy7iS7/rE3+8Y"
    "IpEIoPXQe1dHjIA9HOsRbEQp12K+vSn0tcXg7PZqjrUuiAhmxFBXNtHcvcvCIXqwPe+kA1RbrZdM9fQH2A6sggBSX2JCIwHsZd7N"
    "Of/UyYYxX8WeXmdCTkmrGfgwYmqD6Ngw2glzmRQNxtLbjRCfv+9krlSplWDElzTFB5NssqoUpCl+wMHzwe/y/WqEuJDEtP2GOtXo"
    "ibnXBQKRO4CGJ6/X+zy2GwoRH+5twvYNAJ0E/a4Kh8a765Gue+8o+QUvwa/9nI99ulNIqgMiW8+HEpiM7jqXCWCS4YA+8pr/YlWO"
    "N0LdML7n7W2Kn18Sgpel0x/lJYBBhc4ZAF1Ob1jqfQm9tZ5b/QIR3vNufG1JqmS4fit+uReGNRLs+W3ZreABth9ADvsOe6OYNeW7"
    "jjY/r5Z6QUbyq6gbQR0URTGfGwwgzzyyCYUo0nAmgHyFEngg0gzWcOwc+eBAjBruAZUb9CLFdPHGiE66cTnMZyQc1MAQieRO7hVS"
    "vg3xXzYW46QXzoj1lcgieErHZVG/6SYlMP+4sIpYXfWEdzxX7pzoqWADX1jYYaapK0twb9bJGKPdwrnuAXF6EVrjVO3ORV/xq4eR"
    "HOgVV521CGUAZd/kqdAMsvzUb85H95zUOvvyQy/UAhR6G893zMOQfvjcJmujHrAIuj4CgjRmgP4WEmWEuTNfXDG9RyT5H3EfKAqb"
    "/4pa/09pnyES/yvtE9+IYYDqi4GQUVTTpZwFGuAlqzupgD6W13FtZSC1aa3aHwPkLnqzpzJI9PTvuHjlskuZOD5cUUIsxYo1l3WT"
    "cWYs706SuTqeYD5TLrde1OCoz66YCqlmeGltzueTO+C0d9quLGkWWbKm+KSgaooF+1fa8riIDfA59gi4lT57Ug9PmG+PB5C2bq80"
    "pyv6iFm9ZG+ltKCmxk+KV4K/zvkFYlTbEvF7CZ9PoL+NBraHOCGD7+wmw9tK3kXfphMfw9J37JUye2vBUMjWrBnurIixrKyZV9Yv"
    "AbD5TZZtxPALB2HdDecq8BdXi7kemCe/niu1UI95aG42D3FEJMSn5ioWrkzcaxFZvjqY3brUj3JWJVmKTfdObTIIub8Ia1/kClYN"
    "CdBCRa/lt5tU+Sw1Rwj6nO7JkqkPessPVrEdZb29s+lvX2Z8iJm+bwBaMtZrU6gyV8Qp1L7atw2nrg1r+Ofetea9bc2uTYLFhgmI"
    "yzucjFtrFmLT7LlBNrX64QS87F2McWmWhNgm3riVqN6WgXN6FPazPHItFaf7YShpvD5G7C4a7AKeCziq2BUcFit4OlScrME/VjUA"
    "rOJ5jptxLhOtMfHwu0V5DJ65SQdLBmS4F5bmY4BpKk4BDTv3W9QklNmrDTULpvAnTnQVKA5POBa47MhFyE+CfDb1BncTY2NQZpAS"
    "T6UnF+qD3/ESXecvnQEhX8AcYcfqwSS4XMLPxAVv6yEC/5Jn1fdhfn/M0NKEt+57W4oGcVUHn4tA7WWuzZBtFMR5S0XPYugtE4iw"
    "pvzmGlnmqp4dQYjg+05kKSUEkO5ITSc7h7cOrLH6Atz5dVpjr7A/DpyLArtYcU6GUdMHmrXJuDRL/eI5jeC1iT1E/cfRTiH+DB+r"
    "PaLqh0HZ6cwifjaR3WjvetDwGUB3Cfie8xfsJoMT9anADXx+7UYNjum+r4Vp0IV+Qa5QEuJJEvJdPpojrKBjmBmUtqT5O0SfAUS9"
    "Fquapn49IMljwNgkYSTBn5CvwgduE9rfggNN836qNlzr5dBu4ipjciwAIw5ULYAFMuxKvOWNvk/rBnHqBgdzxTeAIhDz7QFXl72z"
    "LwGG4hiWD0CDbExZaIvjKZ41XASRelQ7ScNe74qThINvPYQQDp41ACi9lzcgUMT+cSFAv5cenhFcoIOGAyvJA/Ht51+PFwWkk2dw"
    "DEF/VSFHAE4r3soMVsvaqUYQzUSXPS8D3OzcHljXWDpqWt4IuNgz8vV9weJMZj/dgO51fzVMvwGqGGoBCgRm6a8THZNZA6elv2/S"
    "1MWzzLIFtcKoD/acnqaJHs/wm/ygCn8BNGHm82HrhiFJSFnRCrUo7ub5jcR0Bk1lAhuwMgd5DucJ6h4V6G3/9TcBAy7g9O6RHgJ6"
    "QgCNBr3Uem0PsNXf1luQGKOI5AWW/vP5ukv693EjgeiXuuk9Grp1+tjj8AwLEsH21mXdTzB5mMYd8Q+cRdJwYff1B+VRYVSjVFJb"
    "e0aHFN7DmHpmIKDgQb7QKI1nD7AjUj10g6Dga9AOzF2kTqIugBSIG2muPsDQpoyTOd/w0iDGmwvL2B+h2AMA5qEvibCTNenVCsSS"
    "+HW8Hp+7OYpUz5A9kHUHpL7BLv++KhAolpbl9iYGQT+x8fd2T9P6mu/sBICzu4jjjkMY0392H524aLQU2N0kvoedErR1GZkf+ppy"
    "EuIFiLgywd8U8kI+ceGAo+SR/YbnW+jzFyx8up9PfpDB8lSBL3/ZC1sqbT7vCQH8akYNbab6dts77r5sYKMjLo4ExIiOJZXz/Pf7"
    "IS2QeKHgBWAUhfOyo+uD0F8/6qLvayVDXaneisYSAlBG1Ji7Lw7itctKZYnIRcQGoav7HbxbB6w5CQwD7IerXSNMS7F+ey2Z9Lin"
    "hT3EtwcJlTGWfLvjwFhruiHNG+A70t3tGCYzwHTKWH46+YsV4cTomafQnGFGAEYij2QBwhQ85W+F3v49/36KMwQ9gNm/AEqA6o75"
    "kSFvXD9qy6coi8rfcDwrb5AMHJDHYxguZkp+Dv7u+S+CP3RySmzwLxTG/EQRCtIF7TQ8SOTbWjr0WeZrV5o8f5ctFvqnYFrr2Kl9"
    "iClO9oLoELLzLNDXCv/9W+++SeRA9sW6/COeO/AH/eYP3Jx3GMo2GhhjOMQykrjHmDBCM9jIYXgtvIRyyRE6ecPRAbiEenzb3oQW"
    "ztF97tMqGT6saEh04oKBaXrdNzR3Vttxxa2VuRDLXRQKGkSr9cC3A7+eSM8ngNqDXWLSj8J3s2iSzqohLUfkCCYA76C9SlPBrzbh"
    "2yqQnFsAUE5wWHOs0jTJNW/AZh2U0gXjGPH0PPDDwwOEhVcKxMaxjX2XG2SWzqdbvGwcOoqiW+JX8ASPzAFqHfLb44YuvIOQy7IR"
    "gCfgrv7FkwwnN+EFxUT4Y15sqHqwXJOvx1WE4cJjVVnw9uJFfJ4gEN4IM4DOJ5wqOfCv/b3igbWPIIg1M81I2/qeKNVVZsIyw4rp"
    "DY8X0tGTMFO4q/73+48X+rB0RgIGE43f13eV8C94Iy4yMczdSn/QpWOhUQ2VLI8fmgomyw+AUeY7en8DZgDnf884bxjBVXLigiOv"
    "AylJf2vqjfljh2JcxwGR6mEb9EoBQ15hFp34FV0C7yb81fsOgToSMVfjSx7VMKyCG3r3WjYsqyMXXFH5Ugj1qKGWzft6/77O6wmF"
    "UjL0FSwx/nYp0YWIJ/ed1IbleG/IiHO3Ofd62Q7aq5+Sx3hWGCn7m7VAFmcxGCG+tp68KoP9Uj9bkwz4zXvGbjUH/XPcnkWCu4Nl"
    "qdjlGtHwIAp7UdRgSVdzCfORpTWE5h12NAPE8+GP6duMhlCpIqnq2Iff+qU0JMy+7sXvQf3xJTzcY/C9JXSgSNUJCAoe5G9eu6uB"
    "ZfximJLGb6h3RGOXVCt2fojCAC/VgZKlnPmN53iWuueYw1OAIV45nwbTr2PdSn0KGf8NBtR/a4INYXagl3TJiE6O9vkBh19CcPzm"
    "sfNeVI204CQNHQEPsJkZ2hjNShYpGJrfi8ckNCBrdiEdTkM2hPZIwr154ZevFhuLQthutcubSz2hE1Z+FX4W7S6v7Ha6c49O5YhM"
    "JkjndVdaWrOvHwOM+PBrkhabcTucdL18euv489NNMDe/nfajOrn6oaOQlqEAyI7vzenancx2JeN3wEip+QS20cT7xNQH951Ti3Zw"
    "0/xZybBxDpT3QSoAcWB5VINF1mBvPnn+IC9N60fQrxsO/iUqKF2fkyEriE/kXFqNDF9KLFBMDV8MzysgRT2Rtz8B+kgHYQT9lL1y"
    "za17HTWfnvD1cxEL5nEIv6SaeuDQA6S+PF/PPKFMqu/zeCZl62dGbLzBqq9zlWhx820dno/80hYSnJxv68fd5lf1cxNvj1T97NSS"
    "qWGQiV63uNqS+JWH9jsFCHGAZyxYp0colRoHOFtVXxmKj6Cg4Jl83tin2/fsmifI8bgxmBM/winDPlXVPnHSICVqjTz+BA8oApsF"
    "zLpdki65uspU0OtkssFvhsyYTjrZK+oFr3OBsdn6nlAtLlDeZTbF0p9MAFQy/3wqRYC4N19+WO0S3X+zO2QsXuWIAhWukerjBf11"
    "auaPNwyX/xY4t9ZMD3WcUFQWRnollBFmSnJFTPUDrFRgPq3sKELPzJpbL8DRcv2PDCq8hmOp/GcbLm48L0BzxmPFzRe+AOOwWF3v"
    "+VRIYNhReZPOk9+6jejXHana5l2KeKFbZTKR5AI+BFAYSDQwmLvFFDu+vn+nmfG1QsAqR8QZqt4msPagBH9nOOOk+W7jlkcZ0Mm+"
    "LQTk+MffZJOvoW3meVtLtPFKFJF/IJKqhwsmOHn0Of7s3T1+CiO8nQQ6xw2clloVYtdI7WRlolVXDDAI5Oj6l457/vT08L8txgP+"
    "ch4iNLhAw+sgo/8YO5AIKzMuTVyvsQD7dSCQY3xAKwY4BC88XvPy5A7ee2cuR0NcoREsgFro06wDJJTp172wYJlqfHdt0b1Whh7L"
    "8bElhEoLFA/FKAXK4A+0VKHqCb5VtmSvnyWrlWmQJ/w6u3+eZvQV3pjE77LKMeNN51YoEs0w+UblA3nXLCBiPqAcQo34xNJ9j+Us"
    "+E4g+i4N6P1OIKKcO3BIzmAeO4MtZYb7G/LHcOHn3LUe/ALxaedRAf85e5eBGqG/O4vWH+uV17yoWu33Nc4vPBuBE5LLDPTqBNPT"
    "2MrULng444kU/JX5wSS7jaBmTGOKkEMtQv78RL9yeJyOCHiBscOWst9RsM0oLRATGKU3YqYchQN04HNgcmWWSc65xdLvwzI1Pqp7"
    "ySqCCSVVWuCWQiw/bwmhv4BOjM5v9tHcaBFOk64JVH23QKni5STA5AYsmr9nxbn7Q8988DBsv6Z+bhDG3QZymQ3pFDN+Vcrx/fHg"
    "PH9iK2tOLAA6ErhKfLn7udQhEB2p/U4SvkBtfVo9eVlEwelP4H+p+iHsFpNDQ+JRufD0FnBVjoBNDVJQPBpuWw0uUIRFLfNXsa1/"
    "ExMZX9UNAk78kNoNmylO++jwlK6iIlSdO8NDTryRX2G3+DvAmY0xdSXA9d6pQP7kMIWgHj/O1CalCEpJOoVkZfv5FLv2tnqcRaAT"
    "QDDDg+LXQFTB7ghPjFeUz3765giA4PD2G4ShXj5+++3AC08CH/aToWzlAT+YrpmNlQGd/Bd4Ub34sNMGsgQvx5zO3otelPjX3lgs"
    "QHOJRmLdKYd4na75POxfYXP7Iq1k5s6bFUHwRyn4DwP0KcjT1c/huoP0uxGhc9uu+lVcTEcjXGdq0LtlzsLbnzt4foCgh0DExcSK"
    "Bor9KCjcRJe0hKQPFG5s7asDdYAPWO8nQPmMqfk+0PUFPomXzBJTn2HJbv5UDktPthrYMfdNyUTNLlp7+oCWEYZV/ULrbAefq3T4"
    "4DhQUlD+JfwLBjOn2hqGuz1D6DQBdtpSZQbU3ykrswa+slvQt1GgqzZk9s+CBjzIN4LqCDuwsEwg9OYDUnqfkoWNja8BoGFXih37"
    "+/VH4c5pgME2Y6N0haOqVN2XpfInAWmssBUXYrRv1yCcoKIO0eagmpQjIFZ8w9WWcVswDRuhOllhdg7TM1CmewH7K6iD+XtmIUrc"
    "3xJWVMjycKAHBuo2weusuMHrrUA64M1iwzuxLS5/UzcFkH1Ypa9y+z4A+DkzHSTS4PWNQcitlRlW010W4PKxQ1Vf0HhMtBkKAgxl"
    "FZ9wymEFjwW4hp4T9szJw/9Ql72BnnD0hR3EMiMsFQaFUTt6H8g4PRoeNMXmS4WRAxDsRQO13jRNfFlvQmb2BmYMlGRZB0T5uN+A"
    "qemvlDnTAuQW/tg+4C2uPH2CoEM4CxoSM9BZxSZ/jTc3BCgpRGaASh8qe/Z1VCwRWFm2vH59/hHdvobEo8I3eJCy6oHIagA48miX"
    "7w23Qr4G8xed1tDelmQVWC5ZgSoihTR1iSIpgYVL1ejOFtwxRye4zA2/kS+uBKLi7oE05eK/OGBK4jPBZrUhAyBLo0foH2AJ4b+R"
    "NTrWAWgBmf2mneW2YVKCqi7E/KkD1BUWSseH7XGTQ0LUhy0wCCHieBOhewAR4YNF+RXuVcN8yDo/evrrJqN6L3fVE0RyB0/4Gmqg"
    "PyzBphaPsfdH+EmliVZ91Z+5XrZMuAccujDuNP/Is83Dbz9IIGma7oXtEX+hRVEkz5hckA4HMLYrNL/Z3as0NJ7am+dn6kQp/ZHf"
    "0hCYeddk4ReINzhNZqyN6clxgDkVztBCUoq5VUqi3+DWnnAcigYFvJMoW73BGgrs49peL/KHiouxkrSQe0AIEwgI5efWSwgQLwwp"
    "Px4u1qBvb3VNn5vvFjg6A5ax1Ctf0bxGkk88TicmWd0CGo2SWAEtWXxpLuc4T182aWrOIt5QJsMluAgNl18X3jrfYX5q2e/kbQEe"
    "rcljHacXDAP0fZewr3FexwyNUyvdbSXYQU5D9eCR6gnwD+8mPg+0dbDrQRvpjN5XBK3mIHNUbrLuqjl2KvOX5kjKwuKFq5yg0IMH"
    "qysnMoL6E54ZQSQVQhP5rgKmoh1dBIXV4RnmkM0iMyi5mXFo93mHN+sfFwBQLGGDPEPo4dC8Dok07XNNOWXcLvay2wh6VnSz6I18"
    "geLvk40MFUKiqpyInfSDlajXUvAarETvXbqV5J5VGhdoUyIo3dKkAF17OQYIjPAkh5+iVkrSjM4693cMdBdxKWD2tka8kRXsUUTV"
    "wdxzHN4PfzPoE3Xfu+m4AHgKWFZZXooQcz4FSF4QvH++uLE5nuIcLrAK3VJ8yXaD32Bfqqq3gQe+zp2PM9NNDIm5lNQFPl0YSVzi"
    "lhxrcgG/FlU1AO69/s2J1MXwTAkHLhf8QUTUkGjikP/6AUIiirIAp3uDilm5hiFarQEtgkOquIINK3uXoJ9oY/cCWp1CVTU0D+nA"
    "h/m5JVlQhy58XLQAKW+kyjPTwKGbRoVGCZHgb+BDko3sx2vcLqMivMMLqBkxaUvhovrHBuqy8AoGlkJ4MkPBDs9D4SSQDB5n0+/I"
    "R4P7uYzgOmGtfA5++zf94UyxlKnqM8/SlG4Mw5MwjVNGhayL22AfD+jFVARMsNeHlFlS38GyG33sFyHf4SvXpVB1NSAXwBH1Fyp+"
    "GSSxtxjQbsYac1OyTY0/Ghoame5P2Mwd8CWgOCT90PUhCLiDlon15+JNBJ71mwE6NQej15Y05D3wSppAn4nB1cf/wMTEDQ2bRLru"
    "yRwePvoVjNCX55dg5xmiy66M2w00BVUXDbUiIVEsJvgLd+ZbAyN2/3svcEYN0caXLsqgKJoWNUPruHyw5RCaMS4Zup/lysuzmoXO"
    "S0SX4HP4CVBGbwCQ+/ksqu1Fz4FQOj2/5chWweHU+HwL2/29bQThTlTfdx7kuxLdgKyP8g30Ixvt1IbkJiaGufBtVgNB4Dprq6W7"
    "lxn4NrhEg+BsSRIol5FvA80bwBgTFu7JCU2KwJlqOB7w/HAOATOQi/x1gRA2Ckh/vGeeUXQjKv/iHYEpOrnSIcWVjIqYnG0mzD39"
    "sSd4WozsY9RDkENYYKgjK8SFsN8O4MkMAWF+gv3JQRWHY2pySSlZjjho1c3DUPr33NG3BH2mo1vmnOr5gzeZDKQgUOtA90+THfoQ"
    "19kmF7VoZUky7xcbHQWXcAKKblzjw8AAiJYnjSVUV0Bbd3PQJOwp4YX8zJD8U4JiIpb70A53EQpkq5f6ZnugxHzu+IcGfW+uoCsu"
    "f+5IeYxPc+tD/d4AkSEGpqKg3e8k/312UkpSpn3NuYJsuOcc2g0qW7gH9H9nGZFCB2+Y5cAg2/YXbJknc/ggYO0AWLssMlSkpU9S"
    "hXrwJZggSezWTAwaKTCuIhsxy9qmKL3/gosVYL27kmVP1XMEiU0uyN5AfESDrDNzGfeaywQwBOoBY8t+dutIeaZuP4ugKYzJ3bgD"
    "8Z0km+/5A98B1FDhI3Ms5xcoXOINBQo6cz5K2EiZyws+Dld0UOILLK4ZJ2+ubR/aj5Bl3oiB6HVXoKvdpAB3/XKlkBVMhvsCzthy"
    "SONmFdGe1eDMfcBEQ+VgCHN+YN61QP0cVK6BNgJnfVbFhFYPTN+yl+7CPqhhGgsRv/3ShFnxProjBHbLTJYi1KTNzHdw3MktJRCm"
    "pEdunSwfhhM/TT/AHEAfEEgoJpTMittzKw7YjsXAdAYKJ7Vy0D+zISwTzZa4n3/dA6F9+0J+ERS4wH3tn/cT7pmNaHKotDsNwHb3"
    "xxHD5UuisB+axE4HMHgB9Wm5zGUt1N7YYVgDmyFR4vS3g9Ekkc9Z3zM4z0GEBFIPfQYBufX6ZQfVrW0n1h32qKH9IhxPUsXhv5li"
    "HFBuMK9CvolDFW5X/TtmiW9aCswKZDXoegxT6dhezUgApvgNFTSSXPc4dDc86guaCsPegMYlHAbSFXu041uipF2UVH3VqTRUk/3O"
    "qNN9bAHYWHL6KwARxEG2pqw0eLZIoPc1wPR13uH2BXS89oVVaEo1Pmhf5EVbtJQbMcy3YVuSM7tdxhhxXOHAoSlM7m/oGO5vf6IP"
    "6PnX+7HYLVR/gL2f1DmAelRWPiQWmGllYEbjMiyIIM32g2TJSwZwiHME3RtfiFT+oBH6Nk8yNxpvWCfVq0EjRDBFp3d4gskgOgS1"
    "9HpMtBsPQSuLT8g2vHbih+EXnwumGabCaeAgtTHAKLQcXa++zb+dnvR48hSRk1dFv1qynkmu+3TwbFllDw5xcPEeGVh8QdspiV28"
    "MXXZGjH6ZsDMe/ztWT1EBasptzQx1IO/wTXwPJlhF3RIq8D79lREoYObUyKBaJRBWFTfCXiNyvd2/NLl8YdQtY/4NqQ7bVXstnFB"
    "ozjWLBMNU8dGCE+O+k0jbFRDb1qvR2GFNLh0y/04BrSXCX9uOIrl+33F6MUAB7MI3TCOLeeRn+Ic1nwXGiNoY/N6B5s6ejkHXNrw"
    "TKBffP8rKet2Iso7/wVxZbSyDv6xHqxDt+UvWOpSzIj+3gGGLz21zvPVs7ZUA7SzENMaZKhuQ4UmVFYaDGIPu+cuzgJ0+u23rp78"
    "hriysgEnB2Y07eP0wLllwQfAWCG4bcNzMKEh6w1lRAyLH8/mBGagHVLP2poRShKQlDQw0X1zVc3zhPhXDD6mMWyaSkv9ejoiV9Xb"
    "cIYVQ4CgwKQGkwJawDFHPeloKGj0jDW6O0/iacQLXZswrzrq0yFzoKx02QavHUf5tfhf0oJqWyDNoawdG+g+bM0u6hjX1NTz3BJH"
    "VYUKXYEXJR09pkK2vXDrNxQjJF2GsgOBHgIHdBJcSeJwnBvUgn3yZ28AZQDZooVioXYeteVnZg7ZmlWtEjApOHbfpZZEuybb+1Ux"
    "d7aEKQF+KoCKao8kCUc4XcDt+2kBYkyPOQsjVxbM8cRzvNnfmvNjwG4eLdA61clBhKKEVhW7e0c/205oSuhdjezvi2/36vEAg11J"
    "5QDnBxufajdYC58i8EuXP43vHWZTW7hTWUNooDrTZTprGkYSlwmAhkaWQwhPCTB+gelGzMTj9MuqXUqo6dJRIYqy5bFxN7u8C+vx"
    "hQIF4GQtyIadZTgP1sDPiEmYvyMVADGp/S6+oMc/WZMpH1nTBi8mCt/D44WInIyBZvAtrtMsYdEGRZ8cvevv/PoKPJCoQgOyBM8W"
    "Eg86uE83F5hfRn0kmwdnRxY4YfsI3ncWYLPNC1r55oMA4HmACr5PoSWYWl9L8WDtu6F9uQdo06cRJ04GeQF4p8NA9J5Bgp8QaZF2"
    "yTS/8umKwZadQZPIsCT4S5YAA4igH5DGgnajXznqwOBdo+AEZyQ4sPJ4eybQ3wiIubz8mTYEJDUQii3XNZ5gooNBNFsOqAbhaAmW"
    "5wtZ6PDGYBwhk26PoJIKf5QSS31Ra/XNMoAlXNr9Yb70Awo3T6tToaVidZnnr9KXhxzPOT54IJxyZ6lB2brgH+p2dPdawoHc6oN8"
    "RIsNmHATU+a5v7n9Bo+wH2JEcNZue1iEBBINFDZzeDPsW/ABOiyvRPxTPaW9fV1CyLvd1HKrKXkogaEwaOABdO0f6PzYkp8iN8Th"
    "1cHyeDhaCPFBsogAS+XSJyVhIgie27E8wh9i0ihE1QrWNrW3fhKfV2daHUL5WDAMrFaaFri9aazR6hcwTnho7ADJ91YIeRDzbohI"
    "kj2DnmTGiVEGEzze+wzkfGJ7rQNcUt1ACLZxgPjCHUZYwsMBautG9JolDXo9i7pL3CCtVDjzqwdikekPuyD9cYtpQEaXX1F/PPQb"
    "gKXGAODVgFg5NtTzIHWEzgX+uT/5uaaymsDWZtdAjs04xXwDpQqWpglQNP+o0I+XYqrys4N18S1/VEbv9sNmkeAYDfltw+kF5jGK"
    "vpkKOIOGYkFQjHKgeZbL4RjCPlAUzcjP5o7lIpfDji2rRdQn+HNuT9S+VIXn5gc4oxIFs55pnZHNEMFR9RkicQUUKoIyIIgNb6GH"
    "dHur/GoDnZFswICRVNK4WpE4PuGZrOq8ZQA38OHFYpoI7jRz2fuvRr74NDPNQPc4XZpe9Ruffonm6+QS0JCl+8Bk8tnP6qDQTcRX"
    "kh8hLXO0ovUAG8aSpt9caU1GRyqvZ9oJptOIpL/dQOalTW/05KR87DagXUWLjDbkJ57XTy8XcgFoHohaju8w0l4AXLcDF0DqM2yT"
    "xjQFZhAMuo+eVFSfh2bqoqWOW//RrJp+n1DWna+GlyzP5DFhWe+fvScX1BODLvMebFtwDTgzjaCCQBMMJHpSMB9sJw/6R5MeKBvO"
    "YCsfuh/Gq01CTNKthCK6mwt6kFpdYLhzwHn0p2UDl8SYSQgNHyf9GTbpupdpVTfOkzdeHNxPMMMqBI1+wFeUccLxsSBON16YF96h"
    "Bm88PCN8XsIDonnnJzCD8SnC8xT8ArR/YhScMXdIbNEp+DTkeaa+HIDUFVIK5YAdO1wodyeEHDFEq2AlAOtNVLmseHOR7YAkT8Sb"
    "nGCKBHoG810RfUBO/6geZJMLrjrgJd+X0+GYJxDPX1ZterzOMZt2EkpzXe8aydx4mqitWidK2danUN/EdVJ0xAdN3R2XDG5WWBxL"
    "pSiOXzB7YYnpUHdUWWBPNkIPiGJwgPMHf1QNEy2sJu7K42kPBmzLudehR56K/DV8GQ/m9XKtpsDe7nHCe7wDFSGqqFybFyVIQf95"
    "5U8RoVecelbA4NoAOA9q/kvzoM9NA19eZHxgYJxiV+cg1wlm8eeTecvNC6lpuNAq3vTm+6bf0OJu76XqTMCMVHAYIWW+z5GSWrvr"
    "ecR81wAcvrSzDNInX1XZyAaKyp8u1UDUouagjILhGR/Jm+t73nvh/uDa2YDkXyYMA+x7vJNes0wm97Kd+xXgXVRJylwCPS8r60D/"
    "HC0NcIdhhYKrwA2JE/A4wEyp/z7Q0/Gq7+OfXwqOBFXzgT6GkoTDSfHpNBbT1ze8dS29D1P0NpWYrYAlCzqCc45XJVUDJRnr9LDT"
    "EqhVwGDh9wW2jgjY59N77D70OdvvEw6agcyNGccJJQmzTqTux8LqMVvKoDUAwXWFmZdqxy0HnnZSUTwrggBcCtCnc+K5kdqvz9vw"
    "YbkilTyg5mzlM3PFlwL+WUB8cM1vYF17ZR10j0f7vO1uCA1agv+6wbaHVpimeca+bBZoksPUMIKNVZYgMJibUOF21wkSGH6+ZdrP"
    "d7fZ7oQZ8JdrMZieD8AMh1DBJ1sOnJ18p1nQSEKHm8kOnsmHHTCnYRX/fYD7ZZb7ckYUoj1NB/hDut8A8C5aAA/y7DXNt7+RZkfe"
    "OYrREDu4pRFS4E/k2KxPB+hXPz7t5kMTnxGliW8GJeGrAgxpluCoCDR2MYQMP/taDcq87goTHe+x7ADJJc1QQ13lkXbxNIm6hhNy"
    "B9iqddqH12AUxdP606DyhK/9JbnfQVs+KCCjJ7XYsXak/kASmZuqashqyteNWKP6mb/CAdvZigtyGPtq+D2+FLfeKIYog3aZMM9v"
    "FidG0+X3P8cb5tT3majBqKAg3s6awF4wWpRE0wPqNe9AzKnbBb33YM9i4W7LWJ0FKPw6WjoQAj/+pGsLD8hSoWGhlvtrTZ+U5FyQ"
    "ki0f0iJMd92eydokoviFsBWoeUYmbM2XuM8nIt27KaSh1lSCUI/d0xuEw2MvXWa7dwwSPDRGBzkRaDSZv9Llt9iju+PzWrvAsXxh"
    "I8AnU7+ry1/9eqDkE7hXF1yMHvhByhK2J4q7MFLJAsnue30TSGncTAjUc6WpVpjhsC0Hfg0bOvhSuCv5Y5n1GyRz2RTQckJ6nmLJ"
    "nn996gsMDD9XAM3+O4ELHgXm/JVBfdRMeHgOUAG8eUofUwgZFIr9dMhJDe/m6vGt+PIpWGGaQhJL8LDC5qBusBhs10Yvbx0LYyst"
    "y+pdVg/f8bxHlTYuZkGLCsRCfrS7s8qtwq9MESH0nIM4+QcpTeN914P/EPfu7U0c2b7w//tTyP3mMNJxW7Z8x4zwA8ZcAhiCzSU4"
    "3kSW2pJsuVtptXzB+H2wyQUC2UnmkgyTzCSZZICEHTO3ncmETPI856OMYwN/zVc4v7Wqqru61ZLNhL3Pnh0starrsmrVqnVfB3pI"
    "Djh/+MyFidHZk/X5Czair7oG5mbnc339SCM4X31lbm6wHeU6esbP288f23sYqaFf6Eb2/e6JF7urXuHomdyxpePjczXY91DXYgB+"
    "gFV3GTUD53vI8ItaBshUZp1bsAuAyfiJE6eXeq3l4+d7kK9878nLtaXD8A++cLEfiW56FlHR8wyq6Y0jOH1gvBspVCfOwsje68yf"
    "X1iwL5/oXzh+8cSxmYnj58YRxVgtO0cPDmYmlkcHD2cunMucPwd5JdeNzNnd04W5XsRZT6BmDdKZjC3nF+H/3eVNnz1YPIGyerWL"
    "F0q9FydQOfPFo8cWL9cPFxE70ZfrrAzMTXQhzsTbuxd1wS4iZxZcRp/34CIwne9bPj3bWVo6myEXp9lisTNzLnPu3Mx8pm9mAn6f"
    "R44fK3fmO4/COgilUcW60NXJv1udh2CRqAMm1VP9Bw70LxYKqBKHJANIVQWR9XKuJ19HDMLBEURdVRa7xg7NolLKXsurQ+AbmUFG"
    "2h5U7Jh/xZufOAVL+anLub5O1H8cO1TscVEZowDLmgeHvYMoeFKDg+HZzPL4XuQTG3P3tg9Mz3R19c/1odLpyAv5V6AEr9UO9b0A"
    "AWTQPuE6jjfvwotxoIzM9UUYs8fGTs/3zHSPjnbOn34BnnN9A/MosWfNTu9tz8NvJtM5DWZ+/uCLY4fKPSNnD525WEbK9aNHjy6e"
    "O4WitXatq+/wmRfPZZYvXr54Ynn5xXrnC7N797Z3Hqe8oYW+kj1y2V0a7Bm7fGEClWBr4yPtaALvWNip2xHGduFi99nLR17oPjL4"
    "AnkpgEWb6ELxm8X5+UHbqbtOf65zIH9qunOpfHGvMz3f294/MboXER+Q188jJV19eumC1YmYtgFko+tZWBocmDk+fhlFizNw0FqE"
    "IxuRsLN9Bw73zNovQmpYXGo/mwcWIs0sykBeGOkaXS7Moa4hihld6Dkzc66zvasOjeORQufehXO1POrDnT9xDooP+3SuPtae804V"
    "7Eymr+8oyusu9mVwYzinC86JYzapK44dyBcOH8PV0H+0ODLgvlK/eB5E95x1fOTIxMn+i7XlWieSQs12Lh1dbp/PL3mnn4dEQHhe"
    "Oz/T8+Kshyz9CAl4YXkUSn7wNQMXzi+eewH5iAZcymDVmTl+9EVvuTg4+sJRhEJeuAi8GTt0Gs58p+bLL3rzl8+6p+vW+Hg7/J4R"
    "enn5dI+9uNRXz9ExHmhfwP17uZZ/sR0VQBDx6kFlY43Ab7LnleqZzNFZu/9yHTWgLnsD1oJ7AsWprBfGc7DoPn9ufK40MtJ5sHZq"
    "EJGnZ87MLU04x0++4NW6luBVP1+E/ApdKvFn5w5fPHv0eL3q2lWE1vecm3lhEHkJRuq9CMLprg0O9MwUUIHKGa+/OLN3+VwnorjH"
    "e5AWfuCVXHvndPv5pc6F/grLjvbBxZFTFehi8shcDuXNsReKL+SfP2otofyf9Txk356BUr7atbiQu1y43LV4pPvibPfB4vyBw88f"
    "L19Ahpwx6KirE6O9PdWcNWMfKS8cP57BGYJXWd/iC53tfUi/CgN5Tw0edKPehbHL+W4UhO0eyztIu3p6tt8b6M84x+uX2wdR9bL3"
    "JKo4Dp6+0Hf4GC4d+2z33FzXcmWuq2S/6BW7vYLVBxccsE4LEwUUVx63zoyPjS4fGslXD0Bj+croXLVyuaeE/Gj9x08fOzWxNPI8"
    "yoDML4z1XMgcOnXuhTOHuo5B71KEIuLA3OzhYhcEOWu2e7A+f266f/pIpnB5+mRnO7LCdPcc7z5XGZuYyywvvnjgCNLajEyPHXjx"
    "xYWzfYde6B2rTZ/vOecMVBYHCq9kkJ3QOj9b75npP9iZB5914Xn4ILfnKl3tlYvIuds9Vj2NJFyvnELW7Asl62QvsgIig3p94FB+"
    "4tBo5zQsKqc7R9xq/gKUwyiIOzt7trfdWT4+ulQrLqD8wkFIpEiLPH2q50zmwIHKseNHL1ePIOTpefgb1VCeoHL4+fFKz+EDi3RB"
    "HnQXRnpnDpG+vev5pdyJ6fLgAuRU+AZ29wyc6KlUKvXx6l7XrQ12HXixf2KkfeGCe+a858LR1O4vj80f9joRjA1Gqbe/K7O4ePrQ"
    "XiTG7Or33OlTmQLi3VCvpGe85E1A5Og5d7B+CiU5Z7urxcUjS2Mw/E4cOnD+4vmS07OcGTgBu+ChhfOnjp90nl88OHh4pHvs0MkJ"
    "KneTh2UQMdDPLyPJ8ZiDzMoXj5x54ZXxw5WROWRdnT93pHpm5BBiImbhgZnxjhxAgfTDxczFC6cP9/VXTwy0L9YRloLIjIWzE11I"
    "yNg3jpx8ew8fRJzHqYvLRyqdSFLUeWB6oDBxtrR40Uahbfo/2FAn5sbrMA+PGKvmeD5rFSYn3KkrV6xCejHn5Uv7Zup2ngocJU4W"
    "k6mVvIMS0QkrW0DihnnL9tJ518p51mjFom9Jo1K254zUPivtWpWsUUZzw7TS3nLVwjcVLUWPSq41kx3Pm35HJStXSOeqVcsuoCBk"
    "pZC0UqtitLPF7ErNyrn50tBPfpovu/mKlcgvZY1Mxkjkl8VfN2sMGJ37f1qFB2GikDXmu7sS3V0dPek++g+//MSctioVdKBanOxP"
    "DOb6E/2JLvwvk8h0J7ryXYmBRE9iL/13tKfW09Gd6OnYq3d7MtOV7kl0Z3KZ9N7eBP/Txf/rSeMTD5OHm8lctz5QZhCjDCQyA5WO"
    "vo6+8Cy7E5mujoF0XwL/ncj0JDL9ohOnqPeAxQyUojPB+ANHuTsdJgMSJgMMk57Iz/LX4EcaqlLDWChk5SUWywWvhJcHjUTJKhdL"
    "nvi8RG0Ty/yviy/doYkAXAtoFZpbn3r2E7NSrnn6WgCMUqYn1HwQ0I95Nhh91oNX012ZyDO8G/NwUD78iVkrORYmUEx4LkrTzSAA"
    "IGvU8gjZTnalu/b2DPSljASUWkDXPFTuQMURp+K4RqLmuc4c0NZ2bMvQZ9ad6MebRwfxz4H+wXRXgv8R/6OHCdTNw++Zgf6YBvxU"
    "dJAZ6D2QoV8y+s+9Ce3tnm78wv9ILOW3M8H40QY8Pncw2N3QuZz5xSjOdA9KtEBTxgyxnZ1FQG++bNdr+v718Wb1MmhxWEOI3o0z"
    "V4qgaT9ORk+6P9edziToPzHPnkTPCRyJvZWOXlpWR+9FsVeLuWqox/4EPAoTvWjVG+qWTsTR3gjGdGfQXQc3D/1CJ6UkTxZCE51F"
    "N35BwbnESSTS0N+B//i1GZQhstzImezuymHFErjdHd3nBoPvHfhewsne6z/KdGTS/Xs70ntP7E1jWem9B4KX0Q4QOdqrv5/oXsj0"
    "6AMkugWQrKXQgaLDVupf6I/QqQQIRDcAHX6MY9Wz0K/NCZ+O9unfQ8vI0LJKiiZVlxWhANYMMkXAv4po9GpEozeOUGAb+vMAQoah"
    "k97LY/Xmu+gRfeOxMl15boEJpPfSmhVRXdDWPL83QUS1g//nNzihtwBUMoMdvIGyCU68qwNuvjuTHiBK0THYkdEhD1o+mOiqdABW"
    "vdoeETiBRdqO0PsdEQB3J/Yu9EYfAf0UNSrbM07kGuuWJLtbnL2uhrf7FzoauhzUepx2lkKY2U0Y3dFfofur1NGLvx09R8N70Zfu"
    "7Uv0pTPYYDRe6A/jWXiZ2JYF6g1w6evoTw/qiIvjPdCfQEGidLcOQkAGW4TuL4vTU65YEZTtPtofRfaGSXRHjtfAxegN2L3QG3lJ"
    "EqZKM6IVAmLfgiRkSw33dX8ifKfN8yMClmAm6mBRynYxzFB0A58jZyd0lmiVg+FFUKcN5z4Kie7oId5b6o70uzd8pksd3VF60F/q"
    "bSARXTHPemOeDUq4FpxFneIDKHsVoeTf69XQGcQJ6hOHVJLRajl6YWQGFvoi7AR4rIH+ENkEmhJGVQivBkOEExvbB9RD+sQc2iT8"
    "e5KQR3vQkVno0DtlmpPpCDrt0HrFe31iEucG/E7okmJIyy67OnqPauSe6YPWNiExv+iWq+Hjvlec9n5x2KNXcV+rX/eGCUWTd5v8"
    "rF4ebP1y8PNPTGfuKSgV0eRuBpC4fn9iek5hR1InuawOmI9LuJpzxGSmuxOCNa1F0KWb2PTcXuCc2I/+dHd3x2C6r19ei9WcXdDx"
    "b4A2kv8XYbsH0AWe0S+KB67kENMdfhk3fNBI/6FX65SunrkIX0CnIuD2Qf4quRChAKb01QidevEfSGFikKHG38/11DqYIcJ/fSDc"
    "g/ivV3y/HLlNu0GWBwQ1ytlPs1O9uFnpv0wvQE3/iLNdpqu9gbPojRKw3iilibBOxMQScKLCDnUHWie2tlRouLH+H95QIXLcKGPQ"
    "kvr9+7ZayS2HyX5vBVcRMRGJQXHqbcvTOCVwnsQq0R/JK/UHrFK/4JR4QPVC91O238vtu3dqrt+GYCl6wrRNp5hMwBYaOJsMWENe"
    "37w174QQBSw+buIwBY7cIjhPmaMDEU6zL3JbDlT66FLOhFHscvSC6Cn1Rx8NqJvfWQzz6RlG2ghTNQihpB9CSUBLMt3pgYF0l+gk"
    "X3Hyc0/JpYEDh6TCR2k1UJqcTq7YQxY6zNVqyNBmDdmrqRUXynXXTtTSs7WlpFFbgEJkJWhhlI32pD1sJIx2VJU2UuYC7BQHweIZ"
    "jOoYo9cwjZxbznWUyoWCZRtDhgdfAMMs5Oyi5Tr1WmV53PKO2bblHp04eWJo5dKlkjdfGTpbnLSg2jGM1VWlWzlXzCbT6bSVyu63"
    "0mDTPMtNHnScipWzU+lZp2wnMY9UsJ6RfHKl7FnzNSxqIVepY0GmY4+UaOQhz6zkoGUZcrX1VlaV0qicPZCu16wz1kzSrlcqKXPS"
    "MXNT4uE4qrBa4vE+CR1+fiK37NS90ZkZYHoyiUnKvvLZclpK68PpV+qWiwVX0MZxkwayVnmOPckAqvFTq5AlAE1hIfk9e3LJlaWh"
    "fNqZmalZ3gkkqzYX/a/n6QABOOakDR1VxbKLXmkqZe4wF9taTJyxauXL1qnpmuUuAIba74V/da4FOddCeK6FyFx9iPnD7NmD9YiZ"
    "JP2HKZPmlE8XyjXMy6ZF0DqxOsbDWtIolBeAiNDLDZW1DTxXBIpaQFFnzx6jlKt1lO2CYWL7XGAJMC83TRoehZGMAAZhAOnwMO7Q"
    "JN5TmI4LOozq6Fj0V/OW0dsKE7AhJ71o+sqaoZf5YwUIciH53IqTXlqtLqVeXo09AqspbNt8rprMZ/fLQQWIMSwpIYf8r/7sDbNc"
    "wP6XC6ZX9vAsn+a/snu1KcaQnc1m8+kFwvZKGdSBoOkl8SQVrDWf5vWvmvQ4NYXN8Q/Oi3ZypYrrNUQLsgZKERr+CfGyJ0FQMP+l"
    "ZJcpPuIAZrq6TOvKla5UqhMf90WIRxSktlxZ1XWKrlWr0QByLXxe0aMx1BV6klsyhmgQ7ZntLBpDPAOQE7uQ9P43GmgLlaOXMbTc"
    "OaOjo2oMeURZtFVfrIBcYHFD0KORHs6QQLaDrjy5926EMPoIqaGLNV/1lhM5G5pkz+pAyisL2KOQR8c5Ob+GDjAXI7qK0yaRaJq3"
    "afuoOk3vqXag2aY35dPM49BHl+28M0/y36Sx9fb7P3z/yQ9ffwk4zzsFY0oqiy6BLODn7ff+8PjO25vXfrm5/vnmtfub167SfuTz"
    "aJcrFNDg8fd/33rzY3pYoJfRBb31wV/wot8jZkHzx2DvvLV1462tz26gAX7Fc/yKJPr00403n9z+DA/xNZiE/6Y+A+ol3IVsLXoK"
    "NQ33CtIDFT/1t/0fv3/01a+33/sy+M2WP2199/nW13/wVwTFUdmiRW2u/3nz2i82r327tXHrh29e1xssX7JcV2/y+M7ao9998/iL"
    "t1T3q6ZVyq4IkJF4L982FfwU5KCTlGAzFRQ1+JGCUS7aDANTgZEVnnJQUwF1irjjSzGD66DyJ0Jt4zqLgWvjPoVmGL9pAmJoK5SZ"
    "wWQU8Ahap+3sCgQ4DaTbX1/fXPse7Zw5dMHSmb4n3722ufYJzbU8L0cQ+O23ECju1glfUNDY83FfbGekg5qbn67XaJZjB8a31v6y"
    "uXb3h79//+gX90Q3izmX+pFNtv66sbn2/vYH32+uXff7kU0AH8butzbXNjavvYOJbK5/vXnt7ua1P//z2+uNb/7z2xvBy1YB3EoY"
    "914DFO4KSG6urW+uv6m1ljh4b/Pa5wRGE/S5ILDex3i8vLmGuXy3ufbB5vrPVZtV8zzIAjjyhSGCr1l0vCED/4Arg/0A+QLJimAW"
    "XKeKz/jXUPKWIf4aJs1hSMxEaAkZkOC1kWiQP66aL/hDEOAf/go7Kkf64dtfb338l62339v67n1+KkZ9dPubx5/ce/Rf63zcxOjb"
    "3/7iySe30BRL/+Hrm5trPwvmIrp5RIRBTGf7z/e2X31bTYj6+uybzbWPN9feVTMTM9lc/+vm+t82r72+eQ0/buDJ1tcPtq+9tvXx"
    "H7FJm9fe4G3DJt3f/uUfsFWba19srr1KW7VqHi2qc71LUtiMDpLtsBFn/3H1jnpZY8yPJlf4MvZpvLyZPO1+dht59eh1eyYJHgLM"
    "keF1GO2W6aaCbrTbI7gQR93kyhzdNvLKt7PHBVM+aclbYacL3pgDw5SYw3D2ZGZKG2ayK8RwjIJTF+y4hQsS65uvFXE/q4Hd7Gl7"
    "0qaBbXli90Vu38aR89VEvoqBXRpYrNNqN4YS9KRrqj3pQWj5x9Vf4LvHgktwHxPzRMdiWLtyDShOwPswY2VIchNuQPofw9TZRXpA"
    "r0BQMK3gRrZLWQsCDHVER27YEEZYY4gf0YnBMwwvvvtjif7EQz6fwwapatQTOqXDON1+E3FQh9UHsI+goUaAU14pCXaId3enTax5"
    "ZcULLeSlVBbLmNglGMI1GMSuABJdiO2qxU8kdlNd4G+CcDfKPT3d8Ka/jBAWTgMLc9pE2sDJtllpe5i2cEjOqpY+7OaK5AWgMV2T"
    "Vpr25KdorLiyo2DiJVX0mxmP7366/dt36FLBJNrQN4h4+AWizzEvvLX19gP1zkK5YCk5pdl8uB1RxZa9b3323pNr97Zu/vLRLx4K"
    "cWRhBk2GG14Rmy8pLkjmeRxrZ7GWOD1C19Prbz36xUfqqiFSick+vvb37at4cuvJ/V/Rk7//buvbt/GmGAzPxXXGV9Pt0Jy4gWg/"
    "doQOEM2KlhKalrh65Lz83gUXht63vn8NTBlmEzseqPzjz+9svX57+z/ubf3+Hl/C0RngddHGP8MBSNskoOSnRjjTDdTYpbzBV0nY"
    "4p3McR/NoL157QuwDZvrDzbXwFhhAR89+ejPW5/+gfmsTzbXPyNWa+3W4zu4Fj/bXLu5uX5DgH/z6hqvE3vyQFyqj6++Rlu1gd3b"
    "vnF1c/1n27feACeyuXaHmjfsgRpHjq8Qj/xlaq0Xqs1ZrtUURwNHkQ+H+LZfYn7SSuedcmhjiR8J+hs5dYzg37jzoSa87PfRUIIV"
    "qcDD04y+8/gNQowngJOYI71lO3mSlVseGFoYrfAaPjx69ZOtN/8mdlOR9kJ2hVmRLiRfHsooTqVbcCQ92o1e85IrRVx2kGdZy6Zk"
    "agBkpoJ7birFmoFkxSxDdJ+s4MoyK3STlfFLzXE99VPSLkzSD1PDw72pDvpWVt+uXKlMdk91lPFPal95JtnmSSVRStJZwup96obF"
    "3qjf99vDXroGYMDrxLQ7MqkhL3LfxhMdV8x5skKz9HUajVR8ppKYqeBqLitMf/TBxtZbf/jnt7822qeTFe0upm+r0N9AgSPn9lM1"
    "SZ8ANh1g3nF9GV6tR3UjwFvJ7scIgG1K6Q9xdEK8gNGOHuQ7HerlqdWwuqSc482M3huuVa2Erg6BUvRYTetlwZBufYfTff+5FfHO"
    "6tYHv1Usvzj4wSlVbS55tWEDZGz7w6tgmHElnrKS/i+pdvW5Vp+nZoBr8IC4nXaDaB7dhS/ri4V8AuEkQS5v1Dq0yAqYQXaPAodW"
    "n5kph/F2sUxXr5tVsDIr+ChVtHPllHpazrrDmqamQpqaTjc11LUjPwfelbRE0IXt2VMBMXGHBRc0VBk2sJDLUCUbqTBUE8+tVFY7"
    "n1txQ4sUWPmibbKGq7waqBQb8aiqEw2gtdGJ8U1bMg4h8LglBR5AhQ5bW9tcenw4TZ7jNZzYeWg3cVrL6SKWXq2JI86Pnex+Jz0/"
    "dwnM4JUr/IkWlkrFnNLWcF4qKjjvBpoYLh9AE+pSBmcqfNX7MhrJRVdv+V83r5KAK46toPThO5SEbWoKVJJQC+sXi2D5oJWyAuFi"
    "0rRD6vWusG69UZNNsCAmJF0j6wHWD10g/24n3ex+tz2TMjNWj+qF1ckwFLh+U09XKMcTtIPV5CHMBTfDYhL6TKunHVt6fPR8hxVi"
    "YJ+D3tDFsSiGTgSaYp9KVjJFl165ACh7aafKCEGkFh9zeH/BCn0hV9R0zcu5Xu18GSy6nZ6zltsBwdSw1or5EbmyNjstRUlwI+4u"
    "WNU2/Y2m2kt3yedDoBLZXPsa+739Af596/F330IzAx6WFBqv3fvh7z8nXcf6fxFDsg55+wG33/jh66uP79xVbMmDreuvh1gUMCfr"
    "a6C2QikjtD1aJ/eeXP1o65s74FSEGB9Br6ZXiwsVcoKV9HHqX9abtpIuIijs60p9iO3PCFuX+t5u/PDwKyKk1GR62bNq/PuFpPqa"
    "ot8quSShgGmn8Ov/+Ss3CJ6BGnfWVB+898MtN1B0IRH3xaIpj5J6mQnTkKJQdML1Y1PJumnP8XIVQYdnKg5MOy4zZYIYi19BkkGs"
    "k4xzBavmSYIlKQ1IFr0TPMcEKnV8TzpYUkpcrkzXWKj3L9drD43Uvp305u5SgjROAvmmMQ6ORCqWgEf23TCJoleeYovLUEMCs5X+"
    "RVCr/yXAK0dO16qoXZWkE5iuOtUkW0qImKWS4QugUmIlTSDFWsPNpwGJet7SZzLvARtqxCxbbVk6w8PGP67+3Gjn5xa2c/Pqh7Sj"
    "fPI1zkPKzsJx2ZZXjxV7ddhq95bz/n3sgimveSQmV0BWjCtXkuq7DcdNfPd/Bh10DSZlddsrV36a7emiu2fPHrfVMhc76oGU9uS9"
    "m1t3b5Ju9NrDJ1f/9PiTWzhbTA42SNX24RdSOwdC8+0vILGw0NYonUDJpppimzwFFIVXasZCR9LyIDVXeJAllHWgAesv9ZLALuKL"
    "hkJw28UwtWbjcAf66nzQCDZsXuEDoeX2xk2SWNovVJjDm5fnPDwl3rp/cUpgDGhS3IWp7TX4g5oDU2SIN97+z09oUsQArN0zTExK"
    "MwnKl/m8iPlVpJR0BGZ8C3Qvu//U9Cxu9TQm55ZBPCAM5oiigE4rXE1OeiRKtOG3nJ3DVUkLPH16wkgpMciDHhP3PYSeDg//pALB"
    "RfMEcEpC3GpwaIgFz5Eiz09KMxjAl2biNY2lMnSNkGc0PSq9Je8Kl/fI9FIhpiGHGcGWqytXbfAKJp3TcSGtXblC3EOssDY5tQ/m"
    "5qQk6QlnJuEJTpMJQAWkuQpRqTuFBh6sOta+SfhNkOUfrhaQHENMaEDTHWI2fOJ9BvKRKR6lot4WqSkB/fMefnLc0Vy+RK+46Wod"
    "6rzJCm6BduOK0e6YSTkxJVpmhiFxyWuh3Uh0JgyWR6aTTgpS2KpabPrc6NjZUeJoBJMMSY3kNOy+/AmkSI0mn5jyr0QA9Q3MgLV0"
    "aiaJ6aTAFJLkc/3R299tfXhPaA2Is5gK5MuAmrExHTtNu+SrZNaI2VFqMLIsSCsDUbRfP/ro94ZyNJFz8t1NsIDlIlaOG7poeWlu"
    "1XirGU6VsAOjim6MkPJh7fbm2t9YGpRTIGrkKkk2vgfWHPh9kKYA8jRLvI23yYG8j5OEi/sUYh6rMWIec5O2f33bu4KXssHc3ly/"
    "uf3+70lgff/3m2u/AL1gA1lgMFQaupv801vM74kVeAEQwdifreJefkZAxFwIgjZD0A2OeOR93VYPriBlTtfwL4vfPzx8k5fFsjQg"
    "60JTgTsRHLbPEXmpgMuOdOyFOobTSyxursbs1Ct6eBvTDRs3+XiD3Gfl5YDYFKMCl5yQhQKUzErIpzt6I1RLUZ46jnkToW9GvH5e"
    "/ao4NDDldrUuccZ4BZc5e714fPnAczFvlUQkiyEZgmsPN9cfsvbtr8KmSprMzz589JffGSYp/UacecSSe+gDRlCFP1b6Fc3rC4ww"
    "HkAU03GI2K75MvkYSd7Od66IW6MHIlhrWCJaCn+iGA5DLVOsj+09CINgZx4DjgjLZw0RiQfjr5XmB6EZu3C+ks38ecv2NFfih5Ti"
    "e4OM5lMaC/wvz2ksOqex2DmNNZ+Tz86F5uTfoNIXZ6ZiLQ1lVnWuXaMkBl0zwU7St4ZpiCbe01IFcmHQKYOk6g049uTj1zWMjfYC"
    "BS+YB70f2H9Ztf5q6xfrNoJRQ8rlYBvXf/bD1zBV3BfKZQ10jectDw+qitg1calrPfpGiQtFIfuGBJYLTWgI8R526NJOhcnKxQqw"
    "RiluP3185704Ov6m5nSgsYz//Pbh43tfbm38+p/f/l3oA7a+vEOQf+etUC+Q+9m8rowUb/Nt+0s2bqwr2deYdlmoN5sy8vOO7fj+"
    "ejNghsbh9ziUyaT7yI2eSiMu5NxkRwfMdCkY9zVk+O7mUOIl/F9mL+IAKSQynel66SXy+7deesmfs9ggX8SaBpv6SgoS9Aly7B1B"
    "mcUkvrnl+STp7Nrakh5JVHyU1YcxMMdg5yBsj5XRyqFbNqUxdzli7myNuSvv2VP2edxyiL1JtWWzORLAfbYPxBAun8lcHMM3k91/"
    "1E5Se3OGuTwoCvgDsdgQ/UbcZE78YjrQRu7DvQZPxbz2+rRoH12wdvWlSKLl9Ta8PJMWJ8BvMhbTBL230Wz27FnOJ2eou7xk+2fM"
    "ekq24PkOZ4bqwZeOjCQW0qROR3Q4WQffWfMukYjRBVvJjP4VxhJbLMfkflJaB/KokiKlLmeN4UQX2ldIz61GaBxCIU6h+Q7pIIju"
    "VniDzGq2EAdeJerPZ4MFMemDw66QE/Znu/ex1MDsdHO9TClMryabt8zsSldXcDyIR1iT8MXDxNogMdHNPaSe4SuZ7Mnxyki1Ouhu"
    "xdCtRjkpYeCV+VaGIm86Zqa+E67WsFhyyCucUwT4soDkJKHXAIEyws62BexNWyYV6yZhiOgfY1Vb0tMOytZd6FCvxo3b1WRcFTpk"
    "yMtAZxQad7G7ETYV1xRWjoIyAhkJcc0HN51bUm3wqLq/qxX887YX1eyIKxCanWr46ouxziio5NIU29Cg8Z0ulHXGh7CC2qXE4uGH"
    "VTLamVzC/ptXV92KfgyaefX6V0oVvl/kxJUZ1C6PCELHe+INwYD1+PM/bZH2nI3XQ8YO1yhmbKkJ71MUfpVu63nc474YjrMfWkLN"
    "gZv8UA7WiRmzVAYz3ZZZNXNKQBe0RO9QkKQljhM4mauaRbqdlrMrq+ai/2xMfdIuqhm6qAqKo6hnT1uKOqX2Labhiw/iuGBhBNBB"
    "Ntqo76bsS1HDhexiuhj8nNq3IN+uWbXj6O3KlQX5unjAVpwF+YpsIwAwkzLHou+Ohd+NvJcylyfVF/gHJbVv2ZUCQqnqafxr4tEQ"
    "/0D8VBgCeb6kg3sptVJUk4nCOAyjpQiMllrDaOnZwehHLplUS0u0BmgJArVQgAhy6knRjqYwk/JVfuqNZMmcBfmaLWP8EtQTUzzo"
    "8uSs+ixuT/Uj5uH/iM/EGCi0mUkN00jqixAHeCC4y0HEG6Jf6w2PzfFscCjoOpxRKyhl22BDGbOT4ylzNrug7tiJ7P6J6B07ip9Z"
    "XcU/ShNRyjychbdC8Au5eCCCFBCu8a75405IrmDnyxhq2gVxHaNng7yyDfMwfaKOS9DScsnvDv5haNxE5Mgx4hNh1BEBF+q2EVEU"
    "4jqiuJG2khmESCzkjaHDruQ5YC3V75lKLTlutjFQwLTaWMshirbG6laSEwr5R8nWCk7Sf5AgCwJ+r7oW8NY7ZM3k6hUCvt5danU3"
    "zMNCOR/vg2ioaPfQ9RrTgR3iGGZaNSbngwK5R7dBJSmuZd9SPjocdjofWnDKhUSX35t/ZS60HgCeRkXIo22z2gj+/GY5EK7Faiil"
    "RBN4UBi8oe68BaOddqyUitCikezzxaQ6M1eu1M1lTQiZxOGcAm2rqyMxmsVBBLFg+gD1GhEHzA+IPspHcyI7xl2V0NUsofPhK1dG"
    "+RTLDs4Fhw0uDJY6YedSZt3KTqgjdiy7/1j0iF2w8TufJP7VP2MnrGwFpvRZ/7emp+yYOGXmITtb8pKHcai97Iic7u6OXk0cPRpP"
    "nr0TVnD40B9ZS8jHehZuR174MJ57isOIwK7ImTvHh+Rc6MwdozN3LHrmjoXP3LHYM+d3t7sztxska2F7rYW8aRgfQBa9ZC6VLlT2"
    "Z7tahN4VyMYSOq8CnTAe4RauWd1Oy3abY+bJwGpzINYKdnJ/V8twP31Echb/JkFncDp5jI7SyVRL7jQgGRfsBppxwd4t0ZjYHdGo"
    "W3FUo25JsnHIbikEVWIY/RL5qh2y/eHLJdLYDc16pprXlKAoNaOd8LFiBSRl1mdGzzVlRs9JZrRLY0bPSWZ0dbX4I9nZ1Z2NfBVd"
    "FwaxiSx+vvOONJXtgz4nJJfLScFWMJcX7huu0ICoX2CH8dIQCuC3CKA8X2Gux5tC38FgzxfDg7F5xSXFj0fKoKU82zSJFAW+jm0V"
    "3w4oOW8Vp6ybAicdItOW6jqXtfGEFXq5K1eCznJ0dqBUqASKIhUdDIqYY46Kgo/LAvArWOGQY3pD+VUfsGXJtiEqOkWGQxC6jhz9"
    "mzKL+WRZd+93fO8osWF6WMcc1ssuTtrxhSrMDjQ5ltRRZIS7o7QD6JrC6xwa9KayJ0nHaGGTIXvKB3/hwKHGXyuwU0rPTjjWOtlK"
    "YKOs+Bo2eL9K7xVMje66XHZWbj3PEscNij03PT56giyS+MO6OnZ3LhfUI0YiNl6StqYQCS7f1+DiRluWhxNpwQ+IFnCX+wQDOloV"
    "gkhtoQaGb5tzDvH3yZVpzgkATwCoK0EToKIs+va85Swkgwn4nyBAPFk0eylWdjH8LNPX1aV7zq2w65z6ndasf1/EgTUn81NqgKq+"
    "f3DOnKjBbgj9k/CFs9P56vALuICYTBfhr4cHk0UAa0r6gY/mTRkMVBRqHA4J8lutmvRHWMSkZ/5SthoEwYTCLzh4TVOxN4aTwbZW"
    "jfiLqJejHiB6fJp6zW58LRzy4RtCjIijSmMke8EMe2i6pOGgQHYcG+hDFFdRBeYJrojur8CQQL+TrceNcD6Woo62VBwKTsWXElyE"
    "DBE+i2+IKBJYqlgPbNFFbJQZwvmdlYChy76q7llPXCPVloyCrQNwsg0gcFrdX1U35ECTa3GnL/CV3CDi8NJyZP1D/gp4Ipjytp/i"
    "677MF70O86b9y/s4sMDIl1qx7qjbHXpDqoyH5/NJ/0uKw5ZaGYIovlHrpo29vawa26Ilk9zaJWjJTFb9ALQrV6oqPk1+FN7BdHwD"
    "hXQLrNeCKGVohnK0xaDsKGvKxVGE4J491TZ1llS3o2CB5oa0Rn4Xz1XMwN92SkWHNF/XvGJhcmro6FSiuBWEAgooythmeXnE2DL9"
    "N8jxk3JrBNLkNKhZDuuA+5L/zCnxyKaNmJAIIJ528RGj3mV46dPBdZAfKhQwimQV5HAAO6EWKNrEtbqSLdMd5IsUSEBapY0B/V5V"
    "1MtPhQtmZ5QEixNgCy0kcUkaeI3FAcq7wfeUagqHNWfBat4at4g11QLFnUIOvk4UMy/CN2lN7D7EywKvyy1IIX4SeWUslo7AkK0o"
    "rxsspqLuzAl+ItYUDn+VeXwpbQKCdvh+oaxZ/IEjwNsy5qwzLR6QH6cLSY6Tf4i2LizmK6tarA/YwsDQejZN3e7T3TRXQKSpU6Xi"
    "14K/ORz5HRFvtLn+O/pw7X2K5MKh+hxMjPTLFhrm9Z8pL4D3KQJMw9it1/64/eENNGBt8j3yvF67I+ywbGBlD8tV39+HXAvzjosk"
    "I2SztNkrlJYluWDBJfFTjgjTnyqugdfkqeCb4ZeF4xTN/D45g4v5rG0oW/D151Zsoi0A2TD/287OwkT1ZOoGjs5m47wwy3+7eQ2M"
    "332GyHWGxC1yjlz7VI+Wga2YAXCbXEXQfu0Wbu/N9be52UfkjE6Rcj/n/ydbNKzTW69dI2fU6w85TPDv5GDy5reNVuiX/x/u0+p5"
    "kImAXeODK9DqypXL4FNz1XKnU+1EXi/Iwl7JspOW1iIpPmQtc046vYCGkOMl0JS7ooxCvRQ5gdqXdj7ho3Gd0Nhzl2VP2RylVUhE"
    "BzTFr+CZp3H3nBV/k/w3G/xEzfgX/kMBD56Ifq7bNqnucC5hDV8Vs4I8I4dcQdAgjPbImoNkMcjPvbqq1rAamewoXmcu+myaziz1"
    "QH+zbV3+sveJteBsxy6lk71ZRNCANg9q3jgN1XvG7301oMm0lDAHfTbNdIOgwB+0UBbVhNfD+0HTVNQjdqKAINzqBYgt+lfMd4Vs"
    "Q63BnFpR0zVpkvLsropRaL+bbFNBXtTBdEfL5iBkhlWOudE8CiHaYgymy+SYDObrbJqzWjOtFODkj/5EaFiBtbR62kdFkp0ciz1+"
    "f6H39NjKApziQ561cDCYI2tclwysl18hUwII5Alk7BiVQB2Bg96NmswuN4mOV3kFOJmA+MqB6UhpJAJpQwo0OYVmnLYWes5C0g4B"
    "4XGpguSb5K61efUqszXA6VpRxrdR4vsyJehqDpSQp5/xj9d/xrGD9JZ4380tUsgA/rSRQIy+fea5sTM3Idx1tPnhRWWo1kLtCkmf"
    "gyG/JYEOzEACwbQIqORlsFGKG3JyggcCBSBnKTR1GpWZl6SjVDDYJfKS0rxh1Q1OXursMFUQClV2W8eF6d+dbpYPDRQcuENdUgQ0"
    "Hj8TEShOKOxNnA78kDPzkXg4XW3Q1URnUKajStNTf/3pafY4mMpW2JHpklcqs1XP/9JGp0LlD6+nxQdO98BtVFt+guGpDf3h71Xs"
    "5CJWjmfqo3huWS6Nwn/5ie3UKpZVxTP5SQwLcnLJ76StjayNwQNs3kyZn9IHk9QabhnhPvREfTFzyCJmkUZwn6QyyICWXGC5rgmr"
    "W88u4PNCA6ubhLnOc6rH5lEstAz4n4YiIVfMEUqQl1aOqNLTsMJ1dsp4Cm6YX+AIRV+rUgaKafvW1qU2yt8eO7o9+rb4W6HtAPoI"
    "Qz0j4ZzRIJwJ4AotTt2HHdAIys2qSfbUKMShkhHubk/BOsLVoNqAi8sUEl+WCljyZV/M8q0BH4S4K7Ief0VikfUq+ZwG4NOHUoCs"
    "SoyX4JRNBCirjOkBOKs+lkuwVgWG+7CtKuwOg7gag9bVCFJXfZReVRd7nYnJPBKUqL1ImaHLWzIpsNEdgo1fcibmAF3Hq+aMBizQ"
    "idxPg7hWEAYtyrW9Dy+E1XuBDtL0P8YwLBxhS2SqLxMoD1fpyb4dtwex4A5zWqHF7np5O17ehUoRN4WHP7vyX0O7jlLzlmHH5UaO"
    "ABnQtUsWgsxbQkrZvPaAdSJS/GGZQTD+f4aoANEmToIgied7boTW90+PJHyZQrMHVyPzt2r5cNaKp5FU7nM2kS/IA4miMW6SL+4X"
    "37PXmZKpggZ+OO899m56EC/QrN3387FIaSYi4nxyi9Nsyf6NsGdaU9c44fZs1/iCD/zgcNPHhx8sEcgQhogJIQfYTRUhy7lIHD8P"
    "TxSa+DHEk3DjVo5zdi0c29mSoYtNmhUOWFGS84bII6bt+3Sct7M2VaR9hJM/38+UWCzW4e8pp3PsNGPNjc1r/4kcasbOztf+qxod"
    "95NtXDVSPLdfyLlxZDwpAZ4dzBgDdw0zHn1VROJQTAE7FnKyjF37nM8ZLZXbYUUpsr+tPaRDJqcbzvxHuhKxls1r7wLcdHgpsv7L"
    "SPAUnVvO6RNSFJjLO8gE2IB1gVPwToxJI6QOtQo2r+1ilycN8prH2KZBfzxxhU4pLl5T1/437O1O0DYYMh9rGhVfVyRcLKNOsaWe"
    "0AyNf7z7cSK8RYFex9jZlbc2r0jWGcqvWK4hHzG0hUJ74NMvyNL+kOKnYUNojGSCQKLoIMKvI8UCciTIzKNi4ovDi4JADe+GmC0q"
    "YoZPHM2vgvrUV/akqJsLAcM8jssZzGq1Bs04MriMQkRX0nTKHMmO79kzjkBTq8Cp18D4gZeup2nxJvzoxumLeJvddPjtOeGRXjPI"
    "ve4sc4uT4hXyMGLey1ZSBiOTxtPauqghftyRG4Blza7BXjY+zNmdhkqcQKboIOfi7gxbtUIpzmtcx5S6L1nvljrWmdS0eoFTN/rt"
    "MXvtGtbchGk9gX4xeGycOi5xRG0Bb+6oedhP1VQrgLkZGoUfF3wXRtR9eBEyMe3GkNzHso1sqrPw/65W4QJgkaiGyAL1jZ1CIAAE"
    "xzyCgaQc8E1w89DCl+0JJMvqWg0RxdAZuxU+tpGcSLQ8EEY9sgiKCGSr0SiFiti9F+r4KoWZxsUTaUTmlmHGbbARx0QReVb9y2mu"
    "30Q2WcmsGbRbrHMWDgmJf7z7Cdi5u5i5Px54LblKCpnVFNC3Rbgxmp86zr7kzCj55LQJmJvQkUjqN9AUvlmiXB0lAHoHzx9kOHsL"
    "Zvk5X1U3mTH8Od8Pkbx65HQhrnMFtjAJNXjNMRxiYApgNhlQ/JAYX0qby8DTcawlp9YSs+TGbn/+EfIT0s2mEhn60EXa3wgrGmGY"
    "BP0+DFlXj6UtMhGBwCcI1C7ICKuXawmEZETmLEon9FaXjNV/PcbUzRXKIC+2pFgnHVjKZBSlkQkiO4tBMCXJbxAvQwqGWIe+loRP"
    "v54jAX1qpwmxDcli7UIAYsGExIqGk4UfSRb5DZOD3/K/dzPInRZETZvPEGpdAdTaWoMt86PA5hvH3heH0AdVSAwMwKKxj+s/E6FI"
    "Epmvrj/a+OTRO69zKhU/NeaDrTe+0eimAlXLUCAUhip0xxytTLeOosXdqaCjADF0xAilnm/tJFJDOvGYezi8oyKWXJ1Z0u2EIuDF"
    "JSx22Ff+SK8YuG0sk61AaVApxg9VnlCYdYTwgPRiPhbUGQl8vakeibyrIC81xdNlMjkpRnA3Cq4qv7FC7Bof2H2CkdizR5+PYC3i"
    "VSh9QkOkbcfb649eu+vLiy2cHUD0xN5RJCwFA3+9feOmz5eL8NhnuoPjgrqq/RLaOR8rl7jIyFB3Nyh+y31SuuyGbSq2cjOKCm5k"
    "7QgJbzLTWcJoKWqKlZy1QxoalpnakyGJXZEEytbIv8oFy4BitAjgnJJEwn/CguPncmJ3IS5svXOLtB4kUr4fXNat91cOgDT4RJBh"
    "bF+/Iwzpz3pfz9boXKptZT1rdFfhkrjDrkp7RLOz17A4IVJLpdy1GzFZKRonehqLDCbqK3GffrKasWSnCbcQZptssLxhW+2suCj8"
    "EwssazVwdEd3hhNpwltQWqEpD6X44Ij7kweOjXWcHjETBw+MHD97uoN5aqWiuBnWPeF+e/zZG5yh/wF7ggAzf7t165ut62+ofJSt"
    "t0DapaLwbwBES2SPEWcisszWa78X2ZuZKQq5s5AW1PeLeXT74ZNbfxJOIU2Fjjdo4ZSE+LpgkGi/4zxihLxx9RbAd3oEAAQ4QKw2"
    "IDr7JqKAelBLTjrx9w99Vp5dZ3yOS4kLzHQh5fQ7YJ4/4RDkeyrp9+c0latrjE93Gb1epZeCPvz4V+aridYajz7/Zvs/X5X4GxYE"
    "mICFX5HEqlXWyqZMdSO38qMSpOAqIstOwBIGxp4IlgW2znCSFMYz48kHD7e/eUfTuTMwGNBP3vu51KcHsiHTqy94q99nP6QPVGmK"
    "6/pPrCB8oB1ucTcp0SbIvymvAPPHwsLyTi/qsAhZuKKXr24Mi4eKIGXq2G9ELh+WOW8znO7rKaOU9SFE1VUqlY2t11/b2vgbWSI+"
    "u0FQIOH6esAfk/Dx5eb6H4Q0IjWs0XEfaMKhxj3/WPCdkbY+HYK+STsCPd9EGA85jZxIsrPOoQ9AHdI6cJDE1VsNxJ/T+Qr2RYjB"
    "95/cfkeAKEJzkVkf8IMHnYR6RGXwNqs4dBLSRGj5eVhioY+gAPeoGoEklyF3u2cE6fOwsupQZqtrBMJskI2H7vlyx+FyIkyuhJoG"
    "OPEmI+VtNmgFejeWUP+L4QQNygPipv766xMHxnwRTSupgM5jKcEP33wjd2d9nbX01xk6YpDXQydZp4+70bwNGYPVJapdGUp+Ez1D"
    "lCntd0I5w5cHmwnpsElT2tpHlLTs479gXVvvvCv0KMpSKPljWsO6bzh8p9Emyq8IchckaBPlJa7/3jeAaHO6H58aSBdj4RJfpkxd"
    "YVYmX6L6gFVyku+KceeqzwM0y02Ec78UE227ICk0ou9ab9QrsT5blXLYjiDVToEijEjNHZZ8v+WqDvebMwEaDm1QAmXB9zUamV9/"
    "LSSXcBkkpUu4eqvhdlAY+RYNfg3qlrtSF0Ng/ihEYqFyib7HitQY0y8GGz95kH699pAZEUImztiGB6jHUkywyvOPqBgigIryc1s3"
    "3tDyP6kDBtpMWgG636ibq7fGzyeQaTpx6vTomQMTp87QzIFwMYi18ejexpNPfksaYSDRtff8Cg7/RM0QXKQonyWdhJmFuspKEnFL"
    "xFL66HYasfpMSmZNHf5c2O3GudQmFn3ecefIE4ycywKrO9bLJSnIEPdff+UPrA5BdBsd8YCpbzKFZpKa4urCt504a0xltm9vIHNl"
    "zG13db2ni5M13tX4hhB9510J7FBKTX1v6+FXm2t/5jFvMA3QL2sg6x8EAnEn33Hnr/POBfcvaqU8+c3vmLddVykkhdZfCa5NAaFF"
    "AgaqRwIBe4YHujWFxg2X/P3HX+Dy/17kOifpg088k7yN7Xuf88X4M85r927LHWnFqzU7XlfXBUMohYTb6/7haj5O42XeKGRoN65f"
    "u4c47T+/sf3xt7JZWADZvaShY5gAvmLgb2mk/HXeurf5WvtUX7BIFq8OCxfMY7N3MBn9DIYNyPVYFuC/HT6SIj3tzJsSjzhIX10L"
    "z1gibihD0Nc8fKstaTFq1IrOHHCT24h8kCKnRAh8UTIZ8TDZDf/R38h/cJbAaBzG2l3+/IFPetSZ/igeBNceavvwUXjD17e/uu6r"
    "wZj06GC9p8WuPdBaKnYOjDAlHv1esrQPHn+PdLa3WVS5HxsrooyMJPEKaiLkmkdvfrX92k0BRWYqNvhg/Jlo0L1faThEc8QtmuE9"
    "irBBX3CjjcClbP1P3EDExAiJ5VV9/o/+69aTtf8QN3mcfWBDpPMmGUAYEwgTPuV9v0GfmxBlTUBvYNIDFKhMVxJ2jV0Yd1QQRpn3"
    "A+otxb1zN1H2XbhHxvPvYUnwbvjY+45pOotnTLV29Jr27NouM8hV3bIv8FFSfN/7Q7dsIskRor61pbEdYExL4EyO5Dl2TSe3CeHX"
    "CjX8xkciZzy7hxSHjaYG5etxe35L2YSkBTd0XMhovhORWQpqETd1fhEF3wMFOLl8NgOCv/SZpktnn1EyQPh0ImrTRhrB/YFn67AR"
    "z6yE3me/qSG9Uyr/Jt3SqrAL+cbnXZkIqOrnB7/1kQvFJ81xiO92Mel3l+JKS9CDJo0JKOKQrSWwx7mtQi9qFPZjhopv1ZqJflrs"
    "ATv8IKhXe5TPoXwINgHQJAv6rlw0eDTKvuIKZxKtZJlwF9I9SurkEUKZyhsCiFpdFPrSnLlhQ4buSe6TuSbQHOL4rkJtEGYxgkR7"
    "zHpSY6D+Pz4EOd548vFrKFwUisKLp9eNB40wEJBawCqGw457mgZesezaXXBTuH2w99jaBvl7NPhviTsu4nqLn/jltRhB16/wEoqN"
    "uYjKSuysYwk/HVvz0/ETb0y6KMigB5fYMZEo5M+Vy+Z9x68Ce/u75O2fJ29/9tOyprIFs5IspFZ3EUDF7mDSukqf2fA5ZJnNy1Lo"
    "nopwxLGEorqBaddFszibhK4grisjhCv9+XUbxOa1O3zzf0UOQqQYb2JAAFRy0uCUb2q/2Wkm1e5gKkEoQXg6YQtV6+n4StX8U9mf"
    "+V4KNoU2JKDKCOAox5ijnWRbyK0/3ySCkjdc4SODy41EUQRLh+n6UDKp5u57IhoRXj3MXdPBppK+wWtapSEuLIEemeQFHcLrWHVy"
    "N5ZSiA7lWzH91ebK1SpdBP5HvW96Vz3WXkatC5a5Bc2425Q5DcogkFpP8ddRZ7cmMsq137L+Q9Qc/1RYXVpQORE7v5ccAIRrQJ5c"
    "A/K+a0A//eIwJQgCXCkiczXWH1cTINdCXqkBearWKPURwuS6UisNEVmUrNqlISrZLj+9UdgHQqCZpcJBVlZhKEfOpcZolDLV1fKJ"
    "UnwLTwRkrbgUFRwKealwRpspFXj6nMi3Q/lrOKN2qYb0F0G8qbVMi+Jcn/jFpnTWVQo5rcJ91bLlSUJAlUO1z3HmKWMnfWAX2yFk"
    "V4Xd+NL8dLVGN6zlV9zSg6XUs+ykzIwTeAeY5NxB3flDda0iiUKpxsVp/c7Y3xZ5qyT/4bJPiMicJvwJUlyNVbVHpBW3yJa4KBUe"
    "XyrMU0iXaJJbDoVu+QnQLZk3nhkB3DJUmQe5VTDO/2e0I9FRUkyJGoHP9YJU4f7jYB6cRsnDRHiWAQ7ZyyqdAsqQh4sGckogkyv2"
    "RK4ySrgA5KNt1IiU4MGwJZx9zVyZrw0NWkjJIeKPcSv2UDRUbD2tisBM5NgCAvnkEBm6o4RQjZFLNTllHMPk0iRXzXI4TgtDzZTd"
    "+eTLpw8cOnRq5HjiyIGJUdKYiiRE8lBfXVsQZUHhsLSa8E0/qOSpezL+W/jpR0LMa9A6vv+IZB/fReR6T9ejuz8Tvp+CL/o3kQaJ"
    "TGSkFwiS2DH9FIYLdg1lBktjX4gJQm2rWG7m5VQqON4NwMO3amVZWOLn0q/Uy54exy+hmiOo5nyoDgq3JuQMKBdE4mxyIQ7P6NVQ"
    "jQLcqpTK2Yhrw+KESZGZFSfHGZ9f9ss8SN0PkVwqF5HgzaB6aTVvlfaKsk3JtBRv6V1y1gsrjZp1q/8LoH3Z5A0cejm8mRvQ6W6/"
    "+jbfC/51JZlf1N/CbieiyOFvpaa313Ai4KFvv2yKeRJ4xKw2IquhtBofXuW13uWYEj/1AYeJB7Ai69Stxru0wR2/pWtgxFfYdwOV"
    "Gpmw49FutEvkSTsY8aQ1hI6ZNTjfBvYCPe7NzyLi25bh2NBkvwngn75NpqHwPqt9e1/zeYi154TP5QOxqY176NtuVGVv4UQOYUIn"
    "BqHOQg7kQU+sGZLuzqQE8s8zsOTmb1jpeH/7y9/xQELB9mYIe9RD5mdCujGparj2UOmvHuiq/q1vsaC3Hn0Fsfs/fKCQCUfoTX/4"
    "+y9ZLAr1aOzGL5U0CqAU45bXou6AxrDEo7rRymkXiXNxDSL6tZVTlU9MNVR4O6yGjb7TWlf2lDoywOAAqiBpjsqyGHrA0XtcmZo+"
    "B+IDrjBUsKV2SF0fpzdrivqSWSWbTsMZeFuom/phxWBXFlHz675GMW5Kq1oLiAoVaSP81I6HRCorquUYFnXfQwXAxOKHnUnZekrU"
    "uMx5fnU3dfQ2eM3MiLO9rMH543oQPHBXEeFLRITT1pKVEBdeLC3WYwzCtoGmHmeSrmEfISEuU4VzC5tezFWHBk36fN7FR2MR/xqr"
    "LfSREm4jIrVNDFb40GDFkLwTjdBT7RYM154AEuWFbEqJbDWT3EPhG/GOvveGyA9C11ygB2qpNyXsFnyAGrSsU3WdCiYWDNW5aTRw"
    "ROs36TbXQxJXiasvu5xRJpr2yCN2s0xVdBu4k2quTPpM5PGR7+ppT5+aS5WPK2Y59JhEtEmkWY0+3NfIzor5xDOzyOII7hSJslH/"
    "FaUIddGkrZiWnzmTAbJu0h+ROjiaGkpkhlIaIdAXSBmUoDHpqT4obQOQSX6jtLPUmxQy8COYe9U9fJjbkNiWePPGbCZuFhK2N+xP"
    "0wtPUnSLKk5I6QKducyfLMrkNWb7UF3yz1wMoc0iASSGsa9KFryIkhf0Vg5nMIcSrbq+YznbBBeearakSoMOdZ9NGVWRty/YkOXw"
    "28vahphlxohDSb/NMCrGfrr9zjekkP/+N1tf/kpXjoD4+b/SnU5crfpJcc7LxDkvh+WRHI1C6T4CeQSPZhaNpnIOAaATDYh60fyM"
    "5s4tG9LhI1TkKzqrIs2qGObn5ayWspbIjOjC7hCu0N7h//LTTN+PYT1jQ5HuBbwSue4i8ugtQVCa52LYLVtq6KFQZIOMGx+h359s"
    "v0e2K92oQ83Bxt14Q/wEjpB5SPa5WvuaWcBXyeNH4/Pki+z1G/ZAWBOqadmbUmpzV/cjzn1PqDG7F5Ix8ZZwR5cZmklRF4iJ4rMs"
    "8i49tz6iq4C0uR/7DmPCqC7Zwcd37+hxrUL47N56+w8sW6p5qZp9ymX0+uN7Vx+/uzv3sBbcJCHzrtnJGDRoGvf1rFg9muApO+D0"
    "Anrjs3Wg+CAqlH7cVw0Vd3AaFa4+rzPTXWiR5jZioCG1p5CvNQIUE58boVOyBKAKh0UD7TlYybe2f/VxKFqldUhDXDBDi/i7ZsEL"
    "BFkKX/DLzwrSHVLM+9EJCV8aS2iFAruN2F2Ql2uDct5omV8hagzTQwWFVQQ0kg0jO0bzqNOxkzzSGjgjWlRkJQQXCl8qWJegZOVk"
    "7YJGyVOPTBPK8VrxwXTwfS9loY7u337vja0vkS3792SrV+f9rrKsrXMIgw7bcjIM0N3FbzwjbjqOS2XKQfyCZkVpc0J8cjWpc8eR"
    "Q2Gwjmt8OO3UiNmG3tpotK2rgQ4vNhlm3vQLdDa4eW6gTDV/+ICVUzhf7/rubNJ4eXXNF22ae6gGl/hXf9Y1hq0dDLCpGbaJK8c2"
    "M86PcieOIZLNZmfJsRYSHXmTQrLjEsdvR+z3Phc7vKSYLNxnlBmmHdLF0qUZ15lnuw7XMf3jmzLkJVDw3TBidqChISsgKfgPUisd"
    "nF9T9/gsyxdor5OVOUheQoRTsgNPyWs1GIJg22LS/2mDXhRldBb9vJWg8//nr01xQowkznsT87S7g1QUKwpoTCblzIM+mJNl+lr6"
    "aPJawd7HsPZe1ih5XnWoszPTPQBCDVI9RLAm+3i7GEMOAON/dnISSSKJ8Blhduq6r0Bip/afRZgbVmqYk5SVHvyFkUEj6UhCT2sl"
    "CqQzNF5M9sKGXuGIfCPwt5GRVG/zu5SKPOZdnDJ+onsh+4EV4kUZ+BzzasRRVnuJ5P16jWLD1HLFkSKc1Fg7DTYyPxVO+PPjp8YY"
    "DlM/ggWHpcrKzScOgVPBOFTaO2cLp2k6Rds/fwvuR89EH6x3TeExRygVYzmfODoxcRrXqkgmcmR0QvrGK37l7JkTnNVAhauohBWk"
    "brjxJ1KaUm3HOzupf/UsJbQxtDiZLYRIZFhXdF2f6wM9LoGUTDeb+bIIywDZEtivWu7zq1ElN+l/fxkNuWuajl1jl8WpOeuGyqK7"
    "wgrICo0gf5CT9dor7cYwJdyks4e/ERw58DTJA8pPc7n3m7lKuWgf8yzoRgwqCkynYr5si6jdrpi7Ps/Mzi5LSiOdpztTcRYJ+QoF"
    "i6q2goCc8p/CeQMZ0MoA0mKp7FnjVbBOlDQkymg4u0l+x8mkdLZitIbKFUHmZEjgAkPDYZy+mG3KRnERmmETTirVJJ9e3qkuC1RV"
    "ffg0n7L5R2sTVJaDvL1NhTCnKnN17pgw4wGzhGvqSL4pLYwfk+8VUut8vHn1w3+8+7uEfkbDIsbTyoe5irfztGLkdnmayW+2wVYX"
    "kA8/kkf5jwVr4BjoQNyV8SKhJGahVYRzoog0RuifHdZZKQ07BSX02YjzPScK+Pg/PyA5Hq4l791mqvd1AxLd5shilvmF0nUjLgoG"
    "Rqq3OO+jEO9vBF7C0rWigtrXVAzLpw/kQ+B7BVDeAygJO/998kDHxVzH5amhzjTZK5GKfZh+G0JRJkU9LN+RsnPypZc6p9qf6zTJ"
    "Ycdrt1fheyHN9ciEH1FdsTtGbZi9Dfawy4PRPmphhFRKFFetmc9lV5TzRqGMmHFOPF6rT6PMg8l8mqFlH6+g3lWe3J2qcL6r5lwv"
    "VPCKPBv2yW9jYXcJVdFcuUvUU/vGAlC4wjsC3iDiU3ZMekbATZGnSf4nCqh+x5SjjYsNJpNjqOGJxY/5/eNrNiu7heMBVeAblu9N"
    "VqbEIp1sebicVh4mDUmppcraLERTVVdFgarkWHb/WHumSbJq5ND2KGs3T99QFa5IFT8G+77a17h94h0qD4ulkG+VtnEohS6IICrH"
    "raCmfD4pKunNqN0UOybccRxNwx1pD78cajnjayCDF4TbECaZITchZyomuzStzyWfGWiZd7XOZMjx4zneB7yERN7yS9Yxn0sT+om8"
    "98/BX3qaqjI/R6ICbb7ZJn5nTwrZVKC66wAqUq2KsrbijWBhWHQ1SP5PMweORV18FArPZEXXqkYnvO5nbeSUwfv8TpaK3gtvuJkh"
    "2VTVUutNCRdhvJOUfkx16Q5VB/8NOpmStQeQbnu+XINJqlJJhiZDr0sDjZbDW+6tVkQOh4NkiTrMEwypyfqUhIv4EkCmUkARu7rv"
    "nLOQCtpQnYehhaDKAym2aVsxHWxraF7sXjVDx5fXxSeLClSSNxN/yurNMbth0ZDxl3YgSVoBm4txJCMIxngE71xld5nPjtGvbGjh"
    "33gM8s8ao57KVLiPi+b9tHc4KT9m5d/2jFlOX5quz1fJhQbXP4f4bURKj2e2N/5r63fvK3UNeSJyRNKnj++8F27K4eS//o+tP34m"
    "lMlwnVQjGQkt2wwzEuxQmBpqU5PkeWDykTl2ZOAah+NhJWQTmue/Mrjm1S/Gp1xHEsowIgQbgszj4vgJIunj1dLk2BSy5dcb0Eui"
    "tF4bkNFN7j5IuSTKM4TX5oyPhjM6Gs5E0XDGR8ORVNCG0XAkQEOViFM12LewZ88B180tp8s1/osqypSG0787FggLQzNqX2AwrFJ6"
    "9Zg171ON63EHizuYoUUt+XUvF7QEoQtxLyE3qJjvOOYL1MXJRDbQtpi2manockYw/5FgOTMpzs8vZjguZkNUmRe0mM1RgUtZg9EZ"
    "zomae7EmRhTYDOgyTvQihUUwzZZ3Kt+2DZQwVIpxDGXH6b5Q9HCG6SE2Epe3qrepPv3v7v2qtfopOU++g4TgW1/eAXsXQXCWNO83"
    "nlHWQY35hLVHEMbpVMjjOKnG3d8zbIi8sXRXimJJyst4QwZCXb3Fo0gvDWYPbwZ5NoWtKHqcyVJI+pZF3IAEbSNXWFD327/m7+Uz"
    "mQhK/gixEbux1+xsohF9MTjfRPzu01sH7Pr8tApdcqon4arLYiPywcF1dwhmR5OCYIYyvj+/8ui9cqUrUFcT1Q5+yp4Ey0LfsH/Y"
    "Sl2JjbcENrNx4OTBTrhgYse7EtnE1vWvKAKZw/5i8hxWd7IdaBDe/iOrZClV0vWtjRvIviEjEEU2icacqJq7Z5CdGqKXsMHJOqwi"
    "Vv8hC0FCi4UMnm831m0VQowQa7bv3ty+/g6bn0IJiGLn0ESNwsINu5EhqOb6GyJ8+/F337JSLghPZRc6ivBev6olLlinCp3ffyIU"
    "YzE1ZinBlA84hKD+WkhTLHQKDV34rOiaOBEvScbMWyHHtp3he7fJUlsPGNLPBVn9AZc3BVBCaYFFmqh1lRP/huqVVWxN3b7ub/2V"
    "vKMiHsaxSwq1RM4MkdEn2uEDPcEnL57u9kv6y6xZfCu8Lfe55NuOHpbRnsOKUg7xva3y2T7Q8tnqOIPtRiZfCkOm5hySgThibfim"
    "qYQbtvXRX+89+eB1aQQPocoDgVc8ELyV/sI7IGJsybGacw+8GbuRYWWdvaylqK/pX1z+gpZcXprducjd30j5MqnrBwA8je52t8rX"
    "TFfE7UGcW3nmhEZCxl7fYt3Im80r9n0dd1J/oTu1N2ot6Kxf/832hx9tXf0skl5r9+qQ0IDSceHRq5+wCY19IdX4Oj2TyTBi/TrC"
    "WVXu+xnjIuoiJF6Tmht9ZbdD97iETZD+SVXeiCK2ru3ScxsXiD8JqXG1VPBCR9G8cAqnCRTBZGUDwt2urO6iPSqiKdcIcYtKUSps"
    "eRcmBgr/p3SBvs8MX1j+RUvMqBLEFkI3q7pVdzUb0imEQvYgWCT0PIYzojyEPsE6jhSqzDVi0ksv6ViE3g8NhR8lEp2JBOUBFfmO"
    "To/gE2vRIm9Gl8maj5arbJF1tlWm2YWdMs0uyEyzSX8SDA4Wr3xh+lByYXepZv/13F7BjklzbeAWM9PoFiOgJh8HgJNv+GwXpUZ8"
    "82+6AWTnyHZdG7+izg1JNmDS62ZGSija8m+AHf2MDdmsgXgaW1ZDznw3FDX2097WXrVa1uHpQwcKhSaTr9ZrJaWqMWJDzaKLChkI"
    "qhVYEEMGAroBlSkap/js+MGgnhHBmsLWxkhioqEgnNH33SVPnj50yJqJLGNMxbBFIb/T+QxF/+8WjmOWNzIT8YmmAphNgEPFCjnb"
    "oTzvYS37bd8sBzDJwrHgpmSajxshD+ZV/aKOv6eVQliq5nYvU4Vf3J/5V3N8N0i3OzshoZi9RVkRV4TYdcah2u1KwqJZRUUrVoXN"
    "c7yqUpKH6WKgKjelthK6H12rGkaTkHpeqEnk1Jwq6foxNTEdTakevD2mNHwCC1dZu5Nq7bUSEf/5rn8XLh6tEy7rWU+fTcUAp3po"
    "PjbzvdRFhrPfU+giITLvcYLyYguZkD9GhEF+Jhg348dm6A/NMqOHvcRPsys6Tag8cLoOHXiRUuvgTzdXwrgRXYKoj9FaP6IJ4zz4"
    "8L90TLQxZM2S3SgrAuYNEAFWa1jAuv7h3Tpycmsk2BJHwqcSHlH7qJkWD2N0L7C85ApxAU6eGzdzYrCiy99oQiUibQW/LN7wDZoR"
    "mMmXBJEMnk07hVCCxyX9hPuK0LFYNeZCzPMYbbCp1LN10nwmBUClqYAbI1E/1J+aVrPOSk6+cOtK01/KRvW6w+PqfRiolIAG/W9b"
    "KazuLYmeFgLk4Q3wWfOZmK2L3TefCAdc1ow6c/XghM1m9xchHcyGnTEbB4kQTj0yi6TsJ5TU7CsZEzXC2zLbjOjOBq9OJ2dBt2dT"
    "kX3e7YIW1IIWQgtaftYLKoUWVGu1oklaktmo1W/T1PqzKXazpdyrH97TyreFnOaFIx7BxiR9e2OP0XUE/qRadtRxQRh2Au9TM8lL"
    "ij2eacUeM4M8oy7PoV27pYtMjkIJKHNjraaeQX66XTPWueVY1poZD7iEL5kBa62yQqxO7YqhJrqn+Gi+R8k3M8MYsCGzdkq17M8E"
    "CoogET9nEbe578dR+Lm2VTpiLbDTD2pldUyMb1jtX840/OOSsPNld6jsBhc/w/YSSK2oHRxhD+VvAVMYlfki6u1YswsxC6G8rUFu"
    "UWbWVNI4I5IUehfVNnxHSwy8m2s/wh8DGAF7zCZqw4gBQZQnDmPbkrJjkeeGYGCFbWmsOe8r1DRRvnfVVO+3rGkRF0qitDoqDezG"
    "1l/viNx9CYA/wW6W7/kpsUW9B6Vh9tMQ3DaiBSefjhVrzlPsTlw5x1ZFf0P4fEe3Q0gjLTdkcVeM5C5uIenRF/b7poqRwiDZeo/1"
    "q3YM0xvjdG48fVwqsgvNV4l/SQUqiEh/Chz6dadeMndxp3GlS7qSdnl9LfrX11D8Ahsm5BuAm10iYeTaFQUMFaITJCYhUsLdjTH+"
    "tnLYv64nx1aUXSh+I3T/b7ryOSzosLezn6yupXAjp4f4m6tr2qw+UqlC5dAhIzJ7ZITncD3W2aTxpuG3/hwyqzDIBVN80GXnMsmn"
    "Wyq106VLEwfOnjl26ZLvELhnDwUkufhLt4czkxBfgacLzhxC2Q3ls2cMh34RQcTROPBCSYUuYMyDbpItKJaWtkb5LLnkgziJGG0w"
    "6oiGokzzFCoP9sZaVI2SNo5akIvKNntQMz01pfSmthjJqVhpymAQ7Qr+kqurkenN7DS90IQuzSAzPhSlfh6taHfl5ZjuIkEV1Lf4"
    "3tbmj1Gk8h5l29Y6195pGMdB7iw1kB0MZO8wEIEkGMhccaCsWY0dL1KhPrwmQpHwlKOxJF1KFHs+S5VLPIC/NhREandxEi92DJ0G"
    "GyciNOZRLa5M+r1F/AZ2h5sInPLXncsFvtBafAvtTacaR0W4wGd15fm0egrfTvXRfJ7VtFmL/wQJkaKriMD8BUskYTPdFPspcrhZ"
    "xcnnKgrqcEdRlQQ3dCsZG63ep7TmMN2HIg5UaaC7/Mb3eukeg3MGmG2ZfQEy0mEKEmlFQ8kJCthUdri0zKLrsC+tC0bZY6YGMTRD"
    "IOf7/NkmK+nFUo7NmTLWZdiIi2yJhGfBh6bCoGOnGGMo6IXDdIaNlkE5oc4oZ2AlTWqpdqOxY+MpX4DvToUyLA2//G8vt/MnztQn"
    "nsHrZkjkJeuS5KLioxJRATgTVUJh8ya5EZ6nBBZAOvNwMak8rmnzA8RSNhGy2RgENKqUcJ915F+oXPV3FVpIY3Vj0d3AkhuCnapM"
    "KSLO178QbgSNd5twKlK+qBJTseXaNHHSgOK+M2QtcM4WmGIo9aDulZ1bFjjfgPEr/w24rqY/XxNaaMvEJ54csgPiI00vS+d13ink"
    "Klz8WqC8f4L9eed1OmxbkqyLF9uywasx0W62uCZlY6HfttQA8NcKbH7gOOPPphuT1zNXC51PuUYJe7VOTuZpiGD+jR1PImWOunMz"
    "aujnlDGqwkyUATLaRQZDcV5EzgpxGEDU5ClwI8ngQv4MycsuXRsjFaeGC18kpc7VTmFlhyrFaKm7WFt3pZjAGwVq7ToVjg+xXK9Q"
    "zlUcPDJybjnXwQIQztT0suH3fzRGbVrqVpWFG9u0AqMK1VqD/vmjFsFwIC35sCMYRY5LVFRZdbmcSmz9DPbOucdeC3/jQ/ElR3x+"
    "rlHDt+IVA/VIpgOsz3a82ArJkRo5sZ48MWgiKwZxEbVmcyRoxeCRdIEwGqLh1vnrx4IckG/Yw1+JQnr8UfOqkjXGo2Yb1qbIPPIw"
    "2rEeizNt3FXV8l6NrZ8dCbmL1GyIbE/gwaSRJ87LhmR1smyB/Oov0Pcd0hI1iFRu72tFp0InTa057Joji4CFfVvCFF9WdgkVDgpc"
    "bZSqRWSGaBHBipuFEmbHxanyT/5Qn7YI52qAZZC6yy9Xcp+FIdHLA1XMSJPGZMkDIffIpCUJla/k6q2JEpxE6Xbiw3SLXX9uqAps"
    "TfZ6h7LLM2zxbKaqeKq0BjslBZsey9VGOA98oK60TcoJd9jJ12shaRps0ZecXvjPbNu7b+wiwbQa4xRfHWoEz4zWaTH0rFxK4qsv"
    "Z8EDN3IqJOA5VfFvGvHWtWH/U1pw30N6nt7CcnLlMMkJK3yRqlsy6BeXouCo5U3RZgdprJDSim82/kSpfdu8YbpSh1pEMk6Xi8Yu"
    "1cZomig6YVUxcT/icpVjEyMkWNOUn98h7uC0ZFvfCoo3xRxHoVUL52WIaKBzy8bTlzePm1Gom3mE+oT68aRe0WicXkzJ8iYw3Q1A"
    "WWhrDdAI4E47i5Z7GqY+L9AEN4MX9/7U8GoV0a8pIqNAs9Mse5IEI6XPYaMbKjSZT4XSN93Y+u6WzEMBfb6sxfSQkv4MNTSNGGJj"
    "8jnM+EfqGZ+mHTLVOw7ZIWVaA7lzAp01T9IGFib++jHaJarJ0AiCTWJ0qVqBRshNRI7NrhBKzKuZ34/8WfgGx95q17Emhf0qR6ZM"
    "TrecnTTS1apHbm/4W5N/vXn5Xf715FdkciijcMNRGOUbN0rbm0Rz4moHbgClcEpUbbp2ZLpC3WGOgPnlcU0qReEP7iNGvACqIUVI"
    "rEFrO41fgeVzoSgTaYtcDcQWO52nqeNf0JFyYWo4+AgjPomIlawr05og2odThhYQkl9Q37BHuLSyGLAK1TjJFZ0vpSf/Pc1xxYjC"
    "nYRVlfwB0p5zgqjBSA5KvRTiZavLgR68TBU0KpxZhvEsedqedKfo5cDS9B1w9RPRV7sRLrp8S1U8IRUvA/vdILFMtN4GQ0AyAK2z"
    "C0zuaKrF6QqdM9ZqBYr1SvjERS4Qn0615/yzwlVEkEHUqUL/Wc0VufohwNV4fgBvRZFX45gD09nBAc1PphW7wDNJfYnyKtWWKtKz"
    "xC21dXqWf32tYg4h38Qmd6WkvascOezIZKU+JS6BEi/goOEwBSetSY5RlbveCfn75hqF/aKDIh4iV+wK+346pHVLrjiU49UktZQj"
    "E3sOG+FEJchhlEsLNQwszNu/+6PIPrJ17W3KmPP3De069Zua5fkifLdyafw17aEgseOqluNdjp7h0YN07/xqJvpWOKF+sFQn3rWZ"
    "8G7IKM+jQ8B7n6P8m+2k+AjIqU9qRg4pkJyIh3P0bDZaPQHYmps3WpS+CdqyT/2u09c5zhHHG6e+Q37zqLTO2irhUPrrrt5Lwk6E"
    "hM1b372fnq0WRZIJ7BQzM8IsphksHdYTORF3GFdgFPLs2wcrdXcoqSd6sSRuBIkZ/n3S+Mk/kNLi6m+m2q9on5/rLJpBJYp9DjRb"
    "UM1jOIb4Ln3Z/dWf5t2MSRJs+BgofCKk47m1Wxdj7h3Vui0v4tNhc07WishOqifcE5iv+RJTrtynGGzCXY7mWNadkEgfsv3hf5J0"
    "ClMp55+cEuXKmqITUUAHmDtHPAaV1XLIA4rtU/6oI/Srzok7c1QADWfMnzw+033j5odCxAKPh6uU18emxDkwx1G+ItT6sillB9I0"
    "UOoGLw3BsgLRjMkAKnNubL31B7kzkMZ5RS2s7Z6oPDYVwwa38ARSxnwfAyLaCdJBNCAHZYlBvJD0jUEKlVv6oeGCw7fEZ8r+xV9F"
    "A5H2Tj6UtTI3xEJ5RNIjcxAiJ1DltIYipAVHMzMQczRJvSJfYDWN76/jL6AxO7lS3BA/Gx1bVhEXGh8Z8UlhgNJP4GO1HTFxj8Lv"
    "EvPbvnFVppNhC7nudBEICPPLnA3Fv5Cggg9dSITTuMsoQWbACJIPbbasURL62aZ0yeXVfWjtmB5RBdxjWsUa4VwpvVfwchnMHmLM"
    "RbmbcmO5m/iCZcJ3g7QU8elfIxHLra0dkazAzb0BnmlqWMfRE8PajREwZU5JqmyY5fiU/yqNb7whCHnfuIHvocM17WL4FqG989V1"
    "esWJOOn23Zia11Mhn71mEQsNwTGZuHRejaHhssapyl+1c6WGsJuPc4ikbHld2sIOGwE0m3/LkbSvT+dIKjwjIiqbSCoMzXdNevZU"
    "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"
    "8zJLwQjMmLJgDPSnsHhTHN5TSlkdM27H2DWAaiLl1k864xe4NO9elBbkpp6JP14VDnrjvfLikOdH87YXWKn9Ux9yqqnc57f7D6gq"
    "fB8mlQw3FWcKgA0KE+CdH/2IvLGwb371mz/7s/9I2M/YUaANhU6qt9+zQ7qdW5i3X/2mnR1CTKL+I4zObtkwD+E1Kd7tvFnQK4km"
    "ouSS12ns9K7RNxKCsoz6IkH6y4uW8Vuy/CREkZ6lU8/rXPN/QMsPb/kLzjhQTkOcBn/BP39gj5j1qB/CxAxZ8Sd//JucauMPyY3+"
    "hS9yScoQ85O//f3keMI8rbC+HDPAfnK793zxa6bsmykiGE2wO5laZ3umPlmX4m/EL+fINEPbgHsXu6CJqmPJGa1s3XkM3XlsdOcW"
    "J5qn4NmtKcoQcr20ReBZvrxxnlVwXVq7utmMN7jyOjP7KGo5qtaUImxIzaKaSS1rprQsnTguV1/6Z519Y5IuJk2dAG1hZGcZEctq"
    "/rvZfWMhGPPlK98UIdLkKRajlmPvzAxUi5+g9XWqTaJRUQynsXRkfrHvI6xFK66vNGuvQoQE5V6JobSkOL/Xlkb3p1+A+C/SKyL7"
    "Hq32nZpFK2lsRNF1eq3/8J3f/ktKD//bP/zpl//l3S98b0/nizr3B+6BDNyD2DC8fRRFlNE7Eb8qHVw//fG3wHGKJf7un/2VK8Kb"
    "tl95U4R4dkopZUUJM7SZ2RvvDx1cC7Vv03mgAZbEzTfMIx+QUJD5wd5OU0R+Tt/M+yrk07cOvrHypevAE8qYYfnTzzI1aX2g6I/l"
    "ma6Uz0bnA7Oym6Z6zsFbaJ0kzJX4FTfS69thc0hOL3xYArOb+ZGcEIpVigWh4n6GMWu12GNVnIykY3GKje39orj9bI73DTmddWyr"
    "qFRja9MYWyrVm7/gJ+f8P77zzp/8OQ3h32Km/zfLX2kL5U6K9qBP7M3tJgl/exrLthwe3NQNKnVMJzObXWLPfzH1dSIifYq95Muo"
    "zc59PkZvTl/7NcqiSlEIQvhAhTWxw1tv+RcVSU3Medp12nrAjRXjpOJjrXyD4X5xCrshJR8iVZwMi/De6Z9sG2edrrKVNUWLaDAc"
    "ke+kjX7pzOqlLtmLLymyeoq/6IQputMEsyHkxoYIxvxISH3avnv1fRuTqh0O+Tdf2e+qdO0OlxOnOsd9lR6VZpriV/333/+3f/l9"
    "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"
    "XABeXVzg"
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
