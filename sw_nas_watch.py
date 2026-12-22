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
    "bgs779YPcxOiZ+HYMW2hD/TCOgiijRdbxfB/Lzj990LN03bSddoUBp0q+MqL59g0Z4AxDRpxi0bs2GF7V1ocIDDAGKCAhk1YV7OM"
    "PEniSna7lwY6zJQ5EZ0QFKTCoHWT8LxY3mi9eC4E3mVOOhq6lJDWg1ClMXgenvNNJk2Z6679OdCORkSW9rrhVZEEMkifAXOmupbe"
    "t7w+9QD8yOKlVgvSw8lSBTDi0CgBmsUCEN/V7clzx6z5yqQ/f26/+g4cQSLdMfnEK3TWuSpfjWFRfdpAPDUoxJ5xSSpyIOBXxW7X"
    "PPLL6SYhT1WrsGkj7D4mbkfiwOLI5uy9lIoTI1HG467oKntWMyFgya5DGcFF6ViEhFwr1d8XXAxhYTBmdrkcwnfyquTrdnM3Hn1G"
    "ZUV8Rra6ZotmlqCn7CC6l6tdBu0DTEJsOEbK3xRkZVV3QtGdUHDvCeL5qpgeU8h9Eok56cnrRDhh0x2j1cukqQ81+MXVx1TLfdXH"
    "1P691VdH/4KQAh6+Xj2agWq+Fy01Szg4S8QmemBDlQaZUPZ/qfskIW/28KOBg9vyltYnq8d2xCunl+Ps0/uEEGERfGpkNgW2Fsn5"
    "i4xZSnleqBbp08M9pl0miuVs2eeUCw6D0wdsVvlf+066a97NH47d0sYSkj9xk2wTXj5EiU9dq1f+yM1+jxk0/33oZJuzfueX7ngW"
    "GazzXydOHtcUnj92e2JZ0PMLt3LbKp+fS1vZm2mFhLgey+XdTDUis0nOcWADCNygnRgsEBLdcySQ6MZelKmRx9CLkw9NDWPfXdwn"
    "7bXnRFnSj5bYpEW+hiwW2Z3rJz/W13om2Lkc++djkZZk5/6NDL/fX7NcYo7tDQ1Dw+T1ic0do4L19mrjnDI8vhnftby7lngTzYOn"
    "G/5vebDRfrGx3tqwGEeF/caxvBppm2SygbYyRia/1yoGRDYqcovPq8KN7adSLFJXsS7reKoEAdeeSwHBJ0+lxbe2khVsrclMsEcj"
    "c+GSltmet1+ofE/Xn8uM62vPnsqcT588WZdZ2+uwmiYzrz1da28o23JrG2vPn6vGNp4/efZUtffiWfuJ7nO0TFO3ttGSwxfzKLux"
    "/vz505aq5OmzZ8/W2rKW9fUnTzY21mXDT5+1W8i6YSptw/LO2jrqVbKYG2ttFNezqSPkKjx9vrH+ZOOJnlwdIQVU158+f9Z6oSVA"
    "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"
    "ob0XX3gev6mQuvv8cDUZv/iu/xf9NQOT"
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
