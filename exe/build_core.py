"""アプリ名のついた Python 本体（runtime/python/PADDOCK_SCOUT_core.exe など）をビルドする（SEVENTHWELL 社内用）

build_app.py から呼ぶ。Linux/Mac/Windows どこでも可。コンパイラは zig（pip install ziglang）を使い、
Windows x64 用の exe をクロスコンパイルする。画面を出す exe（PADDOCK_SCOUT.exe など）は Rust（shell・apps）。
"""
import os
import re
import shutil
import subprocess
import sys
import tempfile
import xml.dom.minidom
import zipfile

HERE = os.path.dirname(os.path.abspath(__file__))


def core_name(v):
    """アプリ名のついた Python 本体の名前（runtime/python/ に置く）"""
    return v["internal"] + "_core.exe"


def build_core(out, version, v, emb):
    """埋め込み用Python（zip）の DLL 名を見て、アプリ名のついた Python 本体（host.c）をビルドする"""
    with zipfile.ZipFile(emb) as z:
        dll = [n for n in z.namelist() if re.fullmatch(r"python3\d+\.dll", n)]
    if len(dll) != 1:
        raise SystemExit("埋め込み用Pythonの DLL が見つかりません: %r" % dll)
    m = re.fullmatch(r"(\d+)\.(\d+)\.(\d+)", version)
    if not m:
        raise SystemExit("バージョンは x.y.z 形式で指定してください: %r" % version)
    for k in v:
        if not re.fullmatch(r"[A-Za-z0-9 ._-]+", v[k]):
            raise SystemExit("名前に使えない文字があります: %r" % v[k])
    with tempfile.TemporaryDirectory() as td:
        shutil.copy(os.path.join(HERE, "host.c"), td)
        shutil.copy(os.path.join(HERE, "icons", v["icon"]), os.path.join(td, "app.ico"))   # アプリごとのアイコン（fresnel で作成）
        rc = open(os.path.join(HERE, "host.rc"), encoding="ascii").read()
        for a, b in (("@V1@", m.group(1)), ("@V2@", m.group(2)), ("@V3@", m.group(3)), ("@VER@", version),
                     ("@TITLE@", v["title"]), ("@INTERNAL@", v["internal"]), ("@FILE@", core_name(v))):
            rc = rc.replace(a, b)
        man = open(os.path.join(HERE, "app.manifest"), encoding="utf-8").read()
        for a, b in (("@VER@", version + ".0"), ("@IDENT@", v["ident"]), ("@TITLE@", v["title"])):
            man = man.replace(a, b)
        xml.dom.minidom.parseString(man.encode("utf-8"))   # 壊れた manifest だと Windows で起動できないため検査
        if "@" in rc or "@" in man:
            raise SystemExit("名前・バージョンの置き換えが残っています")
        open(os.path.join(td, "app.manifest"), "w", encoding="utf-8").write(man)
        open(os.path.join(td, "host.rc"), "w", encoding="ascii").write(rc)
        tmp = os.path.join(td, "core.exe")
        # コンソール用（python.exe と同じ。画面を出す exe が、黒い画面を出さずに起動する）
        subprocess.run([sys.executable, "-m", "ziglang", "cc", "-target", "x86_64-windows-gnu",
                        "-O2", "-s", "-Wall", "-Wextra", "-Werror", '-DPYDLL=L"%s"' % dll[0],
                        "-municode", "-Wl,--subsystem,console",
                        "host.c", "host.rc", "-o", tmp, "-lkernel32"], cwd=td, check=True)
        shutil.copy(tmp, out)
    return out
