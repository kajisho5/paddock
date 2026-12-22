"""3つのアプリの Windows 用の配布 zip を作る（SEVENTHWELL 社内用）

  python3 build_app.py {watch|reception|operator} <embeddable-python.zip> <出力先フォルダ> <ウィンドウの exe>
  （例：python3 build_app.py watch embed.zip dist target/release/PADDOCK_SCOUT.exe）

・ウィンドウの exe は Rust（shell・apps）。cargo build --release で作ったものを渡す
・ソースを含めない保護した zip を作る：sw_nas_*.py → 同梱 Python（3.13）専用のバイトコード runtime/app/*.pyc
  （説明文・assert を除去。画面に足す部分は圧縮＋符号化）
・同梱Pythonと同じバージョン（3.13.x）のPythonで実行すること（.pyc はバージョン固有）。アプリ名のついた Python 本体を作るため、
  pip install ziglang が必要

配布ZIPの中身（例：受付）:
  PADDOCK_SADDLE/PADDOCK_SADDLE.exe, README.md, LICENSE.txt,
  runtime/app/sw_nas_reception.pyc, runtime/app/sw_nas_watch.pyc, runtime/python/*
"""
import base64
import datetime
import os
import py_compile
import re
import stat
import sys
import tempfile
import zipfile
import zlib

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "exe"))
sys.path.insert(0, HERE)
import build_core  # noqa: E402
import build_protected  # noqa: E402

SRC_W = os.path.join(HERE, "sw_nas_watch.py")
APPS = {   # crate：ウィンドウの exe のソース（apps/）
    "watch": {
        "src": "sw_nas_watch.py", "mod": "sw_nas_watch", "blocks": (), "crate": "scout",
        "readme": "README.md",
        "variant": {"title": "PADDOCK SCOUT", "exe": "PADDOCK_SCOUT.exe", "pyc": "sw_nas_watch.pyc",
                    "internal": "PADDOCK_SCOUT", "ident": "SEVENTHWELL.SWNASWATCH", "icon": "watch.ico"},
    },
    "reception": {
        "src": "sw_nas_reception.py", "mod": "sw_nas_reception", "blocks": ("RX_CSS", "RX_JS"), "crate": "saddle",
        "readme": "README_RECEPTION.md",
        "variant": {"title": "PADDOCK SADDLE", "exe": "PADDOCK_SADDLE.exe", "pyc": "sw_nas_reception.pyc",
                    "internal": "PADDOCK_SADDLE", "ident": "SEVENTHWELL.SWNASRECEPTION", "icon": "reception.ico"},
    },
    "operator": {
        "src": "sw_nas_operator.py", "mod": "sw_nas_operator", "blocks": ("OP_CSS", "OP_JS", "SHARE_PS"), "crate": "gate",
        "readme": "README_OPERATOR.md",
        "variant": {"title": "PADDOCK GATE", "exe": "PADDOCK_GATE.exe", "pyc": "sw_nas_operator.pyc",
                    "internal": "PADDOCK_GATE", "ident": "SEVENTHWELL.SWNASOPERATOR", "icon": "operator.ico"},
    },
}


def transform_app(src, blocks):
    for name in blocks:
        m = re.search(r"^%s = r'''(.*?)'''\n" % name, src, flags=re.S | re.M)
        if not m:
            raise SystemExit("%s ブロックが見つかりません" % name)
        blob = base64.b85encode(zlib.compress(m.group(1).encode("utf-8"), 9)).decode("ascii")
        repl = '%s = __import__("zlib").decompress(__import__("base64").b85decode(%r)).decode("utf-8")\n' % (name, blob)
        src = src[:m.start()] + repl + src[m.end():]
    out, n = re.subn(r'^r"""\n.*?\n"""\n', "", src, count=1, flags=re.S | re.M)   # 先頭の説明文
    if n != 1:
        raise SystemExit("先頭の説明文が見つかりません")
    return out


def compile_to(src, name, outdir):
    with tempfile.TemporaryDirectory() as td:
        tmp = os.path.join(td, name + ".py")
        open(tmp, "w", encoding="utf-8").write(src)
        pyc = os.path.join(outdir, name + ".pyc")
        py_compile.compile(tmp, cfile=pyc, dfile=name, optimize=2, doraise=True,
                           invalidation_mode=py_compile.PycInvalidationMode.UNCHECKED_HASH)
    return pyc


def build(kind, emb, outdir, window):
    if sys.version_info[:2] != (3, 13):
        raise SystemExit("同梱Pythonと同じ 3.13 で実行してください（現在 %d.%d）" % sys.version_info[:2])
    app = APPS[kind]
    v = app["variant"]
    top = v["internal"]
    src = open(os.path.join(HERE, app["src"]), encoding="utf-8").read()
    version = re.search(r'^VERSION = "([^"]+)"', src, re.M).group(1)
    cargo = open(os.path.join(HERE, "apps", app["crate"], "Cargo.toml"), encoding="utf-8").read()
    cv = re.search(r'^version = "([^"]+)"', cargo, re.M).group(1)
    if cv != version:
        raise SystemExit("バージョンがそろっていません（%s は %s、apps/%s/Cargo.toml は %s）" % (app["src"], version, app["crate"], cv))
    if not os.path.isfile(window):
        raise SystemExit("ウィンドウの exe が見つかりません: %s" % window)
    os.makedirs(outdir, exist_ok=True)
    with tempfile.TemporaryDirectory() as work:
        pycs = [compile_to(build_protected.transform(open(SRC_W, encoding="utf-8").read()), "sw_nas_watch", work)]
        if kind != "watch":
            pycs.append(compile_to(transform_app(src, app["blocks"]), app["mod"], work))
        core = build_core.build_core(os.path.join(work, build_core.core_name(v)), version, v, emb)
        lic = open(os.path.join(HERE, "LICENSE.txt"), encoding="utf-8").read()
        if "PADDOCK SCOUT 利用条件" not in lic:
            raise SystemExit("LICENSE.txt の見出しが想定と違います")
        lic = lic.replace("PADDOCK SCOUT 利用条件", "%s 利用条件" % v["title"], 1)
        out = os.path.join(outdir, "%s_v%s_Windows.zip" % (top, version))
        # ファイルの日時は、作った日時（日本時間）にする。Windows は exe の設定（マニフェスト）を「場所と日時」で
        # キャッシュするので、いつも同じ日時にすると、前のバージョンに上書きで展開したときに前の設定のまま起動しようとして失敗する
        now = datetime.datetime.now(datetime.timezone(datetime.timedelta(hours=9))).timetuple()[:6]
        with zipfile.ZipFile(out, "w", zipfile.ZIP_DEFLATED, compresslevel=9) as z:
            def add(name, data, mode=0o644):
                zi = zipfile.ZipInfo(top + "/" + name, date_time=now)
                zi.compress_type = zipfile.ZIP_DEFLATED
                zi.external_attr = (stat.S_IFREG | mode) << 16
                z.writestr(zi, data)
            add(v["exe"], open(window, "rb").read(), 0o755)
            add("runtime/python/" + build_core.core_name(v), open(core, "rb").read(), 0o755)
            for p in pycs:
                add("runtime/app/" + os.path.basename(p), open(p, "rb").read())
            add("README.md", open(os.path.join(HERE, app["readme"]), "rb").read())
            add("LICENSE.txt", lic.encode("utf-8"))
            with zipfile.ZipFile(emb) as e:
                for it in e.infolist():
                    add("runtime/python/" + it.filename, e.read(it.filename))
    return out


if __name__ == "__main__":
    if len(sys.argv) != 5 or sys.argv[1] not in APPS:
        raise SystemExit("使い方: python3 build_app.py {%s} <embeddable-python.zip> <出力先フォルダ> <ウィンドウの exe>" % "|".join(APPS))
    print(build(*sys.argv[1:]))
