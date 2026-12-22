"""ソースを読みにくくする：画面（HTML/JS/CSS）は圧縮＋符号化して、テキストとしては読めない形で埋め込む（SEVENTHWELL 社内用）

sw_nas_watch.py を .pyc にする前に掛ける（Windows は build_app.py、Mac は mac/build_mac.py）。
"""
import base64
import re
import zlib


def transform(src):
    m = re.search(r"^HTML = r'''(.*?)'''\n", src, flags=re.S | re.M)
    if not m:
        raise SystemExit("HTML ブロックが見つかりません")
    blob = base64.b85encode(zlib.compress(m.group(1).encode("utf-8"), 9)).decode("ascii")
    repl = 'HTML = __import__("zlib").decompress(__import__("base64").b85decode(%r)).decode("utf-8")\n' % blob
    out = src[:m.start()] + repl + src[m.end():]
    out = re.sub(r'^r"""\n.*?\n"""\n', "", out, count=1, flags=re.S | re.M)   # 先頭の説明文
    return out
