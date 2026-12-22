"""（確認用・あとで消す）GATE・SCOUT が読んでいるあいだ、ほかの PC からフォルダの名前を変えられるか（Windows のファイルサーバー）"""
import os, subprocess, sys, tempfile, time, threading
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
import sw_nas_watch as W
base = tempfile.mkdtemp(prefix="rn_")
subprocess.run(["powershell", "-NoProfile", "-Command", "New-SmbShare -Name rnshare -Path '%s' -FullAccess Everyone | Out-Null" % base], check=True)
unc = r"\\localhost\rnshare"
n = 0


def trial(name, reader_root, renamer_root, hold):
    global n
    n += 1
    d = "p%02d" % n
    os.makedirs(os.path.join(base, d))
    with open(os.path.join(base, d, "movie.mp4"), "wb") as f:
        f.write(b"x" * 5_000_000)
    h = hold(os.path.join(reader_root, d))
    try:
        try:
            os.rename(os.path.join(renamer_root, d), os.path.join(renamer_root, d + "_new"))
            r = "変えられる"
        except OSError as e:
            r = "断られる（%s）" % e.winerror
        print("RESULT %-52s → %s" % (name, r), flush=True)
    finally:
        h()


def file_open(p):
    f = W.open_ro(W.long_path(os.path.join(p, "movie.mp4")))
    f.read(1000)
    return f.close


def file_closed(p):
    file_open(p)()
    return lambda: None


def dir_open(p):
    it = os.scandir(W.long_path(p))
    next(it)
    return it.close


def dir_closed(p):
    list(os.scandir(W.long_path(p)))
    return lambda: None


for who, rr, nr in (("同じPCの中", base, base), ("共有ごしに読み、サーバーで変える", unc, base), ("共有ごしに読み、共有ごしに変える", unc, unc)):
    trial(who + "：中のファイルを読んでいる最中", rr, nr, file_open)
    trial(who + "：ファイルを読み終わった直後", rr, nr, file_closed)
    trial(who + "：フォルダの一覧を取っている最中", rr, nr, dir_open)
    trial(who + "：フォルダの一覧を取り終わった直後", rr, nr, dir_closed)
# 読んでいる最中のファイルそのものは、消す・置き換えるができるか
d = os.path.join(base, "q"); os.makedirs(d); p = os.path.join(d, "a.pptx"); open(p, "wb").write(b"1" * 1000); open(p + ".new", "wb").write(b"2" * 1000)
f = W.open_ro(os.path.join(unc, "q", "a.pptx")); f.read(10)
for what, fn in (("置き換え", lambda: os.replace(p + ".new", p)), ("書き込み", lambda: open(p, "r+b").close()), ("削除", lambda: os.remove(p))):
    try:
        fn(); print("RESULT 読んでいる最中のファイルの%s → できる" % what, flush=True)
    except OSError as e:
        print("RESULT 読んでいる最中のファイルの%s → 断られる（%s）" % (what, e.winerror), flush=True)
f.close()
