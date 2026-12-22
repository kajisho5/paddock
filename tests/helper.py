"""テスト用の共通部品：架空の NAS を一時フォルダに作り、GATE の中身（画面・HTTP なし）を動かす。
実在の学会・会場・人物の名前は使わない（すべて「架空」）。Python の標準ライブラリだけで動く。
  python -m unittest discover -s tests -v
"""
import os
import shutil
import sys
import tempfile
import time

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
import sw_nas_operator as G  # noqa: E402
import sw_nas_watch as W  # noqa: E402

G.GotMarks.EVERY = 0.4
G.GotMarks.GRACE = 0
ROOT = "r00000001"
DEST = "d00000001"


def put(path, data=b"x", age=3600):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "wb") as f:
        f.write(data)
    t = time.time() - age
    os.utime(path, (t, t))
    return path


def until(fn, timeout=30, what=""):
    t0 = time.time()
    while time.time() - t0 < timeout:
        v = fn()
        if v:
            return v
        time.sleep(0.1)
    raise AssertionError("時間内にそうならない: %s" % what)


def rename(a, b, timeout=10):
    """フォルダの名前を変える。Windows では、GATE が中のファイルを読んでいる一瞬は断られるので、人と同じように少しおいてやり直す"""
    t0 = time.time()
    while True:
        try:
            return os.rename(a, b)
        except PermissionError:
            if time.time() - t0 > timeout:
                raise
            time.sleep(0.2)


class Tmp:
    def __init__(self):
        self.dir = tempfile.mkdtemp(prefix="paddock_test_")
        self.nas = os.path.join(self.dir, "nas", "架空学会")
        self.gates = []

    def talk(self, group, name="発表.pptx", data=b"slide", age=3600):
        """NAS の演者フォルダにファイルを置く"""
        return put(os.path.join(self.nas, *group.split("/"), name), data, age)

    def path(self, rel):
        return os.path.join(self.nas, *rel.split("/"))

    def gate(self, name="gate", venue="第1会場", depth=3, days=None, day="", settings=None):
        g = Gate(self, name, venue, depth, days, day, settings)
        self.gates.append(g)
        return g

    def close(self):
        for g in self.gates:
            g.stop()
        shutil.rmtree(self.dir, ignore_errors=True)


class Gate:
    def __init__(self, tmp, name, venue, depth, days, day, settings):
        self.data = os.path.join(tmp.dir, name, "data")
        self.dest = os.path.join(tmp.dir, name, "講演資料")
        os.makedirs(self.data, exist_ok=True)
        self.store = W.LocalStore(self.data)
        raw = self.store.read_json("config.json") or {
            "roots": [{"id": ROOT, "path": tmp.nas, "label": "架空学会", "depth": depth, "enabled": True}],
            "poll_sec": 1, "settle_sec": 0, "analyze": False,
            "op": {"enabled": True, "root": ROOT, "venue": venue, "days": days or [], "day": day, "day_dir": bool(days),
                   "dests": [{"id": DEST, "path": self.dest, "enabled": True, "label": "このPC"}]}}
        self.cfg = W.validate_cfg(raw, self.data)
        self.store.write_json("config.json", self.cfg)
        self.store.write_json("open_settings.json", dict({"enabled": True}, **(settings or {})))
        self.mgr = G.OpManager(self.store, self.cfg)
        self.opener = G.Opener(self.mgr, self.data)
        self.stage = G.Stage(self.mgr)
        self.got = G.GotMarks(self.mgr, self.opener)
        self.mgr.start()

    def stop(self):
        self.opener.settings["got"] = False
        self.mgr.stop()

    def groups(self):
        w = self.mgr.watchers.get(ROOT)
        return {g["key"]: g for g in (w.groups if w else [])}

    def copied(self, group, name="発表.pptx"):
        st = self.mgr.copier.file_states([group + "/" + name]).get(group + "/" + name) or {}
        return (st.get(DEST) or [""])[0] == "ok"

    def day(self, label):
        """画面の日の切り替え（/api/opday）と同じこと"""
        import json
        raw = json.loads(json.dumps(self.mgr.cfg))
        raw["op"]["day"] = label
        self.mgr.apply_config(W.validate_cfg(raw, self.data, self.mgr.cfg))
