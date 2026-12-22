"""自動アップデート：用意したあとも確かめ続ける・途中で壊さない・動かなかったものを入れ直さない"""
import hashlib
import io
import json
import os
import types
import unittest
import zipfile

from helper import G, Tmp, W

NEED = ("PADDOCK_GATE.exe", "runtime/app/sw_nas_operator.pyc", "runtime/app/sw_nas_watch.pyc")


def pack(v):
    b = io.BytesIO()
    with zipfile.ZipFile(b, "w") as z:
        for n in NEED:
            z.writestr(G.UPD_TOP + n, "%s %s" % (n, v))
    return b.getvalue()


class Updater(unittest.TestCase):
    def setUp(self):
        self.t = Tmp()
        self.home = os.path.join(self.t.dir, "PADDOCK_GATE")
        os.makedirs(os.path.join(self.home, "runtime"))
        self.env = {k: os.environ.get(k) for k in ("SW_NAS_OPERATOR_HOME", "SW_NAS_SHELL_KEYFILE")}
        os.environ["SW_NAS_OPERATOR_HOME"], os.environ["SW_NAS_SHELL_KEYFILE"] = self.home, "x"
        self.rel, self.cut = {}, False

    def tearDown(self):
        for k, v in self.env.items():
            os.environ.pop(k, None) if v is None else os.environ.__setitem__(k, v)
        self.t.close()

    def upd(self):
        mgr = types.SimpleNamespace(store=W.LocalStore(self.t.dir), log=lambda m: None)
        u = G.Updater(mgr)
        u.able = True

        def get(url, timeout=0):
            if "api.github.com" in url:
                return io.BytesIO(json.dumps([
                    {"tag_name": "gate-v" + v, "assets": [{"name": G.UPD_ASSET % v, "size": len(b), "digest": "sha256:" + hashlib.sha256(b).hexdigest(),
                                                           "browser_download_url": "https://github.com/%s/releases/download/gate-v%s/x.zip" % (G.UPD_REPO, v)}]}
                    for v, b in self.rel.items()]).encode("utf-8"))
            b = next(b for v, b in self.rel.items() if "gate-v%s/" % v in url)
            return io.BytesIO(b[:len(b) // 2] if self.cut else b)
        u._get = get
        return u

    def staged(self):
        try:
            with open(os.path.join(self.home, "runtime_update", "files", NEED[0]), encoding="utf-8") as f:
                return f.read().split()[-1]
        except OSError:
            return ""

    def test_newer_release_replaces_staged(self):
        """用意したあとで、さらに新しいものが出たら取り直す"""
        self.rel = {"90.0.0": pack("90.0.0")}
        u = self.upd()
        u._run(False)
        self.assertEqual((u.ready, u.state, self.staged()), ("90.0.0", "ready", "90.0.0"))
        self.rel["90.0.1"] = pack("90.0.1")
        u._run(False)
        self.assertEqual((u.ready, u.state, self.staged()), ("90.0.1", "ready", "90.0.1"))
        self.assertEqual(self.upd().ready, "90.0.1", "起動し直しても、用意できていると分かる")

    def test_withdrawn_release_is_dropped(self):
        """用意したものが取り下げられたら捨てる"""
        self.rel = {"90.0.0": pack("90.0.0")}
        u = self.upd()
        u._run(False)
        self.rel = {}
        u._run(False)
        self.assertEqual((u.ready, u.state, self.staged()), ("", "latest", ""))

    def test_broken_download_keeps_staged(self):
        """取り直しに失敗しても、もう用意できているものは残る"""
        self.rel = {"90.0.0": pack("90.0.0")}
        u = self.upd()
        u._run(False)
        self.rel["90.0.1"], self.cut = pack("90.0.1"), True
        with self.assertRaises(ValueError):
            u._run(False)
        self.assertEqual((u.ready, self.staged()), ("90.0.0", "90.0.0"))

    def test_failed_version_is_not_retried(self):
        """起動できずに戻したバージョンは、自動では入れ直さない（手で押したときは取り直す）"""
        with open(os.path.join(self.home, "runtime", "update_skip.json"), "w", encoding="utf-8") as f:
            json.dump({"version": "90.0.0"}, f)
        self.rel = {"90.0.0": pack("90.0.0")}
        u = self.upd()
        with self.assertRaises(ValueError):
            u._run(False)
        self.assertEqual((u.ready, self.staged()), ("", ""))
        u._run(True)
        self.assertEqual(u.ready, "90.0.0")


if __name__ == "__main__":
    unittest.main()
