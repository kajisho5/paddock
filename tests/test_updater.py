"""自動アップデート（3つのアプリで共通）：用意したあとも確かめ続ける・途中で壊さない・動かなかったものを入れ直さない・ほかのアプリのものを取らない"""
import hashlib
import io
import json
import os
import types
import unittest
import zipfile

from helper import G, Tmp, W

import sw_nas_reception as R

# アプリ：Updater に渡すもの（名前、バージョン、場所の環境変数、エンジンのファイル）
APPS = {
    "SCOUT": (W.APP_NAME, W.VERSION, "SW_NAS_WATCH_HOME", ("sw_nas_watch.pyc",)),
    "SADDLE": (R.APP_NAME, R.VERSION, "SW_NAS_RECEPTION_HOME", ("sw_nas_reception.pyc", "sw_nas_watch.pyc")),
    "GATE": (G.APP_NAME, G.VERSION, "SW_NAS_OPERATOR_HOME", ("sw_nas_operator.pyc", "sw_nas_watch.pyc")),
}


def pack(app, v):
    """架空の配布 zip（中身は「名前 バージョン」だけ）"""
    top = "PADDOCK_%s/" % app
    b = io.BytesIO()
    with zipfile.ZipFile(b, "w") as z:
        for n in ["PADDOCK_%s.exe" % app] + ["runtime/app/" + p for p in APPS[app][3]]:
            z.writestr(top + n, "%s %s" % (n, v))
    return b.getvalue()


class Base:
    APP = ""

    def setUp(self):
        self.t = Tmp()
        self.home = os.path.join(self.t.dir, "PADDOCK_" + self.APP)
        os.makedirs(os.path.join(self.home, "runtime"))
        self.home_env = APPS[self.APP][2]
        self.env = {k: os.environ.get(k) for k in (self.home_env, "SW_NAS_SHELL_KEYFILE")}
        os.environ[self.home_env], os.environ["SW_NAS_SHELL_KEYFILE"] = self.home, "x"
        self.rel, self.cut = {}, False

    def tearDown(self):
        for k, v in self.env.items():
            os.environ.pop(k, None) if v is None else os.environ.__setitem__(k, v)
        self.t.close()

    def pack(self, v):
        return pack(self.APP, v)

    def upd(self):
        mgr = types.SimpleNamespace(store=W.LocalStore(self.t.dir), log=lambda m: None)
        u = W.Updater(mgr, *APPS[self.APP])
        u.able = True
        others = [(a, "99.0.0", pack(a, "99.0.0")) for a in APPS if a != self.APP]

        def url_of(a, v):
            return "https://github.com/%s/releases/download/%s-v%s/x.zip" % (W.UPD_REPO, a.lower(), v)

        def get(url, timeout=0):
            # GitHub には、3つのアプリのリリースが混ざって並ぶ。ほかのアプリのほうが新しくても取らない
            rel = [(self.APP, v, b) for v, b in self.rel.items()] + others
            if "api.github.com" in url:
                return io.BytesIO(json.dumps([
                    {"tag_name": "%s-v%s" % (a.lower(), v), "assets": [{"name": "PADDOCK_%s_v%s_Windows.zip" % (a, v), "size": len(b), "digest": "sha256:" + hashlib.sha256(b).hexdigest(),
                                                                        "browser_download_url": url_of(a, v)}]}
                    for a, v, b in rel]).encode("utf-8"))
            b = next(b for a, v, b in rel if url_of(a, v) == url)
            return io.BytesIO(b[:len(b) // 2] if self.cut else b)
        u._get = get
        return u

    def staged(self):
        try:
            with open(os.path.join(self.home, "runtime_update", "files", "PADDOCK_%s.exe" % self.APP), encoding="utf-8") as f:
                return f.read().split()[-1]
        except OSError:
            return ""

    def test_apply_leaves_the_mark(self):
        """［終了して入れ替える］：用意ができているときだけ、起動し直すしるしを置く"""
        u = self.upd()
        with self.assertRaises(ValueError):
            u.apply()
        self.rel = {"90.0.0": self.pack("90.0.0")}
        u = self.upd()
        u._run(False)
        self.assertEqual(u.apply(), "90.0.0")
        self.assertTrue(os.path.isfile(os.path.join(self.home, "runtime_update", "relaunch")))

    def test_newer_release_replaces_staged(self):
        """用意したあとで、さらに新しいものが出たら取り直す"""
        self.rel = {"90.0.0": self.pack("90.0.0")}
        u = self.upd()
        u._run(False)
        self.assertEqual((u.ready, u.state, self.staged()), ("90.0.0", "ready", "90.0.0"))
        self.rel["90.0.1"] = self.pack("90.0.1")
        u._run(False)
        self.assertEqual((u.ready, u.state, self.staged()), ("90.0.1", "ready", "90.0.1"))
        self.assertEqual(self.upd().ready, "90.0.1", "起動し直しても、用意できていると分かる")

    def test_withdrawn_release_is_dropped(self):
        """用意したものが取り下げられたら捨てる"""
        self.rel = {"90.0.0": self.pack("90.0.0")}
        u = self.upd()
        u._run(False)
        self.rel = {}
        u._run(False)
        self.assertEqual((u.ready, u.state, self.staged()), ("", "latest", ""))

    def test_broken_download_keeps_staged(self):
        """取り直しに失敗しても、もう用意できているものは残る"""
        self.rel = {"90.0.0": self.pack("90.0.0")}
        u = self.upd()
        u._run(False)
        self.rel["90.0.1"], self.cut = self.pack("90.0.1"), True
        with self.assertRaises(ValueError):
            u._run(False)
        self.assertEqual((u.ready, self.staged()), ("90.0.0", "90.0.0"))

    def test_failed_version_is_not_retried(self):
        """起動できずに戻したバージョンは、自動では入れ直さない（手で押したときは取り直す）"""
        with open(os.path.join(self.home, "runtime", "update_skip.json"), "w", encoding="utf-8") as f:
            json.dump({"version": "90.0.0"}, f)
        self.rel = {"90.0.0": self.pack("90.0.0")}
        u = self.upd()
        with self.assertRaises(ValueError):
            u._run(False)
        self.assertEqual((u.ready, self.staged()), ("", ""))
        u._run(True)
        self.assertEqual(u.ready, "90.0.0")


class Scout(Base, unittest.TestCase):
    APP = "SCOUT"


class Saddle(Base, unittest.TestCase):
    APP = "SADDLE"


class Gate(Base, unittest.TestCase):
    APP = "GATE"


if __name__ == "__main__":
    unittest.main()
