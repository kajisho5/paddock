"""PADDOCK SADDLE：GATE・SCOUT が読んでいる最中の NAS のファイルも、読み終わりを待って差し替えられること"""
import os
import shutil
import tempfile
import threading
import time
import unittest
from unittest import mock

from helper import W, put

import sw_nas_reception as R


class Replace(unittest.TestCase):
    def setUp(self):
        self.dir = tempfile.mkdtemp(prefix="paddock_test_")
        self.old = put(os.path.join(self.dir, "001_架空A", "発表.pptx"), b"old")
        self.tmp = put(os.path.join(self.dir, "001_架空A", ".swnr_0.part"), b"new slide")

    def tearDown(self):
        shutil.rmtree(self.dir, ignore_errors=True)

    def data(self):
        with open(self.old, "rb") as f:
            return f.read()

    def busy(self, n):
        """os.replace が n 回断られる（Windows のファイル共有と同じエラー）"""
        real, left = os.replace, [n]

        def fn(a, b):
            if left[0] > 0:
                left[0] -= 1
                e = PermissionError(13, "Access is denied")
                e.winerror = 5
                raise e
            return real(a, b)
        return mock.patch("os.replace", fn)

    def test_waits_for_readers(self):
        """断られても、読み終わったら差し替わる"""
        with self.busy(3):
            R.replace_waiting(self.tmp, self.old)
        self.assertEqual(self.data(), b"new slide")
        self.assertFalse(os.path.exists(self.tmp))

    def test_stops_when_opened_or_cancelled(self):
        """会場PCで開かれた・中止したときは、待たずにやめて、もとのファイルを残す"""
        t = time.time()
        with self.busy(99), self.assertRaises(PermissionError):
            R.replace_waiting(self.tmp, self.old, stop=lambda: True)
        self.assertLess(time.time() - t, 2)
        self.assertEqual(self.data(), b"old")

    def test_gives_up(self):
        """ずっと断られるときは、決めた時間でやめる（書き込む権限が無いときなど）"""
        with self.busy(99), self.assertRaises(PermissionError):
            R.replace_waiting(self.tmp, self.old, wait=1.0)
        self.assertEqual(self.data(), b"old")

    @unittest.skipUnless(W.IS_WIN, "Windows のファイルの扱い")
    def test_real_reader(self):
        """GATE・SCOUT と同じ開き方で読んでいるファイルを差し替える（待たないと断られることも確かめる）"""
        f = W.open_ro(W.long_path(self.old))
        f.read(1)
        with self.assertRaises(PermissionError):
            os.replace(self.tmp, self.old)
        threading.Timer(2, f.close).start()
        R.replace_waiting(self.tmp, self.old)
        self.assertEqual(self.data(), b"new slide")


if __name__ == "__main__":
    unittest.main()
