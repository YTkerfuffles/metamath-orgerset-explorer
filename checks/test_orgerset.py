"""Regression checks for the Git storage format and generated local database."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from tools.orgerset import assemble, join, split


class SectionStorage(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        self.source = root / "master.mm"
        self.target = root / "orgerset.mm"
        self.parts = root / "orgerset"
        self.data = (b"$c a $.\r\n$(\r\n########\r\n First\r\n########\r\n$)\r\n"
                     b"$(\n#*#*#*#*\n Subsection\n#*#*#*#*\n$)\n"
                     b"$(\n########\n MISCELLANEA\n########\n$)\nlast $a a $.")
        self.source.write_bytes(self.data)
        self.digest = split(self.source, self.parts)

    def test_round_trip_and_local_changes(self):
        self.assertEqual(len(list(self.parts.glob("*.mm"))), 2)
        self.assertEqual(join(self.parts, self.target), self.digest)
        self.assertEqual(self.target.read_bytes(), self.data)
        self.source.write_bytes(self.data + b"\n")
        split(self.source, self.parts)
        join(self.parts, self.target, self.digest)
        self.assertEqual(self.target.read_bytes(), self.source.read_bytes())
        self.target.write_bytes(b"local edits")
        with self.assertRaises(ValueError):
            join(self.parts, self.target)
        self.assertEqual(self.target.read_bytes(), b"local edits")

    def test_changed_section_cannot_be_published_or_overwritten(self):
        part = next(self.parts.glob("*.mm"))
        part.write_bytes(b"edit")
        with self.assertRaises(ValueError):
            join(self.parts, self.target)
        self.assertFalse(self.target.exists())
        with self.assertRaises(ValueError):
            split(self.source, self.parts)
        self.assertEqual(part.read_bytes(), b"edit")

    def test_order_and_missing_or_extra_parts(self):
        path = self.parts / "manifest.json"
        original = path.read_bytes()
        manifest = json.loads(original)
        manifest["parts"].reverse()
        path.write_bytes(json.dumps(manifest).encode())
        with self.assertRaises(ValueError):
            assemble(self.parts, None)
        path.write_bytes(original)
        extra = self.parts / "extra.mm"
        extra.touch()
        with self.assertRaises(ValueError):
            assemble(self.parts, None)
        extra.unlink()
        next(self.parts.glob("*.mm")).unlink()
        with self.assertRaises(ValueError):
            assemble(self.parts, None)
