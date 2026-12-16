"""Regression checks for complete, correctly ordered native statement exports."""
import gzip
import hashlib
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from checks import validate_site as site


def page(label):
    return (f'<!DOCTYPE HTML PUBLIC "-//W3C//DTD HTML 4.01 Transitional//EN"\n'
            f'    "http://www.w3.org/TR/html4/loose.dtd">\n<HTML LANG="EN-US">\n<HEAD>\n'
            f'<TITLE>{label} - Orger Set Theory Explorer</TITLE>\n</HEAD>\n'
            f'<BODY BGCOLOR="#FFFFFF">Statement {label}</BODY></HTML>\n').encode()


class Statements(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        (self.root / 'databases').mkdir()
        exported = patch.object(site, 'ROOT', self.root)
        exported.start()
        self.addCleanup(exported.stop)
        self.labels = [['wi', '$a'], ['ax-1', '$a'], ['syl', '$p']]
        self.native = dict(original={}, labels=self.pack(self.labels), descriptions=self.pack(['']*3),
                           pages={name + '.html': self.pack(page(name)) for name in
                                  ('mmtheorems', 'mmtheorems1', 'mmascii', 'mmdefinitions')})
        self.index = dict(bundle='bundle', labels=self.native['labels'], groups=[
            [2, self.pack(page('wi') + b'\0' + page('ax-1'))],
            [3, self.pack(page('syl'))]])

    def pack(self, data):
        raw = data if isinstance(data, bytes) else json.dumps(data).encode()
        packed = gzip.compress(raw, mtime=0)
        path = 'databases/' + hashlib.sha256(packed).hexdigest() + '.bin'
        (self.root / path).write_bytes(packed)
        return path

    def validate(self):
        self.native['statements'] = self.pack(self.index)
        return site.validate_native(self.native, {'files': {}}, bundle_path='bundle')

    def test_complete_export_needs_no_wasm_source(self):
        self.assertEqual(self.validate(), self.labels)

    def test_legacy_source_without_static_statements(self):
        self.native['source'] = {'size': 2, 'parts': [self.pack(b'mm')]}
        for name in ('mmascii.html', 'mmdefinitions.html'):
            del self.native['pages'][name]
        self.assertEqual(site.validate_native(self.native, {'files': {}}), self.labels)

    def test_incorrect_bundle_or_labels(self):
        for key in ('bundle', 'labels'):
            with self.subTest(key=key), patch.dict(self.index, {key: 'other'}), self.assertRaises(AssertionError):
                self.validate()

    def test_invalid_ranges(self):
        group1, group2 = self.index['groups']
        for ranges in ([], [group1], [group1, group1, group2], [[True, group1[1]], group2],
                       [group1, [1, group2[1]]], [group1, [4, group2[1]]]):
            with self.subTest(ranges=ranges), patch.dict(self.index, groups=ranges), self.assertRaises(AssertionError):
                self.validate()

    def test_page_count_order_and_html_boundaries(self):
        first, second = page('wi'), page('ax-1')
        for block in (first, first+b'\0'+second+b'\0', second+b'\0'+first, first+b'\0'+page('ax-10'),
                      first+b'\0'+second[:100], first+b'\0'+second[:-9], b'\0'+second,
                      first+b'\0'+second.replace(b'<BODY', b'<BAD')):
            self.index['groups'][0][1] = self.pack(block)
            with self.subTest(block=block), self.assertRaises(AssertionError):
                self.validate()

    def test_group_hash_checked(self):
        (self.root / self.index['groups'][-1][1]).write_bytes(gzip.compress(page('syl')+b' '))
        with self.assertRaises(AssertionError):
            self.validate()

    def test_every_native_index_required(self):
        for missing in tuple(self.native['pages']):
            with self.subTest(missing=missing), patch.dict(self.native['pages']), self.assertRaises(AssertionError):
                del self.native['pages'][missing]
                self.validate()

    def test_release_flag_rejects_missing_statements(self):
        (self.root / 'index.html').touch()
        (self.root / '.nojekyll').touch()
        for databases in ([], [dict(name='orgerset.mm', audit={})]):
            (self.root / 'databases.json').write_text(json.dumps({'databases': databases}))
            with (self.subTest(databases=databases), patch.object(sys, 'argv', ['check', '--require-statements']),
                  self.assertRaisesRegex(AssertionError, 'Missing .*Orgerset')):
                site.main()


if __name__ == '__main__':
    unittest.main()
