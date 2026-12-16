"""Change a loaded database while keeping its labels, and check publication reuse."""
from io import BytesIO
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from build_static_site import export, publication_key
from native_publish import documents


class PublicationInputs(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.main = self.root/'orgerset.mm'
        self.main.write_text('$c wff |- A B $. $[ part.inc $]')
        self.part = self.root/'part.inc'
        self.part.write_text('ax $a |- A $.')
        (self.root/'web').mkdir()
        self.ui = self.root/'web/index.html'
        self.ui.write_text('First version')
        (self.root/'web/native-assets').mkdir()
        (self.root/'tools').mkdir()

    def test_key_covers_includes_and_native_sources(self):
        last = publication_key(self.root)
        for path in (self.main, self.part, self.root/'tools/publication-index.h',
                     self.root/'web/native-assets/mmset.html',self.root/'native_publish.py',
                     self.root/'report.json.gz'):
            with path.open('ab') as out:
                out.write(b' ')
            new = publication_key(self.root)
            self.assertNotEqual(last,new,path)
            last = new

    def test_reuse_updates_interface_and_rejects_stale_database(self):
        from build_static_site import MODULES, SUPPORT_MODULES
        for mod in MODULES+SUPPORT_MODULES:
            (self.root/mod).touch()
        key = publication_key(self.root)
        site = self.root/'site'
        site.mkdir()
        previous = [{'name': 'orgerset.mm', 'bundle': 'db'}]
        (site/'databases.json').write_text(json.dumps(dict(publication_key=key,databases=previous)))
        self.ui.write_text('Updated UI')
        def build(k):
            return export(self.root, site, True, statements=True, cache_key=k)
        self.assertEqual(build(key),previous)
        self.assertEqual((site/'index.html').read_text(),'Updated UI')
        self.part.write_text('ax $a |- B $.')
        with self.assertRaises(ValueError):
            build(key)
        with self.assertRaises(ValueError):
            build(publication_key(self.root))

    def test_stream_crosses_read_boundaries(self):
        first = b'A'*(500*1024)+b'</html>\n'
        second = b'B</HTML>\n'
        self.assertEqual(list(documents(BytesIO(first+b'\0'+second+b'\0'))),[first,second])
        for damaged in (b'A', b'A\0',first+b'\0'+second):
            with self.assertRaises(ValueError):
                list(documents(BytesIO(damaged)))
