from pathlib import Path
import shutil
import tempfile
import unittest
import json
from unittest.mock import patch

from site_server import LocalSite, ROOT, local_links


class NativeSiteTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        (self.root / 'tools').mkdir()
        shutil.copy2(ROOT / 'tools/metamath.exe', self.root / 'tools/metamath.exe')
        self.source = self.root / 'test.mm'
        self.source.write_text('$c wff |- $. $v ph $. wph $f wff ph $. ax $a |- ph $. $( Test result. $) result $p |- ph $= wph ax $.', encoding='utf-8')
        self.site = LocalSite(self.root)
        self.addCleanup(self.site.close)

    def render(self, filename):
        data, _ = self.site.request_page('test.mm', filename)
        if data is None:
            for job in list(self.site.jobs.values()):
                job.result(timeout=30)
            data, _ = self.site.request_page('test.mm', filename)
        return ' '.join(data.decode('utf-8').split())

    def test_native_theorem_and_contents(self):
        before = self.source.read_bytes()
        page = self.render('result.html')
        self.assertIn('Proof of Theorem', page)
        self.assertIn('ax.html', page)
        self.assertIn('Test result.', page)
        self.assertIn('mmtheorems', page)
        self.assertIn('Table of Contents', self.render('mmtheorems.html'))
        self.assertEqual(before, self.source.read_bytes())

    def test_navigation_stays_in_selected_local_database(self):
        page = local_links('<a href="https://us.metamath.org/mpeuni/id.html">id</a><a href="../index.html">Home</a><a href="mmtheorems1.html#id">Nearby</a>', 'personal.mm', 'syl.html')
        self.assertNotIn('https://us.metamath.org', page)
        self.assertIn('/d/personal.mm/id.html', page)
        self.assertIn('/d/personal.mm/local-databases.html', page)
        self.assertIn('/d/personal.mm/mmtheorems1.html#id', page)

    def test_edit_rebuilds_theorem(self):
        first = self.render('result.html')
        original = self.site.directory('test.mm')
        self.source.write_text(self.source.read_text().replace('Test result.', 'Updated description.'), encoding='utf-8')
        second = self.render('result.html')
        self.assertNotEqual(original, self.site.directory('test.mm'))
        self.assertIn('Updated description.', second)
        self.assertNotEqual(first, second)

    def test_include_reload(self):
        part = self.root / 'part.mm'
        part.write_text(self.source.read_text(), encoding='utf-8')
        self.source.write_text('$[ part.mm $]', encoding='utf-8')
        self.assertIn('Test result.', self.render('result.html'))
        part.write_text(part.read_text().replace('Test result.', 'Edited include.'), encoding='utf-8')
        self.assertIn('Edited include.', self.render('result.html'))

    def test_typesetting_update_rebuilds_html_without_changing_database(self):
        donor=self.root/'donor.mm'
        donor.write_text("$( $t althtmldef 'ph' as 'FIRST_RENDER'; $)")
        before=self.source.read_bytes()
        first=self.render('result.html')
        donor.write_text("$( $t althtmldef 'ph' as 'SECOND_RENDER'; $)")
        second=self.render('result.html')
        self.assertIn('FIRST_RENDER',first);self.assertIn('SECOND_RENDER',second)
        self.assertEqual(before,self.source.read_bytes())

    def test_conflicting_folder_declarations_use_literal_until_own_wins(self):
        (self.root/'a.mm').write_text("$( $t althtmldef 'ph' as 'FIRST_GLYPH'; $)")
        (self.root/'b.mm').write_text("$( $t althtmldef 'ph' as 'SECOND_GLYPH'; $)")
        page=self.render('result.html')
        self.assertNotIn('FIRST_GLYPH',page);self.assertNotIn('SECOND_GLYPH',page)
        self.assertIn('ph',page)
        self.source.write_text(self.source.read_text()+" $( $t althtmldef 'ph' as 'OWN_GLYPH'; $)")
        page=self.render('result.html')
        self.assertIn('OWN_GLYPH',page);self.assertNotIn('FIRST_GLYPH',page);self.assertNotIn('SECOND_GLYPH',page)


class StaticExportTests(unittest.TestCase):
    def test_static_database_url_changes_with_source_revision(self):
        from build_static_site import export

        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / 'web').mkdir()
            source = root / 'sample.mm'
            source.write_text('$c wff $.', encoding='utf-8')
            output = root / '_site'
            with (patch('build_static_site.MODULES', ()),
                  patch('build_static_site.SUPPORT_MODULES', ()),
                  patch('build_static_site.LOW_MEMORY_MODULES', ())):
                initial = export(root, output, compress=True)[0]['bundle']
                self.assertEqual(initial, export(root, output, compress=True)[0]['bundle'])
                source.write_text('$c wff class $.', encoding='utf-8')
                updated = export(root, output, compress=True)[0]['bundle']
            self.assertNotEqual(initial, updated)
            self.assertTrue((output / initial).is_file())
            self.assertTrue((output / updated).is_file())


if __name__ == '__main__':
    unittest.main()
