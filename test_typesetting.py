"""Dynamic declaration priority, conflict fallback, and current source discovery."""
from pathlib import Path
from types import SimpleNamespace
import tempfile,unittest
from native_html import catalog,prepare,commands,folder_catalog

class TypesettingTests(unittest.TestCase):
    def render(self,own='',others=()):
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp);source=root/'view.mm'
            source.write_text('$c wff $. $v ph $. wph $f wff ph $. '+own)
            text=Path(prepare(SimpleNamespace(path=source,root=root),root,others)).read_text()
            result=catalog({'view':text})[0]['symbols']
            self.assertEqual(source.read_text(),'$c wff $. $v ph $. wph $f wff ph $. '+own)
            return result['ph']

    def donors(self,*values):
        return catalog({str(i):"$( $t althtmldef 'ph' as '"+value+"'; $)" for i,value in enumerate(values)})

    def test_no_declarations_uses_literal(self):self.assertEqual(self.render(),'ph ')
    def test_one_donor(self):self.assertEqual(self.render(others=self.donors('&phi;')),'&phi;')
    def test_identical_donors_agree(self):self.assertEqual(self.render(others=self.donors('&phi;','&phi;')),'&phi;')
    def test_different_donors_fall_back(self):self.assertEqual(self.render(others=self.donors('FIRST','SECOND')),'ph ')
    def test_three_donors_with_disagreement(self):self.assertEqual(self.render(others=self.donors('FIRST','FIRST','SECOND')),'ph ')
    def test_own_alternate_always_wins(self):self.assertEqual(self.render("$( $t althtmldef 'ph' as 'OWN'; $)",self.donors('FIRST','SECOND')),'OWN')
    def test_own_legacy_always_wins(self):self.assertEqual(self.render("$( $t htmldef 'ph' as 'OWN'; $)",self.donors('FIRST','SECOND')),'OWN')
    def test_alternate_over_legacy_in_donor(self):
        donors=catalog({'a':"$( $t htmldef 'ph' as 'GIF'; althtmldef 'ph' as 'ALT'; $)"})
        self.assertEqual(self.render(others=donors),'ALT')
    def test_quoting_and_concatenation_agree(self):
        donors=catalog({'a':'''$( $t althtmldef "ph" as "A" + 'B'; $)''','b':"$( $t althtmldef 'ph' as 'AB'; $)"})
        self.assertEqual(self.render(others=donors),'AB')
    def test_includes_are_own(self):
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp);(root/'main.mm').write_text('$c ph $. $[ part.data $]')
            (root/'part.data').write_text("$( $t althtmldef 'ph' as 'OWN_INCLUDE'; $)")
            result=Path(prepare(SimpleNamespace(path=root/'main.mm',root=root),root,self.donors('OTHER'))).read_text()
            self.assertEqual(catalog({'x':result})[0]['symbols']['ph'],'OWN_INCLUDE')
    def test_folder_changes_discovered(self):
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp);p=root/'donor.MM';p.write_text("$( $t althtmldef 'ph' as 'ONE'; $)")
            self.assertEqual(folder_catalog(root)[0]['symbols']['ph'],'ONE')
            p.write_text("$( $t althtmldef 'ph' as 'TWO'; $)")
            self.assertEqual(folder_catalog(root)[0]['symbols']['ph'],'TWO')

if __name__=='__main__':unittest.main()
