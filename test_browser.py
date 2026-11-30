"""Behavioral tests: scope, substitution, compressed proofs, includes, reloads."""
from pathlib import Path
import tempfile
import unittest

from browser import Database, SafeMath


FIXTURE = r'''
$(
#*#*#*#*#*#*#*#*#*
Example logic
#*#*#*#*#*#*#*#*#*
$)
$c wff |- ( -> ) $.
$v ph ps $.
wph $f wff ph $.
wps $f wff ps $.
wi $a wff ( ph -> ps ) $.
ax $a |- ph $.
${
  h $e |- ph $.
  pass $a |- ph $.
$}
$( Ordinary proof of ` |- ps ` using ~ ax . $)
ordinary $p |- ps $= wps ax $.
compressed $p |- ps $= ( ax ) AB $.
$( Saved subproof: reuse wps twice to build ( ps -> ps ). $)
saved $p |- ( ps -> ps ) $= ( wi ax ) AZDBC $.
${
  $d ph ps $.
  distinct $a |- ( ph -> ps ) $.
$}
${
  usehyp.1 $e |- ph $.
  usehyp $p |- ph $= ( pass ) ABC $.
$}
unfinished $p |- ph $= ? $.
$( $t althtmldef "ph" as "&phi;";
althtmldef "ps" as '<SPAN STYLE="color:blue">&psi;</SPAN>';
althtmldef "->" as "&rarr;"; $)
'''


class BrowserTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.path = self.root / 'logic.mm'
        self.path.write_text(FIXTURE, encoding='utf-8')
        self.db = Database(self.path)

    def test_proof_formats_and_substitution(self):
        for label in ('ordinary', 'compressed', 'saved', 'usehyp'):
            rows, last = self.db.expand_proof(label)
            self.assertEqual(rows[last - 1][2], self.db.statements[label].expression)
        rows, _ = self.db.expand_proof('saved')
        self.assertEqual(rows[1][1], (1, 1))

    def test_scopes_and_numbers(self):
        self.assertEqual(self.db.statements['pass'].hypotheses, ('wph', 'h'))
        self.assertEqual(self.db.statements['ordinary'].hypotheses, ('wps',))
        self.assertEqual(self.db.statements['distinct'].disjoint, (('ph', 'ps'),))
        self.assertEqual([s.number for s in self.db.assertions], list(range(1, len(self.db.assertions) + 1)))
        self.assertEqual(self.db.sections[0]['title'], 'Example logic')

    def test_unfinished_proof(self):
        with self.assertRaisesRegex(ValueError, 'unfinished'):
            self.db.expand_proof('unfinished')

    def test_hypothesis_declaration_order(self):
        self.path.write_text('$c wff |- $. $v x $. h $e |- x $. wx $f wff x $. rule $a |- x $. result $p |- x $= ( rule ) ABC $.', encoding='utf-8')
        db = Database(self.path)
        self.assertEqual(db.statements['rule'].hypotheses, ('h', 'wx'))
        self.assertEqual(db.expand_proof('result')[0][-1][2], ('|-', 'x'))

    def test_unicode_and_sanitizing(self):
        self.assertIn('φ', self.db.math(('ph',)))
        self.assertIn('ψ', self.db.math(('ps',)))
        parser = SafeMath()
        parser.feed('<img src=x onerror=bad()><script>alert(1)</script><sub>2</sub>')
        result = ''.join(parser.parts)
        self.assertNotIn('<script', result)
        self.assertNotIn('<img', result)
        self.assertIn('<sub>2</sub>', result)





if __name__ == '__main__':
    unittest.main()
