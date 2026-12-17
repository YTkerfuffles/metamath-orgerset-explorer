"""Independent checks for exporting restricted proofs as Metamath."""
import hashlib
from io import StringIO
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

from browser import Database
from checks.verify_definition_proofs import ROOT, verify, write_appendix


SOURCE = """
$c class setvar wff |- = K F $.
$v A B x $.
cA $f class A $. cB $f class B $. vx $f setvar x $.
cv $a class x $. weq $a wff A = B $.
ax-refl $a |- A = A $.
${ $d A x $. h $e |- x = x $.
   ax-keep $a |- A = A $. keep $p |- A = A $= cA vx h ax-keep $. $}
${ free $e |- x = x $. weak $p |- A = A $= cA ax-refl $. $}
${ h1 $e |- A = A $. h2 $e |- A = A $. ax-mix $a |- A = A $. $}
ck $a class K A $. df-old $a |- K A = A $.
${ h3 $e |- K A = A $. ax-drop $a |- A = A $. $}
refl $p |- A = A $= cA cA df-old ax-drop $.
cf $a class F A $. df-new $a |- F A = A $.
ax-late $a |- A = A $.
"""


class RestrictedExport(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.source = Path(tmp.name)/'example.mm'
        self.source.write_bytes(SOURCE.encode())
        self.db = Database(self.source)
        self.spec = dict(roots={'refl':1}, allowed=[], premises=['ax-refl','ax-keep','ax-mix'])
        self.lemmas = [
            dict(theorem='keep',locals=[],steps=[['cA'],['vx'],['h'],['ax-keep',0,1,2]]),
            dict(theorem='refl',locals=['setvar'],
                 steps=[['cA'],[-1],['cv',1],['ax-refl',2],[0,0,1,3],['ax-mix',0,4,4]]),
        ]
        row = dict(label='df-new',status='certified',constructor='cf',replacement='A',
                   dummies=[],parameters=[dict(name='A')],backwards_proofs=[],
                   elimination_support=['refl'],
                   identity_rules={'refl':dict(theorem='refl',premises=[],variables={'A':'A'})},
                   restricted_proof=self.spec)
        self.report = dict(
            sources={self.source.name:hashlib.sha256(SOURCE.encode()).hexdigest()},
            restricted_lemmas=self.lemmas,definitions=[row])

    def export(self):
        out = StringIO()
        write_appendix(self.db,self.report,out,'Fresh')
        return out.getvalue()

    def test_export_shares_steps_and_copies_hypotheses(self):
        text = self.export()
        self.assertIn('$d FreshL0.v0 FreshL0.v1 $.',text)
        self.assertIn('FreshL0.h2 $e |- FreshL0.v1 = FreshL0.v1 $.',text)
        self.assertRegex(text,r'FreshL1.proof \$p .*\) [A-Y]+Z[A-Y]+')
        self.assertIn('FreshL1.proof $.',text)
        self.assertNotIn('df-old',text)

    def test_rejects_hidden_original_dependencies(self):
        self.spec.update(roots={'refl':'refl'},premises=['df-old','ax-drop'])
        with self.assertRaisesRegex(ValueError,'df-old'):
            self.export()
        self.spec['allowed'] = ['df-old']
        self.export()

    def test_rejects_misstated_support(self):
        self.spec['premises'].remove('ax-mix')
        with self.assertRaisesRegex(ValueError,'ax-mix'):
            self.export()

    def test_unused_label_table_entry_is_not_a_premise(self):
        # The implicit cA is A, df-old is B, and ax-refl is C.
        self.db.statements['refl'].proof = tuple('( df-old ax-refl ) AC'.split())
        self.spec.update(roots={'refl':'refl'},premises=['ax-refl'])
        self.export()

    def test_rejects_late_axiom_and_malformed_steps(self):
        for steps in ([['cA'],['ax-late',0]], [[1]], [[-2]],
                      [['vx']], [['ax-refl',0]], [['ax-refl']]):
            self.lemmas[1]['steps'] = steps
            with self.subTest(steps=steps), self.assertRaises(ValueError):
                self.export()

    @unittest.skipUnless(sys.platform == 'win32',
                         'The bundled native verifier runs on Windows')
    def test_native_replay(self):
        appendix = self.source.with_name('appendix.mm')
        self.assertEqual(verify(self.source,self.report,ROOT/'tools/metamath.exe',appendix),1)
        self.assertIn('CertReviewL1.proof $.',appendix.read_text())

    @unittest.skipUnless(sys.platform == 'win32',
                         'The bundled native verifier runs on Windows')
    def test_restricted_proof_cannot_add_a_public_dv(self):
        # The proposed proof of weak uses ax-keep without its required A,x DV.
        # Its only caller happens to supply a private x. That does not justify
        # strengthening the public frame of weak.
        self.lemmas[0]['theorem'] = 'weak'
        self.lemmas[0]['steps'][2] = ['free']
        appendix = self.source.with_name('rejected.mm')
        with self.assertRaisesRegex(ValueError,'Native proof checking failed'):
            verify(self.source,self.report,ROOT/'tools/metamath.exe',appendix)
        self.assertFalse(appendix.exists())
