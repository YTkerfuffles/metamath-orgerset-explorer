from pathlib import Path
import copy,tempfile,unittest
from browser import Database
from essential_trace import EssentialTrace


class TraceTests(unittest.TestCase):
    def setUp(self):
        folder=tempfile.TemporaryDirectory();self.addCleanup(folder.cleanup)
        path=Path(folder.name)/'main.mm'
        path.write_text('''$c wff |- K G T $.
wk $a wff K $. wg $a wff G $. wt $a wff T $.
df-k $a |- K $. df-g $a |- G $. df-t $a |- T $.
${ h1 $e |- G $. h2 $e |- T $. ax-mid $a |- G $. $}
${ h3 $e |- G $. ax-drop $a |- K $. $}
goal $p |- K $= df-g df-t ax-mid ax-drop $.
''')
        self.db=Database(path)
        self.report=dict(certificate_verified=True,proof_verification=dict(status='passed'),grammar_verification=dict(status='passed'),
            definitions=[dict(label='df-'+name,constructor='w'+name,status='exception' if name=='t' else 'certified') for name in ('k','g','t')])

    def test_auxiliary_certified_definitions_hidden_exceptions_and_statement_definitions_kept(self):
        result=EssentialTrace(self.db,self.report).trace('goal')
        names={row['label'] for row in result['premises']}
        self.assertEqual(names,{'df-k','df-t','ax-mid','ax-drop'})
        self.assertEqual(result['excluded_auxiliary_definitions'],['df-g'])
        self.assertTrue(all(self.db.statements[name].expression[0]=='|-' for name in names))

    def test_missing_or_failed_audit_and_non_theorems_rejected(self):
        for report in (None,{},dict(self.report,certificate_verified=False),dict(self.report,proof_verification=dict(status='FAILED'))):
            with self.assertRaisesRegex(ValueError,'verified audit'):EssentialTrace(self.db,report)
        tracer=EssentialTrace(self.db,self.report)
        for label in ('unknown','df-k','wk'):
            with self.assertRaisesRegex(ValueError,'theorem'):tracer.trace(label)

    def test_statement_definitions_are_followed_recursively(self):
        path=self.db.path
        source=path.read_text().replace('$c wff |- K G T $.','$c wff |- K G T ( ) <-> $. $v ph ps $. wph $f wff ph $. wps $f wff ps $. wb $a wff ( ph <-> ps ) $.')
        source=source.replace('df-k $a |- K $.','df-k $a |- ( K <-> G ) $.')
        path.write_text(source);db=Database(path)
        result=EssentialTrace(db,self.report).trace('goal')
        self.assertIn('df-g',{row['label'] for row in result['premises']})
        self.assertNotIn('df-g',result['excluded_auxiliary_definitions'])

    def test_essential_hypotheses_use_their_actual_variable_types(self):
        path=self.db.path
        source=path.read_text().replace('$c wff |- K G T $.','$c wff |- K G T $. $v ph $. wph $f wff ph $.')
        source+=' ${ req $e |- ph $. goal-hyp $p |- K $= df-g df-t ax-mid ax-drop $. $}'
        path.write_text(source);db=Database(path)
        result=EssentialTrace(db,self.report).trace('goal-hyp')
        self.assertEqual(result['theorem'],'goal-hyp')

    def test_unused_compressed_label_is_not_a_used_axiom(self):
        path=self.db.path
        path.write_text(path.read_text()+' ax-unused $a |- T $. compressed $p |- K $= ( df-g df-t ax-unused ax-mid ax-drop ) ABDE $.')
        result=EssentialTrace(Database(path),self.report).trace('compressed')
        self.assertNotIn('ax-unused',{row['label'] for row in result['premises']})
