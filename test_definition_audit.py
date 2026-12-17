"""Regression tests for conservative definitions and the live report."""
from pathlib import Path
import tempfile
import unittest
from browser import Database
from definition_audit import Audit
from audit_page import page

CORE = r'''
$c wff class setvar |- ( ) -> <-> = e. { } | Foo Wrap New A. $.
$v ph ps x y A B $.
wph $f wff ph $. wps $f wff ps $. vx $f setvar x $. vy $f setvar y $.
cA $f class A $. cB $f class B $.
wi $a wff ( ph -> ps ) $. wb $a wff ( ph <-> ps ) $.
cv $a class x $. wceq $a wff A = B $. wcel $a wff A e. B $.
cab $a class { x | ph } $. wal $a wff A. x ph $.
'''

class DefinitionTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)

    def audit(self, text):
        source = self.root/'test.mm'
        source.write_text(text, encoding='utf-8')
        return Audit(Database(source)).run()

    def test_actual_23_november_counterexample(self):
        result = Audit(Database(Path(__file__).parent/'fixtures/counterexample.mm')).run()
        bad = next(r for r in result['definitions'] if r['label']=='zz-df-foo')
        self.assertEqual(bad['status'], 'exception')
        self.assertIn('zz-foo-just requires extra parameter $d x y', bad['reason'])
        import subprocess
        source = Path(__file__).parent/'fixtures/counterexample.mm'
        output = subprocess.run([str(Path(__file__).parent/'tools/metamath.exe')],
                input='set scroll continuous\nread "'+source.as_posix()+'"\nverify proof *\nquit\n',
                text=True, capture_output=True, timeout=30,
                creationflags=getattr(subprocess,'CREATE_NO_WINDOW',0)).stdout
        self.assertIn('All proofs in the database were verified',output)

    def test_dummy_free_and_repeated_parameters(self):
        src = CORE + 'wf $a wff Foo ph ps $. df-foo $a |- ( Foo ph ps <-> ( ph -> ps ) ) $.'
        self.assertEqual(self.audit(src)['definitions'][0]['status'],'satisfied')
        self.assertIn('Repeated parameter', self.audit(src.replace('Foo ph ps <->','Foo ph ph <->'))['definitions'][0]['reason'])

    def test_both_different_definitions_are_exceptions_in_either_order(self):
        rule='wf $a wff Foo ph ps $.'
        first='df-foo $a |- ( Foo ph ps <-> ( ph -> ps ) ) $.'
        second='zz-other $a |- ( Foo ps ph <-> ( ph -> ps ) ) $.'
        for definitions in ((first,second),(second,first)):
            with self.subTest(definitions=definitions):
                result=self.audit(' '.join((CORE,rule,*definitions)))
                self.assertEqual(set(result['definition_conflicts']['wf']),{'df-foo','zz-other'})
                self.assertEqual([row['status'] for row in result['definitions']],['exception','exception'])
                for row,other in zip(result['definitions'],reversed(result['definitions'])):
                    self.assertIn(other['label'],row['reason'])

    def test_renaming_parameters_does_not_make_a_different_definition(self):
        result=self.audit(CORE+'wf $a wff Foo ph ps $. '
            'df-foo $a |- ( Foo ph ps <-> ( ph -> ps ) ) $. '
            'df-copy $a |- ( Foo ps ph <-> ( ps -> ph ) ) $.')
        self.assertEqual(result['definition_conflicts'],{})
        self.assertEqual(result['definitions'][0]['status'],'satisfied')
        self.assertIn('Earlier axiom uses constructor',result['definitions'][1]['reason'])

    def test_conflicting_definitions_cannot_be_restored_from_an_older_audit(self):
        import json
        import sys
        sys.path[:0]=[str(Path(__file__).parent/'web/vendor'),str(Path(__file__).parent/'web/vendor/lark.whl')]
        import browser_runtime as local
        source=CORE+'wf $a wff Foo ph ps $. '
        source+='df-foo $a |- ( Foo ph ps <-> ( ph -> ps ) ) $. '
        source+='df-other $a |- ( Foo ph ps <-> ( ps -> ph ) ) $.'
        local.load_database({'main.mm':source},'main.mm')
        report=local.run_audit()
        self.assertTrue(report['certificate_verified'])
        self.assertEqual([row['status'] for row in report['definitions']],['exception','exception'])
        report=dict(report);del report['definition_conflicts']
        local.load_database({'main.mm':source},'main.mm')
        with self.assertRaisesRegex(ValueError,'predates conflict checks'):
            local.import_report(json.dumps(report))

    def test_binding_is_composed_and_domain_scope_is_precise(self):
        src = CORE + r'''
cw $a class Wrap x ph $.
df-wrap $a |- Wrap x ph = { x | ph } $.
cn $a class New A $.
${ $d x A $. df-new $a |- New A = Wrap x x e. A $. $}
'''
        result = self.audit(src)
        self.assertEqual(result['counts']['satisfied'],2)
        binding = next(r for r in result['bindings'] if r['constructor']=='cw' and r['argument']=='ph')
        self.assertEqual(binding['binder'],'x')
        self.assertEqual(binding['scope'],'all')
        missing = self.audit(src.replace('$d x A $.',''))
        self.assertIn('Missing dummy separation', missing['definitions'][1]['reason'])

    def test_binding_does_not_spread_to_an_unbound_argument(self):
        src = CORE + r'''
$c Part u. $. cu $a class ( A u. B ) $.
cp $a class Part x A B $.
df-part $a |- Part x A B = ( A u. { x | x e. B } ) $.
'''
        result = self.audit(src)
        args = {r['argument'] for r in result['bindings'] if r['constructor']=='cp' and r['binder']=='x'}
        self.assertEqual(args,{'B'})

    def test_primitive_label_cannot_forge_binding_behavior(self):
        src = CORE.replace('cab $a class { x | ph }','cab $a class { ph | x }')
        report = self.audit(src)
        self.assertFalse(any(r['constructor']=='cab' for r in report['bindings']))

    def test_unbound_dummy_and_parameter_dv_rejected(self):
        src = CORE + r'''cn $a class New A $. ${ $d x A $. df-new $a |- New A = x $. $}'''
        self.assertIn('Dummy independence', self.audit(src)['definitions'][0]['reason'])
        src = CORE + r'''wf $a wff Foo ph ps $. ${ $d ph ps $. df-foo $a |- ( Foo ph ps <-> ( ph -> ps ) ) $. $}'''
        report = self.audit(src)
        self.assertIn('parameter pairs',report['definitions'][0]['reason'])
        self.assertTrue(report['global_issues'])

    def test_binding_diagnostics_stay_out_of_the_reader(self):
        result = self.audit(CORE + r'''cw $a class Wrap x ph $. df-wrap $a |- Wrap x ph = { x | ph } $.''')
        result['bindings'][0]['justifications'] = ['first-cert','second-cert']
        html = page(result,'test.mm')
        self.assertNotIn('first-cert.html',html)
        self.assertNotIn('second-cert.html',html)
        self.assertNotIn('Binding checks',html)
        self.assertIn('df-wrap',html)

    def test_nonset_dummy_does_not_allow_nonset_dv_in_justification(self):
        src = CORE + r'''
ax-cert $a |- ( ( ph -> ph ) <-> ( ps -> ps ) ) $.
${ $d ph ps $.
cert $p |- ( ( ph -> ph ) <-> ( ps -> ps ) ) $= wph wps ax-cert $.
$}
wf $a wff Foo $.
df-foo $a |- ( Foo <-> ( ph -> ph ) ) $.
'''
        bad = self.audit(src)['definitions'][0]
        self.assertEqual(bad['status'],'exception')
        self.assertIn('cert requires $d ph ps without a setvar endpoint',bad['reason'])
        good = self.audit(src.replace('$d ph ps $.',''))['definitions'][0]
        self.assertEqual(good['justification'],'cert')

    def test_definition_cannot_pass_with_nonset_dummy_parameter_pair(self):
        src = CORE + r'''
wf $a wff Foo A $.
${ $d ph A $. df-foo $a |- ( Foo A <-> ( ph -> ph ) ) $. $}
'''
        bad = self.audit(src)['definitions'][0]
        self.assertEqual(bad['status'],'exception')
        self.assertIn('without a setvar endpoint',bad['reason'])

    def test_live_include_edit_changes_browser_report(self):
        import sys
        sys.path[:0]=[str(Path(__file__).parent/'web/vendor'),str(Path(__file__).parent/'web/vendor/lark.whl')]
        import browser_runtime as local
        include=CORE+'wf $a wff Foo ph ps $. df-foo $a |- ( Foo ph ps <-> ( ph -> ps ) ) $.'
        local.load_database({'test.mm':'$[ part.mm $]','part.mm':include},'test.mm')
        first=local.run_audit()
        changed=include.replace('Foo ph ps <->','Foo ph ph <->')
        local.load_database({'test.mm':'$[ part.mm $]','part.mm':changed},'test.mm')
        second=local.run_audit()
        self.assertNotEqual(first['source_revision'],second['source_revision'])
        self.assertEqual(second['counts']['exception'],1)
        self.assertEqual(second['proof_verification']['status'],'passed')

    def test_incomplete_proof_is_not_reported_as_verified(self):
        import sys
        sys.path[:0]=[str(Path(__file__).parent/'web/vendor'),str(Path(__file__).parent/'web/vendor/lark.whl')]
        import browser_runtime as local
        local.load_database({'test.mm':CORE+'unfinished $p |- ph $= ? $.\n'},'test.mm')
        result=local.run_audit()
        self.assertEqual(result['proof_verification']['status'],'FAILED')

if __name__=='__main__': unittest.main()
