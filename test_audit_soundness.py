"""Regression cases for proof-gated definition elimination."""
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

ROOT=Path(__file__).parent
sys.path[:0]=[str(ROOT/'web/vendor'),str(ROOT/'web/vendor/lark.whl')]
import browser_runtime as runtime
import test_certificates


class AuditSoundness(unittest.TestCase):
    def setUp(self):
        fixture=test_certificates.Certificates()
        fixture.setUp()
        self.addCleanup(fixture.doCleanups)
        fixture.basics()
        self.core=fixture.source

    def check(self,extra):
        runtime.load_database({'probe.mm':self.core+extra},'probe.mm')
        return runtime.run_audit()

    def test_closed_hypothesis_cannot_supply_independence(self):
        report=self.check("""
            ${ closed $e |- x = y $. $}
            fake $p |- x = y $= ( closed ) C $.
            cf $a class F $. df-new $a |- F = x $.
        """)
        self.assertEqual(report['grammar_verification']['status'],'passed')
        self.assertIn('Inactive compressed proof hypothesis: closed',report['proof_verification']['detail'])
        self.assertFalse(report['certificate_verified'])
        self.assertEqual(report['definitions'][0]['status'],'blocked')

    def test_inactive_floating_hypothesis_with_same_name_and_type(self):
        report=self.check("""
            $v z $. ${ old $f setvar z $. $} current $f setvar z $.
            fake $p setvar z $= ( old ) B $.
        """)
        self.assertIn('Inactive compressed proof hypothesis: old',report['proof_verification']['detail'])
        self.assertFalse(report['certificate_verified'])

    def test_compressed_instructions_are_complete(self):
        for suffix in ('?', 'U', 'UZ', 'ZZ', '0'):
            with self.subTest(suffix=suffix):
                report=self.check('bad $p |- A = A $= ( refl ) AB'+suffix+' $.')
                self.assertIn('Malformed compressed proof',report['proof_verification']['detail'])
                self.assertFalse(report['certificate_verified'])

    def test_active_optional_float_and_implicit_premise(self):
        report=self.check("""
            discard $a class K A $.
            ${ h $e |- A = A $. ax-fix $a |- x = x $. $}
            use $p |- x = x $= ( cA refl ax-fix ) ABBCD $.
            ${ active $e |- A = A $. copy $p |- A = A $= ( ) B $. $}
        """)
        self.assertTrue(report['certificate_verified'],report['proof_verification'])

    def test_interleaved_mandatory_hypotheses_cannot_be_reordered(self):
        report=self.check("""
            ${ h $e |- A = A $. $v z $. vz $f setvar z $.
            ax-fix $a |- z = z $. $}
            test $p |- x = x $= cA vx cA refl ax-fix $.
        """)
        self.assertIn('interleaved mandatory hypotheses',report['proof_verification']['detail'])
        self.assertFalse(report['certificate_verified'])

    def test_snapshot_cannot_overwrite_an_include_of_the_same_name(self):
        name='definition-audit-source.mm'
        runtime.load_database({'main.mm':'$[ '+name+' $]',name:self.core},'main.mm')
        original=(runtime._db.root/name).read_bytes()
        report=runtime.run_audit()
        self.assertTrue(report['certificate_verified'])
        self.assertEqual((runtime._db.root/name).read_bytes(),original)
        self.assertEqual(runtime.run_audit()['sources'],report['sources'])

    def test_earlier_essential_premise_is_indexed_for_freshness(self):
        report=self.check("""
            cf $a class F A $.
            ${ h $e |- F A = A $. ax-use $a |- A = A $. $}
            df-new $a |- F A = A $.
        """)
        self.assertTrue(report['certificate_verified'])
        row=report['definitions'][0]
        self.assertEqual(row['status'],'exception')
        self.assertIn('Earlier axiom uses constructor: ax-use',row['reason'])

    def test_unrelated_constructor_sharing_a_literal_is_allowed(self):
        report=self.check("""
            cff $a class F ( A ) $. ax-use $a |- F ( A ) = A $.
            cf $a class F A $. df-new $a |- F A = A $.
        """)
        self.assertTrue(report['certificate_verified'])
        row=report['definitions'][0]
        self.assertEqual(row['status'],'certified')
        self.assertEqual(set(row['elimination_support']),{'refl'})

    def test_conflicting_constructor_blocks_dependants(self):
        report=self.check("""
            cf $a class F A B $.
            df-l $a |- F A B = A $. df-r $a |- F A B = B $.
            cg $a class G A B $. df-g $a |- G A B = F A B $.
            ck $a class K A B $. df-k $a |- K A B = G A B $.
        """)
        self.assertTrue(report['certificate_verified'])
        rows={row['label']:row for row in report['definitions']}
        self.assertEqual(rows['df-g']['status'],'blocked')
        self.assertEqual(rows['df-g']['obligations'],['df-l','df-r'])
        self.assertEqual(rows['df-k']['status'],'blocked')
        self.assertEqual(rows['df-k']['obligations'],['df-g'])

    def test_binding_loses_proved_status_if_its_definition_fails_replay(self):
        fixture=test_certificates.Certificates()
        fixture.setUp()
        self.addCleanup(fixture.doCleanups)
        fixture.source=self.core+'cg $a class G x y ph $. cf $a class F x ph $. $v z $. vz $f setvar z $. '
        fixture.rule('rename','G x z ph = G y z ps',('( x = y -> ( ph <-> ps ) )',),
                     '$d x y $. $d y ph $. $d x ps $.')
        fixture.rule('dummy','G x y ph = G x z ph')
        fixture.source+='${ $d x y $. $d y ph $. df-new $a |- F x ph = G x y ph $. $}'
        def binding(report):
            return next(row for row in report['bindings'] if row['constructor']=='cf')
        self.assertTrue(binding(fixture.check())['certificate_status'].startswith('Proved'))
        with patch('explanation.replay',side_effect=ValueError('failed replay')):
            failed=binding(fixture.check())
        self.assertEqual(failed['certificate_status'],'Verification blocked')
        self.assertEqual(failed['unresolved_obligations'],['df-new'])

    def test_judgment_marker_must_be_constant(self):
        source='$c wff $. $v |- ph $. t $f wff |- $. f $f wff ph $. ax-bad $a |- ph $.'
        runtime.load_database({'bad.mm':source},'bad.mm')
        report=runtime.run_audit()
        self.assertFalse(report['certificate_verified'])
        self.assertIn('Typecode must be a constant: ax-bad',report['global_issues'])

    def test_admission_cache_rechecks_an_earlier_cutoff(self):
        from certificates import Kernel,Missing
        from definition_audit import Audit
        runtime.load_database({'probe.mm':self.core},'probe.mm')
        kernel=Kernel(Audit(runtime._db),{})
        kernel.all_definitions={}
        kernel.context=runtime._db.statements['trans']
        kernel.admissible('sym')
        kernel.context=runtime._db.statements['refl']
        with self.assertRaises(Missing):kernel.admissible('sym')
