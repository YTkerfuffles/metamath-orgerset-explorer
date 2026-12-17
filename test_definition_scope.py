"""Constructor identity and executed-proof boundaries of definition checks."""
from pathlib import Path
import sys
import unittest

ROOT=Path(__file__).parent
sys.path[:0]=[str(ROOT/'web/vendor'),str(ROOT/'web/vendor/lark.whl')]
import browser_runtime as runtime
from certificates import Kernel,Missing,certify
from definition_audit import Audit
from essential_trace import EssentialTrace
from explanation import replay
import test_certificates


class DefinitionScope(unittest.TestCase):
    def setUp(self):
        self.fixture=test_certificates.Certificates()
        self.fixture.setUp()
        self.addCleanup(self.fixture.doCleanups)

    def structure(self,extra):
        self.fixture.source+=extra
        audit=Audit(self.fixture.db())
        return audit,audit.run()

    def test_unused_compressed_header_does_not_disqualify_witness(self):
        audit,report=self.structure("""
            cg $a class G x $. cf $a class F $.
            ax-independent $a |- G x = G y $.
            witness $p |- G x = G y $= ( ax-independent cf ) ABC $.
            df-new $a |- F = G x $.
        """)
        witness=audit.db.statements['witness']
        self.assertEqual(audit.executed_dependencies(witness),('ax-independent',))
        self.assertEqual(report['definitions'][0]['justification'],'witness')

    def test_executed_forward_reference_is_not_silently_dropped(self):
        audit,report=self.structure("""
            cg $a class G x $. cf $a class F $.
            witness $p |- G x = G y $= ( ax-later ) ABC $.
            ax-later $a |- G x = G y $.
            df-new $a |- F = G x $.
        """)
        witness=audit.db.statements['witness']
        self.assertEqual(audit.executed_dependencies(witness),('ax-later',))
        self.assertIsNone(report['definitions'][0]['justification'])

    def test_only_flat_nonrecursive_base_equations_are_flagged(self):
        audit,report=self.structure("""
            ck $a class K A $. cg $a class G A B $. cf $a class F $.
            $c W $. ww $a wff W ph $.
            ax-k $a |- K A = A $.
            ax-f $a |- F = x $.
            ax-w $a |- ( W ph <-> ( ph -> ph ) ) $.
            ax-recursive $a |- K A = K B $.
            ax-instance $a |- K F = F $.
            ax-repeated $a |- G A A = A $.
            ax-variable $a |- A = F $.
        """)
        self.assertEqual(audit.ax_equations(),{'ax-k':'ck','ax-f':'cf','ax-w':'ww'})
        self.assertEqual(len(report['base_axioms']),7)
        self.assertEqual(report['definitions'],[])

    def test_identity_relation_cannot_define_itself(self):
        _,report=self.structure("""
            bad $a |- ( ( ph <-> ps ) <-> ( ph -> ps ) ) $.
        """)
        row=report['definitions'][0]
        self.assertEqual(row['status'],'exception')
        self.assertIn('Defining relation',row['reason'])

    def test_replay_cannot_treat_a_closed_hypothesis_as_an_axiom(self):
        self.fixture.source+='\n${ ghost $e |- ( ph <-> ph ) $. $}\n'
        self.fixture.wrap(True)
        audit=Audit(self.fixture.db())
        row=self.fixture.row(certify(audit,audit.run()))
        kernel=Kernel(audit,{})
        kernel.all_definitions={}
        kernel.ready={'df-new':row}
        proof=row['backwards_proofs'][0]
        self.assertTrue(replay(kernel,row,proof))
        first=proof['steps'][0]
        self.assertEqual(first['theorem'],'birefl')
        first.update(theorem='ghost',substitution={})
        with self.assertRaises(Missing):replay(kernel,row,proof)

    def test_instance_axioms_are_retained_only_when_used(self):
        self.fixture.basics()
        source=self.fixture.source+"""
            ck $a class K A $. cg $a class G A B $. cf $a class F $.
            df-k $a |- K A = A $. df-g $a |- G A B = A $.
            df-f $a |- F = x $.
            instance $a |- K F = F $. repeated $a |- G A A = A $.
            example $p |- K A = K A $= cA ck refl $.
            cited $p |- K F = F $= instance $.
        """
        runtime.load_database({'example.mm':source},'example.mm')
        report=runtime.run_audit()
        self.assertTrue(report['certificate_verified'])
        for name in ('instance','repeated'):
            row=self.fixture.row(report,name)
            self.assertEqual(row['status'],'exception')
            self.assertIsNone(row['constructor'])
        trace=EssentialTrace(runtime._db,report)
        premises=lambda name:{p['label'] for p in trace.trace(name)['premises']}
        self.assertEqual(premises('example'),{'df-k','ax-refl'})
        self.assertEqual(premises('cited'),{'df-k','df-f','instance'})
