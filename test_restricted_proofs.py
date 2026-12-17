"""Adversarial end-to-end tests of the restricted Metamath proof compiler."""
from copy import deepcopy
import json
from pathlib import Path
import sys
import unittest

ROOT=Path(__file__).parent
sys.path[:0]=[str(ROOT/'web/vendor'),str(ROOT/'web/vendor/lark.whl')]
import browser_runtime as runtime
from certificates import verify_restrictions
from essential_trace import EssentialTrace
import test_certificates


K='ck $a class K A $. df-k $a |- K A = A $.\n'
SYNTAX='cg $a class G x $. cf $a class F $.\n'
DEFINITION='df-new $a |- F = G x $.\n'

# inner instantiates a generic A = B premise with K A = A. The proof
# saves cA and recalls it twice. cf is present only in the header.
HELPERS="""
    ${ h $e |- A = B $. ax-g $a |- G x = G y $. $}
    ${ guard $e |- C = C $.
       inner $p |- G x = G y $= ( cA ck df-k ax-g cf ) ABEZFJJGH $.
    $}
    outer $p |- G x = G y $= vx vy cA cA refl inner $.
"""
EXAMPLE="""
    ${ need $e |- A = B $. ax-example $a |- C = C $. $}
    example $p |- C = C $= cf vx cg cC vx df-new ax-example $.
"""


class RestrictedProofs(unittest.TestCase):
    def setUp(self):
        self.fixture=test_certificates.Certificates()
        self.fixture.setUp()
        self.addCleanup(self.fixture.doCleanups)

    def check(self,source,*,basics=True):
        if basics:self.fixture.basics()
        runtime.load_database({'probe.mm':self.fixture.source+source},'probe.mm')
        report=json.loads(json.dumps(runtime.run_audit()))
        self.assertEqual(report['proof_verification']['status'],'passed',report['proof_verification'])
        self.assertEqual(report['grammar_verification']['status'],'passed',report['grammar_verification'])
        self.assertTrue(report['certificate_verified'])
        self.assertTrue(verify_restrictions(runtime._db,report))
        return report

    def spec(self,report):
        row=self.fixture.row(report)
        self.assertEqual(row['status'],'certified',row.get('obligations'))
        return row['restricted_proof']

    def test_transitive_replacement_and_essential_premises(self):
        report=self.check(K+SYNTAX+HELPERS+DEFINITION+EXAMPLE)
        spec=self.spec(report)
        self.assertEqual(spec['allowed'],[])
        self.assertEqual(spec['removed'],['df-k'])
        self.assertEqual(spec['premises'],['ax-refl','ax-sym','ax-trans','ax-g'])
        self.assertEqual(self.fixture.row(report)['definition_dependencies'],[])
        lemmas=report['restricted_lemmas']
        outer=spec['roots']['outer']
        self.assertIs(type(outer),int)
        self.assertEqual(lemmas[outer]['theorem'],'outer')
        inner=lemmas[outer]['steps'][-1][0]
        self.assertIs(type(inner),int)
        self.assertLess(inner,outer)
        self.assertEqual(lemmas[inner]['theorem'],'inner')
        for proof in (lemmas[inner],lemmas[outer]):
            self.assertFalse({'df-k','ck'}.intersection(step[0] for step in proof['steps']))
        trace=EssentialTrace(runtime._db,report)
        self.assertTrue(trace.proof_mask('outer') & trace.bits['df-k'])
        result=trace.trace('example')
        self.assertEqual([p['label'] for p in result['premises']],spec['premises']+['ax-example'])
        self.assertEqual(result['excluded_auxiliary_definitions'],['df-new'])
        self.assertEqual(result['excluded_conservativity_definitions'],[])

    def test_proof_reader_follows_the_actual_derivation_and_only_shows_logical_lines(self):
        report=self.check(K+SYNTAX+HELPERS+DEFINITION)
        outer=self.spec(report)['roots']['outer']
        inner=report['restricted_lemmas'][outer]['steps'][-1][0]
        self.assertEqual(inner,0)  # Zero is a valid link, not a missing reference.
        html=runtime.dispatch(dict(action='audit',definition='df-new'))['html']
        self.assertIn('data-audit-proof="'+str(outer)+'" data-label="outer"',html)
        self.assertNotIn('href="outer.html"',html.split('</article>')[0])
        top=runtime.dispatch(dict(action='audit_proof',proof=outer))['html']
        self.assertIn('data-audit-proof="0" data-label="inner"',top)
        self.assertNotIn('href="inner.html"',top)
        nested=runtime.dispatch(dict(action='audit_proof',proof=inner))['html']
        self.assertIn('href="ax-g.html"',nested)
        for proof in (top,nested):
            self.assertEqual(proof.count('class="proof-line"'),2)
            self.assertIn('href="#step-1">1</a>',proof)
            self.assertIn('class="proof-goal"',proof)
            self.assertNotIn('df-k',proof)
            self.assertNotIn('restricted',proof.lower())
            self.assertNotIn('audit_local_',proof)
            self.assertNotIn('<pre>',proof)
        for i in (-1, True, len(report['restricted_lemmas'])):
            with self.assertRaises(ValueError):
                runtime.dispatch(dict(action='audit_proof',proof=i))

    def test_displayed_proof_renames_both_variables_and_combines_the_results(self):
        from audit_proofs import Formulas,comparison
        report=self.check('''
           $v t z $. vt $f setvar t $. vz $f setvar z $.
           cg $a class G x y $. cf $a class F $.
           ax-proof $a |- G x y = G t z $.
           helper $p |- G x y = G t z $= vx vy vt vz ax-proof $.
           ${ $d x y $. df-new $a |- F = G x y $. $}
        ''')
        row=self.fixture.row(report)
        math=Formulas({},dict(x='setvar',y='setvar'))
        steps,groups,fresh,is_class=comparison(row,math)
        self.assertTrue(is_class)
        self.assertEqual(len(groups),3)
        self.assertEqual(steps[-1]['label'],'trans')
        x,y=fresh['x'],fresh['y']
        self.assertNotEqual(x,y)
        self.assertEqual(steps[-1]['conclusion'],('|-','G','x','y','=','G',x,y))
        self.assertEqual(steps[-1]['subst']['B'],('G',x,'y'))
        for i,step in enumerate(steps):
            self.assertTrue(all(1<=p<=i for p in step['premises']))
            def apply(label):
                return tuple(t for v in runtime._db.statements[label].expression
                             for t in step['subst'].get(v,(v,)))
            rule=runtime._db.statements[step['label']]
            self.assertEqual(apply(rule.label),step['conclusion'])
            self.assertEqual([apply(h) for h in rule.hypotheses if runtime._db.statements[h].kind=='$e'],
                             [steps[n-1]['conclusion'] for n in step['premises']])

    def test_unused_foundation_hypothesis_does_not_expand_scope(self):
        report=self.check(K+"""
            $c e. $. wcel $a wff A e. B $. wal $a wff A. x ph $.
            ${ hidden $e |- K A = A $.
               df-cleq $a |- ( A = B <-> A. x ( x e. A <-> x e. B ) ) $. $}
            cg $a class G x ph $. cf $a class F A $.
            ${ h $e |- B = C $. ax-g $a |- G x A = A = G y A = A $. $}
            outer $p |- G x A = A = G y A = A $= vx vy cA cA ck cA cA df-k ax-g $.
            ${ $d x A $. df-new $a |- F A = G x A = A $. $}
        """)
        spec=self.spec(report)
        self.assertEqual(spec['allowed'],[])
        self.assertEqual(spec['removed'],['df-k'])
        self.assertNotIn('df-k',spec['premises'])
        self.assertNotIn('df-cleq',spec['premises'])

    def test_recursive_rhs_expansion_can_retain_the_original_helper(self):
        report=self.check(K+SYNTAX+'df-g $a |- G x = K x $.\n'+HELPERS+DEFINITION)
        spec=self.spec(report)
        self.assertEqual(spec['allowed'],['df-k','df-g'])
        self.assertIn('df-k',spec['premises'])
        self.assertEqual(spec['roots']['outer'],'outer')
        self.assertEqual(spec['removed'],[])

    def test_unused_compressed_labels_require_no_replacement(self):
        report=self.check(K+SYNTAX+"""
            ax-independent $a |- G x = G y $.
            direct $p |- G x = G y $= ( ax-independent df-k cf ) ABC $.
        """+DEFINITION)
        spec=self.spec(report)
        self.assertEqual(spec['roots']['direct'],'direct')
        self.assertFalse(spec['removed'])
        self.assertNotIn('df-k',spec['premises'])
        self.assertEqual(report['restricted_lemmas'],[])

    def test_definition_disguised_as_base_axiom_blocks_independence(self):
        report=self.check((K+SYNTAX+HELPERS+DEFINITION+EXAMPLE).replace('df-k','ax-k'))
        row=self.fixture.row(report)
        self.assertEqual(row['status'],'blocked')
        self.assertIn('ax-k',' '.join(row['obligations']))
        result=EssentialTrace(runtime._db,report).trace('example')
        self.assertIn('df-new',{p['label'] for p in result['premises']})

    def test_reflexivity_itself_may_require_translation(self):
        f=self.fixture
        f.rule('refl','A = A')
        f.rule('sym','B = A',('A = B',))
        f.rule('trans','A = C',('A = B','B = C'))
        f.source+=K+"""
            ${ h $e |- A = B $. ax-bi $a |- ( ph <-> ph ) $. $}
            custom-refl $p |- ( ph <-> ph ) $= wph cA ck cA cA df-k ax-bi $.
        """
        f.rule('bisym','( ps <-> ph )',('( ph <-> ps )',))
        f.rule('bitrans','( ph <-> H )',('( ph <-> ps )','( ps <-> H )'))
        report=self.check('wf $a wff F ph $. df-new $a |- ( F ph <-> ph ) $.',basics=False)
        spec=self.spec(report)
        self.assertEqual(spec['removed'],['df-k'])
        self.assertEqual(spec['premises'],['ax-refl','ax-bi'])
        lemma=report['restricted_lemmas'][spec['roots']['custom-refl']]
        self.assertEqual(lemma['theorem'],'custom-refl')

    def test_removed_definition_with_a_dummy_needs_actual_comparison_rules(self):
        f=self.fixture
        f.basics()
        f.rule('rename','{ x | ph } = { y | ps }',('( x = y -> ( ph <-> ps ) )',),
               '$d x y $. $d y ph $. $d x ps $.')
        report=self.check("""
            ck $a class K A $.
            ${ $d x A $. df-k $a |- K A = { x | A = A } $. $}
        """+SYNTAX+"""
            ${ h $e |- A = B $. ax-g $a |- G x = G y $. $}
            ${ $d x A $.
               witness $p |- G x = G y $= vx vy cA ck cA cA weq vx cab vx cA df-k ax-g $.
            $}
        """+DEFINITION,basics=False)
        spec=self.spec(report)
        self.assertEqual(spec['removed'],['df-k'])
        self.assertNotIn('df-k',spec['premises'])
        self.assertTrue({'ax-rename','ax-lift','ax-birefl'}<=set(spec['premises']))
        lemma=report['restricted_lemmas'][spec['roots']['witness']]
        self.assertIn('setvar',lemma['locals'])
        self.assertIn('rename',[step[0] for step in lemma['steps']])

    def test_replay_rejects_tampering_and_late_support(self):
        original=self.check(K+SYNTAX+HELPERS+DEFINITION+'ax-late $a |- A = A $.')
        for attack in ('original root','original child','wrong frame','forward edge',
                       'forward lemma','late axiom','inactive hypothesis','changed local',
                       'extra permission','missing premise','missing comparison','order'):
            with self.subTest(attack=attack):
                report=deepcopy(original)
                spec=self.spec(report)
                lemmas=report['restricted_lemmas']
                outer=spec['roots']['outer']
                last=lemmas[outer]['steps'][-1]
                inner=lemmas[last[0]]
                if attack=='original root':spec['roots']['outer']='outer'
                elif attack=='original child':last[0]='inner'
                elif attack=='wrong frame':spec['roots']['outer']=last[0]
                elif attack=='forward edge':last[1]=len(lemmas[outer]['steps'])-1
                elif attack=='forward lemma':last[0]=outer
                elif attack=='late axiom':
                    # Identical conclusion and hypotheses, but declared after df-new.
                    step=next(s for s in inner['steps'] if s[0]=='refl')
                    step[0]='ax-late'
                elif attack=='inactive hypothesis':
                    next(s for s in inner['steps'] if s[0]==-1)[0]='cA'
                elif attack=='changed local':inner['locals'][0]='wff'
                elif attack=='extra permission':spec['allowed'].append('df-k')
                elif attack=='missing premise':spec['premises'].remove('ax-g')
                elif attack=='missing comparison':self.fixture.row(report)['backwards_proofs']=[]
                elif attack=='order':report['definitions'].reverse()
                with self.assertRaises(ValueError):verify_restrictions(runtime._db,report)
