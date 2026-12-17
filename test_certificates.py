"""Adversarial tests of certificate acceptance, not just structural hints."""
from pathlib import Path
import copy,os,tempfile,unittest
from browser import Database
from definition_audit import Audit
from certificates import certify
from verification import fingerprint,snapshot,unchanged,gate,verify_source

CORE=r'''$c wff class setvar |- ( ) -> <-> = { } | A. K G F $.
$v ph ps H x y A B C $.
wph $f wff ph $. wps $f wff ps $. wH $f wff H $.
vx $f setvar x $. vy $f setvar y $.
cA $f class A $. cB $f class B $. cC $f class C $.
wi $a wff ( ph -> ps ) $. wb $a wff ( ph <-> ps ) $.
cv $a class x $. weq $a wff A = B $. cab $a class { x | ph } $.
'''

class Certificates(unittest.TestCase):
    def setUp(self):
        self.temp=tempfile.TemporaryDirectory();self.addCleanup(self.temp.cleanup)
        self.root=Path(self.temp.name);self.file=self.root/'test.mm';self.source=CORE
    def db(self):
        self.file.write_text(self.source,encoding='utf-8');return Database(self.file)
    def rule(self,label,conclusion,hyp=(),dv=''):
        block='${ '+dv+' '+''.join(label+'.h'+str(i)+' $e |- '+h+' $. ' for i,h in enumerate(hyp))+'ax-'+label+' $a |- '+conclusion+' $. '
        self.file.write_text(self.source+block+'$}',encoding='utf-8')
        s=Database(self.file).statements['ax-'+label]
        self.source+=block+label+' $p |- '+conclusion+' $= '+' '.join(s.hypotheses)+ ' ax-'+label+' $. $}\n'
    def basics(self):
        self.rule('refl','A = A');self.rule('sym','B = A',('A = B',))
        self.rule('trans','A = C',('A = B','B = C'))
        self.rule('birefl','( ph <-> ph )');self.rule('lift','( H -> ph )',('ph',))
    def check(self):
        a=Audit(self.db());return certify(a,a.run())
    def row(self,report,label='df-new'):return next(r for r in report['definitions'] if r['label']==label)
    def wrap(self,congruence=False):
        self.basics()
        self.rule('rename','{ x | ph } = { y | ps }',('( x = y -> ( ph <-> ps ) )',),'$d x y $. $d y ph $. $d x ps $.')
        self.source+='ck $a class K A $. cf $a class F ph $.\n'
        if congruence:self.rule('arbitrary-name','K A = K B',('A = B',))
        self.source+='${ $d x ph $. df-new $a |- F ph = K { x | ph } $. $}\n'
    def test_unknown_notation_needs_actual_congruence(self):
        self.wrap();r=self.row(self.check());self.assertNotEqual(r['status'],'certified')
        self.assertIn('ck',' '.join(r['obligations']))
    def test_arbitrary_named_verified_helper_closes_obligation(self):
        self.wrap(True);r=self.row(self.check());self.assertEqual(r['status'],'certified')
        self.assertIn('arbitrary-name',r['support_theorems']);self.assertIn('rename',r['support_theorems'])
    def test_extra_helper_dv_does_not_get_ignored(self):
        self.wrap(True);self.source=self.source.replace('arbitrary-name $p',' $d A B $. arbitrary-name $p')
        self.assertNotEqual(self.row(self.check())['status'],'certified')
    def test_circular_renaming_proof_is_rejected(self):
        self.basics()
        self.rule('three','B = C',('A = B','A = C'))
        self.source+='cg $a class G x $. cf $a class F $. df-new $a |- F = G x $.\n'
        self.source+='circular $p |- G x = G y $= cf vx cg vy cg vx df-new vy df-new three $.\n'
        self.source+='indirect $p |- G x = G y $= ( circular ) ABC $.\n'
        r=self.row(self.check());self.assertEqual(r['status'],'blocked')
        self.assertIn('df-new',r['obligations'])
    def test_later_helper_using_only_old_axioms_is_rejected(self):
        self.basics();self.source+='cg $a class G x $. cf $a class F $. ax-independent $a |- G x = G y $. df-new $a |- F = G x $.\n'
        self.source+='fresh-label $p |- G x = G y $= vx vy ax-independent $.\n'
        r=self.row(self.check());self.assertEqual(r['status'],'blocked');self.assertIn('fresh-label',r['obligations'])

    def test_dummy_free_definition_requires_earlier_identity_rules(self):
        self.rule('refl','A = A')
        self.rule('trans','A = C',('A = B','B = C'))
        self.source+='cf $a class F A $. df-new $a |- F A = A $.\n'
        self.rule('sym','B = A',('A = B',))
        row=self.row(self.check())
        self.assertEqual(row['status'],'blocked')
        self.assertIn('ax-sym',row['obligations'])
    def test_direct_witness_cannot_use_later_independent_axiom(self):
        self.basics();self.source+='cg $a class G x $. cf $a class F $. df-new $a |- F = G x $. ax-late $a |- G x = G y $. late $p |- G x = G y $= vx vy ax-late $.\n'
        report=self.check()
        row=self.row(report)
        self.assertEqual(row['status'],'blocked')
        self.assertIsNone(row['justification'])
        self.assertIn('ax-late',row['obligations'])

    def test_generated_derivation_cannot_use_later_independent_axiom(self):
        self.wrap()
        self.rule('later-congruence','K A = K B',('A = B',))
        report=self.check()
        row=self.row(report)
        self.assertEqual(row['status'],'blocked')
        self.assertIsNone(row['justification'])
        self.assertIn('ax-later-congruence',row['obligations'])

    def test_later_definition_cannot_supply_inherited_justification(self):
        self.basics()
        self.source+='cg $a class G x $. cf $a class F $. ck $a class K A $.\n'
        self.source+='${ h $e |- C = C $. ax-transport $a |- { y | y = y } = { x | x = x } $. $}\n'
        self.source+='early-renaming $p |- { y | y = y } = { x | x = x } $= vx vy vx cg vx cg refl ax-transport $.\n'
        self.source+='df-new $a |- F = { y | y = y } $.\n'
        self.rule('late-renaming','K { y | y = y } = K { x | x = x }')
        self.source+='${ $d x y $. df-late $a |- G x = K { y | y = y } $. $}\n'
        report=self.check()
        later=self.row(report,'df-late')
        self.assertEqual(later['status'],'certified')
        self.assertIn('late-renaming',later['support_theorems'])
        self.assertEqual(self.row(report)['status'],'blocked')
        self.assertIn('df-late',self.row(report)['obligations'])

    def test_unknown_class_coercion_is_not_assumed_to_preserve_identity(self):
        self.basics();self.source+='coerce $a class ph $. cf $a class F x $. ${ $d x ph $. df-new $a |- F x = ph $. $}\n'
        self.assertNotEqual(self.row(self.check())['status'],'certified')

    def test_two_definitions_cannot_certify_each_other_via_syntax(self):
        self.basics()
        self.source += '''
        cg $a class G x $. cf $a class F $. ck $a class K A $.
        ${ h $e |- C = C $. ax-one $a |- { y | y = y } = { x | x = x } $. $}
        use-g $p |- { y | y = y } = { x | x = x } $= vx vy vx cg vx cg refl ax-one $.
        df-first $a |- F = { y | y = y } $.
        ${ h2 $e |- C = C $. ax-two $a |- K { y | y = y } = K { x | x = x } $. $}
        use-f $p |- K { y | y = y } = K { x | x = x } $= vx vy cf cf refl ax-two $.
        ${ $d x y $. df-second $a |- G x = K { y | y = y } $. $}
        '''
        report = self.check()
        for label, dependency in [('df-first','df-second'), ('df-second','df-first')]:
            row = self.row(report, label)
            self.assertEqual(row['status'], 'blocked')
            self.assertIn(dependency, row['obligations'])
    def test_no_green_when_native_or_grammar_check_is_missing(self):
        self.wrap(True);r=self.check();self.assertEqual(self.row(r)['status'],'certified')
        gate(r);self.assertFalse(r['certificate_verified']);self.assertEqual(self.row(r)['status'],'blocked')
    def test_content_hash_detects_same_size_same_timestamp_include_edit(self):
        include=self.root/'part.data';include.write_text(CORE)
        self.file.write_text('$[ part.data $]');old=fingerprint(self.file,self.root);stat=include.stat()
        image,sources=snapshot(self.file,self.root,self.root);self.assertTrue(unchanged(sources,self.root))
        include.write_text(CORE.replace(' K ',' Q '));os.utime(include,ns=(stat.st_atime_ns,stat.st_mtime_ns))
        self.assertNotEqual(old,fingerprint(self.file,self.root));self.assertFalse(unchanged(sources,self.root))
    def test_nonvariable_setvar_sort_is_a_global_failure(self):
        self.source+='$c boom $. bad-sort $a setvar boom $.\n';self.assertTrue(self.check()['global_issues'])
    def test_original_bad_definition_rejected_by_certificate_layer(self):
        path=Path(__file__).parent/'fixtures/counterexample.mm';a=Audit(Database(path));r=certify(a,a.run())
        self.assertNotEqual(self.row(r,'zz-df-foo')['status'],'certified')

    def occurrence_fixture(self):
        self.basics()
        self.rule('rename','{ x | ph } = { y | ps }',('( x = y -> ( ph <-> ps ) )',),'$d x y $. $d y ph $. $d x ps $.')
        self.source+='cg $a wff G x y $. cf $a class F $. '
        self.rule('diagonal','( x = y -> ( G x x <-> G y y ) )')
        self.source+='df-new $a |- F = { x | G x x } $.'
        a=Audit(self.db());report=certify(a,a.run());row=self.row(report)
        self.assertEqual(row['status'],'certified',row.get('obligations'))
        from certificates import Kernel
        k=Kernel(a,{});k.all_definitions={};k.ready={'df-new':row}
        return a,report,row,k

    def test_each_printed_dummy_occurrence_has_a_separate_position(self):
        a,report,row,k=self.occurrence_fixture();p=row['backwards_proofs'][0]
        self.assertEqual([o['token_position'] for o in p['occurrences']],[2,5,6])
        self.assertEqual(len({o['number'] for o in p['occurrences']}),3)
        self.assertEqual(len(p['occurrences']),3)
        from explanation import replay
        self.assertTrue(replay(k,row,p))
        from audit_page import page
        report['certificate_verified']=True;html=page(report,'test.mm','df-new')
        self.assertIn('Proof of independence',html)
        self.assertEqual(html.count('class="proof-line"'),len(p['steps']))
        for detail in ('RHS token','binder argument','body occurrence','Closing step','Binding checks'):
            self.assertNotIn(detail,html)

    def test_concrete_replay_rejects_tampered_proof_and_occurrence_links(self):
        a,report,row,k=self.occurrence_fixture();original=row['backwards_proofs'][0]
        from explanation import replay
        from certificates import Missing
        for change in ('conclusion','premise','dv','occurrence','closure','substitution'):
            with self.subTest(change=change):
                p=copy.deepcopy(original)
                if change=='conclusion':p['steps'][-1]['conclusion'].append('F')
                elif change=='premise':p['steps'][-1]['instantiated_premises']=[]
                elif change=='dv':p['steps'][-1]['dv']=[]
                elif change=='occurrence':p['occurrences'].pop()
                elif change=='closure':p['occurrences'][0]['closed_by']=p['steps'][0]['id']
                else:p['steps'][-1]['substitution']['x']=['ph']
                with self.assertRaises((Missing,KeyError,ValueError)):replay(k,row,p)

    def test_derived_constructor_binding_exposes_the_actual_equation(self):
        self.basics()
        self.rule('rename','{ x | ph } = { y | ps }',('( x = y -> ( ph <-> ps ) )',),'$d x y $. $d y ph $. $d x ps $.')
        self.source+='ck $a class K x ph $. cf $a class F ph $. df-old $a |- K x ph = { x | ph } $. ${ $d x ph $. df-new $a |- F ph = K x ph $. $}'
        report=self.check();row=self.row(report);self.assertEqual(row['status'],'certified',row.get('obligations'))
        proof=row['backwards_proofs'][0];steps={s['id']:s for s in proof['steps']}
        occurrence=proof['occurrences'][0]
        self.assertEqual(occurrence['closure']['expansion'],'df-old')
        self.assertEqual(steps[occurrence['closed_by']]['context']['constructor'],'ck')
        equations=[s for s in proof['steps'] if s['kind']=='definition']
        self.assertEqual(len(equations),2);self.assertTrue(all(s['theorem']=='df-old' for s in equations))
        plain=next(s for s in proof['steps'] if s['theorem']=='rename')
        self.assertIsNone(plain['context']['source_path'])

    def test_direct_actual_constructor_rule_is_used_before_expansion(self):
        self.basics()
        self.source+='ck $a class K x ph $. cf $a class F ph $. '
        self.rule('actual-constructor','K x ph = K y ps',('( x = y -> ( ph <-> ps ) )',),'$d x y $. $d y ph $. $d x ps $.')
        self.source+='${ $d x ph $. df-new $a |- F ph = K x ph $. $}'
        report=self.check();row=self.row(report);self.assertEqual(row['status'],'certified',row.get('obligations'))
        proof=row['backwards_proofs'][0]
        closing=next(s for s in proof['steps'] if s['id']==proof['occurrences'][0]['closed_by'])
        self.assertEqual(closing['theorem'],'actual-constructor');self.assertEqual(closing['context']['constructor'],'ck')
        self.assertFalse(any(s['kind']=='definition' for s in proof['steps']))
    def test_supports_do_not_leak_between_databases(self):
        self.wrap(True);self.assertEqual(self.row(self.check())['status'],'certified')
        self.source=CORE;self.wrap(False);self.assertNotEqual(self.row(self.check())['status'],'certified')

    def test_nested_includes_use_main_database_root_like_metamath(self):
        folder=self.root/'folder';folder.mkdir()
        (folder/'part.mm').write_text('$[ leaf.data $]')
        (self.root/'leaf.data').write_text(CORE)
        (folder/'leaf.data').write_text('not a database')
        self.file.write_text('$[ folder/part.mm $]')
        db=Database(self.file);self.assertIn('cab',db.statements)
        image,sources=snapshot(self.file,self.root,self.root)
        self.assertIn('leaf.data',sources);self.assertNotIn('folder/leaf.data',sources)
        self.assertIn('cab',Database(image).statements)

    def test_conditional_equation_is_not_silently_strengthened_for_inheritance(self):
        self.basics()
        self.source+='cg $a class G x ph $. cf $a class F ph $. ${{ h $e |- H $. df-old $a |- G x ph = {{ x | ph }} $. $}} ${{ $d x ph $. df-new $a |- F ph = G x ph $. $}}'.replace('{{','{').replace('}}','}')
        r=self.check();self.assertEqual(self.row(r,'df-old')['status'],'certified')
        self.assertNotEqual(self.row(r)['status'],'certified')
        self.assertIn('unconditional defining equation',' '.join(self.row(r)['obligations']))
    def test_rejected_rhs_definition_blocks_its_dependants(self):
        self.basics()
        self.source+='cg $a class G x $. cf $a class F x $. df-old $a |- G x = y $. df-new $a |- F x = G x $.'
        r=self.check();self.assertEqual(self.row(r,'df-old')['status'],'exception')
        self.assertEqual(self.row(r)['status'],'blocked');self.assertIn('df-old',self.row(r)['obligations'])

    def test_page_omits_disclaimer_prose(self):
        from audit_page import page
        self.wrap(True);r=self.check();html=page(r,'test.mm')
        self.assertNotIn('do not certify',html);self.assertNotIn('soundness',html)
        self.assertNotIn('independent assumptions below',html)

    def test_argument_order_cannot_swap_identity_premises(self):
        self.basics()
        self.source+='cg $a class G x A ph $. df-old $a |- G x A ph = A $. cf $a class F ph $. ${ $d x ph $. df-new $a |- F ph = G x x ph $. $}'
        r=self.check();self.assertEqual(self.row(r,'df-old')['status'],'certified')
        self.assertNotEqual(self.row(r)['status'],'certified')

    def test_literal_constant_cannot_be_mistaken_for_a_contract_variable(self):
        self.basics()
        self.rule('rename','{ x | ph } = { y | ps }',('( x = y -> ( ph <-> ps ) )',),'$d x y $. $d y ph $. $d x ps $.')
        self.source+='$c a0 $. pair $a class ( A B ) $. unknown $a class ( a0 A ) $. cf $a class F ph $. '
        self.rule('pair-rule','( A A ) = ( A B )',('A = B',))
        self.source+='${ $d x ph $. df-new $a |- F ph = ( a0 { x | ph } ) $. $}'
        self.assertNotEqual(self.row(self.check())['status'],'certified')

    def test_matching_independence_hypothesis_alone_is_not_a_certificate(self):
        self.basics()
        self.source+='cf $a class F $. ${ $d x y $. h $e |- x = y $. df-new $a |- F = x $. $}'
        self.assertNotEqual(self.row(self.check())['status'],'certified')

    def test_previous_certificate_is_linked_without_repeating_its_theorems(self):
        from audit_page import page
        self.basics()
        self.rule('rename','{ x | ph } = { y | ps }',('( x = y -> ( ph <-> ps ) )',),'$d x y $. $d y ph $. $d x ps $.')
        self.source+='cg $a class G ph $. ${ $d x ph $. df-old $a |- G ph = { x | ph } $. $} cf $a class F ph $. df-new $a |- F ph = G ph $.'
        r=self.check();row=self.row(r)
        self.assertEqual(row['evidence_paths']['rename'],['df-new','df-old','rename'])
        self.assertNotIn('rename',row['local_support_theorems'])
        r['certificate_verified']=True;html=page(r,'test.mm','df-new')
        self.assertEqual(row['definition_specific_support_theorems'],[])
        self.assertIn('df-old',row['earlier_definition_interfaces'])
        selected=html.split('<h2 id="certificate">',1)[1].split('</article>',1)[0]
        self.assertNotIn('href="rename.html"',selected);self.assertNotIn('href="refl.html"',selected)
        self.assertIn('href="ax-refl.html"',selected)
        self.assertNotIn('Inherited',html);self.assertIn('This definition',html)
        self.assertIn('no dummy variables',selected);self.assertIn('definition=df-old#certificate',html)

    def test_shared_rules_are_discovered_by_contract_not_theorem_name(self):
        from audit_page import page
        self.wrap(True);self.source=self.source.replace('birefl','renamed-birefl').replace('trans','renamed-trans')
        r=self.check();r['certificate_verified']=True
        shared={x['theorem'] for x in r['shared_rule_contracts']}
        self.assertIn('renamed-birefl',shared);self.assertIn('renamed-trans',shared)
        row=self.row(r)
        self.assertNotIn('renamed-birefl',row['definition_specific_support_theorems'])
        self.assertNotIn('renamed-trans',row['definition_specific_support_theorems'])
        html=page(r,'test.mm','df-new')
        self.assertNotIn('Shared identity rules',html)
        self.assertNotIn('href="renamed-trans.html"',html)
        self.assertIn('href="ax-renamed-trans.html"',html)

    def test_simplification_keeps_actual_local_congruence_and_renaming(self):
        self.wrap(True);r=self.check();row=self.row(r)
        self.assertEqual(set(row['definition_specific_support_theorems']),{'arbitrary-name','rename'})
        self.assertIn('rename',row['dummy_derivations'][0]['definition_specific_support_theorems'])

    def test_unfamiliar_binder_is_discovered_from_its_actual_theorem(self):
        self.basics();self.source+='novel $a class K x ph $. cf $a class F ph $. '
        self.rule('novel-rename','K x ph = K y ps',('( x = y -> ( ph <-> ps ) )',),'$d x y $. $d y ph $. $d x ps $.')
        self.source+='${ $d x ph $. df-new $a |- F ph = K x ph $. $}'
        report=self.check();self.assertEqual(self.row(report)['status'],'certified')
        binding=next(b for b in report['binding_checks'] if b['constructor']=='novel')
        self.assertTrue(binding['certificate_status'].startswith('Proved'))
        self.assertIn('novel-rename',binding['support_theorems'])

    def test_rejected_justification_reason_is_visible_on_the_page(self):
        from audit_page import page
        path=Path(__file__).parent/'fixtures/counterexample.mm';a=Audit(Database(path));r=certify(a,a.run())
        self.assertIn('extra parameter $d x y',page(r,'bad.mm','zz-df-foo'))

    def test_constructor_formation_conditions_are_checked_globally(self):
        self.source+='${ $d x A $. bad-formation $a class G x A $. $}'
        report=self.check()
        self.assertTrue(any('Syntax formation rule' in issue for issue in report['global_issues']))

    def test_unused_ambiguous_constructor_blocks_grammar_acceptance(self):
        self.source+='amb $a wff ph -> ps $. ax-probe $a |- A = A $.'
        self.db();result=verify_source(self.file,self.root,Path(__file__).parent/'tools')
        self.assertEqual(result['proof_verification']['status'],'passed')
        self.assertNotEqual(result['grammar_verification']['status'],'passed')

    def test_unknown_sorts_and_judgments_cannot_silently_pass(self):
        for extra in ('$c other $. ax-hidden $a other ph $.', '$c other $. $v t $. ft $f other t $.'):
            with self.subTest(extra=extra):
                self.source=CORE;self.basics()
                self.source+=extra+' cf $a class F ph $. df-new $a |- F ph = { x | ph } $.'
                report=self.check()
                self.assertTrue(any('Unsupported typecode' in x for x in report['global_issues']))
                report.update(proof_verification={'status':'passed'},grammar_verification={'status':'passed'})
                gate(report);self.assertFalse(report['certificate_verified'])
                self.assertNotEqual(self.row(report)['status'],'certified')

    def test_native_and_grammar_gate_on_real_fixture(self):
        self.wrap(True);self.db()
        result=verify_source(self.file,self.root,Path(__file__).parent/'tools')
        self.assertEqual(result['proof_verification']['status'],'passed',result)
        self.assertEqual(result['grammar_verification']['status'],'passed',result)
        report=self.check();report.update(result);gate(report)
        self.assertTrue(report['certificate_verified']);self.assertEqual(self.row(report)['status'],'certified')
        self.source+='duplicate $a class K A $.\n';self.db()
        result=verify_source(self.file,self.root,Path(__file__).parent/'tools')
        self.assertNotEqual(result['grammar_verification']['status'],'passed')

if __name__=='__main__':unittest.main()
