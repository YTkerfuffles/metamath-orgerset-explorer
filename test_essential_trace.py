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

    def test_definition_in_retained_axiom_hypotheses_is_protected(self):
        result=EssentialTrace(self.db,self.report).trace('goal')
        names={row['label'] for row in result['premises']}
        self.assertEqual(names,{'df-k','df-g','df-t','ax-mid','ax-drop'})
        self.assertEqual(result['excluded_auxiliary_definitions'],[])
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

    def test_counts_follow_source_order_and_distinguish_proof_and_statement_premises(self):
        self.db.path.write_text('''$c wff |- K G T U $.
wk $a wff K $. wg $a wff G $. wt $a wff T $. wu $a wff U $.
df-k $a |- K $. df-g $a |- G $. df-t $a |- T $.
${ hg $e |- G $. ht $e |- T $. ax-start $a |- U $. $}
ax-unused $a |- T $.
inner $p |- U $= ( df-g df-t ax-start ax-unused ) ABC $.
${ hu $e |- U $. ax-end $a |- K $. $}
outer $p |- K $= inner ax-end $.
df-u $a |- U $.
''')
        self.report['definitions'].append(dict(label='df-u',constructor='wu',status='certified'))
        trace=EssentialTrace(Database(self.db.path),self.report)
        rows=trace.premise_counts()
        counts={row['label']:(row['all_count'],row['essential_count']) for row in rows}
        self.assertEqual(list(counts),[s.label for s in trace.db.assertions if s.kind=='$a'])
        self.assertEqual(counts['df-t'],(0,0))
        self.assertEqual(counts['ax-start'],(1,0))
        self.assertEqual(counts['ax-unused'],(1,0))
        self.assertEqual(counts['ax-end'],(2,0))
        self.assertEqual(counts['df-u'],(2,2))
        for row in rows:
            self.assertEqual(row['uses'],sum(
                any(p['label']==row['label'] for p in trace.trace(name)['premises'])
                for name in ('inner','outer')))
            order=trace.db.statements[row['label']].order
            self.assertEqual(row['essential_count'],sum(
                all(trace.db.statements[p['label']].order<=order for p in trace.trace(name)['premises'])
                for name in ('inner','outer')))

    def test_cumulative_by_uses_counts_only_complete_theorems_in_stable_order(self):
        from essential_trace import count_by_uses
        # Logical premises A, B, C, D are separated by a syntax declaration.
        # B and C tie, with B earlier. One theorem has no prerequisites.
        rows=[dict(logical=i!=1,uses=n) for i,n in enumerate([1,0,2,2,3])]
        a,b,c,d=1,4,8,16
        count_by_uses(rows,[a|d,b,b|d,c,c|d,0])
        self.assertNotIn('count_descending',rows[1])
        self.assertEqual([rows[i]['count_descending'] for i in (4,2,3,0)],[1,3,5,6])
        self.assertEqual([rows[i]['count_ascending'] for i in (0,2,3,4)],[1,2,3,6])
        empty=[dict(logical=True,uses=0)]
        count_by_uses(empty,[])
        self.assertEqual(empty[0]['count_ascending'],0)

    def test_ranked_counts_match_individual_essential_traces(self):
        self.db.path.write_text(self.db.path.read_text()+"""
plain $p |- T $= df-t $.
other $p |- G $= df-g df-t ax-mid $.
formation $p wff G $= wg $.
""")
        trace=EssentialTrace(Database(self.db.path),self.report)
        rows=trace.premise_counts()
        traces=[{p['label'] for p in trace.trace(t)['premises']} for t in ('goal','plain','other')]
        for direction in ('descending','ascending'):
            prefix=set()
            for row in sorted((r for r in rows if r['logical']),key=lambda r:r['uses'],
                              reverse=direction=='descending'):
                prefix.add(row['label'])
                self.assertEqual(row['count_'+direction],sum(t<=prefix for t in traces))

    def test_count_dispatch_requires_a_verified_audit(self):
        from unittest.mock import patch
        import browser_runtime as local
        self.report['grammar_verification']['detail']='Strict conflict-free LALR grammar (fixture)'
        with (patch.object(local,'_db',self.db),patch.object(local,'_report',None),
              patch.object(local,'_essential_trace',None),
              patch.object(local,'verify_grammar',side_effect=AssertionError('Counts must reuse the audit'))):
            with self.assertRaisesRegex(ValueError,'verified audit'):
                local.dispatch({'action':'premise_counts'})
            local._report=self.report
            page=local.dispatch({'action':'premise_counts'})['html']
            self.assertIn('Theorems by all proof premises',page)
            self.assertIn('Theorems by essential premises',page)
            self.assertIn('data-statement="wk"',page)

    def test_shared_literal_does_not_count_a_constructor_absent_from_the_parse(self):
        from essential_trace import StatementDefinitionRank
        self.db.path.write_text('''$c wff |- K F ( ) -> $.
$v ph ps $. wph $f wff ph $. wps $f wff ps $.
wk $a wff K $. wi $a wff ( ph -> ps ) $.
wf $a wff F ph $. wg $a wff ( F ph ) $.
${ h $e |- F K $. ax-expand $a |- ( F K -> K ) $. $}
df-f $a |- F K $. df-g $a |- ( F K ) $.
goal $p |- ( F K -> K ) $= df-f ax-expand $.
''')
        self.report['definitions']=[dict(label='df-'+letter,constructor='w'+letter,status='certified') for letter in 'fg']
        trace=EssentialTrace(Database(self.db.path),self.report)
        positions={s.label:i for i,s in enumerate((s for s in trace.db.assertions if s.kind=='$a'),1)}
        rank=StatementDefinitionRank(trace,positions)
        self.assertEqual(rank.expression(trace.db.statements['goal']),positions['df-f'])
        self.assertEqual(trace.premise_counts()[-2]['essential_count'],1)

    def test_auxiliary_elimination_keeps_actual_support_recursively(self):
        self.db.path.write_text("""$c wff |- K G T $. $v ph $. wph $f wff ph $.
wk $a wff K $. wg $a wff G $. wt $a wff T $.
ax-old $a |- T $. ax-ignored $a |- T $.
support $p |- T $= ( ax-old ax-ignored ) A $.
df-t $a |- T $. df-g $a |- G $.
${ h $e |- ph $. ax-drop $a |- K $. $}
goal $p |- K $= wg df-g ax-drop $.
""")
        self.report['definitions']=[
            dict(label='df-t',constructor='wt',status='certified',elimination_support=['support']),
            dict(label='df-g',constructor='wg',status='certified',elimination_support=['df-t'])]
        trace=EssentialTrace(Database(self.db.path),self.report)
        result=trace.trace('goal')
        self.assertEqual([p['label'] for p in result['premises']],['ax-old','df-t','ax-drop'])
        self.assertEqual(result['excluded_auxiliary_definitions'],['df-g'])
        self.assertIn('conservativity',result['premises'][0]['reasons'][0])
        self.assertEqual(result['conservativity_theorems'],['support'])
        counts={row['label']:row['uses'] for row in trace.premise_counts()}
        self.assertEqual(counts,{'wk':0,'wg':0,'wt':0,'ax-old':2,'ax-ignored':0,'df-t':2,'df-g':0,'ax-drop':1})
        self.assertEqual(trace.premise_counts()[-1]['essential_count'],2)

    def test_formation_proof_has_no_logical_premises_or_usage_count(self):
        self.db.path.write_text(self.db.path.read_text()+' form $p wff G $= wg $.')
        trace=EssentialTrace(Database(self.db.path),self.report)
        rows=trace.premise_counts()
        self.assertEqual(rows[-1]['all_count'],2)
        self.assertEqual(rows[-1]['essential_count'],1)
        actual={p['label'] for p in trace.trace('goal')['premises']}
        for row in rows:
            self.assertEqual(row['uses'],int(row['label'] in actual))

    def test_reverse_elimination_also_simplifies_the_comparison_proof(self):
        self.db.path.write_text("""$c wff |- K G T $. $v ph $. wph $f wff ph $.
wk $a wff K $. wg $a wff G $. wt $a wff T $.
ax-old $a |- K $. ax-unrelated $a |- K $.
irrelevant $p |- K $= ax-unrelated $.
df-t $a |- T $.
${ h $e |- ph $. ax-drop $a |- K $. $}
helper $p |- K $= wt df-t ax-drop $.
df-g $a |- G $.
goal $p |- K $= wg df-g ax-drop $.
""")
        self.report['definitions']=[
            dict(label='df-t',constructor='wt',status='certified',elimination_support=['ax-old']),
            dict(label='df-g',constructor='wg',status='certified',elimination_support=['helper'],
                 support_theorems=['helper','irrelevant'])]
        trace=EssentialTrace(Database(self.db.path),self.report)
        result=trace.trace('goal')
        self.assertEqual([p['label'] for p in result['premises']],['ax-old','ax-drop'])
        self.assertEqual(result['excluded_auxiliary_definitions'],['df-g'])
        self.assertEqual(result['excluded_conservativity_definitions'],['df-t'])
        self.assertEqual(result['conservativity_theorems'],['helper'])
        counts={row['label']:row['uses'] for row in trace.premise_counts()}
        self.assertEqual((counts['ax-old'],counts['df-t'],counts['df-g']),(2,0,0))
        self.assertEqual(counts['ax-unrelated'],1)
