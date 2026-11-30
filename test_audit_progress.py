"""Progress reports preserve the grammar and proof-checking results."""
import sys,unittest
from pathlib import Path
sys.path[:0]=[str(Path(__file__).parent/'web/vendor'),str(Path(__file__).parent/'web/vendor/lark.whl')]
import browser_runtime as local
import test_certificates

class AuditProgressTests(unittest.TestCase):
    def test_reports_all_stages_and_real_totals(self):
        fixture=test_certificates.Certificates();fixture.setUp();self.addCleanup(fixture.doCleanups);fixture.wrap(True)
        local.load_database({'progress.mm':fixture.source},'progress.mm')
        messages=[];report=local.run_audit(messages.append)
        self.assertTrue(report['certificate_verified'])
        for stage in range(1,5):self.assertTrue(any(message.startswith('Stage '+str(stage)+'/4:') for message in messages),stage)
        total=sum(s.kind=='$p' for s in local._db.statements.values())
        self.assertTrue(any('Proofs verified: '+str(total)+'/'+str(total) in message for message in messages))
        total=len(local._db.statements)
        self.assertTrue(any('Typed statements parsed: '+str(total)+'/'+str(total) in message for message in messages))
        self.assertTrue(any('Grammar lookbacks complete' in message for message in messages))
        for phase in ('Propagating read sets','Propagating follow sets','Assigning reduction lookaheads'):
            self.assertTrue(any(phase in message and '/' in message for message in messages),phase)

    def test_state_construction_matches_original_lark(self):
        from browser_lalr import analyzer_class
        from lark.grammar import Rule,NonTerminal,Terminal
        from lark.common import ParserConf
        from lark.parsers.lalr_analysis import LALR_Analyzer
        start=NonTerminal('start');term=NonTerminal('term')
        rules=[Rule(start,[term]),Rule(term,[Terminal('X'),term]),Rule(term,[Terminal('Y')])]
        config=ParserConf(rules,{},['start']);messages=[]
        cls=analyzer_class(messages.append);original=cls(config,strict=True);reporting=cls(config,strict=True)
        LALR_Analyzer.compute_lr0_states(original);reporting.compute_lr0_states()
        def graph(lr):return {frozenset(state.kernel):(frozenset(state.closure),frozenset((symbol,frozenset(goal.kernel)) for symbol,goal in state.transitions.items())) for state in lr.lr0_itemsets}
        self.assertEqual(graph(original),graph(reporting))
        self.assertTrue(any('processed' in message for message in messages))

    def test_lookahead_propagation_matches_original_lark(self):
        from browser_lalr import analyzer_class
        from lark.grammar import Rule,NonTerminal,Terminal
        from lark.common import ParserConf
        from lark.parsers.lalr_analysis import LALR_Analyzer
        start=NonTerminal('start');term=NonTerminal('term')
        rules=[Rule(start,[term]),Rule(term,[Terminal('X'),term]),Rule(term,[Terminal('Y')])]
        config=ParserConf(rules,{},['start']);messages=[];cls=analyzer_class(messages.append)
        original=cls(config,strict=True);reporting=cls(config,strict=True)
        for lr in (original,reporting):
            lr.compute_lr0_states();lr.compute_reads_relations();lr.compute_includes_lookback()
        LALR_Analyzer.compute_lookaheads(original);reporting.compute_lookaheads()
        def lookaheads(lr):return {frozenset(state.kernel):dict(state.lookaheads) for state in lr.lr0_itemsets}
        self.assertEqual(lookaheads(original),lookaheads(reporting))
        self.assertTrue(any('edges visited' in message for message in messages))

    def test_nullable_lookbacks_match_original_lark(self):
        from browser_lalr import analyzer_class
        from lark.grammar import Rule,NonTerminal,Terminal
        from lark.common import ParserConf
        from lark.parsers.lalr_analysis import LALR_Analyzer
        start,a,b=map(NonTerminal,('start','a','b'))
        rules=[Rule(start,[a,b]),Rule(a,[]),Rule(a,[Terminal('X'),a]),Rule(b,[]),Rule(b,[Terminal('Y')])]
        config=ParserConf(rules,{},['start']);cls=analyzer_class();original=cls(config,strict=True);optimized=cls(config,strict=True)
        for lr in (original,optimized):lr.compute_lr0_states();lr.compute_reads_relations()
        LALR_Analyzer.compute_includes_lookback(original);optimized.compute_includes_lookback()
        def key(nt):return (frozenset(nt[0].kernel),nt[1])
        def relations(lr):return ({key(nt):{key(x) for x in targets} for nt,targets in lr.includes.items() if targets},
                                 {key(nt):{(frozenset(state.kernel),rule) for state,rule in targets} for nt,targets in lr.lookback.items() if targets})
        self.assertEqual(relations(original),relations(optimized))

if __name__=='__main__':unittest.main()
