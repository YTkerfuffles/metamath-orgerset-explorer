from pathlib import Path
import sys,tempfile,types,unittest
sys.path[:0]=[str(Path(__file__).parent/'web/vendor/lark.whl')]

class PerformanceEquivalence(unittest.TestCase):
    def test_cyclic_bitset_graphs_shared_seeds_and_duplicate_assignments(self):
        import copy,random
        from collections import defaultdict
        from browser_lalr import analyzer_class
        from lark.parsers.lalr_analysis import LALR_Analyzer
        class State:
            def __init__(self):self.lookaheads=defaultdict(set)
        for seed in range(6):
            randomizer=random.Random(seed);nodes=list(range(90));states=[State() for _ in range(6)]
            shared={'shared'}
            initial={node:{'T'+str(node)} for node in nodes}
            initial[1]=initial[2]=shared
            reads={node:set(randomizer.sample(nodes,3)) for node in nodes}
            includes={node:set(randomizer.sample(nodes,2)) for node in nodes}
            lookback={node:{(states[randomizer.randrange(6)],randomizer.randrange(8)) for _ in range(4)} for node in nodes}
            cls=analyzer_class();left=object.__new__(cls);right=object.__new__(cls)
            for lr in (left,right):
                lr.nonterminal_transitions=nodes;lr.reads=defaultdict(set,reads);lr.includes=defaultdict(set,includes)
                lr.directly_reads=defaultdict(set,copy.deepcopy(initial));lr.lookback=lookback
            LALR_Analyzer.compute_lookaheads(left)
            expected=[{symbol:frozenset(values) for symbol,values in state.lookaheads.items()} for state in states]
            for state in states:state.lookaheads.clear()
            right.compute_lookaheads()
            self.assertEqual(expected,[{symbol:frozenset(values) for symbol,values in state.lookaheads.items()} for state in states])
            self.assertEqual(dict(left.directly_reads),dict(right.directly_reads))

    def test_large_terminal_lookaheads_and_seed_sets_match_lark(self):
        from browser_lalr import analyzer_class
        from lark.grammar import Rule,NonTerminal,Terminal
        from lark.common import ParserConf
        from lark.parsers.lalr_analysis import LALR_Analyzer
        term,start=NonTerminal('term'),NonTerminal('start')
        rules=[Rule(start,[term]),Rule(term,[Terminal('VAR')])]+[Rule(term,[Terminal('OP'+str(i)),term,term,Terminal('END')]) for i in range(70)]
        cls=analyzer_class();config=ParserConf(rules,{},['start']);left=cls(config,strict=True);right=cls(config,strict=True)
        for lr in (left,right):lr.compute_lr0_states();lr.compute_reads_relations();lr.compute_includes_lookback()
        LALR_Analyzer.compute_lookaheads(left);right.compute_lookaheads()
        def result(lr):return ({frozenset(state.kernel):{token:frozenset(values) for token,values in state.lookaheads.items()} for state in lr.lr0_itemsets},
                               {(frozenset(state.kernel),symbol):frozenset(values) for (state,symbol),values in lr.directly_reads.items()})
        self.assertEqual(result(left),result(right))
        left.compute_lalr1_states();right.compute_lalr1_states()

    def test_render_copy_retains_source_tokens_and_include_order(self):
        from browser import Database,TOKEN
        from native_html import prepare
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp);source='$c wff |- X $. $[ part.data $] $( original description $) ax $a |- X $.'
            (root/'main.mm').write_text(source);(root/'part.data').write_text('wx $a wff X $.')
            db=Database(root/'main.mm',root);result=Path(prepare(db,root)).read_text()
            expected=source.replace('$[ part.data $]','wx $a wff X $.')
            actual=[m[0] for m in TOKEN.finditer(result)];wanted=[m[0] for m in TOKEN.finditer(expected)]
            self.assertEqual(actual[:len(wanted)],wanted)
            self.assertEqual((root/'main.mm').read_text(),source)

if __name__=='__main__':unittest.main()
