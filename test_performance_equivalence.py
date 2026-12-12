from pathlib import Path
import sys,tempfile,types,unittest
import unittest.mock
sys.path[:0]=[str(Path(__file__).parent/'web/vendor/lark.whl')]

class PerformanceEquivalence(unittest.TestCase):
    def test_shared_prefix_expansion_preserves_both_syntax_paths(self):
        from browser_lalr import compile_grammar
        from lark.grammar import Rule,NonTerminal,Terminal
        from lark.parsers.lalr_analysis import Shift,Reduce
        start,arg=map(NonTerminal,('start','arg'))
        k,t,u,v,w=map(Terminal,'KTUVW')
        rules=[Rule(origin,body,order=i,alias=name) for i,(origin,body,name) in enumerate([
            (arg,[k],'short'),(arg,[w],'other'),
            (start,[arg,t,u],'wrapped'),(start,[k,t,v],'literal')])]
        metadata={r.alias:((r.alias,),False) for r in rules}
        lr,passes=compile_grammar(rules,metadata,['start'])
        self.assertEqual(passes,1)
        table=lr.parse_table
        def parse(text):
            states=[table.start_states['start']]
            labels=[]
            for token in [*text,'$END']:
                while True:
                    action,value=table.states[states[-1]][token]
                    if action is Shift:
                        states.append(value)
                        break
                    self.assertIs(action,Reduce)
                    labels.extend(metadata[value.alias][0])
                    del states[-len(value.expansion):]
                    states.append(table.states[states[-1]][value.origin.name][1])
                    if states[-1]==table.end_states['start']:
                        self.assertEqual(token,'$END')
                        return sorted(labels)
        self.assertEqual(parse('KTU'),['short','wrapped'])
        self.assertEqual(parse('KTV'),['literal'])
        self.assertEqual(parse('WTU'),['other','wrapped'])
        with self.assertRaises(KeyError):parse('WTV')

    def test_parse_cache_respects_types_and_declaration_order(self):
        from browser import Database
        from definition_audit import Grammar
        source='$c wff class K $. $v ph $. wph $f wff ph $. wk $a wff K $.'
        with tempfile.TemporaryDirectory() as tmp:
            p=Path(tmp)/'main.mm';p.write_text(source);db=Database(p);grammar=Grammar(db)
            for expression,types in [(('wff','K'),{}),(('wff','ph'),{'ph':'wff'})]:
                result=grammar.parse(expression,variable_types=types)
                self.assertEqual(result,grammar.parse_uncached(expression,variable_types=types))
                self.assertIs(result,grammar.parse(expression,variable_types=types))
            with self.assertRaises(ValueError):grammar.parse(('wff','ph'),variable_types={'ph':'class'})
            with self.assertRaises(ValueError):grammar.parse(('wff','K'),before=db.statements['wk'].order)
    def test_precomputed_grammar_filters_preserve_rules_and_parse_results(self):
        from browser import Database
        from definition_audit import Grammar
        import random
        source='$c wff |- ( ) -> K $. $v ph ps $. wph $f wff ph $. wps $f wff ps $. wi $a wff ( ph -> ps ) $. wk $a wff K $.'
        with tempfile.TemporaryDirectory() as tmp:
            p=Path(tmp)/'main.mm';p.write_text(source);db=Database(p);grammar=Grammar(db)
            def reference(before,present,count):
                return [r for r in grammar.rules if db.statements[r[2]].order<before
                        and all(x[1] in present for x in r[1] if x[0]=='T') and len(r[1])<=count]
            rng=random.Random(7)
            for _ in range(100):
                present=set(rng.sample(['(',')','->','K','ph','ps'],rng.randrange(7)))
                before=rng.randrange(12);count=rng.randrange(12)
                self.assertEqual(reference(before,present,count),grammar.eligible_rules(before,present,count))
            for expr in ('wff K','wff ( K -> ph )','wff ( ( ph -> ps ) -> K )'):
                actual=grammar.parse(tuple(expr.split()))
                with unittest.mock.patch.object(grammar,'eligible_rules',reference):
                    self.assertEqual(actual,grammar.parse(tuple(expr.split())))
    def test_batched_evidence_paths_preserve_individual_bfs_and_tie_order(self):
        import random
        from collections import deque
        from certificates import evidence_paths
        def original(ready,row):
            paths={}
            for theorem in row['support_theorems']:
                queue=deque([(row['label'],[row['label']])]);seen=set()
                while queue:
                    label,path=queue.popleft()
                    if label in seen:continue
                    seen.add(label);origin=ready[label]
                    if theorem in origin.get('local_support_theorems',[]):
                        paths[theorem]=path+[theorem];break
                    immediate=origin.get('rhs_definition_dependencies',[])
                    deps=immediate+[d for d in origin['definition_dependencies'] if d not in immediate]
                    queue.extend((d,path+[d]) for d in deps if d in ready and theorem in ready[d]['support_theorems'])
            return paths
        for seed in range(30):
            rng=random.Random(seed);names=['d'+str(i) for i in range(40)];theorems=['t'+str(i) for i in range(20)]
            ready={name:dict(label=name,support_theorems=rng.sample(theorems,15),local_support_theorems=rng.sample(theorems,2),
                definition_dependencies=rng.sample(names,5),rhs_definition_dependencies=rng.sample(names,2)) for name in names}
            for row in ready.values():
                self.assertEqual(original(ready,row),evidence_paths(ready,row))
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
