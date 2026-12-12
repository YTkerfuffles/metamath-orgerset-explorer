"""Certify a grammar by reversible production expansions and strict LALR.

For one occurrence of N in a rule, partition its possible child derivations:
either its root rule is P, or it is one of the other N rules. Inline P in
the first case; use a fresh nonterminal with exactly the other rules in the
second. This is a bijection on derivation trees. It preserves ambiguity,
including when the occurrence is recursive. No conflicting action is chosen
by preference. Acceptance requires a final conflict-free strict LALR table.
"""
from collections import defaultdict
from itertools import product
import gc
import time


def analyzer_class(progress=lambda message:None):
    """Use Lark's LALR algorithm with cached closures and indexed lookbacks.

    LALR uses NULLABLE and its state-specific reads/includes relations; it
    never uses GrammarAnalyzer's generic FIRST/FOLLOW tables. Avoid building
    those unused tables. The remaining operations are the same operations as
    Lark 1.3.1, with indices replacing repeated scans (Lark: MIT, bundled).
    """
    from lark.grammar import Rule,NonTerminal,Terminal
    from lark.parsers.lalr_analysis import LALR_Analyzer
    from lark.parsers.grammar_analysis import LR0ItemSet,RulePtr
    class IndexedLALR(LALR_Analyzer):
        def tick(self,phase,done=None,total=None,force=False,detail=''):
            now=time.monotonic()
            if force or phase!=getattr(self,'_phase',None) or now-getattr(self,'_last_update',0)>=.25:
                self._phase=phase;self._last_update=now
                count='' if done is None else ' · '+format(done,',')+('/'+format(total,',') if total is not None else '')
                progress(phase+count+detail)
        def __init__(self,conf,debug=False,strict=True):
            if not strict:raise ValueError('Grammar checks require strict conflict detection')
            self.debug=debug;self.strict=True;self._closures={}
            roots={start:Rule(NonTerminal('$root_'+start),[NonTerminal(start),Terminal('$END')]) for start in conf.start}
            rules=conf.rules+list(roots.values())
            self.rules_by_origin=defaultdict(list)
            for r in rules:self.rules_by_origin[r.origin].append(r)
            if len(rules)!=len(set(rules)):raise ValueError('Duplicate grammar rules')
            for r in rules:
                if any(not s.is_term and s not in self.rules_by_origin for s in r.expansion):raise ValueError('Undefined grammar category')
            self.start_states={start:self.expand_rule(r.origin) for start,r in roots.items()}
            self.end_states={start:frozenset([RulePtr(r,len(r.expansion))]) for start,r in roots.items()}
            lr0roots={start:Rule(NonTerminal('$root_'+start),[NonTerminal(start)]) for start in conf.start}
            self.lr0_rules_by_origin=defaultdict(list)
            for r in conf.rules+list(lr0roots.values()):self.lr0_rules_by_origin[r.origin].append(r)
            self.lr0_start_states={start:LR0ItemSet([RulePtr(r,0)],self.expand_rule(r.origin,self.lr0_rules_by_origin)) for start,r in lr0roots.items()}
            self.NULLABLE=set();changed=True
            while changed:
                old=len(self.NULLABLE)
                for r in rules:
                    if all(s in self.NULLABLE for s in r.expansion):self.NULLABLE.add(r.origin)
                changed=old!=len(self.NULLABLE)
            self.FIRST={};self.FOLLOW={}
            self.nonterminal_transitions=[]
            self.directly_reads=defaultdict(set);self.reads=defaultdict(set)
            self.includes=defaultdict(set);self.lookback=defaultdict(set)
        def expand_rule(self,source_rule,rules_by_origin=None):
            actual=self.rules_by_origin if rules_by_origin is None else rules_by_origin
            key=(id(actual),source_rule)
            if key not in self._closures:self._closures[key]=super().expand_rule(source_rule,actual)
            return self._closures[key]
        def compute_lr0_states(self):
            # Lark's state construction, with counters at completed states.
            from lark.utils import classify_bool,classify,bfs,fzset
            self.lr0_itemsets=set();cache={}
            def step(state):
                _,unsat=classify_bool(state.closure,lambda rp:rp.is_satisfied)
                for sym,rps in classify(unsat,lambda rp:rp.next).items():
                    kernel=fzset({rp.advance(sym) for rp in rps})
                    new_state=cache.get(kernel)
                    if new_state is None:
                        closure=set(kernel)
                        pending={rp.next for rp in kernel if not rp.is_satisfied and not rp.next.is_term}
                        for symbol in pending:
                            closure|=self.expand_rule(symbol,self.lr0_rules_by_origin)
                        new_state=LR0ItemSet(kernel,closure);cache[kernel]=new_state
                    state.transitions[sym]=new_state
                    yield new_state
                self.lr0_itemsets.add(state)
                self.tick('Constructing grammar states',len(self.lr0_itemsets),detail=' processed; '+format(len(cache),',')+' discovered (total still growing)')
            for _ in bfs(self.lr0_start_states.values(),step):pass
            self.tick('Grammar states constructed',len(self.lr0_itemsets),force=True)
        def compute_includes_lookback(self):
            completed={};by_origin={}
            nullable_suffix={}
            total=len(self.lr0_itemsets)
            for index,state in enumerate(self.lr0_itemsets,1):
                # The same completed item can occur in thousands of lookbacks.
                # Share its immutable pair across the sets that refer to it.
                completed[state]={rp.rule:(state,rp.rule) for rp in state.closure if rp.is_satisfied}
                grouped=defaultdict(list)
                for rp in state.closure:
                    grouped[rp.rule.origin].append(rp)
                    rule=rp.rule
                    if rule not in nullable_suffix:
                        suffix=[True]*(len(rule.expansion)+1)
                        for i in range(len(rule.expansion)-1,-1,-1):
                            suffix[i]=suffix[i+1] and rule.expansion[i] in self.NULLABLE
                        nullable_suffix[rule]=suffix
                by_origin[state]=grouped
                self.tick('Indexing grammar states',index,total)
            total=len(self.nonterminal_transitions)
            for index,nt in enumerate(self.nonterminal_transitions,1):
                state,nonterminal=nt;includes=[];lookback=self.lookback[nt]
                for rp in by_origin[state].get(nonterminal,()):
                    state2=state
                    for i in range(rp.index,len(rp.rule.expansion)):
                        symbol=rp.rule.expansion[i];nt2=(state2,symbol);state2=state2.transitions[symbol]
                        if nt2 in self.reads and nullable_suffix[rp.rule][i+1]:includes.append(nt2)
                    if rp.index==0 and rp.rule in completed[state2]:lookback.add(completed[state2][rp.rule])
                for nt2 in includes:self.includes[nt2].add(nt)
                self.tick('Computing grammar lookbacks',index,total)
            self.tick('Grammar lookbacks complete',total,total,force=True)
        def compute_reads_relations(self):
            from lark.grammar import Terminal
            for root in self.lr0_start_states.values():
                for rp in root.kernel:self.directly_reads[root,rp.next]={Terminal('$END')}
            heads={state:{rp.next for rp in state.closure if not rp.is_satisfied} for state in self.lr0_itemsets}
            total=len(self.lr0_itemsets)
            for index,state in enumerate(self.lr0_itemsets,1):
                for symbol in heads[state]:
                    if symbol not in self.lr0_rules_by_origin:continue
                    nt=(state,symbol);self.nonterminal_transitions.append(nt)
                    after=state.transitions[symbol]
                    self.directly_reads[nt].update(h for h in heads[after] if h not in self.lr0_rules_by_origin)
                    self.reads[nt].update((after,h) for h in heads[after] if h in self.NULLABLE)
                self.tick('Computing grammar read relations',index,total)
        def compute_lookaheads(self):
            from lark.parsers.lalr_analysis import digraph
            owner=self
            # A bijection from terminals to bits makes union an integer OR.
            # Mutable holders preserve digraph's set sharing across SCCs.
            symbols=list({symbol for values in self.directly_reads.values() for symbol in values})
            bits={symbol:1<<index for index,symbol in enumerate(symbols)}
            decoded={}
            def decode(value):
                if value not in decoded:
                    result=[];remaining=value
                    while remaining:
                        bit=remaining&-remaining;result.append(symbols[bit.bit_length()-1]);remaining^=bit
                    decoded[value]=tuple(result)
                return decoded[value]
            class BitSet:
                def __init__(self,values):self.value=sum(bits[symbol] for symbol in values)
                def update(self,other):self.value|=other.value
                def __len__(self):return self.value.bit_count()
                def __iter__(self):return iter(decode(self.value))
            holders={};originals={};seeds={}
            if len(symbols)<64:
                seeds=self.directly_reads
            else:
                for nt in self.nonterminal_transitions:
                    values=self.directly_reads[nt];identity=id(values)
                    if identity not in holders:
                        holders[identity]=BitSet(values);originals[identity]=values
                    seeds[nt]=holders[identity]
            def propagate(phase,relations,seeds):
                nodes=self.nonterminal_transitions
                total_edges=sum(len(relations.get(node,())) for node in nodes)
                counts=[0,0]
                class ReportingRelations:
                    def __getitem__(self,node):
                        # Keep Lark's graph traversal and set propagation intact.
                        for neighbour in relations[node]:
                            counts[1]+=1
                            if counts[1]%256==0:
                                owner.tick(phase,counts[0],len(nodes),detail=' nodes scanned; '+format(counts[1],',')+'/'+format(total_edges,',')+' edges visited')
                            yield neighbour
                        counts[0]+=1
                        if counts[0]%256==0:
                            owner.tick(phase,counts[0],len(nodes),detail=' nodes scanned; '+format(counts[1],',')+'/'+format(total_edges,',')+' edges visited')
                self.tick(phase,0,len(nodes),force=True)
                result=digraph(nodes,ReportingRelations(),seeds)
                self.tick(phase,len(nodes),len(nodes),force=True,detail=' nodes scanned; '+format(counts[1],',')+'/'+format(total_edges,',')+' edges visited')
                return result
            read_sets=propagate('Propagating read sets',self.reads,seeds)
            follow_sets=propagate('Propagating follow sets',self.includes,read_sets)
            # Different graph nodes often assign the same follow set to the
            # same reduction. Union their masks once before emitting actions.
            combined={};mask_cache={}
            total=sum(len(lookbacks) for lookbacks in self.lookback.values());done=0
            self.tick('Combining reduction lookaheads',0,total,force=True)
            for nt,lookbacks in self.lookback.items():
                values=follow_sets[nt]
                if isinstance(values,BitSet):mask=values.value
                else:
                    identity=id(values)
                    if identity not in mask_cache:mask_cache[identity]=sum(bits[symbol] for symbol in values)
                    mask=mask_cache[identity]
                for state,rule in lookbacks:
                    key=(state,rule);combined[key]=combined.get(key,0)|mask
                    done+=1
                    if done%256==0:self.tick('Combining reduction lookaheads',done,total)
            total=sum(mask.bit_count() for mask in combined.values());done=0
            self.tick('Assigning reduction lookaheads',0,total,force=True)
            while combined:
                (state,rule),mask=combined.popitem()
                # Most tokens in a state have the same single reduction. Keep
                # all competing rules on overlaps without mutating shared sets.
                one=frozenset((rule,))
                actions=state.lookaheads
                for symbol in decode(mask):
                    existing=actions.get(symbol)
                    actions[symbol]=one if existing is None else existing | one
                done+=mask.bit_count();self.tick('Assigning reduction lookaheads',done,total)
            self.tick('Assigning reduction lookaheads',done,total,force=True)
            # Preserve the original analyzer's observable seed sets as well.
            for identity,values in originals.items():
                values.clear();values.update(holders[identity])
    return IndexedLALR


def _expansion_targets(lr,conflicts,selected):
    # Only the selected production's symbols are followed backwards. Keep
    # state references local so they cannot retain a discarded grammar pass.
    reverse={symbol:defaultdict(set) for symbol in selected.expansion}
    for state in lr.lr0_itemsets:
        for symbol in reverse:
            goal=state.transitions.get(symbol)
            if goal is not None:reverse[symbol][goal].add(state)
    targets=defaultdict(set)
    for r,token,state in conflicts:
        if r!=selected:continue
        back={state}
        for symbol in reversed(r.expansion):
            back={previous for goal in back for previous in reverse[symbol].get(goal,())}
        for previous in back:
            after=previous.transitions.get(r.origin)
            if after is None or token not in after.transitions:continue
            for item in previous.closure:
                if not item.is_satisfied and item.next==r.origin:targets[item.rule].add(item.index)
    return targets


def compile_grammar(rules,metadata,starts,progress=lambda message:None):
    from lark.grammar import Rule,NonTerminal
    from lark.common import ParserConf
    aliases=len(metadata);partitions={}
    for iteration in range(32):
        if len(rules)>30000:raise ValueError('Grammar expansion limit reached; no unambiguity certificate')
        shapes=set()
        for r in rules:
            shape=(r.origin,tuple(r.expansion))
            if shape in shapes:raise ValueError('Competing syntax derivations with the same production')
            shapes.add(shape)
        progress('Grammar pass '+str(iteration+1)+' ('+format(len(rules),',')+' rules; further passes may be needed)…')
        pass_progress=lambda message:progress('Grammar pass '+str(iteration+1)+' | '+message)
        LALR_Analyzer=analyzer_class(pass_progress)
        lr=LALR_Analyzer(ParserConf(rules,{},starts),strict=True)
        lr.compute_lr0_states()
        lr.compute_reads_relations()
        lr.compute_includes_lookback()
        pass_progress('Propagating grammar lookaheads ('+format(len(lr.nonterminal_transitions),',')+' transitions)…')
        lr.compute_lookaheads()
        # Lark's final strict table only needs transitions and lookaheads.
        # Release the propagation graph before constructing the action table.
        lr.lookback.clear()
        lr.directly_reads.clear()
        lr.reads.clear()
        lr.includes.clear()
        gc.collect()
        conflicts=[]
        for state in lr.lr0_itemsets:
            for token,reductions in state.lookaheads.items():
                if len(reductions)>1:raise ValueError('Competing syntax reductions; grammar unambiguity not established')
                if reductions and token in state.transitions:
                    conflicts.append((next(iter(reductions)),token,state))
        if not conflicts:
            pass_progress('Checking final grammar actions ('+format(len(lr.lr0_itemsets),',')+' states)…')
            lr.compute_lalr1_states()
            progress('Strict grammar certificate complete ('+format(len(lr.parse_table.states),',')+' states).')
            return lr,iteration
        # Resolve one whole family of conflicts by a grammar equivalence,
        # rather than changing a parser's shift/reduce preference.
        selected=min((r for r,_,_ in conflicts),key=lambda r:(r.order,r.alias or ''))
        progress('Expanding grammar for the next pass ('+format(len(conflicts),',')+' conflicts to separate)…')
        targets=_expansion_targets(lr,conflicts,selected)
        del lr,conflicts,state
        gc.collect()
        if not targets:raise ValueError('Grammar needs an unambiguity certificate beyond the checked expansions')
        key=(selected.origin,selected.alias,tuple(selected.expansion))
        if key in partitions:
            rest=partitions[key];extra=[]
        else:
            other=[r for r in rules if r.origin==selected.origin and r!=selected]
            rest=NonTerminal('partition_'+str(len(partitions))) if other else None
            extra=[Rule(rest,list(r.expansion),order=r.order,alias=r.alias) for r in other]
            partitions[key]=rest
        new=[]
        for r in rules:
            if r not in targets:new.append(r);continue
            positions=sorted(targets[r]);choices=[(False,True) if rest is not None else (True,) for _ in positions]
            for chosen in product(*choices):
                picks=dict(zip(positions,chosen));expansion=[];labels,nonlinear=metadata[r.alias]
                labels=tuple(labels)
                for pos,symbol in enumerate(r.expansion):
                    if pos not in picks:expansion.append(symbol)
                    elif not picks[pos]:expansion.append(rest)
                    else:
                        expansion.extend(selected.expansion)
                        child_labels,child_nonlinear=metadata[selected.alias]
                        labels+=tuple(child_labels);nonlinear|=child_nonlinear
                alias='expanded_'+str(aliases);aliases+=1
                metadata[alias]=(labels,nonlinear)
                new.append(Rule(r.origin,expansion,order=r.order,alias=alias))
        rules=new+extra
    raise ValueError('Grammar expansion limit reached; no unambiguity certificate')
