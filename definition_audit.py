"""Syntactic definition and binding audit; no third party dependencies."""
from __future__ import annotations
from dataclasses import dataclass
from collections import defaultdict,OrderedDict
from functools import lru_cache
from itertools import combinations
import json
import argparse
from browser import Database
from definition_usage import references

TYPES = {'setvar', 'class', 'wff'}
FOUNDATION = {'df-bi', 'df-clab', 'df-cleq', 'df-clel'}
FOUNDATION_FORMS = (
    '|- -. ( ( ( ph <-> ps ) -> -. ( ( ph -> ps ) -> -. ( ps -> ph ) ) ) -> -. ( -. ( ( ph -> ps ) -> -. ( ps -> ph ) ) -> ( ph <-> ps ) ) )',
    '|- ( x e. { y | ph } <-> [ x / y ] ph )',
    '|- ( A = B <-> A. x ( x e. A <-> x e. B ) )',
    '|- ( A e. B <-> E. x ( x = A /\\ x e. B ) )',
)
FOUNDATION_ROLES = ('wb', 'cab', 'wceq', 'wcel')
PRIMITIVE_SYNTAX = {
    'wn': 'wff -. ph', 'wi': 'wff ( ph -> ps )', 'wb': 'wff ( ph <-> ps )',
    'cv': 'class x', 'wceq': 'wff A = B', 'wcel': 'wff A e. B',
    'wal': 'wff A. x ph', 'cab': 'class { x | ph }',
}

@dataclass(frozen=True)
class Tree:
    label: str
    args: tuple = ()
    variable: str = ''
    typ: str = ''

class Grammar:
    def __init__(self, db):
        self.db = db
        self.rules = []
        self.floats = {}
        for s in db.statements.values():
            if s.kind == '$f':
                self.floats[s.expression[1]] = s.expression[0]
            elif s.kind == '$a' and s.expression[0] in TYPES:
                vs = {db.statements[h].expression[1]: db.statements[h].expression[0]
                      for h in s.hypotheses if db.statements[h].kind == '$f'}
                if any(db.statements[h].kind == '$e' for h in s.hypotheses):
                    continue
                rhs = tuple(('N', vs[t], t) if t in vs else ('T', t, '') for t in s.expression[1:])
                self.rules.append((s.expression[0], rhs, s.label))
        self.variables = set(self.floats)
        self.parse_cache=OrderedDict()
        self.rule_filters=[(db.statements[label].order,len(rhs),frozenset(x[1] for x in rhs if x[0]=='T'),rule)
                           for rule in self.rules for _,rhs,label in (rule,)]

    def eligible_rules(self,before,present,count):
        # Grammar is immutable. Precompute each rule's literal requirements once,
        # rather than walking every RHS for every concrete certificate step.
        return [rule for order,length,literals,rule in self.rule_filters
                if order<before and literals<=present and length<=count]

    def parse(self, expression, before=10**12, variable_types=None):
        expression=tuple(expression);present=set(expression[1:])
        types=self.floats if variable_types is None else variable_types
        context=tuple((v,t) for v,t in types.items() if v in present)
        key=(expression,before,context)
        if key in self.parse_cache:
            self.parse_cache.move_to_end(key)
            return self.parse_cache[key]
        result=self.parse_uncached(expression,before,dict(context))
        self.parse_cache[key]=result
        if len(self.parse_cache)>8192:self.parse_cache.popitem(last=False)
        return result

    def parse_uncached(self, expression, before=10**12, variable_types=None):
        typ, *tokens = expression
        if typ == '|-': typ = 'wff'
        tokens = tuple(tokens)
        present = set(tokens)
        rules = [(None, (('N', typ, '_'),), '')]
        variable_types = self.floats if variable_types is None else variable_types
        rules += [(t, (('T', v, ''),), '@' + v) for v, t in variable_types.items() if v in present]
        rules += self.eligible_rules(before,present,len(tokens))
        by_type = defaultdict(list)
        for i, r in enumerate(rules[1:], 1): by_type[r[0]].append(i)
        chart = [dict() for _ in range(len(tokens) + 1)]
        queues = [[] for _ in chart]
        def add(p, state, bindings):
            if state not in chart[p]:
                chart[p][state] = bindings
                queues[p].append(state)
        add(0, (0, 0, 0), {})
        for p, queue in enumerate(queues):
            for i, dot, start in queue:
                lhs, rhs, label = rules[i]
                bindings = chart[p][i, dot, start]
                if dot == len(rhs):
                    if i == 0:
                        if p == len(tokens): return bindings['_']
                        continue
                    child = Tree('', variable=label[1:], typ=lhs) if label.startswith('@') else Tree(label, tuple(bindings.items()), typ=lhs)
                    for state, bound in list(chart[start].items()):
                        pi, pd, ps = state
                        pr = rules[pi][1]
                        if pd < len(pr) and pr[pd][:2] == ('N', lhs):
                            key = pr[pd][2]
                            if key in bound and bound[key] != child: continue
                            add(p, (pi, pd + 1, ps), dict(bound, **{key: child}))
                elif rhs[dot][0] == 'N':
                    for pred in by_type[rhs[dot][1]]: add(p, (pred, 0, p), {})
                elif p < len(tokens) and rhs[dot][1] == tokens[p]:
                    add(p + 1, (i, dot + 1, start), bindings)
        raise ValueError('No syntax parse: ' + ' '.join(expression))

def leaves(tree):
    if tree.variable: return {tree.variable}
    return set().union(*(leaves(t) for _, t in tree.args)) if tree.args else set()

def constructors(tree):
    return ({tree.label} | set().union(*(constructors(t) for _, t in tree.args))) if not tree.variable else set()

class Audit:
    def __init__(self, db):
        self.db, self.g = db, Grammar(db)
        self.signatures = {}
        self.rows = []
        self.bindings = []
        self.evidence = {}
        self.definition_evidence = {}
        self.witness_evidence = set()
        self.justification_matches = {}
        self._executed_dependencies = {}
        self.global_issues = []
        for statement in db.statements.values():
            if statement.kind not in {'$f','$e','$a','$p'}:continue
            allowed=TYPES if statement.kind=='$f' else TYPES|{'|-'}
            if statement.expression[0] not in allowed:
                self.global_issues.append('Unsupported typecode outside the three-sort criterion: '+statement.label+' ('+statement.expression[0]+')')
            elif any(v==statement.expression[0] for v,_ in statement.expression_types):
                self.global_issues.append('Typecode must be a constant: '+statement.label)
        self.trees = {}
        self.definition_labels = {s.label for s in db.assertions if s.kind=='$a' and s.expression[0]=='|-' and not s.label.startswith('ax-')}
        self.nonset_dv_axioms = {}
        expected_types = {'ph':'wff','ps':'wff','x':'setvar','A':'class','B':'class'}
        self.roles = {}
        self.role_labels = {}
        primitive_candidates=defaultdict(list)
        for s in db.assertions:
            if s.kind=='$a' and s.expression[0] in TYPES and not s.disjoint and not self.essential(s):
                primitive_candidates[self.normal(s.expression,self.types(s))].append(s)
        for role,expr in PRIMITIVE_SYNTAX.items():
            candidates=primitive_candidates[self.normal(tuple(expr.split()),expected_types)]
            if len(candidates)>1:
                self.global_issues.append('Ambiguous syntax constructor for '+role)
            elif candidates:
                label=candidates[0].label
                self.roles[label]=role;self.role_labels[role]=label
        ftypes=dict(expected_types,y='setvar')
        forms={self.normal(tuple(expr.split()),ftypes):role for expr,role in zip(FOUNDATION_FORMS,FOUNDATION_ROLES)}
        self.foundation_constructors={s.label:self.role_labels.get(forms[form]) for s in db.assertions
                                      if s.label in self.definition_labels
                                      and (form:=self.normal(s.expression,self.types(s))) in forms}
        self.foundation_labels=set(self.foundation_constructors)
        self.normal_theorems = defaultdict(list)
        # Conservative default for a primitive: every argument may be free.
        # Definitions refine this only after their own check succeeds.
        for _,_,label in self.g.rules:
            self.signatures[label] = [(v, frozenset()) for v in self.types(db.statements[label])]
        for s in db.assertions:
            if s.kind == '$p' and s.expression[0] == '|-' and not self.essential(s):
                self.normal_theorems[self.normal(s.expression, self.types(s))].append(s)
        # Each signature entry (argument, binders) describes an occurrence
        # of that argument in a primitive expansion. Binder slots themselves
        # are not free occurrences.
        for role in ('wn', 'wi', 'wb', 'cv', 'wceq', 'wcel'):
            label=self.role_labels.get(role)
            if label:
                self.signatures[label] = [(v, frozenset()) for v in self.types(db.statements[label])]
        for role in ('wal', 'cab'):
            label=self.role_labels.get(role)
            if label:
                ts = self.types(db.statements[label])
                binder = next(v for v,t in ts.items() if t == 'setvar')
                body = next(v for v,t in ts.items() if t == 'wff')
                self.signatures[label] = [(body, frozenset({binder}))]
        for s in db.assertions:
            if s.kind!='$a' and s.expression[0]!='setvar':continue
            ts = self.types(s)
            if s.kind=='$a' and s.expression[0] in TYPES and (s.disjoint or self.essential(s)):
                self.global_issues.append('Syntax formation rule has essential hypotheses or DV requirements: '+s.label)
            if s.expression[0]=='setvar' and (len(s.expression)!=2 or ts.get(s.expression[1])!='setvar'):
                self.global_issues.append('The setvar sort has a non-variable expression: '+s.label)
            if s.kind == '$a':
                for a,b in s.disjoint:
                    if ts[a] != 'setvar' and ts[b] != 'setvar':
                        self.global_issues.append(s.label + ': $d ' + a + ' ' + b + ' has no setvar endpoint')
                        self.nonset_dv_axioms.setdefault(s.label, []).append((a,b))

    def types(self, s):
        return {self.db.statements[h].expression[1]: self.db.statements[h].expression[0]
                for h in s.hypotheses if self.db.statements[h].kind == '$f'}

    def essential(self,s):
        return any(self.db.statements[h].kind == '$e' for h in s.hypotheses)

    @staticmethod
    def normal(expr, ts):
        names = {}
        result = []
        for t in expr:
            if t in ts:
                if t not in names: names[t] = (ts[t], len(names))
                result.append(names[t])
            else: result.append(t)
        return tuple(result)

    def signature(self, tree, bound=frozenset()):
        if tree.variable: return [(tree.variable, bound)]
        if tree.label not in self.signatures: raise ValueError('Unknown binding behavior: ' + tree.label)
        args = dict(tree.args)
        out = []
        for arg, binders in self.signatures[tree.label]:
            names = set(bound)
            for b in binders:
                value = args[b]
                if not value.variable or value.typ != 'setvar': raise ValueError('Nonvariable binder')
                names.add(value.variable)
            out.extend(self.signature(args[arg], frozenset(names)))
        return list(dict.fromkeys(out))

    def executed_dependencies(self, statement):
        """Executed assertion references, including any illegal forward use.

        Statement.dependencies lists the whole compressed header and excludes
        assertions declared later. Both decisions would change a scope check.
        """
        if statement.kind!='$p':return ()
        if statement.label not in self._executed_dependencies:
            names=references(statement,self.db.statements.keys())
            self._executed_dependencies[statement.label]=tuple(sorted(
                name for name in names if self.db.statements[name].kind in {'$a','$p'}))
        return self._executed_dependencies[statement.label]

    def justification(self, s, rhs, dummies, ts, relation):
        occupied=set(rhs)|set(ts);renaming={}
        for v in sorted(dummies):
            fresh='__fresh_'+v
            while fresh in occupied:fresh+='_' 
            occupied.add(fresh);renaming[v]=fresh
        target = ('|-',) + ((('(',) + rhs + ('<->',) + tuple(renaming.get(t,t) for t in rhs) + (')',)) if relation == 'wb'
                            else rhs + ('=',) + tuple(renaming.get(t,t) for t in rhs))
        newtypes = dict(ts, **{renaming[v]: ts[v] for v in dummies})
        for candidate in self.normal_theorems.get(self.normal(target, newtypes), []):
            if candidate.order >= s.order: continue
            cts = self.types(candidate)
            unsupported = [(a,b) for a,b in candidate.disjoint if cts[a] != 'setvar' and cts[b] != 'setvar']
            if unsupported:
                self.rejected.append(candidate.label + ' requires $d ' + ', '.join(a+' '+b for a,b in unsupported) + ' without a setvar endpoint')
                continue
            mapping = {}
            for a,b in zip(candidate.expression, target):
                if a in cts: mapping[a] = b
            params = set(ts) - set(dummies)
            extra = [(mapping[a],mapping[b]) for a,b in candidate.disjoint if mapping[a] in params and mapping[b] in params]
            if extra:
                self.rejected.append(candidate.label + ' requires extra parameter $d ' + ', '.join(a + ' ' + b for a,b in extra))
                continue
            # The certificate kernel checks inferred definition interfaces too.
            pending, seen = [candidate.label], set()
            safe = True
            while pending:
                lab = pending.pop()
                if lab in seen: continue
                seen.add(lab)
                rule = self.db.statements[lab]
                if rule.order >= s.order or '?' in rule.proof:
                    safe = False; break
                if rule.kind == '$a' and rule.expression[0] in TYPES and rule.label == self.current_constructor:
                    safe = False; break
                dependencies=self.executed_dependencies(rule)
                if any(self.db.statements[dep].order>=rule.order for dep in dependencies):
                    safe=False;break
                pending.extend(dependencies)
            if safe:
                if not hasattr(self,'justification_matches'):self.justification_matches={}
                roles={}
                for actual,formal in mapping.items():
                    original=next((v for v,fresh in renaming.items() if fresh==formal),None)
                    roles[actual]={'role':'fresh copy' if original else 'dummy' if formal in dummies else 'parameter',
                                   'definition_variable':original or formal,'type':cts[actual]}
                self.justification_matches[s.label]=dict(theorem=candidate.label,variable_roles=roles,
                    checked_conditions=['Exact typed dummy-renaming pattern','No essential hypotheses',
                        'No parameter-pair DV requirements','Every DV pair has a setvar endpoint','The theorem and every proof dependency precede the definition'])
                self.witness_evidence = set().union(*(self.definition_evidence.get(lab,set()) for lab in seen))
                return candidate.label
        return None

    @staticmethod
    def flat_parameters(lhs):
        if not lhs.label:raise ValueError('Left side is not a syntax constructor')
        parameters=[arg.variable for _,arg in lhs.args]
        if '' in parameters:raise ValueError('Left side is not a flat constructor application')
        if len(set(parameters))!=len(parameters):raise ValueError('Repeated parameter on left side')
        return parameters

    def ax_equations(self):
        """Find definition-shaped base axioms without changing their status."""
        equations={}
        for s in self.db.assertions:
            if s.kind!='$a' or s.expression[0]!='|-' or not s.label.startswith('ax-'):continue
            try:
                tree=self.g.parse(s.expression,s.order,self.types(s))
                if self.roles.get(tree.label) not in {'wb','wceq'}:continue
                lhs,rhs=(child for _,child in tree.args)
                self.flat_parameters(lhs)
            except ValueError:continue
            if lhs.label not in constructors(rhs):equations[s.label]=lhs.label
        return equations

    def conflicting_definitions(self):
        """Group different defining equations for the same syntax constructor."""
        equations=defaultdict(dict)
        for statement in self.db.assertions:
            name=statement.label
            if name not in self.definition_labels:continue
            types=self.types(statement)
            if name in self.foundation_labels:
                constructor=self.foundation_constructors[name]
            else:
                try:tree=self.g.parse(statement.expression,statement.order,types)
                except ValueError:continue  # The ordinary audit reports this parse failure.
                if self.roles.get(tree.label) not in {'wb','wceq'}:continue
                lhs,rhs=(child for _,child in tree.args)
                try:self.flat_parameters(lhs)
                except ValueError:continue
                constructor=lhs.label
            if constructor:
                equations[constructor][name]=self.normal(statement.expression,types)
        return {constructor:tuple(rows) for constructor,rows in equations.items() if len(set(rows.values()))>1}

    def index_axioms(self):
        """Index previous conclusions and essential hypotheses in source order."""
        self.axiom_expressions=[]
        self.axioms_by_token=defaultdict(list)
        for s in self.db.assertions:
            if s.kind!='$a':continue
            for item in (s,*(self.db.statements[h] for h in s.hypotheses)):
                if item.kind=='$f' or item.expression[0] not in TYPES|{'|-'}:continue
                tokens=frozenset(item.expression)
                entry=(s,item.expression,tokens)
                self.axiom_expressions.append(entry)
                for token in tokens:self.axioms_by_token[token].append(entry)

    def check_freshness(self,syntax,before):
        # Every occurrence contains every literal of the constructor. Starting
        # with the rarest one skips unrelated axioms without skipping shared
        # notation. A conversion with no literals needs the full index.
        literals=set(syntax.expression[1:])-self.types(syntax).keys()
        candidates=min((self.axioms_by_token[t] for t in literals),key=len,default=self.axiom_expressions)
        for old,expr,tokens in candidates:
            if old.order>=before:break
            if old.label==syntax.label or not literals<=tokens:continue
            try:oldtree=self.g.parse(expr,old.order+1,self.types(old))
            except ValueError:raise ValueError('Cannot establish freshness in '+old.label)
            if syntax.label in constructors(oldtree):
                raise ValueError('Earlier axiom uses constructor: '+old.label)

    def run(self):
        logical_axioms = [s for s in self.db.assertions if s.kind == '$a' and s.expression[0] == '|-']
        self.index_axioms()
        conflicts=self.conflicting_definitions()
        conflict_for={name:(constructor,names) for constructor,names in conflicts.items() for name in names}
        for s in logical_axioms:
            # ax-* are separately exposed assumptions. Every other logical
            # axiom is a candidate, including the regression's zz-df-foo.
            if s.label.startswith('ax-'): continue
            row = dict(label=s.label, status='exception', reason='', justification=None, justifications=[], constructor=None)
            self.rows.append(row)
            self.rejected = []
            try:
                if s.label in conflict_for:
                    constructor,names=conflict_for[s.label]
                    row['constructor']=constructor
                    raise ValueError('Conflicting definitions of '+constructor+': '+', '.join(n for n in names if n!=s.label))
                if s.label in self.foundation_labels: raise ValueError('Elementary foundation; requires separate justification')
                tree = self.g.parse(s.expression, s.order, self.types(s))
                if self.roles.get(tree.label) not in {'wb','wceq'}: raise ValueError('Definition root is not biconditional or equality')
                # child ordering follows grammar token order, not $f order.
                lhs,rhs=(child for _,child in tree.args)
                params=self.flat_parameters(lhs)
                syntax = self.db.statements.get(lhs.label)
                if syntax is None or syntax.kind != '$a': raise ValueError('Left side is not a syntax constructor')
                if syntax.disjoint or self.essential(syntax): raise ValueError('Syntax constructor has hypotheses or DV restrictions')
                if any(syntax.expression[1:].count(v) != 1 for v in self.types(syntax)):
                    raise ValueError('Syntax constructor is not linear in its parameters')
                # An equation about a particular instance is still an assumption
                # when cited, but cannot define every application of its head.
                self.trees[s.label] = tree
                row['constructor'] = lhs.label
                self.current_constructor = lhs.label
                if lhs.label==tree.label:raise ValueError('Defining relation is the new constructor')
                ts = {v:t for v,t in self.types(s).items() if v in leaves(tree)}
                dummies = leaves(rhs) - set(params)
                dv = {frozenset(p) for p in s.disjoint}
                if any(a in params and b in params for a,b in s.disjoint): raise ValueError('Definition restricts parameter pairs with $d')
                if s.label in self.nonset_dv_axioms:
                    raise ValueError('Definition has a DV pair without a setvar endpoint: ' + ', '.join(a+' '+b for a,b in self.nonset_dv_axioms[s.label]))
                for d in dummies:
                    for v in set(ts) - {d}:
                        if frozenset({d,v}) not in dv: raise ValueError('Missing dummy separation: $d ' + d + ' ' + v)
                if lhs.label in constructors(rhs): raise ValueError('Recursive definiens')
                self.check_freshness(syntax,s.order)
                # Recover the literal RHS from the expression using the syntax tree.
                rhs_tokens = self.render(rhs)
                self.witness_evidence = set()
                witness = self.justification(s, rhs_tokens, dummies, ts, self.roles[tree.label]) if dummies else None
                evidence = ({witness} | self.witness_evidence) if witness else set()
                for c in constructors(rhs):
                    if self.types(self.db.statements[c]):
                        evidence.update(self.evidence.get(c, set()))
                row['justifications'] = sorted(evidence, key=lambda x:self.db.statements[x].order)
                sig = self.signature(rhs)
                bad = [d for d in dummies if ts[d] != 'setvar' or any(v == d and d not in bound for v,bound in sig)]
                if bad and not witness: raise ValueError('Dummy independence needs an admissible old theorem: ' + ', '.join(sorted(bad)))
                # Export only parameter occurrences: fresh dummies cannot contain input variables.
                pmap = {t.variable: key for key,t in lhs.args}
                self.signatures[lhs.label] = list(dict.fromkeys((pmap[v], frozenset(pmap[b] for b in bound if b in pmap))
                                                              for v,bound in sig if v in pmap))
                self.evidence[lhs.label] = evidence
                self.definition_evidence[s.label] = evidence
                row.update(status='justified' if witness else 'satisfied', reason='Matching theorem with no parameter-pair $d restrictions' if witness else 'Flat fresh definition; dummies are syntactically bound' if dummies else 'Flat fresh definition; no dummies', justification=witness)
            except (ValueError, StopIteration) as e:
                row['reason'] = str(e) + ('; rejected: ' + '; '.join(self.rejected) if self.rejected else '')
            row['rejected_justifications'] = self.rejected
        for row in self.rows:
            if row['constructor']:
                row['syntax'] = ' '.join(self.db.statements[row['constructor']].expression[1:])
            row['expression'] = ' '.join(self.db.statements[row['label']].expression)
        for label, sig in self.signatures.items():
            s = self.db.statements[label]
            ts = self.types(s)
            for v,t in ts.items():
                if t != 'setvar': continue
                for arg in ts:
                    if arg == v: continue
                    occurrences = [bound for a,bound in sig if a == arg]
                    if any(v in b for b in occurrences):
                        self.bindings.append(dict(constructor=label, binder=v, argument=arg,
                                                  scope='all' if all(v in b for b in occurrences) else 'partial',
                                                  justifications=sorted(self.evidence.get(label,set()), key=lambda x:self.db.statements[x].order),
                                                  syntax=' '.join(s.expression[1:])))
        base_axioms = [s.label for s in logical_axioms if s.label.startswith('ax-')]
        return dict(version=1, definitions=self.rows, bindings=self.bindings, definition_conflicts=conflicts,
                    global_issues=self.global_issues, foundational_exceptions=sorted(self.foundation_labels),
                    base_axioms=base_axioms,
                    counts={status:sum(r['status']==status for r in self.rows) for status in ('satisfied','justified','exception')})

    def render(self, tree):
        if tree.variable: return (tree.variable,)
        s = self.db.statements[tree.label]
        sub = {v:self.render(t) for v,t in tree.args}
        return tuple(y for x in s.expression[1:] for y in sub.get(x,(x,)))

if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('database')
    ap.add_argument('--output')
    args = ap.parse_args()
    import tempfile
    from pathlib import Path
    from verification import snapshot,verify_source,unchanged,gate
    from certificates import certify
    original=Path(args.database).resolve()
    with tempfile.TemporaryDirectory(prefix='metamath-audit-') as temp:
        source,sources=snapshot(original,original.parent,Path(temp))
        verified=verify_source(source,Path(temp),Path(__file__).parent/'tools')
        audit=Audit(Database(source))
        result=certify(audit,audit.run())
        result.update(verified,sources=sources)
        if not unchanged(sources,original.parent):
            result['global_issues'].append('Source changed during verification')
        result=gate(result)
    payload = json.dumps(result, indent=2)
    if args.output:
        from pathlib import Path
        Path(args.output).write_text(payload, encoding='utf-8')
    else: print(payload)
