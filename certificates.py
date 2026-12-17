"""Proof-backed, database-local certificates for definition elimination.

No theorem name is trusted. Contracts are matched against actual assertions,
essential hypotheses and mandatory DV pairs. Their definition dependencies
must already have certificates; fixed-point construction cannot admit cycles.
"""
from collections import defaultdict
from dataclasses import dataclass
from itertools import permutations, combinations

from definition_audit import Tree, constructors, leaves


def relation(left, right, typ):
    if typ not in ('wff','class'):
        raise Missing('No identity relation supplied for sort '+typ,(typ,))
    return ('(',)+left+('<->',)+right+(')',) if typ=='wff' else left+('=',)+right

def implies(left,right):
    return ('(',)+left+('->',)+right+(')',)

def formula(tokens): return ('|-',)+tokens


@dataclass
class Missing(Exception):
    reason: str
    obligations: tuple=()
    def __str__(self): return self.reason

@dataclass(frozen=True,order=True)
class Symbol:
    """A contract metavariable, distinct from every database token."""
    name: str

class Use(set):
    def __init__(self,label,premises,record=None):
        super().__init__([label]);self.premises=tuple(premises);self.record=record


SHARED_RULE_KINDS=frozenset(('refl','sym','trans','conditional-trans','lift','identity'))


def organize_evidence(report):
    """Present modular certificates without discarding the checked proof graph.

    Earlier certified definitions supply their dummy-independence property.
    Congruence/renaming needed for the current derivation is still local evidence;
    independence is not a blanket congruence assumption. Rule *contracts*, never
    theorem spellings, determine which reusable rules belong in the shared panel.
    """
    rules=report.get('support_rules',[])
    shared=[r for r in rules if r['rule'].partition(':')[0] in SHARED_RULE_KINDS]
    shared_names={r['theorem'] for r in shared}
    specific_names={r['theorem'] for r in rules if r not in shared}
    report['shared_rule_contracts']=shared
    report['definition_rule_contracts']=[r for r in rules if r not in shared]
    for row in report['definitions']:
        local=row.get('local_support_theorems',[])
        # A theorem with a specific second role must remain visible in that role.
        specific=lambda label: label not in shared_names or label in specific_names or label==row.get('justification')
        row['definition_specific_support_theorems']=[x for x in local if specific(x)]
        row['shared_rule_uses']=[x for x in local if x in shared_names]
        row['earlier_definition_interfaces']=list(row.get('definition_dependencies',[]))
        if row['status']=='certified':
            row['established_property']='RHS-only dummy choices give provably identical results with the displayed parameter values fixed.'
        for proof in row.get('dummy_derivations',[]):
            proof['definition_specific_support_theorems']=[x for x in proof['support_theorems'] if specific(x)]
    for binding in report.get('bindings',[])+report.get('binding_checks',[]):
        binding['specific_support_theorems']=[x for x in binding.get('support_theorems',[]) if x not in shared_names or x in specific_names]
    return report


def evidence_paths(ready,row):
    """Run the same ordered BFS for all inherited theorems in shared batches."""
    from collections import deque
    wanted=set(row['support_theorems']);found={};seen=defaultdict(set)
    queue=deque([(row['label'],[row['label']],wanted)])
    while queue:
        label,path,targets=queue.popleft()
        targets=targets-seen[label]-found.keys()
        if not targets:continue
        seen[label].update(targets);origin=ready[label]
        local=targets.intersection(origin.get('local_support_theorems',[]))
        for theorem in local:found[theorem]=path+[theorem]
        targets-=local
        immediate=origin.get('rhs_definition_dependencies',[])
        deps=immediate+[d for d in origin['definition_dependencies'] if d not in immediate]
        for dep in deps:
            if dep in ready:
                inherited=targets.intersection(ready[dep]['support_theorems'])
                if inherited:queue.append((dep,path+[dep],inherited))
    return {theorem:found[theorem] for theorem in row['support_theorems'] if theorem in found}


class Kernel:
    def __init__(self, audit, macros):
        self.audit, self.db, self.macros = audit, audit.db, macros
        self.ready = {}
        self.support = {}
        self.history = {}
        self.dependency_cache = {}
        self.admitted_at = {}
        self.axiom_syntax = {}
        self.index = defaultdict(list)
        self.generation = 0
        self.context = None
        self.failed = set()
        for s in self.db.assertions:
            if s.kind=='$p' and s.expression[0]=='|-':
                ts=audit.types(s)
                key=audit.normal(s.expression,ts)
                self.index[key].append(s)

    def render(self,tree): return self.audit.render(tree)

    def dependencies(self,label):
        if label in self.dependency_cache:return self.dependency_cache[label]
        pending=[label];seen=set();defs=set();axioms=set()
        while pending:
            name=pending.pop()
            if name in seen:continue
            seen.add(name)
            s=self.db.statements.get(name)
            if s is None or '?' in s.proof:
                raise Missing('Incomplete or unknown proof dependency: '+name)
            for dep in self.audit.executed_dependencies(s):
                if self.db.statements[dep].order>=s.order:
                    raise Missing('Forward proof reference: '+name+' -> '+dep)
                pending.append(dep)
            defs.update(self.all_definitions.get(name,()))
            if s.kind=='$a' and s.expression[0]!='|-':axioms.add(name)
            if s.kind=='$a' and s.expression[0]=='|-':
                axioms.add(name)
                if name in self.audit.definition_labels and name not in self.audit.foundation_labels:
                    defs.add(name)
                if name not in self.axiom_syntax:
                    exprs=[s.expression]+[self.db.statements[h].expression for h in s.hypotheses if self.db.statements[h].kind=='$e']
                    used=set()
                    for expr in exprs:
                        try: used.update(constructors(self.audit.g.parse(expr,s.order+1,self.audit.types(s))))
                        except ValueError: raise Missing('Cannot parse supporting axiom '+name)
                    self.axiom_syntax[name]=used
                for c in self.axiom_syntax[name]:defs.update(self.all_definitions.get(c,()))
        result=(frozenset(defs),frozenset(axioms))
        self.dependency_cache[label]=result
        return result

    def require_earlier(self,labels,reason):
        if self.context is not None:
            late=tuple(sorted(name for name in labels if self.db.statements[name].order>=self.context.order))
            if late:raise Missing(reason+': '+', '.join(late),late)

    def admissible(self,label):
        st=self.db.statements.get(label)
        if st is None or st.kind not in ('$a','$p') or st.expression[0]!='|-':
            raise Missing('Only logical assertions can be certificate rules: '+label)
        defs,axioms=self.dependencies(label)
        # A support closure is immutable. Once checked against a cutoff it
        # still precedes any later cutoff. Recheck admission of its definitions
        # even when reusing that order check, especially after concrete replay.
        if (self.context is not None and label in self.admitted_at
                and self.admitted_at[label]<=self.context.order and defs<=self.ready.keys()):
            return defs,axioms
        # A syntax axiom can precede the definition of its constructor.
        # Include inferred interfaces and directly used foundation definitions.
        definitions=defs | (axioms & self.audit.definition_labels)
        self.require_earlier(definitions,'Supporting proof depends on a non-earlier definition')
        self.require_earlier(axioms,'Supporting axiom must precede the definition')
        self.require_earlier((label,), 'Supporting statement must precede the definition')
        missing={name for name in defs if name not in self.ready}
        if missing:raise Missing('Supporting proof depends on uncertified definitions: '+', '.join(sorted(missing)),tuple(sorted(missing)))
        if self.context is not None:self.admitted_at[label]=self.context.order
        return defs,axioms

    def contract(self,key,conclusion,hypotheses,types,allowed_dv=()):
        cachekey=(key,tuple(conclusion),tuple(map(tuple,hypotheses)),tuple(sorted(types.items())),tuple(sorted(tuple(sorted(x)) for x in allowed_dv)))
        if cachekey in self.support:
            record=self.support[cachekey]
            try:
                self.admissible(record['theorem'])
                return Use(record['theorem'],record['premise_indices'],record)
            except Missing:pass
        failkey=(cachekey,self.generation,self.context.label if self.context else None)
        if failkey in self.failed:raise Missing('Missing checked rule: '+key,(key,))
        candidates=self.index.get(self.audit.normal(tuple(conclusion),types),[])
        allowed={frozenset(x) for x in allowed_dv}
        blocked=set()
        for s in candidates:
            ts=self.audit.types(s)
            actual_h=[self.db.statements[h].expression for h in s.hypotheses if self.db.statements[h].kind=='$e']
            if len(actual_h)>len(hypotheses):continue
            def match(expected,actual,mapping,reverse):
                if len(expected)!=len(actual):return None
                mapping=dict(mapping);reverse=dict(reverse)
                for e,a in zip(expected,actual):
                    if e in types:
                        if a not in ts or types[e]!=ts[a] or mapping.get(e,a)!=a or reverse.get(a,e)!=e:return None
                        mapping[e]=a;reverse[a]=e
                    elif e!=a:return None
                return mapping,reverse
            first=match(conclusion,s.expression,{}, {})
            if first is None:continue
            def premises(pos,mapping,reverse,used):
                if pos==len(actual_h):
                    yield mapping,reverse,used;return
                for i,expected in enumerate(hypotheses):
                    if i in used:continue
                    matched=match(expected,actual_h[pos],mapping,reverse)
                    if matched is not None:yield from premises(pos+1,*matched,used+(i,))
            for mapping,reverse,used_premises in premises(0,*first,()):
                if set(reverse)!=set(ts):continue
                if any(frozenset((reverse[a],reverse[b])) not in allowed for a,b in s.disjoint):continue
                if any(ts[a]!='setvar' and ts[b]!='setvar' for a,b in s.disjoint):continue
                try:defs,axioms=self.admissible(s.label)
                except Missing as exc:blocked.update(exc.obligations);continue
                record=dict(rule=key,theorem=s.label,conclusion=' '.join(s.expression),
                            hypotheses=[' '.join(x) for x in actual_h],dv=[list(p) for p in s.disjoint],
                            premise_indices=list(used_premises),
                            definition_dependencies=sorted(defs),axiom_dependencies=sorted(axioms))
                name=lambda v:v.name if isinstance(v,Symbol) else str(v)
                tokens=lambda seq:[dict(variable=name(t),type=types[t]) if t in types else dict(constant=str(t)) for t in seq]
                record['checked_schema']=dict(conclusion=tokens(conclusion),hypotheses=[tokens(h) for h in hypotheses],
                    allowed_dv=[[name(a),name(b)] for a,b in allowed_dv],
                    matching_variables={name(v):actual for v,actual in mapping.items()},
                    used_premise_indices=list(used_premises))
                self.support[cachekey]=record
                self.history[(cachekey,s.label)]=record
                return Use(s.label,used_premises,record)
        self.failed.add(failkey)
        details=tuple(sorted(blocked)) or (key,)
        raise Missing('Missing checked rule: '+key,details)

    def basic(self,name,typ='wff'):
        ts={'P':'wff','Q':'wff','R':'wff','H':'wff','A':'class','B':'class','C':'class'}
        ts={Symbol(v):t for v,t in ts.items()};H=Symbol('H')
        a,b,c=tuple((Symbol(v),) for v in ('P','Q','R') if typ=='wff') if typ=='wff' else tuple((Symbol(v),) for v in ('A','B','C'))
        eq=lambda x,y:relation(x,y,typ)
        if name=='refl':con=eq(a,a);hyp=[]
        elif name=='sym':con=eq(b,a);hyp=[eq(a,b)]
        elif name=='trans':con=eq(a,c);hyp=[eq(a,b),eq(b,c)]
        elif name=='conditional-trans':con=implies((H,),eq(a,c));hyp=[implies((H,),eq(a,b)),implies((H,),eq(b,c))]
        elif name=='lift':con=implies((H,),(Symbol('P'),));hyp=[(Symbol('P'),)]
        elif name=='identity':con=implies((Symbol('P'),),(Symbol('P'),));hyp=[]
        else:raise ValueError(name)
        used=set(con).union(*(set(h) for h in hyp))
        ts={v:t for v,t in ts.items() if v in used}
        return self.contract(name+':'+typ,formula(con),list(map(formula,hyp)),ts)

    def congruence(self,label,conditional=False,changed_bodies=None):
        s=self.db.statements[label];ts0=self.audit.types(s)
        H=Symbol('H');ts={H:'wff'} if conditional else {}
        left={};right={};hs=[];allowed=[]
        for i,(v,t) in enumerate(ts0.items()):
            p=Symbol('a'+str(i));ts[p]=t;left[v]=(p,)
            if t=='setvar' or (changed_bodies is not None and v not in changed_bodies):
                right[v]=(p,)
                if conditional and t=='setvar':allowed.append((p,H))
            else:
                q=Symbol('b'+str(i));ts[q]=t;right[v]=(q,)
                e=relation((p,),(q,),t)
                hs.append(implies((H,),e) if conditional else e)
        def inst(sub):return tuple(y for x in s.expression[1:] for y in sub.get(x,(x,)))
        con=relation(inst(left),inst(right),s.expression[0])
        if conditional:con=implies((H,),con)
        return self.contract(('guarded congruence: ' if conditional else 'congruence: ')+label+(' changed='+','.join(changed_bodies) if changed_bodies is not None else ''),
                             formula(con),list(map(formula,hs)),ts,allowed)

    def binder(self,label,slots,captured,fixed=()):
        """Universally quantified renaming rule, not a test on sample bodies."""
        s=self.db.statements[label];params=self.audit.types(s)
        x=Symbol('x');y=Symbol('y');H=Symbol('H');ts={x:'setvar',y:'setvar'};left={};right={};hs=[];allowed=[(x,y)]
        guard=(x,'=',y)
        for i,(v,t) in enumerate(params.items()):
            if t=='setvar':
                if v in slots:left[v]=(x,);right[v]=(y,)
                else:
                    p=Symbol('v'+str(i));ts[p]=t;left[v]=right[v]=(p,)
                    allowed.extend([(x,p),(y,p)])
            else:
                p=Symbol('a'+str(i));q=Symbol('b'+str(i));ts[p]=t
                if v in fixed:
                    left[v]=right[v]=(p,);allowed.extend([(x,p),(y,p)]);continue
                ts[q]=t
                left[v]=(p,);right[v]=(q,)
                e=relation((p,),(q,),t)
                hs.append(implies(guard,e) if v in captured else e)
                allowed.extend([(y,p),(x,q)])
        def inst(sub):return tuple(y for x in s.expression[1:] for y in sub.get(x,(x,)))
        con=relation(inst(left),inst(right),s.expression[0])
        return self.contract('bound renaming: '+label+' slots='+','.join(slots)+' bodies='+','.join(captured)+(' fixed='+','.join(fixed) if fixed else ''),
                             formula(con),list(map(formula,hs)),ts,allowed)

    def changed_variables(self,label,slots,general_guard=False):
        s=self.db.statements[label];params=self.audit.types(s)
        x=Symbol('x');y=Symbol('y');H=Symbol('H');ts={x:'setvar',y:'setvar'}
        if general_guard:ts[H]='wff'
        guard=(H,) if general_guard else (x,'=',y)
        left={};right={};hs=[implies(guard,(x,'=',y))] if general_guard else []
        allowed=[(x,y)]
        for i,(v,t) in enumerate(params.items()):
            if t=='setvar':
                if v in slots:left[v]=(x,);right[v]=(y,)
                else:
                    p=Symbol('v'+str(i));ts[p]=t;left[v]=right[v]=(p,)
                    allowed.extend([(x,p),(y,p)])
                    if general_guard:allowed.append((p,H))
            else:
                p=Symbol('a'+str(i));q=Symbol('b'+str(i));ts[p]=ts[q]=t
                left[v]=(p,);right[v]=(q,)
                hs.append(implies(guard,relation((p,),(q,),t)))
                allowed.extend([(y,p),(x,q)])
        def inst(sub):return tuple(y for x in s.expression[1:] for y in sub.get(x,(x,)))
        con=implies(guard,relation(inst(left),inst(right),s.expression[0]))
        return self.contract('variable congruence: '+label+':'+str(general_guard)+':'+','.join(slots),
                             formula(con),list(map(formula,hs)),ts,allowed)

    def defining_equation(self,macro):
        s=macro['statement']
        if not self.audit.essential(s):return {s.label}
        ts={v:t for v,t in self.audit.types(s).items() if v in s.expression}
        allowed=[(a,b) for a,b in s.disjoint if a in ts and b in ts]
        return self.contract('unconditional defining equation: '+s.label,s.expression,[],ts,allowed)



def certify(audit,report):
    """Turn structural candidates into acyclic, proof-backed certificates."""
    from derivations import Prover
    macros={};rows={r['label']:r for r in report['definitions']}
    retry_prefix=('Dummy independence','Unknown binding behavior')
    for row in report['definitions']:
        row['structural_status']=row['status']
        row['support_theorems']=[];row['definition_dependencies']=[];row['obligations']=[]
        tree=audit.trees.get(row['label'])
        if not tree or (row['status']=='exception' and not row['reason'].startswith(retry_prefix)):continue
        lhs,rhs=list(dict(tree.args).values())
        params={t.variable for _,t in lhs.args};ts=audit.types(audit.db.statements[row['label']])
        macros.setdefault(lhs.label,dict(statement=audit.db.statements[row['label']],rhs=rhs,
                                         dummies={v:ts[v] for v in leaves(rhs)-params}))
        row['status']='pending'
        row['parameters']=[dict(name=t.variable,type=t.typ) for _,t in lhs.args]
        row['dummies']=[dict(name=v,type=ts[v]) for v in sorted(leaves(rhs)-params)]
        row['replacement']=' '.join(audit.render(rhs))
        row['essential_hypotheses']=[' '.join(audit.db.statements[h].expression) for h in audit.db.statements[row['label']].hypotheses if audit.db.statements[h].kind=='$e']
        row['definition_dv']=[list(x) for x in audit.db.statements[row['label']].disjoint]
        row['structural_checks']=['Fresh constructor','Flat left side with distinct parameters',
            'Old-language RHS','No parameter-pair DV requirements','Complete dummy separation',
            'Every definition DV pair has a setvar endpoint']
    all_definitions={}
    for name,t in audit.trees.items():
        if t.args:all_definitions.setdefault(t.args[0][1].label,(name,))
    # Conflicting definitions fail before their syntax trees are recorded.
    # Keep them visible to both RHS checks and support-axiom dependencies,
    # otherwise their constructor is mistaken for a primitive.
    for constructor,names in report.get('definition_conflicts',{}).items():
        all_definitions[constructor]=tuple(n for n in names if n not in audit.foundation_labels)
    kernel=Kernel(audit,macros)
    kernel.all_definitions=all_definitions
    for name in audit.foundation_labels:
        if name in rows:rows[name]['certificate_kind']='elementary foundation requiring separate review'
    changed=True
    while changed:
        changed=False
        for ctor,macro in macros.items():
            s=macro['statement'];row=rows[s.label]
            if s.label in kernel.ready:continue
            kernel.context=s
            if getattr(audit,'progress',None):audit.progress(s.label)
            dependencies={name for c in constructors(macro['rhs']) for name in all_definitions.get(c,())}
            row['definition_dependencies']=sorted(dependencies)
            row['rhs_definition_dependencies']=sorted(dependencies)
            try:
                kernel.require_earlier(dependencies,'Replacement depends on a non-earlier definition')
                missing=dependencies-kernel.ready.keys()
                if missing:
                    row['obligations']=sorted(missing);continue
                typ=macro['rhs'].typ;used=set();witness=row.get('justification')
                row['dummy_derivations']=[]
                if not macro['dummies']:
                    method='literal macro substitution; reflexivity'
                    row['local_check']='No RHS-only dummies. Replacing the new constructor by this RHS makes the defining equation reflexive.'
                elif witness:
                    deps,_=kernel.admissible(witness);dependencies.update(deps)
                    used.add(witness)
                    method='literal macro substitution; checked dummy-independence theorem'
                    row['local_check']='Dummy choices are reconciled by '+witness+', then symmetry and transitivity.'
                    if s.label not in getattr(audit,'justification_matches',{}):
                        audit.current_constructor=ctor
                        ts={v:t for v,t in audit.types(s).items() if v in leaves(audit.trees[s.label])}
                        audit.justification(s,audit.render(macro['rhs']),set(macro['dummies']),ts,audit.roles[audit.trees[s.label].label])
                    row['justification_match']=getattr(audit,'justification_matches',{}).get(s.label,{})
                    row['hypothesis_discharges']=[]
                    w=audit.db.statements[witness]
                    for h in s.hypotheses:
                        hypothesis=audit.db.statements[h]
                        if hypothesis.kind=='$e' and audit.normal(hypothesis.expression,audit.types(s))==audit.normal(w.expression,audit.types(w)):
                            # A shape match alone cannot supply missing DVs.
                            mapping={v:a for v,a in zip(w.expression,hypothesis.expression) if v in audit.types(w)}
                            declared={frozenset(pair) for pair in s.disjoint}
                            if any(frozenset((mapping[x],mapping[y])) not in declared for x,y in w.disjoint):
                                continue
                            row['hypothesis_discharges'].append(dict(hypothesis=h,statement=' '.join(hypothesis.expression),theorem=witness,match='Same typed statement'))
                else:
                    if any(t!='setvar' for t in macro['dummies'].values()):
                        raise Missing('Non-setvar dummy needs a checked independence theorem')
                    prover=Prover(kernel)
                    for dummy in sorted(macro['dummies']):
                        evidence=prover.prove(macro['rhs'],dummy);used|=evidence
                        row['dummy_derivations'].append(dict(dummy=dummy,support_theorems=sorted(evidence,key=lambda x:audit.db.statements[x].order)))
                    method='literal macro substitution; checked structural renaming derivation'
                    row['local_check']='A checked renaming derivation removes each RHS dummy choice; symmetry and transitivity combine the comparisons.'
                # The written criterion requires all three DV-free identity rules.
                # Distinguish checking the three contracts from actually
                # invoking them in an expanded defining step. Without dummies
                # that step uses only reflexivity. With dummies the concrete
                # comparisons below are joined by symmetry and transitivity.
                elimination=set()
                row['identity_rules']={}
                for identity in ('refl','sym','trans'):
                    rule=kernel.basic(identity,typ)
                    used.update(rule)
                    row['identity_rules'][identity]=dict(theorem=next(iter(rule)),premises=list(rule.premises),
                        variables=rule.record['checked_schema']['matching_variables'])
                    if macro['dummies'] or identity=='refl':elimination.update(rule)
                for label in used:
                    deps,_=kernel.admissible(label);dependencies.update(deps)
                row['elimination_support']=sorted(elimination,key=lambda x:audit.db.statements[x].order)
                supports={x for x in used if audit.db.statements[x].kind=='$p'}
                row['local_support_theorems']=sorted(supports,key=lambda x:audit.db.statements[x].order)
                for dep in dependencies:
                    supports.update(kernel.ready[dep]['support_theorems'])
                for label in tuple(used):
                    if label in rows and label in kernel.ready:
                        supports.update(kernel.ready[label]['support_theorems'])
                        dependencies.add(label)
                row['status']='certified'
                row['certificate_kind']=method
                row['support_theorems']=sorted(supports,key=lambda x:audit.db.statements[x].order)
                row['definition_dependencies']=sorted(dependencies,key=lambda x:audit.db.statements[x].order)
                row['obligations']=[]
                kernel.ready[s.label]=row;kernel.generation+=1;changed=True
            except Missing as exc:
                row['certificate_kind']='unresolved'
                row['certificate_reason']=str(exc)
                row['obligations']=list(exc.obligations) or [str(exc)]
    for row in report['definitions']:
        if row['status']=='pending':
            if row.get('certificate_reason','').startswith(('Unbound dummy','Non-setvar dummy')):
                row['status']='exception'
                row['reason']=row['certificate_reason']
            else:row['status']='blocked'
    # Try every variable/body position; scope estimates only describe syntax.
    from types import SimpleNamespace
    kernel.context=SimpleNamespace(order=max(s.order for s in audit.db.assertions)+1,label='binding-report')
    proposals={(b['constructor'],b['binder'],b['argument']):b for b in report.get('bindings',[])}
    report['binding_checks']=[]
    binding_dependencies=[]
    for _,_,label in audit.g.rules:
        syntax=audit.db.statements[label];params=audit.types(syntax)
        bodies=[v for v,t in params.items() if t!='setvar']
        for binder,t in params.items():
            if t!='setvar':continue
            for index,body in enumerate(bodies):
                key=(label,binder,body)
                binding=proposals.get(key,dict(constructor=label,binder=binder,argument=body,
                    scope='No syntactic scope estimate',syntax=' '.join(syntax.expression[1:])))
                binding['support_theorems']=[]
                binding['certificate_status']='No renaming certificate found'
                try:
                    if label in macros:
                        grades=tuple('C' if v==body else 'U' for v in bodies)
                        result=Prover(kernel).profile(label,(binder,),grades,'U')
                        used=set(result.support);uses_body=(index,'C') in result.inputs
                    else:
                        rule=kernel.binder(label,(binder,),(body,));used=set(rule)
                        uses_body=index in rule.premises
                    if uses_body:
                        required=set()
                        for name in tuple(used):
                            defs,_=kernel.admissible(name)
                            required.update(defs)
                            if audit.db.statements[name].kind=='$p':
                                for d in defs:
                                    if d in kernel.ready:used.update(kernel.ready[d]['support_theorems'])
                        binding_dependencies.append((binding,required))
                        binding['certificate_status']='Proved renaming with the listed freshness conditions'
                        binding['freshness_conditions']=['The old and new binder names are distinct and DV.', 'The new binder name is DV from every old argument value.', 'The old binder name is DV from every new argument value.', 'Unchanged setvar arguments are DV from both binder names.']
                        binding['support_theorems']=sorted((x for x in used if audit.db.statements[x].kind=='$p'),key=lambda x:audit.db.statements[x].order)
                        proposals[key]=binding
                    else:binding['certificate_status']='Renaming proof does not use this body comparison'
                except Missing as error:binding['unresolved_obligations']=list(error.obligations) or [str(error)]
                report['binding_checks'].append(binding)
    report['bindings']=list(proposals.values())
    from explanation import explain,replay
    from restricted import Restrictions
    compiler=Restrictions(audit,report)
    report['restricted_proof_version']=1
    report['restricted_lemmas']=compiler.lemmas
    report['explanation_failures']={}
    # Final proof construction follows source order even when the initial
    # contract search took several passes. Never reuse a failed earlier row.
    for row in report['definitions']:
        if row['label'] not in kernel.ready:continue
        if getattr(audit,'progress',None):audit.progress('concrete '+row['label'])
        try:
            row['backwards_proofs']=explain(kernel,row) if row.get('dummies') else []
            for proof in row['backwards_proofs']:replay(kernel,row,proof)
            labels=set(row['elimination_support'])
            labels.update(step['theorem'] for proof in row['backwards_proofs'] for step in proof['steps'])
            row['elimination_support']=compiler.ordered(labels)
            restricted=compiler.restrictions(row['label'])
            row['restricted_proof']=restricted
            # Only actual leaves of the new derivations supply assumptions.
            # The helper names identify their statement and hypothesis frame.
            trace_defs=set(restricted['premises']) & set(restricted['allowed'])
            row['trace_definition_dependencies']=compiler.ordered(trace_defs)
            deps=set(row['rhs_definition_dependencies'])|trace_defs
            row['definition_dependencies']=compiler.ordered(deps)
            local={n for n in labels if audit.db.statements[n].kind=='$p'}
            row['local_support_theorems']=compiler.ordered(local)
            row['support_theorems']=compiler.ordered(local.union(*(rows[d]['support_theorems'] for d in deps)))
            row['backwards_verified']=True
        except (Missing,ValueError,KeyError,IndexError,StopIteration,RecursionError) as error:
            row['backwards_verified']=False
            report['explanation_failures'][row['label']]=str(error) or type(error).__name__
    # No successful result may rely on an unreadable, unreplayed recipe.
    blocked=set(report['explanation_failures'])
    changed=True
    while changed:
        changed=False
        for row in kernel.ready.values():
            if row['label'] not in blocked and blocked.intersection(row['definition_dependencies']):
                blocked.add(row['label']);changed=True
    for label in blocked:
        row=kernel.ready.pop(label);row['status']='blocked'
        row['certificate_reason']=report['explanation_failures'].get(label,'An earlier concrete certificate is unresolved')
        row['obligations']=[row['certificate_reason']]
    for binding,required in binding_dependencies:
        if blocked.intersection(required):
            binding['certificate_status']='Verification blocked'
            binding['unresolved_obligations']=sorted(blocked.intersection(required))
    # Explain each inherited label by an explicit shortest certificate path.
    for row in kernel.ready.values():
        row['evidence_paths']=evidence_paths(kernel.ready,row)
    support_names={x for r in kernel.ready.values() for x in r['support_theorems']}
    support_names.update(x['theorem'] for x in kernel.history.values())
    support_names.update(step['theorem'] for row in kernel.ready.values() for proof in row.get('backwards_proofs',[]) for step in proof['steps'])
    report['support_theorems']={}
    for name in sorted(support_names,key=lambda x:audit.db.statements[x].order):
        statement=audit.db.statements[name];defs,axioms=kernel.dependencies(name)
        report['support_theorems'][name]=dict(statement=' '.join(statement.expression),
            essential_hypotheses=[' '.join(audit.db.statements[h].expression) for h in statement.hypotheses if audit.db.statements[h].kind=='$e'],
            dv=[list(x) for x in statement.disjoint],definition_dependencies=sorted(defs),axiom_dependencies=sorted(axioms))
    report['support_rules']=list(kernel.history.values())
    # Store each matched form once; concrete steps retain their own instances.
    import hashlib,json
    report['explanation_contracts']={}
    for row in report['definitions']:
        for proof in row.get('backwards_proofs',[]):
            for step in proof['steps']:
                record=step.get('contract')
                if record:
                    key=hashlib.sha256(json.dumps(record,sort_keys=True).encode()).hexdigest()[:20]
                    report['explanation_contracts'][key]=record;step['contract']=key
    report['certificate_verified']=False
    report['certificate_counts']={k:sum(r['status']==k for r in report['definitions']) for k in ('certified','exception','blocked')}
    report['counts']={'satisfied':sum(r['status']=='certified' and not r.get('justification') for r in report['definitions']),
                      'justified':sum(r['status']=='certified' and bool(r.get('justification')) for r in report['definitions']),
                      'exception':report['certificate_counts']['exception'],
                      'blocked':report['certificate_counts']['blocked']}
    report['scope']='Conservative elimination relative to the explicitly listed independent axioms and elementary foundations; no primitive congruence is assumed without a checked contract.'
    from definition_usage import annotate
    return annotate(organize_evidence(report),audit.db)


def verify_restrictions(db,report):
    """Replay a saved audit against its authenticated source, including private lemmas."""
    from definition_audit import Audit
    from restricted import Restrictions,require
    from explanation import replay
    audit=Audit(db)
    structural=audit.run()
    expected={r['label']:r for r in structural['definitions']}
    rows=report['definitions']
    require(report.get('restricted_proof_version')==1,'Missing restricted proofs')
    require(not structural['global_issues'] and not report.get('global_issues'),'Global check failed')
    require([r['label'] for r in rows]==list(expected),'Wrong definition inventory or order')
    require(structural['base_axioms']==report['base_axioms'] and
            structural['foundational_exceptions']==report['foundational_exceptions'] and
            {k:list(v) for k,v in structural['definition_conflicts'].items()}==
            {k:list(v) for k,v in report['definition_conflicts'].items()},'Changed axiom or exception inventory')
    checker=Restrictions(audit,report)
    for proof in report['restricted_lemmas']:
        checker.check_lemma(proof)
    kernel=Kernel(audit,{})
    kernel.all_definitions={k:tuple(n for n in v if n not in audit.foundation_labels)
                            for k,v in checker.by_constructor.items()}
    for row in rows:
        name=row['label']
        original=expected[name]
        require(row['constructor']==original['constructor'] and row['expression']==original['expression'],
                'Changed defining form: '+name)
        if row['status']!='certified':
            continue
        require(original['status'] in ('satisfied','justified') or
                original['reason'].startswith(('Dummy independence','Unknown binding behavior')),
                'Invalid structural certificate: '+name)
        lhs,rhs=(child for _,child in audit.trees[name].args)
        parameters=[dict(name=t.variable,type=t.typ) for _,t in lhs.args]
        dummies=sorted(leaves(rhs)-{p['name'] for p in parameters})
        types=checker.floats(name)
        require(row['parameters']==parameters and row['replacement']==' '.join(audit.render(rhs)) and
                row['dummies']==[dict(name=v,type=types[v]) for v in dummies],
                'Changed replacement or variable frame: '+name)
        kernel.context=db.statements[name]
        require(set(row['identity_rules'])=={'refl','sym','trans'},'Incomplete identity checks')
        for identity,record in row['identity_rules'].items():
            rule=kernel.basic(identity,rhs.typ)
            require(record==dict(theorem=next(iter(rule)),premises=list(rule.premises),
                                 variables=rule.record['checked_schema']['matching_variables']),
                    'Incorrect identity contract: '+name)
        for proof in row['backwards_proofs']:
            replay(kernel,row,proof)
        checker.restrictions(name,row['restricted_proof'])
        kernel.ready[name]=row
        kernel.generation+=1
    return True
