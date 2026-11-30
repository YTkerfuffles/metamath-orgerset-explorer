"""Symbolic identity derivations; macros compose recipes, not expanded texts."""
from dataclasses import dataclass
from itertools import combinations
from certificates import Missing


@dataclass(frozen=True)
class Proof:
    support: frozenset=frozenset()
    inputs: frozenset=frozenset()

    def merge(self,other):return Proof(self.support|other.support,self.inputs|other.inputs)
    def rules(self,names):return Proof(self.support|frozenset(names),self.inputs)


class Node:
    def __init__(self,prover,typ,label='',args=(),grade='same',input_index=None,changed=False):
        self.p=prover;self.typ=typ;self.label=label
        supplied=dict(args)
        # Contract premises follow mandatory floating-hypothesis order,
        # which need not be the constructor's printed argument order.
        order=prover.k.audit.types(prover.k.db.statements[label]) if label else supplied
        self.args={v:supplied[v] for v in order}
        self.grade=grade;self.input_index=input_index;self.changed=changed
        self.cache={};self.errors={}
        if not label:self.free=changed or grade in ('C','blocked')
        else:
            signature=prover.k.audit.signatures.get(label,[(v,frozenset()) for v in self.args])
            self.free=any(self.args[v].free and not any(self.args[b].changed for b in bound)
                          for v,bound in signature)
        self.same=(not changed and grade=='same') if not label else all(c.same for c in self.args.values())

    def get(self,goal):
        if goal in self.cache:return self.cache[goal]
        if goal in self.errors:raise self.errors[goal]
        try:result=self._get(goal)
        except Missing as error:
            self.errors[goal]=error;raise
        self.cache[goal]=result;return result

    def best(self):
        if self.same:return 'same'
        if not self.free:
            try:self.get('U');return 'U'
            except Missing:pass
        try:self.get('C');return 'C'
        except Missing:return 'blocked'

    def expand_macro(self,goal):
        k=self.p.k;macro=k.macros[self.label];name=macro['statement'].label
        if name not in k.ready:raise Missing('Uncertified defining equation: '+name,(name,))
        equation=k.defining_equation(macro)
        if not hasattr(self,'expanded'):
            lhs=k.audit.trees[name].args[0][1]
            env={leaf.variable:self.args[param] for param,leaf in lhs.args}
            env.update({d:Node(self.p,t) for d,t in macro['dummies'].items()})
            self.expanded=self.p.tree(macro['rhs'],None,env)
        result=self.expanded.get(goal).rules(equation)
        result=result.rules(k.basic('sym',self.typ)).rules(k.basic('trans',self.typ))
        if goal=='C':result=result.rules(k.basic('lift')).rules(k.basic('conditional-trans',self.typ))
        return result

    def _get(self,goal):
        k=self.p.k
        if self.same:
            result=Proof().rules(k.basic('refl',self.typ))
            return result.rules(k.basic('lift')) if goal=='C' else result
        if not self.label:
            if self.typ=='setvar':
                if goal=='U':raise Missing('Unbound dummy')
                return Proof().rules(k.basic('identity'))
            if self.grade=='blocked':raise Missing('An argument has no checked identity derivation')
            if goal=='U' and self.grade=='C':raise Missing('Unbound dummy')
            required='U' if self.grade=='U' else 'C'
            result=Proof(inputs=frozenset({(self.input_index,required)}))
            return result.rules(k.basic('lift')) if goal=='C' and required=='U' else result
        slots=tuple(v for v,c in self.args.items() if c.typ=='setvar' and c.changed)
        bodies=[v for v,c in self.args.items() if c.typ!='setvar']
        if self.label in k.macros:
            grades=tuple(self.args[v].best() for v in bodies)
            try:profile=self.p.profile(self.label,slots,grades,goal)
            except Missing:
                # Keep the concrete argument DAG: reducing a body to a single
                # U/C grade can lose distinct scopes of repeated occurrences.
                if goal=='U' and self.free:raise Missing('Unbound dummy')
                return self.expand_macro(goal)
            result=Proof(profile.support)
            for index,required in profile.inputs:
                result=result.merge(self.args[bodies[index]].get(required))
            return result
        if self.typ=='class' and len(k.db.statements[self.label].expression)==2 and len(self.args)==1 and next(iter(self.args.values())).typ=='setvar':
            if goal=='U':raise Missing('Unbound dummy')
            return Proof().rules(k.basic('identity'))
        errors=[]
        if not slots:
            try:
                rule=k.congruence(self.label,goal=='C');result=Proof().rules(rule)
                for i in rule.premises:result=result.merge(self.args[bodies[i]].get(goal))
                return result
            except Missing as exc:errors.append(exc)
        # A binder rule can turn identities guarded by d=d' into an
        # unconditional identity. All required hypotheses are actually proved.
        for count in range(len(bodies),-1,-1):
            for captured in combinations(bodies,count):
                try:
                    rule=k.binder(self.label,slots,captured);result=Proof().rules(rule)
                    for i in rule.premises:
                        v=bodies[i];result=result.merge(self.args[v].get('C' if v in captured else 'U'))
                    return result.rules(k.basic('lift')) if goal=='C' else result
                except Missing as exc:errors.append(exc)
        if goal=='C' and slots:
            for general in (False,True):
                try:
                    rule=k.changed_variables(self.label,slots,general);result=Proof().rules(rule)
                    for i in rule.premises:
                        if general and i==0:result=result.rules(k.basic('identity'))
                        else:result=result.merge(self.args[bodies[i-int(general)]].get('C'))
                    return result
                except Missing as exc:errors.append(exc)
        unbound=next((e for e in errors if e.reason.startswith('Unbound dummy')),None)
        if unbound:raise unbound
        obligations=tuple(sorted({x for e in errors for x in e.obligations}))
        raise Missing('No checked '+('guarded ' if goal=='C' else '')+'identity rule for '+self.label,
                      obligations or (self.label,))


class Prover:
    def __init__(self,kernel):
        self.k=kernel
        if not hasattr(kernel,'profile_cache'):kernel.profile_cache={}
        self.active=set()

    def tree(self,tree,dummy,env=None):
        if tree.variable:
            if env is not None:return env[tree.variable]
            return Node(self,tree.typ,changed=tree.typ=='setvar' and tree.variable==dummy)
        return Node(self,tree.typ,tree.label,[(v,self.tree(c,dummy,env)) for v,c in tree.args])

    def profile(self,label,slots,grades,goal):
        key=(label,slots,grades,goal)
        if key in self.k.profile_cache:
            cached=self.k.profile_cache[key]
            try:
                for name in cached.support:
                    if self.k.db.statements[name].kind=='$p':self.k.admissible(name)
                return cached
            except Missing:pass
        if key in self.active:raise Missing('Cyclic congruence derivation: '+label,(label,))
        self.active.add(key)
        try:
            macro=self.k.macros[label];name=macro['statement'].label
            if name not in self.k.ready:raise Missing('Uncertified defining equation: '+name,(name,))
            equation=self.k.defining_equation(macro)
            env={};index=0
            syntax=self.k.db.statements[label]
            # Formal names in the syntax production can differ from the
            # names used in the defining equation's flat left-hand side.
            lhs=self.k.audit.trees[name].args[0][1]
            actual_parameters=dict(lhs.args)
            for parameter,typ in self.k.audit.types(syntax).items():
                source_name=actual_parameters[parameter].variable
                if typ=='setvar':env[source_name]=Node(self,typ,changed=parameter in slots)
                else:
                    env[source_name]=Node(self,typ,grade=grades[index],input_index=index)
                    index+=1
            for dummy,typ in macro['dummies'].items():env[dummy]=Node(self,typ)
            result=self.tree(macro['rhs'],None,env).get(goal).rules(equation)
            typ=macro['rhs'].typ
            result=result.rules(self.k.basic('sym',typ)).rules(self.k.basic('trans',typ))
            if goal=='C':result=result.rules(self.k.basic('lift')).rules(self.k.basic('conditional-trans',typ))
            self.k.profile_cache[key]=result
            return result
        finally:self.active.remove(key)

    def prove(self,tree,dummy,conditional=False):
        return set(self.tree(tree,dummy).get('C' if conditional else 'U').support)
