"""Concrete, backwards-readable old-theory proofs of dummy independence.

Unlike the support-set search, every application here is replayed: types,
essential premises, instantiated conclusion and every DV pair are checked.
Direct contracts for the actual constructor are tried before expansion.
"""
from itertools import combinations
from certificates import Missing,relation,implies,formula


class Recorder:
    def __init__(self,kernel,statement,dummy):
        self.k=kernel;self.statement=statement;self.dummy=dummy
        self.types=dict(kernel.audit.types(statement));self.original=set(self.types)
        self.declared={frozenset(p) for p in statement.disjoint}
        self.steps=[];self.bindings=[];self.type_cache=set();self.counter=0
        if not hasattr(kernel,'explanation_names'):
            kernel.explanation_names=set(kernel.audit.g.variables)
            kernel.explanation_names.update(t for s in kernel.db.statements.values() for t in s.expression)
        self.used=set(kernel.explanation_names)
        self.new=self.fresh(self.types[dummy],dummy)
        self.guard=relation((dummy,),(self.new,),'class' if self.types[dummy]=='setvar' else self.types[dummy])

    def fresh(self,typ,hint='v'):
        while True:
            self.counter+=1;name='audit_'+hint+'_'+str(self.counter)
            if name not in self.used:break
        self.used.add(name);self.types[name]=typ;return name

    def conclusion(self,step):return tuple(self.steps[step-1]['conclusion'])

    def apply(self,use,values,premises=None,expected=None,kind='transport',context=None):
        premises=premises or {}
        label=next(iter(use)) if not isinstance(use,str) else use
        self.k.admissible(label)
        s=self.k.db.statements[label];record=getattr(use,'record',None)
        if record:
            mapping=record['checked_schema']['matching_variables']
            substitution={actual:tuple(values[formal]) for formal,actual in mapping.items()}
            indices=list(use.premises)
        else:substitution={v:tuple(x) for v,x in values.items()};indices=[]
        actual_types=self.k.audit.types(s)
        if set(substitution)!=set(actual_types):raise Missing('Incomplete concrete substitution: '+label)
        for variable,typ in actual_types.items():
            tokens=substitution[variable];key=(typ,tokens)
            if typ=='setvar' and (len(tokens)!=1 or self.types.get(tokens[0])!='setvar'):
                raise Missing('Invalid concrete setvar substitution: '+label)
            if key not in self.type_cache:
                tree=self.k.audit.g.parse((typ,)+tokens,self.statement.order,self.types)
                from definition_audit import constructors
                current=self.k.audit.trees[self.statement.label].args[0][1].label
                if current in constructors(tree):raise Missing('Comparison uses its own constructor: '+current)
                self.type_cache.add(key)
        inst=lambda expression:tuple(t for v in expression for t in substitution.get(v,(v,)))
        essential=[self.k.db.statements[h].expression for h in s.hypotheses if self.k.db.statements[h].kind=='$e']
        if len(indices)!=len(essential):raise Missing('Unaccounted essential premise: '+label)
        children=[]
        for expression,index in zip(essential,indices):
            if index not in premises or self.conclusion(premises[index])!=inst(expression):
                raise Missing('Concrete premise mismatch: '+label)
            children.append(premises[index])
        conclusion=inst(s.expression)
        if expected is not None and conclusion!=tuple(expected):raise Missing('Concrete conclusion mismatch: '+label)
        dv=[]
        for a,b in s.disjoint:
            av={t for t in substitution[a] if t in self.types};bv={t for t in substitution[b] if t in self.types}
            for x in sorted(av):
                for y in sorted(bv):
                    if x==y:raise Missing('Overlapping concrete DV values: '+label)
                    if self.types[x]!='setvar' and self.types[y]!='setvar':raise Missing('Concrete DV has no setvar endpoint: '+label)
                    if x in self.original and y in self.original:
                        if frozenset((x,y)) not in self.declared:raise Missing('New original-variable DV pair: '+x+', '+y)
                        source='definition DV declaration'
                    else:source='fresh variable; no new pair between original variables'
                    dv.append(dict(pair=[x,y],source=source))
        number=len(self.steps)+1
        self.steps.append(dict(id=number,kind=kind,theorem=label,contract=record,
            substitution={v:list(t) for v,t in substitution.items()},premises=children,
            instantiated_premises=[list(inst(h)) for h in essential],conclusion=list(conclusion),dv=dv,context=context))
        return number

    def basic(self,name,typ,values,premises=None,expected=None):
        return self.apply(self.k.basic(name,typ),values,premises,expected,kind='shared')

    def lift(self,step):
        body=self.conclusion(step)[1:]
        return self.basic('lift','wff',dict(H=self.guard,P=body),{0:step},formula(implies(self.guard,body)))

    def tree(self,tree,env=None,path=()):
        if tree.variable:
            if env is not None:return env[tree.variable]
            return Node(self,tree.typ,name=tree.variable,path=path)
        return Node(self,tree.typ,label=tree.label,
                    args=[(v,self.tree(child,env,None if path is None else path+(v,))) for v,child in tree.args],path=path)


class Node:
    def __init__(self,r,typ,label='',args=(),name='',path=None):
        self.r=r;self.typ=typ;self.label=label;self.name=name;self.path=path;self.cache={}
        supplied=dict(args)
        order=r.k.audit.types(r.k.db.statements[label]) if label else supplied
        self.args={v:supplied[v] for v in order}
        if not label:
            self.left=(name,);self.right=(r.new if name==r.dummy else name,)
            self.origins={path} if name==r.dummy and path is not None else set()
        else:
            s=r.k.db.statements[label]
            self.left=tuple(t for v in s.expression[1:] for t in (self.args[v].left if v in self.args else (v,)))
            self.right=tuple(t for v in s.expression[1:] for t in (self.args[v].right if v in self.args else (v,)))
            self.origins=set().union(*(n.origins for n in self.args.values()))
        self.same=self.left==self.right

    def eq(self):return relation(self.left,self.right,'class' if self.typ=='setvar' else self.typ)
    def goal(self,mode):return formula(implies(self.r.guard,self.eq()) if mode=='C' else self.eq())

    def values(self):
        result=dict(x=(self.r.dummy,),y=(self.r.new,),H=self.r.guard)
        for i,(v,node) in enumerate(self.args.items()):
            if node.typ=='setvar':
                result['v'+str(i)]=node.left
                result['a'+str(i)]=node.left
            else:result['a'+str(i)]=node.left;result['b'+str(i)]=node.right
        return result

    def get(self,mode):
        if mode in self.cache:
            answer=self.cache[mode]
            if isinstance(answer,Missing):raise answer
            return answer
        try:answer=self.derive(mode)
        except Missing as error:self.cache[mode]=error;raise
        self.cache[mode]=answer;return answer

    def derive(self,mode):
        r=self.r;k=r.k
        if self.same:
            typ='class' if self.typ=='setvar' else self.typ
            variable='A' if typ=='class' else 'P'
            answer=r.basic('refl',typ,{variable:self.left},expected=formula(relation(self.left,self.left,typ)))
            return r.lift(answer) if mode=='C' else answer
        if not self.label:
            if self.typ!='setvar' or mode!='C':raise Missing('An original dummy occurrence is not discharged')
            return r.basic('identity','wff',{'P':r.guard},expected=self.goal('C'))
        if self.typ=='class' and len(k.db.statements[self.label].expression)==2 and len(self.args)==1 and next(iter(self.args.values())).typ=='setvar':
            if mode!='C':raise Missing('A free setvar occurrence remains')
            return next(iter(self.args.values())).get('C')
        slots=tuple(v for v,n in self.args.items() if n.typ=='setvar' and not n.same)
        bodies=[v for v,n in self.args.items() if n.typ!='setvar' and not n.same]
        fixed=tuple(v for v,n in self.args.items() if n.typ!='setvar' and n.same)
        context=dict(constructor=self.label,syntax=' '.join(k.db.statements[self.label].expression),left=list(self.left),right=list(self.right),source_path=None if self.path is None else list(self.path))
        errors=[]
        all_bodies=[v for v,n in self.args.items() if n.typ!='setvar']
        if not slots:
            for changed in (tuple(bodies),None) if fixed else (tuple(bodies),):
                try:
                    used_bodies=bodies if changed is not None else all_bodies
                    use=k.congruence(self.label,mode=='C',changed)
                    children={i:self.args[used_bodies[i]].get(mode) for i in use.premises}
                    step=r.apply(use,self.values(),children,self.goal(mode),'transport',context)
                    ignored=[v for i,v in enumerate(used_bodies) if i not in use.premises and not self.args[v].same]
                    if mode=='U' and ignored:
                        paths=set().union(*(self.args[v].origins for v in ignored))
                        r.bindings.append(dict(step=step,paths=[list(p) for p in sorted(paths)],slots=[],captured=[],ignored=ignored))
                    return step
                except Missing as error:errors.append(error)
        for held in (fixed,()) if fixed else ((),):
            used_bodies=[v for v in all_bodies if v not in held]
            for size in range(len(used_bodies),-1,-1):
                for captured in combinations(used_bodies,size):
                    try:
                        use=k.binder(self.label,slots,captured,held)
                        children={i:self.args[used_bodies[i]].get('C' if used_bodies[i] in captured else 'U') for i in use.premises}
                        step=r.apply(use,self.values(),children,self.goal('U'),'binding',context)
                        r.bindings.append(dict(step=step,paths=[list(p) for p in sorted(self.origins)],slots=list(slots),captured=list(captured)))
                        return r.lift(step) if mode=='C' else step
                    except Missing as error:errors.append(error)
        if mode=='C' and slots:
            for general in (False,True):
                try:
                    use=k.changed_variables(self.label,slots,general);all_bodies=[v for v,n in self.args.items() if n.typ!='setvar']
                    children={}
                    for i in use.premises:
                        children[i]=r.basic('identity','wff',{'P':r.guard}) if general and i==0 else self.args[all_bodies[i-int(general)]].get('C')
                    return r.apply(use,self.values(),children,self.goal(mode),'transport',context)
                except Missing as error:errors.append(error)
        if self.label in k.macros:return self.expand(mode)
        raise Missing('No concrete checked rule for '+self.label,tuple(str(e) for e in errors[-2:]))

    def expand(self,mode):
        r=self.r;k=r.k;macro=k.macros[self.label];s=macro['statement']
        if s.label not in k.ready:raise Missing('Uncertified expansion: '+s.label)
        use=k.defining_equation(macro)
        lhs=k.audit.trees[s.label].args[0][1]
        env={leaf.variable:self.args[param] for param,leaf in lhs.args}
        for v,typ in macro['dummies'].items():env[v]=Node(r,typ,name=r.fresh(typ,'local'))
        body=r.tree(macro['rhs'],env,None)
        left=r.apply(use,{v:n.left for v,n in env.items()},expected=formula(relation(self.left,body.left,self.typ)),kind='definition',context={'definition':s.label})
        right=r.apply(use,{v:n.right for v,n in env.items()},expected=formula(relation(self.right,body.right,self.typ)),kind='definition',context={'definition':s.label})
        names=('A','B','C') if self.typ=='class' else ('P','Q','R')
        values=lambda a,b,c:dict(zip(names,(a,b,c)))
        reverse=r.basic('sym',self.typ,values(self.right,body.right,()),{0:right})
        inner=body.get(mode)
        if mode=='C':
            left=r.lift(left);reverse=r.lift(reverse);rule='conditional-trans'
        else:rule='trans'
        v=values(self.left,body.left,body.right);v['H']=r.guard
        first=r.basic(rule,self.typ,v,{0:left,1:inner})
        v=values(self.left,body.right,self.right);v['H']=r.guard
        result=r.basic(rule,self.typ,v,{0:first,1:reverse},self.goal(mode))
        r.steps[result-1]['context']=dict(definition=s.label,constructor=self.label,left=list(self.left),right=list(self.right),source_path=None if self.path is None else list(self.path))
        if mode=='U':r.bindings.append(dict(step=result,paths=[list(p) for p in sorted(self.origins)],slots=[],captured=[],expansion=s.label))
        return result


def occurrences(audit,tree,dummy):
    result=[];position=0
    def walk(node,path,ancestors):
        nonlocal position
        if node.variable:
            position+=1
            if node.variable==dummy:result.append(dict(number=len(result)+1,token_position=position,path=list(path),context=ancestors[-2:] or []))
            return
        children=dict(node.args);syntax=audit.db.statements[node.label]
        # Walk the printed production, including repeated argument occurrences.
        for token in syntax.expression[1:]:
            if token in children:walk(children[token],path+(token,),ancestors+[dict(constructor=node.label,argument=token,syntax=' '.join(syntax.expression),expression=' '.join(audit.render(node)))])
            else:position+=1
    walk(tree,(),[]);return result


def explain(kernel,row):
    statement=kernel.db.statements[row['label']];kernel.context=statement
    rhs=kernel.audit.trees[row['label']].args[1][1];proofs=[]
    for dummy in row.get('dummies',[]):
        r=Recorder(kernel,statement,dummy['name']);root=r.tree(rhs)
        if row.get('justification'):
            witness=row['justification'];roles=row['justification_match']['variable_roles']
            variables={v:r.fresh(typ,'bridge') for v,typ in kernel.macros[row['constructor']]['dummies'].items()}
            def witness_values(target):
                out={}
                for v,info in roles.items():
                    original=info['definition_variable']
                    out[v]=(variables[original],) if info['role']=='fresh copy' else ((r.new if target and original==r.dummy else original),)
                return out
            first=r.apply(witness,witness_values(False),kind='direct independence')
            second=r.apply(witness,witness_values(True),kind='direct independence')
            # The two comparisons meet at the same fresh bridge expression.
            f=r.conclusion(first)[1:];g=r.conclusion(second)[1:]
            parsed1=kernel.audit.g.parse(('|-',)+f,statement.order,r.types)
            parsed2=kernel.audit.g.parse(('|-',)+g,statement.order,r.types)
            a,b=[kernel.audit.render(t) for _,t in parsed1.args];c,d=[kernel.audit.render(t) for _,t in parsed2.args]
            if b!=d:raise Missing('Direct justification bridge mismatch')
            typ=rhs.typ;names=('A','B','C') if typ=='class' else ('P','Q','R')
            reverse=r.basic('sym',typ,dict(zip(names,(c,d,()))),{0:second})
            end=r.basic('trans',typ,dict(zip(names,(a,b,c))),{0:first,1:reverse},root.goal('U'))
            r.bindings.append(dict(step=end,paths=[o['path'] for o in occurrences(kernel.audit,rhs,r.dummy)],slots=[],captured=[],direct=witness))
        else:end=root.get('U')
        reachable=set()
        def visit(step):
            if step in reachable:return
            reachable.add(step)
            for child in r.steps[step-1]['premises']:visit(child)
        visit(end)
        found=occurrences(kernel.audit,rhs,r.dummy)
        for occurrence in found:
            choices=[]
            for binding in r.bindings:
                if binding['step'] not in reachable or occurrence['path'] not in binding['paths']:continue
                source=(r.steps[binding['step']-1].get('context') or {}).get('source_path')
                if binding.get('direct') or source is not None and occurrence['path'][:len(source)]==source:choices.append(binding)
            if not choices:raise Missing('No binding/independence step covers an occurrence of '+r.dummy)
            choices.sort(key=lambda b:len((r.steps[b['step']-1].get('context') or {}).get('source_path') or []),reverse=True)
            occurrence['closed_by']=choices[0]['step'];occurrence['closure']=choices[0]
        proofs.append(dict(dummy=r.dummy,fresh=r.new,guard=list(r.guard),root=end,
            steps=[s for s in r.steps if s['id'] in reachable],variable_types=r.types,
            occurrences=found,verified=True))
    return proofs


def replay(kernel,row,proof):
    """Check a serialized certificate using theorem application alone."""
    from certificates import Use
    statement=kernel.db.statements[row['label']];kernel.context=statement
    if proof['dummy'] not in {d['name'] for d in row['dummies']}:raise Missing('Not an RHS dummy')
    check=Recorder(kernel,statement,proof['dummy'])
    original=dict(kernel.audit.types(statement));types=proof['variable_types']
    if any(types.get(v)!=typ for v,typ in original.items()):raise Missing('Changed original variable type')
    for v,typ in types.items():
        if typ not in ('setvar','class','wff'):raise Missing('Unsupported fresh variable type')
        if v not in original and (v in kernel.explanation_names or not v or any(c.isspace() or c=='$' for c in v)):
            raise Missing('Fresh variable is not fresh')
    check.types=dict(types);check.new=proof['fresh']
    if check.new in original or types.get(check.new)!=original[proof['dummy']]:raise Missing('Invalid dummy copy')
    remap={};last=0
    for step in proof['steps']:
        if step['id']<=last:raise Missing('Certificate steps are not topologically ordered')
        last=step['id'];s=kernel.db.statements[step['theorem']]
        essential=[h for h in s.hypotheses if kernel.db.statements[h].kind=='$e']
        use=Use(s.label,range(len(essential)),{'checked_schema':{'matching_variables':{v:v for v in kernel.audit.types(s)}}})
        if len(step['premises'])!=len(essential):raise Missing('Wrong number of concrete premises')
        children={i:remap[child] for i,child in enumerate(step['premises'])}
        remap[step['id']]=check.apply(use,step['substitution'],children,step['conclusion'])
        actual=check.steps[-1]
        if step['instantiated_premises']!=actual['instantiated_premises'] or step['dv']!=actual['dv']:
            raise Missing('Altered displayed premise or DV check')
    rhs=kernel.audit.trees[row['label']].args[1][1];left=kernel.audit.render(rhs)
    right=tuple(check.new if t==proof['dummy'] else t for t in left)
    if check.conclusion(remap[proof['root']])!=formula(relation(left,right,rhs.typ)):raise Missing('Certificate proves the wrong goal')
    expected=occurrences(kernel.audit,rhs,proof['dummy'])
    if [(o['token_position'],o['path']) for o in proof['occurrences']]!=[(o['token_position'],o['path']) for o in expected]:
        raise Missing('Missing or altered dummy occurrence')
    for occurrence in proof['occurrences']:
        if occurrence['closed_by'] not in remap:raise Missing('Occurrence points outside its proof')
        closing=next(s for s in proof['steps'] if s['id']==occurrence['closed_by'])
        source=(closing.get('context') or {}).get('source_path')
        if occurrence['closure'].get('direct'):
            if occurrence['closed_by']!=proof['root']:raise Missing('Direct closure is not the complete comparison')
            subtree=rhs
        else:
            if source is None or occurrence['path'][:len(source)]!=source:raise Missing('Closing step is not an enclosing source expression')
            subtree=rhs
            for argument in source:subtree=dict(subtree.args)[argument]
        a=kernel.audit.render(subtree);b=tuple(check.new if t==proof['dummy'] else t for t in a)
        if tuple(closing['conclusion'])!=formula(relation(a,b,subtree.typ)):
            raise Missing('Closing step does not prove the displayed source comparison')
    return True
