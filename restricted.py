"""Compile and replay ordinary Metamath derivations under an exact definition scope."""


def decode(db, statement):
    """Return (label, child indices) nodes in proof order, with the root last.

    The caller verifies the source, including hypothesis scope, substitutions,
    and distinct variables. Saved subproofs share nodes in this representation.
    """
    proof = statement.proof
    nodes, stack = [], []

    def fail(message):
        raise ValueError(f'{statement.label}: {message}')

    def lookup(label):
        ref = db.statements.get(label)
        if label == '?' or ref is None or ref.kind not in ('$f', '$e', '$a', '$p'):
            fail(f'Invalid proof reference {label}')
        if ref.order >= statement.order:
            fail(f'Non-earlier proof reference {label}')
        return label, len(ref.hypotheses) if ref.kind in ('$a', '$p') else 0

    def apply(label, arity):
        if arity > len(stack):
            fail(f'Stack underflow applying {label}')
        args = ()
        if arity:
            args = tuple(stack[-arity:])
            del stack[-arity:]
        stack.append(len(nodes))
        nodes.append((label, args))

    if statement.kind != '$p' or not proof:
        fail('Expected a nonempty theorem proof')
    if proof[0] != '(':
        for label in proof:
            apply(*lookup(label))
    else:
        if ')' not in proof:
            fail('Unclosed compressed label list')
        end = proof.index(')')
        labels = [lookup(h) for h in statement.hypotheses]
        labels.extend(lookup(h) for h in proof[1:end])
        saved = []
        prefix = 0
        can_save = False
        for block in proof[end+1:]:
            for digit in block:
                if 'U' <= digit <= 'Y':
                    prefix = 5 * prefix + ord(digit) - ord('U') + 1
                elif 'A' <= digit <= 'T':
                    index = 20 * prefix + ord(digit) - ord('A')
                    prefix = 0
                    if index < len(labels):
                        apply(*labels[index])
                    elif index - len(labels) < len(saved):
                        stack.append(saved[index - len(labels)])
                    else:
                        fail('Compressed reference out of bounds')
                    can_save = True
                elif digit == 'Z' and can_save and not prefix:
                    saved.append(stack[-1])
                    can_save = False
                else:
                    fail(f'Invalid compressed instruction {digit}')
        if prefix:
            fail('Unfinished compressed reference')
    if len(stack) != 1:
        fail(f'Expected one final stack entry, got {len(stack)}')
    if stack[0] != len(nodes) - 1:
        nodes.append(nodes[stack[0]])
    return nodes


def require(condition, message):
    if not condition:
        raise ValueError(message)


def instantiate(tree, values):
    """A term is a variable or (formation label, *arguments in $f order)."""
    if isinstance(tree, tuple):
        return (tree[0], *(instantiate(child, values) for child in tree[1:]))
    return values[tree]


class Restrictions:
    """Produce actual Metamath proofs for helpers outside the allowed language.

    Scope is fixed by the defining expression, never expanded by a helper.
    A clean interface gets one reusable lemma. Otherwise inline its proof at
    the application so we can translate all intermediate syntax consistently.
    """
    def __init__(self, audit, report):
        self.audit = audit
        self.db = audit.db
        self.st = self.db.statements
        self.rows = {r['label']:r for r in report['definitions']}
        self.by_constructor = {}
        for name,row in self.rows.items():
            label = row.get('constructor') or audit.foundation_constructors.get(name)
            if label:
                self.by_constructor.setdefault(label,set()).add(name)
        self.exceptions = audit.foundation_labels
        self.equations = audit.ax_equations()
        self.lemmas = []
        self.checked = []
        self.cache = {}
        self.frames = {}
        self.terms = {}
        self.proofs = {}
        self.dependencies = {}
        self.types = {}
        self.templates = {}
        self.finished = set()

    def floats(self, label):
        if label not in self.types:
            self.types[label] = self.audit.types(self.st[label])
        return self.types[label]

    def term(self, tree):
        if tree.variable:
            return tree.variable
        args = dict(tree.args)
        return (tree.label, *(self.term(args[v]) for v in self.floats(tree.label)))

    def expression(self, label):
        if label not in self.terms:
            s = self.st[label]
            self.terms[label] = self.term(self.audit.g.parse(s.expression,s.order,self.floats(label)))
        return self.terms[label]

    def frame(self, label):
        if label not in self.frames:
            from definition_audit import constructors
            st = self.st[label]
            exprs = [st.expression]+[self.st[h].expression for h in st.hypotheses if self.st[h].kind=='$e']
            self.frames[label] = set()
            for expr in exprs:
                self.frames[label].update(constructors(self.audit.g.parse(expr,st.order,self.floats(label))))
        return self.frames[label]

    def scope(self, name):
        # Only occurrences on the RHS seed the closure. For an encountered
        # foundation the whole defining form is available, up to the cutoff.
        from definition_audit import constructors
        limit = self.st[name].order
        allowed,seen = set(),set()
        pending = list(constructors(self.audit.trees[name].args[1][1]))
        while pending:
            ctor = pending.pop()
            if ctor in seen:
                continue
            seen.add(ctor)
            for d in self.by_constructor.get(ctor,()):
                if d in self.exceptions:
                    if self.st[d].order < limit:
                        # An attached premise is not part of the expansion.
                        # If the proof uses this exception, restrictions()
                        # separately checks its entire frame, including $e.
                        st = self.st[d]
                        pending.extend(constructors(self.audit.g.parse(
                            st.expression, st.order, self.floats(d))))
                    continue
                require(d in self.finished and self.st[d].order < limit,
                        'Unverified or non-earlier expansion: '+d)
                allowed.add(d)
                pending.extend(constructors(self.audit.trees[d].args[1][1]))
        return allowed,seen

    def dag(self, label):
        if label not in self.proofs:
            self.proofs[label] = decode(self.db,self.st[label])
        return self.proofs[label]

    def leaves(self, label):
        """Transitive executed logical axioms. Ignore unused compression entries."""
        if label not in self.dependencies:
            s = self.st[label]
            if s.kind=='$a':
                deps = {label} if s.expression[0]=='|-' else set()
            else:
                require(s.kind=='$p','A hypothesis is not an assertion: '+label)
                deps = set()
                for ref in self.audit.executed_dependencies(s):
                    require(self.st[ref].order<s.order,'Non-earlier proof reference: '+ref)
                    deps.update(self.leaves(ref))
            self.dependencies[label] = frozenset(deps)
        return self.dependencies[label]

    def ordered(self, labels):
        return sorted(labels,key=lambda n:self.st[n].order)

    def rules(self, name):
        row = self.rows[name]
        proofs = row['backwards_proofs']
        require([p['dummy'] for p in proofs]==[d['name'] for d in row['dummies']],
                'Missing or duplicate dummy comparison: '+name)
        roots = {s['theorem'] for p in proofs for s in p['steps']}
        for role,rule in row['identity_rules'].items():
            if proofs or role=='refl':
                roots.add(rule['theorem'])
        require(all(self.st[x].order<self.st[name].order for x in roots),
                'Non-earlier comparison or identity rule: '+name)
        require(self.ordered(roots)==row['elimination_support'],'Inconsistent comparison rules: '+name)
        return roots

    def compile(self, label, banned):
        # A lemma is reusable only for an identical restriction on its proof,
        # including any new premises of the repairs. Always check its actual
        # axiom leaves again at its point of use.
        if not self.leaves(label).intersection(banned):
            return label
        key = (label,banned)
        if key not in self.cache:
            require(self.st[label].kind=='$p','Disallowed direct definition: '+label)
            require(self.clean(label,banned),'Cannot change a fixed comparison frame: '+label)
            proof = Translation(self,label,banned).build()
            index = len(self.lemmas)
            self.check_lemma(proof)
            self.lemmas.append(proof)
            self.cache[key] = index
        return self.cache[key]

    def clean(self,label,banned):
        return not any(self.rows[d]['constructor'] in self.frame(label) for d in banned)

    def restrictions(self, name, recorded=None):
        row = self.rows[name]
        allowed,vocabulary = self.scope(name)
        roots = self.rules(name)
        source = set().union(*(self.leaves(h) for h in roots))
        # Close over uses introduced by the replacement itself. These are
        # all strictly earlier. Nothing found here enlarges the allowlist.
        pending = (source & self.rows.keys()) - allowed - self.exceptions
        banned = set()
        while pending:
            d = max(pending,key=lambda x:self.st[x].order)
            pending.remove(d)
            require(d in self.finished and self.st[d].order < self.st[name].order,
                    'Uncertified or non-earlier definition in comparison: '+d)
            banned.add(d)
            extra = set().union(*(self.leaves(h) for h in self.rules(d)))
            pending.update((extra & self.rows.keys()) - allowed - self.exceptions - banned)
        banned = frozenset(banned)
        overrides = {}
        premises = set()
        for h in self.ordered(roots):
            rule = self.compile(h,banned) if recorded is None else recorded['roots'][h]
            overrides[h] = rule
            if type(rule) is int:
                require(0<=rule<len(self.checked),'Unknown restricted lemma')
                original,leaves,latest = self.checked[rule]
                require(original==h and latest<self.st[name].order,'Wrong lemma or late dependency: '+h)
            else:
                require(rule==h,'Unrelated comparison rule: '+h)
                leaves = self.leaves(h)
            premises.update(leaves)
        for h in premises:
            require(self.st[h].order<self.st[name].order,'Late axiom in comparison: '+h)
            require(h not in self.rows or h in allowed or h in self.exceptions,
                    'Forbidden definition in comparison: '+h)
            # A non-definitional axiom is fixed, including every $e.
            # It cannot extend the language admitted for this comparison.
            for ctor in self.frame(h):
                for dep in self.by_constructor.get(ctor,()):
                    require(dep in self.exceptions or dep in allowed,
                            'Out-of-scope constructor in retained premise '+h+': '+dep)
            require(h not in self.equations or self.equations[h] in vocabulary,
                    'Definition-shaped base axiom outside expansion: '+h)
        result = dict(roots=overrides,allowed=self.ordered(allowed),premises=self.ordered(premises),
                      removed=self.ordered(banned))
        if recorded is not None:
            require(result==recorded,'Mismatched restricted comparison: '+name)
        self.finished.add(name)
        return result

    def check_lemma(self, proof):
        """Replay ordinary proof instructions, independent of the translator.

        Variables local to a new proof may carry local DVs. Original variables
        have exactly the mandatory pairs of the original helper, never more.
        """
        label = proof['theorem']
        target = self.st[label]
        require(target.kind=='$p' and target.expression[0]=='|-','Invalid lemma frame')
        public = self.floats(label)
        dv = {frozenset(pair) for pair in target.disjoint}
        types = dict(public)
        for i,typ in enumerate(proof['locals']):
            require(typ in ('wff','class','setvar'),'Invalid private variable sort')
            types[-i-1] = typ
        expressions,used,leaves = [],set(),set()
        latest = target.order
        for i,(rule,*args) in enumerate(proof['steps']):
            require(all(type(j) is int and 0<=j<i for j in args),'Invalid lemma proof edge')
            used.update(args)
            if type(rule) is int and rule<0:
                require(rule in types and not args,'Unknown private variable')
                expressions.append((types[rule],rule))
                continue
            if type(rule) is int:
                require(rule<len(self.checked),'Unknown or forward lemma reference')
                name,deps,limit = self.checked[rule]
                s = self.st[name]
                latest = max(latest,limit)
                leaves.update(deps)
            else:
                s = self.st[rule]
                if s.kind in ('$f','$e'):
                    require(not args and rule in target.hypotheses,'Inactive proof hypothesis: '+rule)
                    expressions.append(s.expression)
                    continue
                leaves.update(self.leaves(rule))
                latest = max(latest,s.order)
            require(len(args)==len(s.hypotheses),'Wrong arity: '+s.label)
            subst = {}
            def inst(expr):
                return tuple(t for token in expr for t in subst.get(token,(token,)))
            for h,j in zip(s.hypotheses,args):
                hyp = self.st[h]
                if hyp.kind=='$f':
                    sort,var = hyp.expression
                    require(expressions[j][0]==sort,'Wrong type: '+s.label)
                    subst[var] = expressions[j][1:]
                else:
                    require(inst(hyp.expression)==expressions[j],'Wrong essential premise: '+s.label)
            for x,y in s.disjoint:
                for a in types.keys() & set(subst[x]):
                    for b in types.keys() & set(subst[y]):
                        require(a!=b and (a not in public or b not in public or frozenset((a,b)) in dv),
                                'Illegal DV substitution in '+label+' at '+s.label)
            expressions.append(inst(s.expression))
        require(expressions and expressions[-1]==target.expression,'Wrong lemma conclusion: '+label)
        require(len(used)==len(expressions)-1,'Dead instructions in restricted proof')
        self.checked.append((label,frozenset(leaves),latest))


class Translation:
    """Specialize one stored helper by replacing unwanted axiom applications."""
    def __init__(self, compiler, label, banned):
        self.c,self.label,self.banned = compiler,label,banned
        self.st = compiler.st
        self.macros = {compiler.rows[d]['constructor']:d for d in banned}
        self.floats = {self.st[h].expression[1]:h for h in self.st[label].hypotheses
                       if self.st[h].kind=='$f'}
        self.nodes,self.index,self.locals = [],{},[]
        self.syntax,self.copies,self.expanded = {},{},{}

    def fresh(self, typ):
        self.locals.append(typ)
        return -len(self.locals)

    def add(self, rule, args=()):
        key = (rule,*args)
        if key not in self.index:
            self.index[key] = len(self.nodes)
            self.nodes.append(list(key))
        return self.index[key]

    def body(self, d, args):
        # Left-hand parameter order can differ from mandatory float order.
        if d not in self.c.templates:
            lhs,rhs = (t for v,t in self.c.audit.trees[d].args)
            slots = dict(lhs.args)
            params = [slots[v].variable for v in self.c.floats(lhs.label)]
            self.c.templates[d] = params,self.c.term(rhs)
        params,rhs = self.c.templates[d]
        return dict(zip(params,args,strict=True)),rhs

    def choices(self,d,key):
        if key not in self.copies:
            self.copies[key] = {v['name']:self.fresh(v['type']) for v in self.c.rows[d]['dummies']}
        return self.copies[key]

    def expand(self,t):
        if not isinstance(t,tuple):
            return t
        if t not in self.expanded:
            op,*args = t
            if op in self.macros:
                d = self.macros[op]
                env,rhs = self.body(d,args)
                env.update(self.choices(d,t))
                result = self.expand(instantiate(rhs,env))
            else:
                result = (op,*(self.expand(x) for x in args))
            self.expanded[t] = result
        return self.expanded[t]

    def formation(self,t):
        if t not in self.syntax:
            if isinstance(t,tuple):
                result = self.add(t[0],[self.formation(x) for x in t[1:]])
            else:
                result = self.add(t if type(t) is int else self.floats[t])
            self.syntax[t] = result
        return self.syntax[t]

    def apply(self,label,env,premises):
        if label in self.banned:
            return self.replace(label,env)
        s = self.st[label]
        if not self.c.clean(label,self.banned):
            require(s.kind=='$p','Cannot expand a fixed axiom: '+label)
            return self.inline(label,env,premises)
        rule = self.c.compile(label,self.banned)
        children = iter(premises)
        args = []
        for h in s.hypotheses:
            hyp = self.st[h]
            if hyp.kind=='$f':
                args.append(self.formation(self.expand(env[hyp.expression[1]])))
            else:
                args.append(next(children))
        require(next(children,None) is None,'Extra premise at '+label)
        return self.add(rule,args)

    def inline(self,label,env,premises):
        s = self.st[label]
        local = dict(env)
        inputs = dict(zip((h for h in s.hypotheses if self.st[h].kind=='$e'),premises,strict=True))
        stack = []
        for name,args in self.c.dag(label):
            rule = self.st[name]
            if rule.kind=='$f':
                typ,v = rule.expression
                if v not in local:
                    local[v] = self.fresh(typ)
                value = local[v]
            elif rule.kind=='$e':
                value = inputs[name]
            else:
                values,hyps = {},[]
                for h,j in zip(rule.hypotheses,args):
                    hyp = self.st[h]
                    if hyp.kind=='$f':
                        values[hyp.expression[1]] = stack[j]
                    else:
                        hyps.append(stack[j])
                if rule.expression[0]=='|-':
                    value = self.apply(name,values,hyps)
                elif rule.kind=='$a':
                    value = (name,*values.values())
                else:
                    # A proved formation (e.g. weq) can be reconstructed
                    # canonically with just the grammar and floating leaves.
                    value = instantiate(self.c.expression(name),values)
            stack.append(value)
        return stack[-1]

    def basic(self,d,role,terms,proofs=()):
        row = self.c.rows[d]
        rule = row['identity_rules'][role]
        keys = ('A','B','C') if self.st[row['constructor']].expression[0]=='class' else ('P','Q','R')
        values = dict(zip(keys,terms))
        return self.apply(rule['theorem'],{v:values[k] for k,v in rule['variables'].items()},
                          [proofs[i] for i in rule['premises']])

    def compare(self,d,rhs,env,bridge):
        """Join the checked one-dummy comparisons at the supplied substitutions."""
        current = dict(env)
        initial = instantiate(rhs,current)
        accumulated = None
        for proof in self.c.rows[d]['backwards_proofs']:
            dummy = proof['dummy']
            before = instantiate(rhs,current)
            mapping = dict(current)
            mapping[proof['fresh']] = bridge[dummy]
            for var,typ in proof['variable_types'].items():
                if var not in mapping:
                    mapping[var] = self.fresh(typ)
            local = {}
            for step in proof['steps']:
                name = step['theorem']
                values = {}
                for var,tokens in step['substitution'].items():
                    key = (d,dummy,step['id'],var)
                    if key not in self.c.templates:
                        typ = self.c.floats(name)[var]
                        tree = self.c.audit.g.parse((typ,*tokens),self.st[d].order,proof['variable_types'])
                        self.c.templates[key] = self.c.term(tree)
                    values[var] = instantiate(self.c.templates[key],mapping)
                local[step['id']] = self.apply(name,values,[local[i] for i in step['premises']])
            current[dummy] = bridge[dummy]
            part = local[proof['root']]
            if accumulated is None:
                accumulated = part
            else:
                accumulated = self.basic(d,'trans',[initial,before,instantiate(rhs,current)],[accumulated,part])
        return accumulated

    def replace(self,d,env):
        row = self.c.rows[d]
        key = instantiate(self.c.term(self.c.audit.trees[d].args[0][1]),env)
        params,rhs = self.body(d,key[1:])
        left = {**params,**self.choices(d,key)}
        a = instantiate(rhs,left)
        if not row['dummies']:
            return self.basic(d,'refl',[a])
        bridge = {v['name']:self.fresh(v['type']) for v in row['dummies']}
        b = instantiate(rhs,env)
        middle = instantiate(rhs,{**params,**bridge})
        first = self.compare(d,rhs,left,bridge)
        second = self.compare(d,rhs,env,bridge)
        reverse = self.basic(d,'sym',[b,middle],[second])
        return self.basic(d,'trans',[a,middle,b],[first,reverse])

    def build(self):
        s = self.st[self.label]
        params = {v:v for v in self.floats}
        inputs = [self.add(h) for h in s.hypotheses if self.st[h].kind=='$e']
        end = self.inline(self.label,params,inputs)
        # Dropping a conditional equation can drop its supplied premises.
        # Keep only reachable nodes so there are no hidden or unused cites.
        used = {end}
        for i in range(end,-1,-1):
            if i in used:
                used.update(self.nodes[i][1:])
        remap = {old:new for new,old in enumerate(sorted(used))}
        steps = [[self.nodes[i][0],*(remap[j] for j in self.nodes[i][1:])] for i in remap]
        return dict(theorem=self.label,locals=self.locals,steps=steps)
