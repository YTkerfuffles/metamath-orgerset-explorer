"""Logical steps of the proofs shown in a definition audit.

All inputs come from the verified report and its matching database. The display
uses one-based numbers for logical steps only. Syntax applications reconstruct
the substitutions used by each step.
"""
from html import escape
from urllib.parse import quote


def link(label):
    return ('<a data-statement="'+escape(label)+'" href="'+quote(label,safe='._-')+
            '.html">'+escape(label)+'</a>')


def reference(label, proof=None):
    if type(proof) is int:
        return ('<a href="#proof" data-audit-proof="'+str(proof)+'" data-label="'+
                escape(label)+'">'+escape(label)+'</a>')
    return link(label)


def step_link(number):
    return '<a href="#step-'+str(number)+'">'+str(number)+'</a>'


def typography(symbols):
    from browser import SafeMath
    result = {}
    for token, html in symbols.items():
        safe = SafeMath()
        safe.feed(html)
        result[token] = ''.join(safe.parts)
    return result


class Formulas:
    """Use primes for renamed variables and subscripts for other local variables."""

    def __init__(self, symbols, types):
        self.symbols = symbols
        self.types = dict(types)
        self.alias = {}
        self.cache = {}
        self.taken = {self.display(v) for v in types}

    def display(self, token):
        return self.symbols[token] if token in self.symbols else escape(token)

    def fresh(self, sort, original=None):
        key = -1-len(self.alias)
        if original:
            name = self.display(original)+'′'
            while name in self.taken:
                name += '′'
        else:
            base = {'setvar':'𝑢', 'class':'𝐶', 'wff':'𝜒'}[sort]
            i = 1
            while base+'<sub>'+str(i)+'</sub>' in self.taken:
                i += 1
            name = base+'<sub>'+str(i)+'</sub>'
        self.taken.add(name)
        self.types[key] = sort
        self.alias[key] = name
        return key

    def token(self, value):
        if value not in self.cache:
            html = self.alias[value] if value in self.alias else self.display(value)
            sort = self.types.get(value)
            if sort in ('class','setvar','wff'):
                html = '<span class="'+sort+'">'+html+'</span>'
            self.cache[value] = html
        return self.cache[value]

    def __call__(self, tokens):
        if isinstance(tokens,str):
            tokens = tokens.split()
        return '<span class="math">'+' '.join(map(self.token,tokens))+'</span>'

    def pairs(self, pairs):
        return ', '.join(self(('(',v,',',w,')')) for v,w in pairs) or 'None'


def _types(statements, target):
    return {h.expression[1]:h.expression[0] for label in target.hypotheses
            if (h:=statements[label]).kind=='$f'}


def _inst(tokens, subst):
    return tuple(t for v in tokens for t in subst.get(v,(v,)))


def _step(label, ref, conclusion, premises, subst, dv=(), hypothesis=False):
    return dict(label=label,ref=ref,conclusion=tuple(conclusion),premises=premises,
                subst=subst,dv=dv,hypothesis=hypothesis)


def logical_steps(statements, lemmas, index, math):
    """Recover the assertion at every node, including nested theorem applications."""
    lemma = lemmas[index]
    target = statements[lemma['theorem']]
    private = [math.fresh(sort) for sort in lemma['locals']]
    expressions, numbers, steps = [], {}, []
    for i,(rule,*inputs) in enumerate(lemma['steps']):
        if type(rule) is int and rule < 0:
            key = private[-rule-1]
            expressions.append((math.types[key],key))
            continue
        ref = None
        if type(rule) is int:
            if rule >= index:
                raise ValueError('Invalid dependency in the proof of '+target.label)
            ref,rule = rule,lemmas[rule]['theorem']
        statement = statements[rule]
        subst,uses = {},[]
        for h,j in zip(statement.hypotheses,inputs,strict=True):
            hyp = statements[h]
            if hyp.kind=='$f':
                sort,var = hyp.expression
                if expressions[j][0]!=sort:
                    raise ValueError('Incorrect variable type in '+rule)
                subst[var] = expressions[j][1:]
        for h,j in zip(statement.hypotheses,inputs):
            hyp = statements[h]
            if hyp.kind=='$e':
                if expressions[j]!=_inst(hyp.expression,subst):
                    raise ValueError('Incorrect hypothesis in '+rule)
                uses.append(numbers[j])
        expr = _inst(statement.expression,subst)
        expressions.append(expr)
        if expr[0]!='|-':
            continue
        dv = [(a,b) for x,y in statement.disjoint
              for a in dict.fromkeys(subst[x]) if a in math.types
              for b in dict.fromkeys(subst[y]) if b in math.types]
        steps.append(_step(rule,ref,expr,uses,subst,dv,statement.kind=='$e'))
        numbers[i] = len(steps)
    if not steps or steps[-1]['conclusion']!=target.expression:
        raise ValueError('The displayed proof does not prove '+target.label)
    return steps


def comparison(row, math):
    """Combine the checked one-variable proofs in the same order as the .mm export."""
    roots = row.get('restricted_proof',{}).get('roots',{})
    proofs = row['backwards_proofs']
    copies = {p['dummy']:math.fresh(p['variable_types'][p['dummy']],p['dummy']) for p in proofs}
    rhs = tuple(row['replacement'].split())
    is_class = 'A' in row['identity_rules']['refl']['variables']

    def identity(left,right):
        if is_class:
            return ('|-',*left,'=',*right)
        return ('|-','(',*left,'<->',*right,')')

    current, steps, groups = {}, [], {}
    previous = None
    for p in proofs:
        dummy = p['dummy']
        names = {**current,p['fresh']:copies[dummy]}
        for v,sort in p['variable_types'].items():
            if v not in names and v not in math.types:
                names[v] = math.fresh(sort)
        def renamed(tokens):
            return tuple(names.get(t,t) for t in tokens)
        before = renamed(rhs)
        numbers = {}
        if len(proofs)>1:
            groups[len(steps)+1] = 'Rename '+math([dummy])+' to '+math([copies[dummy]])
        for step in p['steps']:
            label = step['theorem']
            uses = [numbers[n] for n in step['premises']]
            if [steps[n-1]['conclusion'] for n in uses]!=[renamed(q) for q in step['instantiated_premises']]:
                raise ValueError('Incorrect comparison step in '+row['label'])
            steps.append(_step(label,roots.get(label),renamed(step['conclusion']),uses,
                               {v:renamed(value) for v,value in step['substitution'].items()},
                               [renamed(d['pair']) for d in step['dv']]))
            numbers[step['id']] = len(steps)
        current[dummy] = copies[dummy]
        after = tuple(current.get(t,t) for t in rhs)
        part = numbers[p['root']]
        if steps[part-1]['conclusion']!=identity(before,after):
            raise ValueError('Wrong renaming result in '+row['label'])
        if previous is None:
            previous = part
        else:
            rule = row['identity_rules']['trans']
            values = dict(zip('ABC' if is_class else 'PQR',(rhs,before,after)))
            label = rule['theorem']
            uses = [(previous,part)[j] for j in rule['premises']]
            groups[len(steps)+1] = 'Combine the two results'
            steps.append(_step(label,roots.get(label),identity(rhs,after),uses,
                               {v:values[k] for k,v in rule['variables'].items()}))
            previous = len(steps)
    return steps,groups,copies,is_class


def _details(step,math):
    formula = math(step['conclusion'])
    if not step['subst'] and not step['dv']:
        return formula
    parts = ['<details class="step-info"><summary title="Show substitutions and variable conditions">'+
             formula+'</summary>']
    if step['subst']:
        parts.append('<b>Substitutions</b><dl>')
        for var,value in step['subst'].items():
            parts.append('<dt><span class="math">'+math.display(var)+'</span> ↦</dt><dd>'+math(value)+'</dd>')
        parts.append('</dl>')
    if step['dv']:
        distinct = {frozenset(p):p for p in step['dv']}
        parts.append('<p>Distinct variable pairs<br>'+math.pairs(distinct.values())+'</p>')
    return ''.join(parts)+'</details>'


def proof_table(steps, math, groups=None):
    out = ['<table class="certificate-proof"><thead><tr>'+
           ''.join('<th scope="col">'+s+'</th>' for s in ('Step','Hyp','Ref','Expression'))+
           '</tr></thead><tbody><!--proof-start-->']
    for i,step in enumerate(steps,1):
        if i>1 and (i-1)%30==0:
            out.append('<!--proof-page-->')
        if groups and i in groups:
            out.append('<tr class="proof-group"><th colspan="4">'+groups[i]+'</th></tr>')
        uses = ', '.join(map(step_link,step['premises']))
        if step['hypothesis']:
            ref = '<a href="#assumption-'+quote(step['label'],safe='._-')+'">'+escape(step['label'])+'</a>'
        else:
            ref = reference(step['label'],step['ref'])
        out.append('<tr id="step-'+str(i)+'" class="proof-line"><td class="proof-step">'+str(i)+
                   '</td><td class="proof-hyp">'+uses+'</td><td class="proof-ref">'+ref+
                   '</td><td class="proof-expression">'+
                   _details(step,math)+'</td></tr>')
    out.append('<!--proof-end--></tbody></table>')
    return ''.join(out)


def proof_page(statements, lemmas, index, symbols):
    """Render just one theorem. Linked proofs are fetched only when opened."""
    if type(index) is not int or not 0<=index<len(lemmas):
        raise ValueError('Unknown theorem proof')
    label = lemmas[index]['theorem']
    target = statements[label]
    math = Formulas(symbols,_types(statements,target))
    steps = logical_steps(statements,lemmas,index,math)
    out = ['<article class="audit-reader theorem-proof" data-proof-label="'+escape(label)+'">',
           '<button type="button" data-proof-back>← Back</button>',
           '<h2 id="proof">Proof of '+escape(label)+'</h2>']
    hyps = [statements[n] for n in target.hypotheses if statements[n].kind=='$e']
    if hyps:
        out.append('<h3>Hypotheses</h3>')
        for h in hyps:
            out.append('<p class="assumption" id="assumption-'+escape(h.label)+'"><b>'+
                       escape(h.label)+'</b> '+math(h.expression)+'</p>')
    out.append('<h3>Conclusion</h3><p class="proof-goal">'+math(target.expression)+'</p>')
    if target.disjoint:
        out.append('<p class="distinct">Distinct variable pairs &nbsp; '+math.pairs(target.disjoint)+'</p>')
    out.append('<h3>Proof</h3>'+proof_table(steps,math)+'<button type="button" data-proof-back>← Back</button></article>')
    return ''.join(out)
