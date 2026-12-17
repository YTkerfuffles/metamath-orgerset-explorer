"""Verify restricted supporting lemmas and simultaneous dummy comparisons.

Run after generating the prepared report. Use --appendix FILE to keep the
verified ordinary Metamath statements for inspection or independent replay.
"""
import argparse
from collections import ChainMap
import gzip
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from types import SimpleNamespace

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from browser import Database, Statement
from definition_audit import Audit, TYPES
from restricted import decode


def number(index):
    """Encode a one-based Metamath proof reference."""
    prefix, digit = divmod(index-1, 20)
    result = chr(ord('A') + digit)
    while prefix:
        prefix, digit = divmod(prefix-1, 5)
        result = chr(ord('U') + digit) + result
    return result


def compressed(hypotheses, nodes):
    """Write the reachable DAG in postfix order, saving shared subproofs."""
    if not nodes:
        raise ValueError('Empty restricted proof')
    uses = [0] * len(nodes)
    uses[-1] = 1
    for i in reversed(range(len(nodes))):
        if uses[i]:
            for child in nodes[i][1]:
                uses[child] += 1
    if not all(uses):
        raise ValueError('Dead instruction in restricted proof')
    table = {name:i for i,name in enumerate(hypotheses, 1)}
    for i,(label,_) in enumerate(nodes):
        if uses[i]:
            table.setdefault(label, len(table)+1)
    saved, instructions = {}, []
    pending = [len(nodes)-1]
    while pending:
        i = pending.pop()
        if i < 0:  # All child proofs have now been written.
            i = ~i
            label, children = nodes[i]
            instructions.append(number(table[label]))
            if children and uses[i] > 1:
                saved[i] = len(table)+len(saved)+1
                instructions.append('Z')
        elif i in saved:
            instructions.append(number(saved[i]))
        else:
            pending.append(~i)
            pending.extend(reversed(nodes[i][1]))
    code = ''.join(instructions)
    return ('(', *list(table)[len(hypotheses):], ')',
            *(code[i:i+72] for i in range(0,len(code),72)))


class RestrictedProofs:
    """Recompute dependencies from executed original and exported instructions."""

    def __init__(self, db, prefix):
        self.db = db
        self.prefix = prefix
        self.lemmas = []
        self.generated = {}
        self.bits = {s.label:1<<i for i,s in enumerate(s for s in db.assertions if s.kind=='$a')}
        self.logical = sum(bit for label,bit in self.bits.items()
                           if db.statements[label].expression[0]=='|-')
        self.dependencies = {name:(bit, db.statements[name].order) for name,bit in self.bits.items()}

    def support(self, name):
        """Return all reachable axiom bits and the latest original rule."""
        pending = [(name, None)]
        while pending:
            label, children = pending.pop()
            if label in self.dependencies:
                continue
            statement = self.db.statements[label]
            if statement.kind != '$p':
                raise ValueError('Expected an assertion: '+label)
            if children is None:
                children = {ref for ref,_ in decode(self.db, statement)
                            if self.db.statements[ref].kind in ('$a','$p')}
                pending.append((label, children))
                pending.extend((child,None) for child in children if child not in self.dependencies)
            else:
                mask = 0
                for child in children:
                    mask |= self.dependencies[child][0]
                self.dependencies[label] = mask, statement.order
        return self.dependencies[name]

    def lemma(self, data, out):
        source = self.db.statements[data['theorem']]
        if (source.kind != '$p' or source.expression[0] != '|-'
                or any(t not in TYPES for t in data['locals'])):
            raise ValueError('Invalid restricted lemma frame: '+source.label)
        prefix = self.prefix+'L'+str(len(self.lemmas))+'.'
        label = prefix+'proof'
        order = len(self.db.statements)+2*len(self.lemmas)+1
        public = {h:prefix+'h'+str(i) for i,h in enumerate(source.hypotheses)}
        variables = {self.db.statements[h].expression[1]:prefix+'v'+str(i)
                     for i,h in enumerate(public) if self.db.statements[h].kind=='$f'}
        private = [prefix+'u'+str(i) for i in range(len(data['locals']))]
        leaves = {}

        def rename(expr):
            return tuple(variables.get(t,t) for t in expr)

        def leaf(name, kind, expr):
            leaves[name] = Statement(name,kind,expr,order=order-1)
            print(name,kind,*expr,'$.',file=out)

        print('${',file=out)
        if variables or private:
            print('$v',*variables.values(),*private,'$.',file=out)
        for h,new in public.items():
            hyp = self.db.statements[h]
            leaf(new,hyp.kind,rename(hyp.expression))
        for v,sort in zip(private,data['locals']):
            leaf(v+'.f','$f',(sort,v))
        for a,b in source.disjoint:
            print('$d',variables[a],variables[b],'$.',file=out)
        # Only private names can introduce additional disjointness.
        if len(private) > 1:
            print('$d',*private,'$.',file=out)
        if private:
            for v in variables.values():
                print('$d',v,*private,'$.',file=out)

        nodes = []
        view = SimpleNamespace(statements=ChainMap(leaves,self.generated,self.db.statements))
        for i,(rule,*args) in enumerate(data['steps']):
            if type(rule) is int and 0 <= rule < len(self.lemmas):
                ref = self.lemmas[rule][1]
            elif type(rule) is int and -len(private) <= rule < 0:
                ref = private[-1-rule]+'.f'
            elif isinstance(rule,str) and rule in public:
                ref = public[rule]
            elif (isinstance(rule,str) and rule in self.db.statements
                  and self.db.statements[rule].kind in ('$a','$p')):
                ref = rule
            else:
                raise ValueError(f'Invalid rule {rule} in {label}')
            if (len(args) != len(view.statements[ref].hypotheses)
                    or any(type(arg) is not int or not 0 <= arg < i for arg in args)):
                raise ValueError(f'Invalid arguments for {ref} at {label} step {i}')
            nodes.append((ref,args))
        mandatory = tuple(public.values())
        theorem = Statement(label,'$p',rename(source.expression),hypotheses=mandatory,
                            order=order,proof=compressed(mandatory,nodes))
        mask, latest = 0, source.order
        for ref,_ in decode(view,theorem):
            if ref not in leaves:
                bits, cutoff = self.support(ref)
                mask |= bits
                latest = max(latest,cutoff)
        print(label,'$p',*theorem.expression,'$=',*theorem.proof,'$.','$}',file=out)
        self.dependencies[label] = mask, latest
        self.generated[label] = theorem
        self.lemmas.append((source.label,label))

    def overrides(self, audit, row):
        spec = row['restricted_proof']
        roots = spec['roots']
        name = row['label']
        expected = {step['theorem'] for p in row['backwards_proofs'] for step in p['steps']}
        for role in (('refl','sym','trans') if row['dummies'] else ('refl',)):
            expected.add(row['identity_rules'][role]['theorem'])
        if set(roots) != set(row['elimination_support']) or expected != set(roots):
            raise ValueError('Incomplete restricted roots for '+name)
        overrides, mask = {}, 0
        for original, rule in roots.items():
            if type(rule) is int and 0 <= rule < len(self.lemmas):
                theorem, label = self.lemmas[rule]
                if theorem != original:
                    raise ValueError('Wrong restricted lemma for '+original)
            elif rule == original:
                label = original
            else:
                raise ValueError('Invalid restricted root for '+original)
            bits, latest = self.support(label)
            if latest >= self.db.statements[name].order or bits & self.bits[row['constructor']]:
                raise ValueError('Non-prefix proof for '+name+' via '+original)
            overrides[original] = label
            mask |= bits
        actual = {label for label,bit in self.bits.items() if bit & mask & self.logical}
        forbidden = (actual & audit.definition_labels) - set(spec['allowed']) - audit.foundation_labels
        if forbidden or actual != set(spec['premises']):
            raise ValueError(f'Incorrect restricted premises for {name}: '
                             f'{sorted(forbidden | (actual ^ set(spec["premises"])))}')
        return overrides


def verify_row(db, grammar, row, out, overrides, namespace):
    definition = db.statements[row['label']]
    typ = db.statements[row['constructor']].expression[0]
    rhs = row['replacement'].split()
    params = {item['name'] for item in row['parameters']}
    dummies = [item['name'] for item in row['dummies']]
    proofs = row['backwards_proofs']
    assert [p['dummy'] for p in proofs] == dummies
    prefix = namespace + str(definition.order) + '.'
    types = {}
    variables = {}
    steps = []

    def variable(sort):
        name = prefix + 'v' + str(len(types))
        types[name] = sort
        return name

    for h in definition.hypotheses:
        hyp = db.statements[h]
        if hyp.kind == '$f':
            sort, name = hyp.expression
            variables[name] = variable(sort)
    copies = {d:variable(types[variables[d]]) for d in dummies}
    fixed = {variables[p] for p in params}
    essential_vars = fixed | {variables[d] for d in dummies} | set(copies.values())

    def rename(tokens, mapping):
        return [mapping.get(t,t) for t in tokens]

    def identity(left,right):
        if typ == 'class':
            return ['|-', *left, '=', *right]
        return ['|-', '(', *left, '<->', *right, ')']

    def syntax(tree):
        if tree.variable:
            return [tree.variable + '.f']
        rule = db.statements[tree.label]
        assert rule.kind == '$a' and rule.order < definition.order and rule.label != row['constructor']
        result = []
        args = dict(tree.args)
        for h in rule.hypotheses:
            sort, name = db.statements[h].expression
            result.extend(syntax(args[name]))
        return result + [rule.label]

    def emit(label, substitution, premises, conclusion):
        theorem = db.statements[label]
        assert theorem.kind in ('$p','$a') and theorem.order < definition.order
        proof = []
        children = iter(premises)
        for h in theorem.hypotheses:
            hyp = db.statements[h]
            if hyp.kind == '$f':
                sort, name = hyp.expression
                proof.extend(syntax(grammar.parse([sort, *substitution[name]], definition.order, types)))
            else:
                proof.extend(next(children))
        assert next(children, None) is None
        step = prefix + 's' + str(len(steps))
        steps.append(' '.join([step, '$p', *conclusion, '$=', *proof, overrides[label], '$.']))
        return [v+'.f' for v in types if v in conclusion] + [step]

    def basic(name, expressions, premises, conclusion):
        match = row['identity_rules'][name]
        subst = {v:expressions[k] for k,v in match['variables'].items()}
        return emit(match['theorem'], subst, [premises[i] for i in match['premises']], conclusion)

    original = rename(rhs, variables)
    current = variables.copy()
    accumulated = None
    for p in proofs:
        d = p['dummy']
        mapping = current.copy()
        before = rename(rhs, current)
        mapping[p['fresh']] = copies[d]
        for name,sort in p['variable_types'].items():
            if name not in mapping:
                mapping[name] = variable(sort)
        local = {}
        for step in p['steps']:
            conclusion = rename(step['conclusion'], mapping)
            subst = {v:rename(tokens,mapping) for v,tokens in step['substitution'].items()}
            local[step['id']] = emit(step['theorem'], subst, [local[i] for i in step['premises']], conclusion)
        current[d] = copies[d]
        after = rename(rhs, current)
        endpoint = next(s for s in p['steps'] if s['id'] == p['root'])
        assert rename(endpoint['conclusion'], mapping) == identity(before,after)
        part = local[p['root']]
        if accumulated is None:
            accumulated = part
        else:
            keys = ('A','B','C') if typ == 'class' else ('P','Q','R')
            accumulated = basic('trans',dict(zip(keys,[original,before,after])),
                                [accumulated,part],identity(original,after))
    if accumulated is None:
        accumulated = basic('refl',{'A' if typ == 'class' else 'P': original},[],identity(original,original))
    final = identity(original,rename(rhs,current))
    from itertools import combinations
    print('${', file=out)
    for v,t in types.items():
        print('$v',v,'$.',v+'.f','$f',t,v,'$.',file=out)
    for a,b in combinations(types,2):
        if types[a]!='setvar' and types[b]!='setvar':
            continue
        if a in fixed and b in fixed:
            continue
        print('$d',a,b,'$.',file=out)
    assert set(final).intersection(types) <= essential_vars
    for line in steps:
        print(line,file=out)
    print(prefix+'J','$p',*final,'$=',*accumulated,'$.','$}',file=out)


def write_appendix(db, report, out, namespace):
    audit = Audit(db)
    proofs = RestrictedProofs(db, namespace)
    print(file=out)
    for lemma in report['restricted_lemmas']:
        proofs.lemma(lemma, out)
    rows = [r for r in report['definitions'] if r['status']=='certified']
    for row in rows:
        overrides = proofs.overrides(audit, row)
        verify_row(db,audit.g,row,out,overrides,namespace)
    return len(rows)


def verify(source, report, executable, appendix=None):
    raw = source.read_bytes()
    if report['sources'] != {source.name:hashlib.sha256(raw).hexdigest()}:
        raise ValueError('The report does not match this single-file source')
    namespace = 'CertReview'
    while namespace.encode() in raw:
        namespace += '_'
    with tempfile.TemporaryDirectory() as folder:
        combined = Path(folder)/'comparison-proofs.mm'
        combined.write_bytes(raw)
        del raw
        extra = Path(folder)/'appendix.mm'
        with extra.open('w',encoding='utf-8',newline='\n') as out:
            count = write_appendix(Database(combined),report,out,namespace)
        with combined.open('ab') as out, extra.open('rb') as src:
            shutil.copyfileobj(src,out)
        check = subprocess.run([str(executable)],cwd=folder,text=True,
                               input='set scroll continuous\nread comparison-proofs.mm\nverify proof *\nexit\n',
                               capture_output=True,check=True,timeout=900)
        if 'All proofs in the database were verified' not in check.stdout or '?Error' in check.stdout:
            raise ValueError('Native proof checking failed\n'+check.stdout[-6000:])
        if appendix:
            with appendix.open('xb') as out, extra.open('rb') as src:
                shutil.copyfileobj(src,out)
    return count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source',type=Path,default=ROOT/'orgerset.mm')
    parser.add_argument('--report',type=Path,help='Source audit JSON or gzipped JSON')
    parser.add_argument('--metamath',type=Path,default=ROOT/'tools/metamath.exe')
    parser.add_argument('--appendix',type=Path,help='New .mm file for the verified appendix')
    args = parser.parse_args()
    path = args.report or args.source.with_suffix('.mm.definition-audit.json.gz')
    reader = gzip.open if path.suffix == '.gz' else open
    with reader(path,'rt',encoding='utf-8') as f:
        report = json.load(f)
    if 'report_json' in report:
        report = json.loads(report['report_json'])
    count = verify(args.source,report,args.metamath.resolve(),args.appendix)
    print(f"Native Metamath verified {len(report['restricted_lemmas'])} restricted lemmas "
          f"and {count} simultaneous comparison theorems with their premises.")


if __name__ == '__main__':
    main()
