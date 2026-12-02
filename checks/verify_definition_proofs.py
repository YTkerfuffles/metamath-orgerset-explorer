"""Verify every certified simultaneous dummy comparison with native Metamath.

Run from the explorer root after generating its prepared report. The temporary
database appends ordinary $p statements, using a private typed proof frame
with no essential hypotheses. All original proof and syntax references are
restricted to the prefix preceding the definition under review.
"""
import gzip
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from browser import Database
from definition_audit import Grammar


def verify_row(db, grammar, row, rules, out):
    definition = db.statements[row['label']]
    typ = db.statements[row['constructor']].expression[0]
    rhs = row['replacement'].split()
    params = {item['name'] for item in row['parameters']}
    dummies = [item['name'] for item in row['dummies']]
    proofs = row['backwards_proofs']
    assert [p['dummy'] for p in proofs] == dummies
    prefix = 'CertReview' + str(definition.order) + '.'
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
        steps.append(' '.join([step, '$p', *conclusion, '$=', *proof, label, '$.']))
        return [v+'.f' for v in types if v in conclusion] + [step]

    def basic(name, expressions, premises, conclusion):
        match = next(rule for rule in rules[name + ':' + typ]
                     if rule['theorem'] in row['local_support_theorems'])
        mapping = match['checked_schema']['matching_variables']
        subst = {v:expressions[k] for k,v in mapping.items()}
        return emit(match['theorem'], subst, [premises[i] for i in match['premise_indices']], conclusion)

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


def main():
    source = ROOT/'orgerset.mm'
    with gzip.open(ROOT/'orgerset.mm.definition-audit.json.gz','rt',encoding='utf-8') as f:
        report = json.load(f)
    if 'report_json' in report:
        report = json.loads(report['report_json'])
    assert report['sources'] == {source.name:hashlib.sha256(source.read_bytes()).hexdigest()}
    db = Database(source)
    grammar = Grammar(db)
    from collections import defaultdict
    rules = defaultdict(list)
    for rule in report['support_rules']:
        rules[rule['rule']].append(rule)
    rows = [r for r in report['definitions'] if r['status']=='certified']
    with tempfile.TemporaryDirectory() as folder:
        combined = Path(folder)/'comparison-proofs.mm'
        shutil.copyfile(source, combined)
        with combined.open('a',encoding='utf-8') as out:
            print(file=out)
            for row in rows:
                verify_row(db,grammar,row,rules,out)
        check = subprocess.run([str(ROOT/'tools/metamath.exe')],cwd=folder,text=True,
                               input='set scroll continuous\nread comparison-proofs.mm\nverify proof *\nexit\n',
                               capture_output=True,check=True,timeout=900)
        assert 'All proofs in the database were verified' in check.stdout and '?Error' not in check.stdout, check.stdout[-6000:]
    print(f'Native Metamath verified all {len(rows)} simultaneous comparison theorems and their premises.')


if __name__ == '__main__':
    main()
