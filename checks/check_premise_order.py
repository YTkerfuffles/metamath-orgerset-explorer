"""Recount published logical premises and check both use orders.

Run from the repository root with python checks/check_premise_order.py _site.
"""
from base64 import b64decode
from collections import Counter
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from browser import Database
from checks import validate_site as site
from essential_trace import EssentialTrace


def cumulative_by_use(order, bits, masks):
    """Recount by the maximum rank of each theorem's displayed premises."""
    ranks = {bits[name].bit_length(): rank for rank, name in enumerate(order, 1)}
    completed = Counter()
    for mask, multiplicity in masks.items():
        last = 0
        while mask:
            bit = mask.bit_length()
            last = max(last, ranks[bit])
            mask ^= 1 << (bit-1)
        completed[last] += multiplicity
    total = completed[0]  # Theorems with no premises count from the first row.
    result = {}
    for i, name in enumerate(order, 1):
        total += completed[i]
        result[name] = total
    assert total == sum(masks.values())
    return result


def main():
    site.ROOT = Path(sys.argv[1] if len(sys.argv)>1 else '_site').resolve()
    manifest = json.loads((site.ROOT / 'databases.json').read_bytes())
    item = next(x for x in manifest['databases'] if x['name']=='orgerset.mm')
    data = json.loads(site.native_block(item['audit']['views']))
    db = Database(ROOT/item['name'])
    report = json.loads(site.raw(item['audit'],'url'))
    if 'report_json' in report:
        report = json.loads(report['report_json'])
    trace = EssentialTrace(db,report)
    # Independently enumerate the bits actually shown in each trace.
    frequencies = Counter()
    last_essential = Counter()
    masks = Counter()
    last_any = Counter(trace.proof_mask(s.label).bit_length() for s in db.assertions if s.kind=='$p')
    seen = set()
    count = with_support = 0
    raw_total = baseline_total = essential_total = 0
    shorter = grew = grew_with_language = 0
    examples = {}
    for path in data['groups'].values():
        group = json.loads(site.native_block(path))
        for label,row in group['rows'].items():
            bits = int.from_bytes(b64decode(row[2]),'little') | int.from_bytes(b64decode(row[3]),'little')
            # Independent fixed-point check. Every omitted equation, including
            # a witness's own intermediate equations, must be accounted for.
            used = trace.proof_mask(label) & trace.logical
            needed = int.from_bytes(b64decode(row[1]),'little')
            support = int.from_bytes(b64decode(row[5]),'little')
            base = (used | support) & ~trace.hidden
            assert bits == base | needed | trace.frame_definitions(base), label
            assert (used & ~bits).bit_count() == row[4], label
            assert int.from_bytes(b64decode(group['omitted'][label]), 'little') == used & ~bits, label
            omitted = (used | support) & ~bits
            required = 0
            while omitted:
                i = omitted.bit_length()-1
                required |= trace.elimination(i)[0]
                omitted ^= 1<<i
            assert required == support, label
            # Orgerset regression: adding the comparison witnesses must not
            # protect any extra ordinary definition. The original statement,
            # hypotheses, retained axioms and exceptions fix the vocabulary.
            original = needed | trace.frame_definitions(used & ~trace.hidden)
            assert not bits & trace.hidden & ~original, label
            before = used.bit_count()
            baseline = (used | original).bit_count()
            after = bits.bit_count()
            raw_total += before
            baseline_total += baseline
            essential_total += after
            shorter += after < before
            grew += after > before
            grew_with_language += after > baseline
            if label in ('syl','cbvopab1v','cbvopab2v','elxp','pick','rvclt','rmfinal','wgftbinomial'):
                examples[label] = (before,baseline,after)
            assert label not in seen, label
            seen.add(label)
            last_essential[bits.bit_length()] += 1
            masks[bits] += 1
            count += 1
            with_support += bool(row[5])
            assert not bits & ~trace.logical, label
            while bits:
                i = bits.bit_length()-1
                frequencies[trace.axioms[i].label] += 1
                bits ^= 1 << i
    assert count == sum(s.kind=='$p' and s.expression[0]=='|-' for s in db.assertions)
    html = site.native_block(data['counts']).decode()
    entries = re.findall(r'<tr data-source="(\d+)" data-uses="(-?\d+)">(.*?)</tr>',html)
    assert len(entries)==len(trace.axioms)
    # Sort each direction from the original order so ties always stay in
    # source order. Reversing the descending list would also reverse ties.
    logical = [s.label for s in trace.axioms if s.expression[0]=='|-']
    order = sorted(logical,key=lambda label:-frequencies[label])
    descending = cumulative_by_use(order, trace.bits, masks)
    ascending = cumulative_by_use(sorted(logical,key=frequencies.__getitem__), trace.bits, masks)
    cumulative, essential = last_any[0], last_essential[0]
    for i,(s,(source_order,uses,cells)) in enumerate(zip(trace.axioms,entries),1):
        assert int(source_order)==i and f'data-statement="{s.label}"' in cells
        cumulative += last_any[i]
        essential += last_essential[i]
        if s.expression[0]=='|-':
            assert int(uses)==frequencies[s.label],s.label
            desc, asc = descending[s.label], ascending[s.label]
            ranked = f'<td data-descending="{desc:,}" data-ascending="{asc:,}">{desc:,}</td>'
        else:
            assert int(uses)==-1 and not frequencies[s.label]
            ranked = '<td>—</td>'
        displayed = re.findall(r'<td\b[^>]*>.*?</td>', cells)
        assert displayed==[f'<td>{i:,}</td>',f'<td>{int(uses):,}</td>' if int(uses)>=0 else '<td>—</td>',
                           ranked,f'<td>{cumulative:,}</td>',f'<td>{essential:,}</td>'],s.label
    ranks = {name:i for i,name in enumerate(order)}
    edges = {(d,label) for label in order for d in trace.statement_definitions(label) if d!=label}
    reversals = sorted((d,label) for d,label in edges if ranks[d]>ranks[label])
    later = [(d,label) for d,label in reversals if db.statements[d].order<db.statements[label].order]
    print(count,'logical theorem traces,',with_support,'with conservativity support,',len(order),'logical premises.')
    print('Stored proof, proof plus statement definitions, essential:',raw_total,baseline_total,essential_total)
    print('Shorter than stored proof:',shorter,'longer:',grew,'longer than proof plus statement definitions:',grew_with_language)
    print('Examples (stored, with statement definitions, essential):',examples)
    print('Highest counts:',[(label,frequencies[label]) for label in order[:10]])
    print(len(edges),'definition dependencies,',len(reversals),'reversed pairs including forward references.')
    print('Reversals:',[(d,frequencies[d],label,frequencies[label]) for d,label in reversals[:20]])
    print('Reversals of previously ordered pairs:',len(later))
    assert not later, later[:20]

    # A definition can occur in a theorem's statement without being
    # eliminated. Its certificate is then unnecessary for that use.
    # Report the separate question of replaying the existing certificates
    # if someone tries to put the source itself in this order.
    proof_pairs = []
    for i,s in enumerate(trace.axioms):
        if trace.rows.get(s.label,{}).get('status')!='certified':
            continue
        mask,_ = trace.elimination(i)
        while mask:
            j = mask.bit_length()-1
            support = trace.axioms[j].label
            assert j<i, (support,s.label)
            if ranks[support]>ranks[s.label]:
                proof_pairs.append((support,s.label))
            mask ^= 1<<j
    print(len(proof_pairs),'certificate prerequisites would move after the definitions they support.')
    print('Examples:',proof_pairs[:5])


if __name__=='__main__':
    main()
