"""Check deployed bundles, source hashes, runtime hashes and Pages size."""
from pathlib import Path
from base64 import b64decode
from html import escape
import gzip
import hashlib
import json
import re
import sys
import zipfile
import argparse
from urllib.parse import unquote

PROJECT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(PROJECT))
from build_static_site import MODULES
from browser_runtime import report_main, validate_report
from essential_trace import count_by_uses, counts_page
from published_audits import native_version

ROOT = PROJECT / '_site'

def raw(item, key):
    data = (ROOT / item[key]).read_bytes()
    return gzip.decompress(data) if item.get('encoding') == 'gzip' else data

def native_block(path):
    data = (ROOT / path).read_bytes()
    assert path == 'databases/' + hashlib.sha256(data).hexdigest() + '.bin', path
    return gzip.decompress(data)

def validate_statements(native, labels, bundle_path):
    """Check all statement pages in source order without keeping the whole site open."""
    index = json.loads(native_block(native['statements']))
    assert bundle_path and index['bundle'] == bundle_path, 'Statement index belongs to another database'
    assert index['labels'] == native['labels'], 'Statement index belongs to another label table'
    assert isinstance(index['groups'], list) and index['groups'], 'Missing native statement groups'
    # Metamath writes "<TITLE>label - Explorer title</TITLE>". The title
    # suffix changes between the main database and individual mathboxes.
    title = re.compile(rb'<TITLE>\s*([^\s<]+)\s+-\s+.*?</TITLE>', re.I | re.S)
    document = re.compile(rb'\s*(?:<!DOCTYPE\s+HTML[^>]*>\s*)?<HTML\b[^>]*>\s*<HEAD>', re.I)
    body = re.compile(rb'</HEAD>\s*<BODY\b[^>]*>', re.I)
    closing = re.compile(rb'</BODY>\s*</HTML>\s*\Z', re.I)
    start = 0
    for end, path in index['groups']:
        assert type(end) is int and start < end <= len(labels), f'Invalid statement range {start}..{end}'
        block = native_block(path)
        block.decode('utf-8')  # The worker decodes every block strictly.
        # Locate separators rather than splitting and copying every HTML file.
        offset = 0
        for i in range(start, end):
            label = labels[i][0]
            stop = block.find(b'\0', offset)
            if i + 1 == end:
                assert stop == -1, f'Extra page or trailing separator after {label}'
                stop = len(block)
            else:
                assert stop >= 0, f'Missing page after {label}'
            assert document.match(block, offset, stop), f'Invalid document start for {label}'
            match = title.search(block, offset, stop)
            assert match and match[1] == label.encode(), f'Wrong statement at position {i+1}, expected {label}'
            assert body.search(block, match.end(), stop), f'Missing body for {label}'
            assert closing.search(block, max(offset, stop-128), stop), f'Incomplete native statement {label}'
            offset = stop + 1
        start = end
    assert start == len(labels), f'Only {start} of {len(labels)} native statements published'

def validate_native(native, bundle, *, bundle_path=None):
    for name, text in bundle['files'].items():
        assert (ROOT / native['original'][name]).read_bytes() == text.encode('utf-8')
    labels = json.loads(native_block(native['labels']))
    assert len({label for label, kind in labels if kind in ('$a', '$p')}) == len(labels)
    assert len(json.loads(native_block(native['descriptions']))) == len(labels)
    if 'source' in native:
        source = native['source']
        assert sum(len(native_block(path)) for path in source['parts']) == source['size']
    else:
        assert 'statements' in native, 'Missing both statement pages and rendering source'
    special = {'mmdefinitions.html', 'mmascii.html'}
    if 'statements' in native:
        assert special <= native.get('pages', {}).keys(), 'Missing native definition or symbol index'
        validate_statements(native, labels, bundle_path)
    if 'pages' in native:
        pages = native['pages']
        expected = {'mmtheorems.html'} | {f'mmtheorems{i+1}.html' for i in range((len(labels)+99)//100)}
        assert set(pages) - special == expected, 'Missing or unexpected theorem list pages'
        for filename, path in pages.items():
            assert native_block(path)[-128:].rstrip().lower().endswith(b'</html>'), filename
    return labels

def shipped_version():
    return {
        'audit_implementation': hashlib.sha256(b''.join((ROOT / 'python' / m).read_bytes() for m in MODULES)).hexdigest(),
        'verifier_hashes': {name: hashlib.sha256((ROOT / 'vendor' / name).read_bytes()).hexdigest()
                            for name in ('mmverify.py', 'lark.whl')},
    }


def validate_counts(html, axioms, table, selections, total):
    """Recount the essential columns from the traces, even on a cache hit."""
    all_counts = re.findall(r'<td>([\d,]+)</td><td>[\d,]+</td></tr>', html)
    assert len(all_counts) == len(axioms)
    # The original proof column includes formation theorems, whose proofs are
    # not in the logical traces. Check source ordering and the final total.
    all_counts = [int(n.replace(',', '')) for n in all_counts]
    assert all_counts == sorted(all_counts) and (not all_counts or all_counts[-1] == total)
    uses = [0] * len(axioms)
    last = [0] * (len(axioms)+1)
    for mask in selections:
        last[mask.bit_length()] += 1
        while mask:
            i = mask.bit_length()-1
            uses[i] += 1
            mask ^= 1 << i
    cumulative = last[0]
    rows = []
    for i, (_, name) in enumerate(axioms):
        cumulative += last[i+1]
        rows.append(dict(label=name, logical=table[i] is not None, uses=uses[i],
                         all_count=all_counts[i], essential_count=cumulative))
    count_by_uses(rows, selections)
    assert counts_page(rows) == html, 'Premise counts disagree with the published theorem traces'


def validate_views(item, report, labels):
    """Follow every content-addressed report link, including all theorem groups."""
    validate_report(report)
    audit = item['audit']
    assert hashlib.sha256((ROOT / audit['url']).read_bytes()).hexdigest() == audit['download_sha256']
    index = json.loads(native_block(audit['views']))
    assert index['report'] == audit['sha256'] and index['bundle'] == item['bundle']
    assert index['labels'] == item['native_input']['labels']
    shipped = shipped_version()
    assert index['checker'] == audit['compatibility'] == shipped
    assert all(report[k] == audit[k] == v for k, v in shipped.items())
    assert report['source_main'] == item['name'] and not report.get('verification_obligations')
    assert report['source_revision'] in native_block(index['summary']).decode()
    definitions = {row['label']: row for row in report['definitions']}
    assert set(index['certificates']) == definitions.keys()
    lemmas = report['restricted_lemmas']
    assert len(index['proofs']) == len(lemmas)
    def check_links(html):
        for i, name in re.findall(r'data-audit-proof="(\d+)" data-label="([^"]+)"', html):
            assert escape(lemmas[int(i)]['theorem']) == name, (i, name)
    for label, path in index['certificates'].items():
        html = native_block(path).decode()
        assert '<h2 id="certificate">' + escape(label) + '</h2>' in html, label
        check_links(html)
    for lemma, path in zip(lemmas,index['proofs']):
        html = native_block(path).decode()
        assert 'data-proof-label="' + escape(lemma['theorem']) + '"' in html
        assert 'class="proof-line"' in html
        check_links(html)

    positions = {label: i for i, (label, kind) in enumerate(labels) if kind == '$p'}
    axioms = [(i+1, label) for i, (label, kind) in enumerate(labels) if kind == '$a']
    table = json.loads(native_block(index['axioms']))
    assert len(table) == len(axioms)
    logical = defined = certified = 0
    base = set(report['base_axioms'])
    for i, ((number, label), row) in enumerate(zip(axioms, table)):
        if label not in definitions and label not in base:
            assert row is None, label
            continue
        assert row['label'] == label and row['number'] == number
        assert row['definition'] == (label in definitions)
        logical |= 1 << i
        if label in definitions:
            assert row['expression'] == definitions[label]['expression'], label
            defined |= 1 << i
            if definitions[label]['status'] == 'certified':
                certified |= 1 << i
    assert logical.bit_count() == len(base) + len(definitions)

    helpers = json.loads(native_block(index['helpers']))
    assert len(helpers) == len(set(helpers)) and set(helpers) <= positions.keys()
    # Reconstruct both displayed sets from the certificates for precisely
    # the omitted equations, including replacements inside other proofs.
    bits = {name: 1 << i for i, (_, name) in enumerate(axioms)}
    helper_bits = {name: 1 << i for i, name in enumerate(helpers)}
    replacements = {}
    for name, definition in definitions.items():
        if definition['status'] == 'certified':
            spec = definition['restricted_proof']
            replacements[bits[name]] = (
                sum(bits[n] for n in set(spec['premises'])),
                sum(helper_bits.get(n, 1 << len(helpers)) for n in spec['roots'] if n in positions))
    seen = set()
    size = index['group_size']
    assert isinstance(size, int) and size > 0
    selections = []
    for key, path in index['groups'].items():
        group = json.loads(native_block(path))
        assert key == str(group['number']) and group['rows']
        assert group['omitted'].keys() == group['rows'].keys()
        for label, row in group['rows'].items():
            assert label not in seen, label
            seen.add(label)
            assert positions[label] // size == group['number'], label
            assert len(row) == 7 and isinstance(row[4], int) and 0 <= row[4] <= certified.bit_count(), label
            used, needed, retained, protected = (
                int.from_bytes(b64decode(x, validate=True), 'little') for x in row[:4])
            support, witnesses = (int.from_bytes(b64decode(x, validate=True), 'little') for x in row[5:])
            # A certificate may itself use auxiliary definitions. Only
            # certified equations can disappear during reverse elimination.
            assert not support & ~(protected | retained | certified), label
            omitted = int.from_bytes(b64decode(group['omitted'][label], validate=True), 'little')
            assert not omitted & (~certified | protected) and omitted.bit_count() == row[4], label
            pending = omitted | (support & ~(protected | retained))
            expected = rules = 0
            while pending:
                bit = pending & -pending
                extra, roots = replacements[bit]
                expected |= extra
                rules |= roots
                pending ^= bit
            assert witnesses.bit_length() <= len(helpers), label
            assert (support, witnesses) == (expected, rules), label
            assert not used & ~retained and not needed & ~protected, label
            assert not retained & (~logical | certified) and not protected & ~defined, label
            selections.append(retained | protected)
    validate_counts(native_block(index['counts']).decode(), axioms, table, selections, len(positions))

def main():
    global ROOT
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--site',type=Path,default=ROOT)
    parser.add_argument('--require-statements',action='store_true',
                        help='Require pre-rendered native pages for every Orgerset assertion.')
    args=parser.parse_args()
    ROOT=args.site.resolve()
    assert (ROOT / 'index.html').is_file()
    assert (ROOT / '.nojekyll').is_file()
    site_bytes = 0
    for path in ROOT.rglob('*'):
        if path.is_file():
            # Pages receives an artifact. Git's per-blob limit applies to the
            # tracked sections, not the generated source download in this tree.
            site_bytes += path.stat().st_size
            assert '__pycache__' not in path.parts and path.suffix != '.pyc', path
    assert site_bytes <= 1024**3, f'Pages site exceeds 1 GiB: {site_bytes} bytes'
    manifest = json.loads((ROOT / 'databases.json').read_text(encoding='utf-8'))
    if args.require_statements:
        assert any(item['name'] == 'orgerset.mm' for item in manifest['databases']), 'Missing Orgerset database'
    for item in manifest['databases']:
        if item['name'] == 'orgerset.mm':
            assert 'audit' in item, 'Orgerset requires its matching prepared audit.'
            if args.require_statements:
                assert 'statements' in item.get('native_input', {}), 'Missing pre-rendered Orgerset statements'
        bundle_bytes = raw(item, 'bundle')
        digest = hashlib.sha256(bundle_bytes).hexdigest()
        suffix = '.json.gz' if item.get('encoding') == 'gzip' else '.json'
        assert unquote(Path(item['bundle']).name) == f"{item['name']}-{digest}{suffix}"
        bundle = json.loads(bundle_bytes)
        assert bundle['main'] == item['name'] and bundle['main'] in bundle['files']
        if 'native_input' in item:
            labels = validate_native(item['native_input'], bundle, bundle_path=item['bundle'])
        if 'audit' in item:
            audit = item['audit']
            report_bytes = raw(audit, 'url')
            assert hashlib.sha256(report_bytes).hexdigest() == audit['sha256']
            if args.require_statements:
                # A restored Pages manifest must still point to the exact
                # report in this release, even when its source hashes match.
                saved = (PROJECT / audit['file']).resolve()
                assert saved.parent == PROJECT
                digest = hashlib.sha256()
                opener = gzip.open if saved.name.lower().endswith('.gz') else open
                with opener(saved, 'rb') as stream:
                    for chunk in iter(lambda: stream.read(1024**2), b''):
                        digest.update(chunk)
                assert digest.hexdigest() == audit['sha256'], 'Cached audit differs from the saved report'
            report = json.loads(report_bytes)
            if report.get('format') == 'metamath-browser-saved-audit-v1':
                report = json.loads(report['report_json'])
            assert audit['backend'] in ('browser','native')
            assert report_main(report, audit['backend']) == audit['source_main'] == item['name']
            assert audit['compatibility'] == shipped_version()
            producer = audit['compatibility'] if audit['backend']=='browser' else native_version(PROJECT)
            assert producer and all(report[k] == audit[k] == v for k,v in producer.items())
            expected = {name: hashlib.sha256(source.encode('utf-8')).hexdigest()
                for name, source in bundle['files'].items()}
            assert {name.replace('\\', '/'): value for name, value in report['sources'].items()} == expected
            if args.require_statements:
                for name, digest in expected.items():
                    source = (PROJECT / name).resolve()
                    assert source.is_relative_to(PROJECT)
                    assert hashlib.sha256(source.read_bytes()).hexdigest() == digest, name
            if 'native_input' in item:
                validate_views(item, report, labels)
            else:
                validate_report(report)
        print('Validated:', item['name'], '(prepared audit)' if 'audit' in item else '')
    provenance = json.loads((ROOT / 'vendor/metamath/build-provenance.json').read_text())
    for name, digest in provenance['artifacts'].items():
        assert hashlib.sha256((ROOT / 'vendor/metamath' / name).read_bytes()).hexdigest() == digest
    # source_archive_sha256 identifies the original upstream archive; the bundled
    # archive contains the compiled sources, including the WebAssembly additions.
    with zipfile.ZipFile(ROOT / 'vendor/metamath/metamath-source.zip') as archive:
        for name, digest in provenance['sources'].items():
            assert hashlib.sha256(archive.read(name)).hexdigest() == digest, name
    print('Runtime integrity and publication file checks passed.')

if __name__ == '__main__':
    main()
