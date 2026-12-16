"""Check the deployed bundles, source hashes, runtime hashes and GitHub file limit."""
from pathlib import Path
from base64 import b64decode
from html import escape
import gzip
import hashlib
import json
import sys
import zipfile
import argparse
from urllib.parse import unquote

PROJECT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(PROJECT))
from build_static_site import MODULES

ROOT = PROJECT / '_site'

def raw(item, key):
    data = (ROOT / item[key]).read_bytes()
    return gzip.decompress(data) if item.get('encoding') == 'gzip' else data

def native_block(path):
    data = (ROOT / path).read_bytes()
    assert path == 'databases/' + hashlib.sha256(data).hexdigest() + '.bin', path
    return gzip.decompress(data)

def validate_native(native, bundle):
    for name, text in bundle['files'].items():
        assert (ROOT / native['original'][name]).read_bytes() == text.encode('utf-8')
    labels = json.loads(native_block(native['labels']))
    assert len({label for label, kind in labels if kind in ('$a', '$p')}) == len(labels)
    assert len(json.loads(native_block(native['descriptions']))) == len(labels)
    source = native['source']
    assert sum(len(native_block(path)) for path in source['parts']) == source['size']
    if 'pages' in native:
        pages = native['pages']
        assert 'mmtheorems.html' in pages and 'mmtheorems1.html' in pages
        assert len(pages) == (len(labels) + 99) // 100 + 1
        for filename, path in pages.items():
            assert native_block(path).rstrip().lower().endswith(b'</html>'), filename
    return labels

def validate_views(item, report, labels):
    """Follow every content-addressed report link, including all theorem groups."""
    audit = item['audit']
    assert hashlib.sha256((ROOT / audit['url']).read_bytes()).hexdigest() == audit['download_sha256']
    index = json.loads(native_block(audit['views']))
    assert index['report'] == audit['sha256'] and index['bundle'] == item['bundle']
    assert index['labels'] == item['native_input']['labels']
    shipped = {
        'audit_implementation': hashlib.sha256(b''.join((ROOT / 'python' / m).read_bytes() for m in MODULES)).hexdigest(),
        'verifier_hashes': {name: hashlib.sha256((ROOT / 'vendor' / name).read_bytes()).hexdigest()
                            for name in ('mmverify.py', 'lark.whl')},
    }
    assert index['checker'] == audit['compatibility'] == shipped
    assert all(report[k] == audit[k] == v for k, v in shipped.items())
    assert report['source_main'] == item['name'] and not report.get('verification_obligations')
    assert report['source_revision'] in native_block(index['summary']).decode()
    assert b'Theorem premise counts' in native_block(index['counts'])
    definitions = {row['label']: row for row in report['definitions']}
    assert set(index['certificates']) == definitions.keys()
    for label, path in index['certificates'].items():
        assert ('Complete certificate: ' + escape(label) + '</h2>').encode() in native_block(path), label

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
            defined |= 1 << i
            if definitions[label]['status'] == 'certified':
                certified |= 1 << i
    assert logical.bit_count() == len(base) + len(definitions)

    helpers = json.loads(native_block(index['helpers']))
    assert len(helpers) == len(set(helpers)) and set(helpers) <= positions.keys()
    size = index['group_size']
    assert isinstance(size, int) and size > 0
    for key, path in index['groups'].items():
        group = json.loads(native_block(path))
        assert key == str(group['number']) and group['rows']
        for label, row in group['rows'].items():
            assert positions[label] // size == group['number'], label
            assert len(row) == 7 and isinstance(row[4], int) and 0 <= row[4] <= certified.bit_count(), label
            used, needed, retained, protected = (
                int.from_bytes(b64decode(x, validate=True), 'little') for x in row[:4])
            support, witnesses = (int.from_bytes(b64decode(x, validate=True), 'little') for x in row[5:])
            # A certificate may itself use auxiliary definitions. Only
            # certified equations can disappear during reverse elimination.
            assert not support & ~(protected | retained | certified), label
            assert witnesses.bit_length() <= len(helpers), label
            assert not used & ~retained and not needed & ~protected, label
            assert not retained & (~logical | certified) and not protected & ~defined, label

def main():
    global ROOT
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--site',type=Path,default=ROOT)
    ROOT=parser.parse_args().site.resolve()
    assert (ROOT / 'index.html').is_file()
    assert (ROOT / '.nojekyll').is_file()
    for path in ROOT.rglob('*'):
        if path.is_file():
            assert path.stat().st_size < 100 * 1024**2, f'GitHub file limit: {path}'
            assert '__pycache__' not in path.parts and path.suffix != '.pyc', path
    manifest = json.loads((ROOT / 'databases.json').read_text(encoding='utf-8'))
    for item in manifest['databases']:
        if item['name'] == 'orgerset.mm':
            assert 'audit' in item, 'Orgerset requires its matching prepared audit.'
        bundle_bytes = raw(item, 'bundle')
        digest = hashlib.sha256(bundle_bytes).hexdigest()
        suffix = '.json.gz' if item.get('encoding') == 'gzip' else '.json'
        assert unquote(Path(item['bundle']).name) == f"{item['name']}-{digest}{suffix}"
        bundle = json.loads(bundle_bytes)
        assert bundle['main'] == item['name'] and bundle['main'] in bundle['files']
        if 'native_input' in item:
            labels = validate_native(item['native_input'], bundle)
        if 'audit' in item:
            audit = item['audit']
            report_bytes = raw(audit, 'url')
            assert hashlib.sha256(report_bytes).hexdigest() == audit['sha256']
            report = json.loads(report_bytes)
            if report.get('format') == 'metamath-browser-saved-audit-v1':
                report = json.loads(report['report_json'])
            expected = {name: hashlib.sha256(source.encode('utf-8')).hexdigest()
                for name, source in bundle['files'].items()}
            assert {name.replace('\\', '/'): value for name, value in report['sources'].items()} == expected
            assert report['certificate_verified'] is True
            assert report['proof_verification']['status'] == 'passed'
            assert report['grammar_verification']['status'] == 'passed'
            if 'native_input' in item:
                validate_views(item, report, labels)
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
