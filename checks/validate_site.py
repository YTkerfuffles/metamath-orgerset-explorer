"""Check the deployed bundles, source hashes, runtime hashes and GitHub file limit."""
from pathlib import Path
import gzip
import hashlib
import json
import re
import zipfile
import argparse
from urllib.parse import unquote

ROOT = Path(__file__).resolve().parents[1] / '_site'

def raw(item, key):
    data = (ROOT / item[key]).read_bytes()
    return gzip.decompress(data) if item.get('encoding') == 'gzip' else data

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
    embedded = re.search(r'<script type="application/json" id="published-databases">(.*?)</script>',
                         (ROOT / 'index.html').read_text(encoding='utf-8'), re.DOTALL)
    assert embedded and json.loads(embedded[1]) == manifest
    for item in manifest['databases']:
        if item['name'] == 'orgerset.mm':
            assert 'audit' in item, 'Orgerset requires its matching prepared audit.'
        bundle_bytes = raw(item, 'bundle')
        digest = hashlib.sha256(bundle_bytes).hexdigest()
        suffix = '.json.gz' if item.get('encoding') == 'gzip' else '.json'
        assert unquote(Path(item['bundle']).name) == f"{item['name']}-{digest}{suffix}"
        bundle = json.loads(bundle_bytes)
        assert bundle['main'] == item['name'] and bundle['main'] in bundle['files']
        assert {source['name'] for source in item['source_files']} == set(bundle['files'])
        for source in item['source_files']:
            assert b''.join((ROOT / part).read_bytes() for part in source['parts']) == (ROOT / source['url']).read_bytes()
            source_bytes = raw({**source, 'encoding': item.get('encoding')}, 'url')
            assert len(source_bytes) == source['size']
            assert source_bytes == bundle['files'][source['name']].encode('utf-8')
        if 'native_input' in item:
            native = item['native_input']
            assert set(native) == {'source','index'}
            for name, entry in native.items():
                unpacked = gzip.decompress(b''.join((ROOT / part).read_bytes() for part in entry['parts']))
                assert len(unpacked) == entry['size'], name
                if name == 'index':
                    rows = json.loads(unpacked)
                    assert all(len(row) == 3 and row[1] in {'$a','$p'} for row in rows)
                    assert len({row[0] for row in rows}) == len(rows)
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
        print('Validated:', item['name'], '(prepared audit)' if 'audit' in item else '')
    runtime_dir = ROOT / 'vendor/pyodide'
    runtime_parts = json.loads((runtime_dir / 'runtime-parts.json').read_text())
    assert set(runtime_parts) == {'pyodide.asm.wasm', 'python_stdlib.zip'}
    for name, item in runtime_parts.items():
        original = (runtime_dir / name).read_bytes()
        assert len(original) == item['size']
        assert b''.join((runtime_dir / part).read_bytes() for part in item['parts']) == original
    for name in ('metamath','metamath-low-memory'):
        vendor = ROOT / 'vendor' / name
        provenance = json.loads((vendor / 'build-provenance.json').read_text())
        for name, digest in provenance['artifacts'].items():
            assert hashlib.sha256((vendor / name).read_bytes()).hexdigest() == digest
        # The source archive includes the sources and the WebAssembly additions.
        with zipfile.ZipFile(vendor / 'metamath-source.zip') as archive:
            for name, digest in provenance['sources'].items():
                assert hashlib.sha256(archive.read(name)).hexdigest() == digest, name
    print('Runtime integrity and publication file checks passed.')

if __name__ == '__main__':
    main()
