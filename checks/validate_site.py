"""Check the deployed bundles, source hashes, runtime hashes and GitHub file limit."""
from pathlib import Path
import gzip
import hashlib
import json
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
    total = 0
    for path in ROOT.rglob('*'):
        if path.is_file():
            size = path.stat().st_size
            total += size
            assert size < 100 * 1024**2, f'GitHub file limit: {path}'
            assert '__pycache__' not in path.parts and path.suffix != '.pyc', path
    assert total < 1024**3, 'Published site exceeds the GitHub Pages size limit.'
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
        browse = ROOT / item['browse']
        index = json.loads(gzip.decompress((browse / 'index.json.gz').read_bytes()))
        assert len(index) == len({row[0] for row in index})
        for number in range(1, len(index) + 1):
            assert (browse / f'{number}.html.gz').is_file(), f'Missing statement {number}'
        contents = gzip.decompress((browse / 'mmtheorems.html.gz').read_bytes())
        assert b'Table of Contents' in contents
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
