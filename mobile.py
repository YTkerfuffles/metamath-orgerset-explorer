"""Prepare published Orgerset for native browsing without a second Python runtime."""
import gzip
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import tempfile


def publish_native_input(root, output, item, typesetting, db=None, *, statements=False, renderer=None):
    """Export authenticated native pages or local on-demand rendering inputs."""
    from browser import Database
    from native_html import prepare

    root, output = Path(root), Path(output)
    if db is None:
        db = Database(root / item['name'], root)
    target = output / 'databases'
    target.mkdir(exist_ok=True)

    def write(raw, suffix):
        digest = hashlib.sha256(raw).hexdigest()
        path = target / (digest + suffix)
        path.write_bytes(raw)
        return path.relative_to(output).as_posix()

    def packed(raw):
        # A lost connection only costs one small chunk. Verify chunks before
        # passing any data to the renderer, including on a non-HTTPS localhost.
        data = gzip.compress(raw, compresslevel=4, mtime=0)
        return write(data, '.bin')

    def index(entries):
        return packed(json.dumps(entries, separators=(',', ':')).encode())

    result = {
        'original': {name.relative_to(root).as_posix(): write(name.read_bytes(), '.mm')
                     for name in db.files},
        'labels': index([(s.label, s.kind) for s in db.assertions]),
        'descriptions': index([s.description.casefold() for s in db.assertions]),
    }
    with tempfile.TemporaryDirectory() as directory:
        source = Path(prepare(db, directory, typesetting))
        if statements:
            from native_publish import publish_statements
            publish_statements(root,source,item,result,db,packed,index,renderer)
            return result
        result['source'] = {'size': source.stat().st_size, 'parts': []}
        with source.open('rb') as stream:
            for part in iter(lambda: stream.read(3 * 1024**2), b''):
                result['source']['parts'].append(packed(part))

        # The release builder has Node. A Python-only local export still works
        # by using the same Wasm module on demand in the browser.
        node = shutil.which('node')
        if node:
            pages = Path(directory) / 'pages'
            pages.mkdir()
            subprocess.run([node, root / 'tools' / 'publish-native.cjs', source, item['name'], pages],
                           cwd=root, check=True)
            result['pages'] = {p.name: packed(p.read_bytes()) for p in sorted(pages.glob('*.html'))}
    return result
