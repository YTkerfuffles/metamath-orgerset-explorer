"""Run the same four stages as the worker, using the bundled verifier and wheel."""
import gzip
import hashlib
import json
from pathlib import Path
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / 'web/vendor'), str(ROOT / 'web/vendor/lark.whl')]
import browser_runtime as runtime
from browser import Database
from published_audits import browser_version
from verification import unchanged


def main():
    source = ROOT / 'orgerset.mm'
    start = time.monotonic()
    last = -10
    def progress(message):
        nonlocal last
        elapsed = time.monotonic() - start
        if elapsed - last > 10:
            print(f'{elapsed:.1f}s {message}', flush=True)
            last = elapsed

    version = browser_version(ROOT)
    digest = hashlib.sha256(source.read_bytes()).hexdigest()
    runtime._db = Database(source)
    # Keep the strict parser's reductions for publication. No second LALR
    # construction or per-theorem search is needed during the Pages build.
    syntax = {}
    def collect(statement, constructors):
        if statement.kind in ('$e', '$p'):
            syntax[statement.label] = sorted(constructors)
    report = runtime.run_audit(progress, record_constructors=collect)
    report['statement_constructors'] = syntax
    print(report['proof_verification'], report['grammar_verification'], report['certificate_counts'])
    print('Review separately:', [r['label'] for r in report['definitions'] if r['status'] != 'certified'])
    if not report['certificate_verified']:
        raise RuntimeError(report['verification_obligations'])
    if (version != browser_version(ROOT) or any(report[k] != v for k, v in version.items())
            or report['sources'].get(source.name) != digest or not unchanged(report['sources'], ROOT)
            or runtime._db.changed()):
        raise RuntimeError('Database or checker changed during verification')
    report['execution'] = 'Local Python with the bundled browser checker'
    report['proof_verification']['title'] = 'Proof verification'
    report['proof_verification']['detail'] = 'Bundled mmverify.py verified every proof, including DV conditions.'
    target = source.with_name(source.name + '.definition-audit.json.gz')
    raw = json.dumps(report, separators=(',', ':')).encode()
    packed = gzip.compress(raw, compresslevel=6, mtime=0)
    temporary = target.with_suffix('.tmp')
    temporary.write_bytes(packed)
    temporary.replace(target)
    print('Wrote', target.name, 'for', digest, 'in', round(time.monotonic()-start, 2), 's')


if __name__ == '__main__':
    main()
