"""Compare prepared premises against the interactive, tree-parsing path.

Run python checks/test_published_views.py for small fixtures.
Add --site _site to check a sample of the current Orgerset export as well.
"""
from base64 import b64decode
from ast import literal_eval
import gzip
import hashlib
import json
from pathlib import Path
import re
import shutil
import sys
import tempfile
import unittest
from unittest.mock import patch

PROJECT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(PROJECT), str(PROJECT / 'web/vendor'), str(PROJECT / 'web/vendor/lark.whl')]
from browser import Database
import browser_runtime as runtime
from checks import validate_site as site
from essential_trace import EssentialTrace
from published_views import publish_views
from published_audits import browser_version, native_version
from build_static_site import MODULES, SUPPORT_MODULES
import test_certificates


def compare_premises(item, report, db, samples=None):
    trace = EssentialTrace(db, report)
    index = json.loads(site.native_block(item['audit']['views']))
    logical = [s.label for s in db.assertions if s.kind == '$p' and s.expression[0] == '|-']
    sample = set(logical if samples is None else logical[::max(1, len(logical)//samples)])
    helpers=json.loads(site.native_block(index['helpers']))
    seen = set()
    for path in index['groups'].values():
        group = json.loads(site.native_block(path))
        for name, row in group['rows'].items():
            assert name not in seen, name
            seen.add(name)
            if name not in sample:
                continue
            # Interactive lookup independently parses the theorem and all its
            # essential hypotheses with Grammar.parse, without LALR metadata.
            expected = trace.trace(name)
            used, needed, retained, protected = (
                int.from_bytes(b64decode(x), 'little') for x in row[:4])
            assert needed == trace.definition_mask(name), name
            assert used == trace.proof_mask(name) & retained, name
            assert retained | protected == sum(trace.bits[r['label']] for r in expected['premises']), name
            support, witnesses = (int.from_bytes(b64decode(x), 'little') for x in row[5:])
            assert {h for i,h in enumerate(helpers) if witnesses & (1<<i)} == set(expected['conservativity_theorems'])
            assert support & (retained | protected) == sum(trace.bits[r['label']] for r in expected['premises']
                                  if 'Used in a conservativity proof' in r['reasons'])
            assert support & ~(retained | protected) == sum(
                trace.bits[label] for label in expected['excluded_conservativity_definitions'])
            assert row[4] == len(expected['excluded_auxiliary_definitions']), name
            assert int.from_bytes(b64decode(group['omitted'][name]), 'little') == sum(
                trace.bits[n] for n in expected['excluded_auxiliary_definitions']), name
    assert seen == set(logical), seen.symmetric_difference(logical)
    return len(sample)


class PublicationVersions(unittest.TestCase):
    def test_checker_fingerprints_and_worker_modules_match(self):
        worker = (PROJECT / 'web/browser-worker.js').read_text(encoding='utf-8')
        modules = literal_eval(re.search(r'const modules=(\[.*?\]);', worker)[1])
        self.assertIn('restricted.py', MODULES)
        self.assertEqual(tuple(modules), MODULES + SUPPORT_MODULES)
        self.assertEqual(browser_version(PROJECT), runtime.implementation_info())
        from site_server import LocalSite
        site = LocalSite(PROJECT)
        self.addCleanup(site.close)
        self.assertEqual(native_version(PROJECT)['audit_implementation'], site.loaded_implementation)


class PreparedViews(unittest.TestCase):
    def setUp(self):
        fixture = test_certificates.Certificates()
        fixture.setUp()
        self.addCleanup(fixture.doCleanups)
        fixture.wrap(True)
        source = fixture.source + """
            syntax $p class A $= cA $.
            direct $p |- F ph = F ph $= wph cf refl $.
            ${ hyp $e |- F ph = A $. hyp-only $p |- A = A $= cA refl $. $}
            ${ temp $e |- A = B $. ax-end $a |- x = x $. $}
            $d x ph $.
            hidden $p |- x = x $= vx wph cf wph vx cab ck wph vx df-new ax-end $.
        """
        name = 'probe.mm'
        runtime.load_database({name: source}, name)
        self.db = runtime._db
        root = self.db.root
        self.report = runtime.run_audit()
        self.assertTrue(self.report['certificate_verified'], self.report['proof_verification'])
        raw = json.dumps(self.report).encode()
        output = fixture.root
        (output / 'databases').mkdir()
        (output / 'python').mkdir()
        (root / 'web/vendor').mkdir(parents=True)
        (output / 'vendor').mkdir()
        for module in site.MODULES:
            shutil.copyfile(PROJECT / module, root / module)
            shutil.copyfile(PROJECT / module, output / 'python' / module)
        for dep in ('mmverify.py', 'lark.whl'):
            shutil.copyfile(PROJECT / 'web/vendor' / dep, root / 'web/vendor' / dep)
            shutil.copyfile(PROJECT / 'web/vendor' / dep, output / 'vendor' / dep)
        self.labels = [(s.label, s.kind) for s in self.db.assertions]
        packed = gzip.compress(raw)
        (output / 'report.gz').write_bytes(packed)
        version = runtime.implementation_info()
        audit = dict(**version, compatibility=version, url='report.gz',
                     sha256=hashlib.sha256(raw).hexdigest(), download_sha256=hashlib.sha256(packed).hexdigest())
        self.item = dict(audit=audit, name=name, bundle='bundle', native_input=dict(labels='labels'))
        with patch('published_views.GROUP', 3):
            audit['views'] = publish_views(root, output, self.item, self.db, raw)
        exported = patch.object(site, 'ROOT', output)
        exported.start()
        self.addCleanup(exported.stop)

    def test_premises_match_interactive_parser(self):
        site.validate_views(self.item, self.report, self.labels)
        compare_premises(self.item, self.report, self.db)

    def publish_changed(self):
        raw = json.dumps(self.report).encode()
        self.item['audit']['sha256'] = hashlib.sha256(raw).hexdigest()
        publish_views(self.db.root, site.ROOT, self.item, self.db, raw)

    def test_supplied_constructor_hints_must_match_checked_grammar(self):
        hints = {}
        def record(s, labels):
            if s.kind in ('$e', '$p'):
                hints[s.label] = sorted(labels)
        runtime.verify_grammar(self.db, record_constructors=record)
        self.report['statement_constructors'] = hints
        self.publish_changed()
        hints['direct'].remove('cf')
        with self.assertRaisesRegex(ValueError, 'constructors do not match direct'):
            self.publish_changed()

    def test_missing_base_axiom_blocks_publication(self):
        self.report['base_axioms'].pop()
        with self.assertRaisesRegex(ValueError, 'logical axioms'):
            self.publish_changed()

    def test_omitted_comparison_premises_block_publication(self):
        proof = self.report['definitions'][0]['restricted_proof']
        self.assertTrue(proof['premises'])
        proof['premises'] = []
        with self.assertRaisesRegex(ValueError, 'restricted comparison'):
            self.publish_changed()

    def test_counts_must_agree_with_traces_even_with_valid_checksums(self):
        def write(raw):
            data = gzip.compress(raw)
            path = 'databases/' + hashlib.sha256(data).hexdigest() + '.bin'
            (site.ROOT / path).write_bytes(data)
            return path
        audit = self.item['audit']
        index = json.loads(site.native_block(audit['views']))
        html = site.native_block(index['counts'])
        index['counts'] = write(html.replace(b'data-descending="', b'data-descending="42', 1))
        audit['views'] = write(json.dumps(index).encode())
        with self.assertRaisesRegex(AssertionError, 'Premise counts'):
            site.validate_views(self.item, self.report, self.labels)

    def test_reject_changed_certificate_bytes(self):
        index = json.loads(site.native_block(self.item['audit']['views']))
        (site.ROOT / index['certificates']['df-new']).write_bytes(gzip.compress(b'wrong'))
        with self.assertRaises(AssertionError):
            site.validate_views(self.item, self.report, self.labels)

    def test_reject_mismatched_bundle(self):
        self.item['bundle'] = 'other'
        with self.assertRaises(AssertionError):
            site.validate_views(self.item, self.report, self.labels)

    def test_reject_disagreement_between_checker_and_export(self):
        (site.ROOT / 'python' / 'certificates.py').write_text('changed')
        with self.assertRaises(AssertionError):
            site.validate_views(self.item, self.report, self.labels)

    def test_reject_protected_syntax_axiom_even_with_valid_checksums(self):
        def write(obj):
            raw = gzip.compress(json.dumps(obj).encode())
            path = 'databases/' + hashlib.sha256(raw).hexdigest() + '.bin'
            (site.ROOT / path).write_bytes(raw)
            return path
        audit = self.item['audit']
        index = json.loads(site.native_block(audit['views']))
        for key, path in index['groups'].items():
            group = json.loads(site.native_block(path))
            if 'hidden' in group['rows']:
                group['rows']['hidden'][3] = 'AQ=='  # first $a is syntax
                index['groups'][key] = write(group)
                break
        audit['views'] = write(index)
        with self.assertRaises(AssertionError):
            site.validate_views(self.item, self.report, self.labels)


if __name__ == '__main__':
    if '--site' in sys.argv:
        site.ROOT = Path(sys.argv[sys.argv.index('--site') + 1]).resolve()
        manifest = json.loads((site.ROOT / 'databases.json').read_bytes())
        item = next(d for d in manifest['databases'] if d['name'] == 'orgerset.mm')
        report = json.loads(site.raw(item['audit'], 'url'))
        if 'report_json' in report:
            report = json.loads(report['report_json'])
        db = Database(PROJECT / item['name'])
        assert {p.relative_to(PROJECT).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
                for p in db.files} == report['sources']
        print('Compared interactive premises for', compare_premises(item, report, db, samples=100), 'theorems.')
    else:
        unittest.main()
