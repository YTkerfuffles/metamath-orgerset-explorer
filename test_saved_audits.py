import copy,gzip,hashlib,json,tempfile,unittest
from pathlib import Path
from unittest.mock import patch
import browser_runtime as local
import test_certificates
from published_audits import published_audits

class SavedAuditTests(unittest.TestCase):
    def setUp(self):
        fixture=test_certificates.Certificates();fixture.setUp();fixture.wrap(True);self.addCleanup(fixture.doCleanups)
        self.files={'personal.mm':'$[ part.data $]','part.data':fixture.source}
        local.load_database(self.files,'personal.mm');self.report=copy.deepcopy(local.run_audit())
        local.load_database(self.files,'personal.mm')

    def test_restore_does_not_rerun_verifiers(self):
        with patch.object(local,'verify_proofs',side_effect=AssertionError('rerun')),patch.object(local,'verify_grammar',side_effect=AssertionError('rerun')):
            result=local.dispatch({'action':'import_audit','json':json.dumps(self.report)})
            self.assertTrue(result['verified']);self.assertIn('Saved audit restored.',result['html'])
            self.assertTrue(local.dispatch({'action':'audit'})['verified'])

    def test_changed_include_rejected(self):
        local.load_database({**self.files,'part.data':self.files['part.data']+' $( changed $)'},'personal.mm')
        with self.assertRaisesRegex(ValueError,'does not match'):local.import_report(json.dumps(self.report))
        self.assertIsNone(local._report)

    def test_versions_and_incomplete_reports_rejected(self):
        for key,value in [('audit_implementation','wrong'),('verifier_hashes',{}),('certificate_verified',False),('resume_format',0)]:
            report=copy.deepcopy(self.report);report[key]=value
            with self.subTest(key=key),self.assertRaises(ValueError):local.import_report(json.dumps(report))
        self.assertIsNone(local._report)

    def test_failed_import_preserves_previous_report(self):
        local.import_report(json.dumps(self.report));old=local._report
        with self.assertRaises(ValueError):local.import_report('[]')
        self.assertIs(local._report,old)

    def test_recognized_earlier_private_save_remains_importable(self):
        from audit_compatibility import compatible_versions
        current=local.implementation_info()
        from audit_compatibility import PREVIOUS_BROWSERS
        previous=PREVIOUS_BROWSERS[0]
        report=copy.deepcopy(self.report);report.update(previous)
        with patch('audit_compatibility.CURRENT_BROWSER',current):
            restored=local.import_report(json.dumps(report))
        self.assertEqual(restored['resume_compatibility'],current)

    def test_published_discovery_and_export(self):
        from build_static_site import export,MODULES,SUPPORT_MODULES
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp)/'project';root.mkdir();(root/'web').mkdir();(root/'web/index.html').write_text('site')
            for name,content in self.files.items():(root/name).write_text(content,encoding='utf-8')
            for name in MODULES+SUPPORT_MODULES:(root/name).write_text('module')
            (root/'my-saved-report.json').write_text(json.dumps({'format':'metamath-browser-saved-audit-v1','report_json':json.dumps(self.report)}))
            with patch('published_audits.browser_version',return_value=local.implementation_info()),patch('published_audits.native_version',return_value=None):
                saved=published_audits(root,['personal.mm']);self.assertIn('personal.mm',saved)
                items=export(root,Path(tmp)/'export');self.assertIn('audit',items[0])
                self.assertEqual(len(list((Path(tmp)/'export/audits').glob('audit-*.json'))),1)
                compressed=Path(tmp)/'compressed'
                compressed_items=export(root,compressed,compress=True)
                item=compressed_items[0]
                self.assertEqual(item['encoding'],'gzip')
                bundle=json.loads(gzip.decompress((compressed/item['bundle']).read_bytes()))
                original_bundle=json.loads((Path(tmp)/'export'/items[0]['bundle']).read_text(encoding='utf-8'))
                self.assertEqual(bundle,original_bundle)
                audit=item['audit'];self.assertEqual(audit['encoding'],'gzip')
                raw=gzip.decompress((compressed/audit['url']).read_bytes())
                self.assertEqual(hashlib.sha256(raw).hexdigest(),audit['sha256'])
                self.assertEqual(raw,(root/'my-saved-report.json').read_bytes())
                self.assertTrue((compressed/'.nojekyll').exists())
                report_path=root/'my-saved-report.json'
                (root/'my-saved-report.json.gz').write_bytes(gzip.compress(report_path.read_bytes(),mtime=0))
                report_path.unlink()
                saved=published_audits(root,['personal.mm'])
                self.assertEqual(saved['personal.mm']['encoding'],'gzip')
                compressed_input=Path(tmp)/'compressed-input'
                item=export(root,compressed_input,compress=True)[0]
                self.assertEqual(gzip.decompress((compressed_input/item['audit']['url']).read_bytes()),raw)
                plain_output=Path(tmp)/'plain-output'
                item=export(root,plain_output)[0]
                self.assertNotIn('encoding',item['audit'])
                self.assertEqual((plain_output/item['audit']['url']).read_bytes(),raw)
                for name in SUPPORT_MODULES:
                    self.assertEqual((Path(tmp)/'export/python'/name).read_bytes(),(root/name).read_bytes())
                    self.assertEqual((Path(tmp)/'export/vendor'/name).read_bytes(),(root/name).read_bytes())
                (root/'part.data').write_text(self.files['part.data']+' $( new $)',encoding='utf-8')
                self.assertEqual(published_audits(root,['personal.mm']),{})

    def test_published_native_report_and_resaving(self):
        report=copy.deepcopy(self.report);report.pop('resume_format');report.pop('source_main')
        report['audit_implementation']='native-checker';report['verifier_hashes']={'native':'hash'}
        publication=dict(compatibility=local.implementation_info(),source_main='personal.mm',audit_implementation='native-checker',verifier_hashes={'native':'hash'})
        result=local.dispatch({'action':'published_audit','json':json.dumps(report),'publication':publication})
        self.assertIn('Published audit loaded.',result['html'])
        saved=local.dispatch({'action':'json'})['json'];local.load_database(self.files,'personal.mm')
        self.assertTrue(local.dispatch({'action':'import_audit','json':saved})['verified'])

    def test_windows_source_paths_can_restore_in_browser(self):
        files={'personal.mm':'$[ includes/part.data $]','includes/part.data':self.files['part.data']}
        local.load_database(files,'personal.mm');report=local.run_audit()
        report['sources']={name.replace('/','\\'):value for name,value in report['sources'].items()}
        local.load_database(files,'personal.mm')
        self.assertTrue(local.dispatch({'action':'import_audit','json':json.dumps(report)})['verified'])

if __name__=='__main__':unittest.main()
