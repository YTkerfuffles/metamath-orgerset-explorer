import copy,gzip,hashlib,json,sys,tempfile,unittest
from pathlib import Path
from unittest.mock import patch
ROOT=Path(__file__).resolve().parent
sys.path[:0]=[str(ROOT/'web/vendor'),str(ROOT/'web/vendor/lark.whl')]
import browser_runtime as local
import test_certificates
from published_audits import metadata,published_audits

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
        with patch.object(local,'report_page',side_effect=ValueError('incomplete summary')):
            with self.assertRaisesRegex(ValueError,'incomplete summary'):
                local.dispatch(dict(action='import_audit',json=json.dumps(self.report)))
        self.assertIs(local._report,old)

    def test_pre_scope_check_reports_require_reverification(self):
        report=copy.deepcopy(self.report)
        report['audit_implementation']='d8cf7c4de7dd84127906b9a66df7b91da4dcd1f00d760eecd59bd7fe8ffc2de3'
        report['resume_compatibility']=local.implementation_info()
        with self.assertRaisesRegex(ValueError,'different checker'):
            local.import_report(json.dumps(report))
        self.assertIsNone(local._report)

    def test_incomplete_evidence_cannot_replace_a_verified_report(self):
        previous=local.import_report(json.dumps(self.report))
        for target,key,value in [
            ('report','global_issues',['unsupported syntax']),
            ('report','verification_obligations',['not checked']),
            ('report','restricted_proof_version',0),
            ('report','certificate_counts',{}),
            ('report','counts',{}),
            ('report','source_revision','stale'),
            ('report','definitions',self.report['definitions']*2),
            ('report','base_axioms',['df-new']),
            ('row','obligations',['pending']),
            ('row','backwards_verified',False),
            ('row','backwards_proofs',[]),
            ('row','reason',None),
            ('row','replacement',None),
            ('row','elimination_support',[]),
            ('row','restricted_proof',{}),
        ]:
            with self.subTest(key=key):
                report=copy.deepcopy(self.report)
                record=report if target=='report' else report['definitions'][0]
                record[key]=value
                raw=json.dumps(report)
                self.assertIsNone(metadata(raw.encode()))
                with self.assertRaises(ValueError):local.import_report(raw)
                self.assertIs(local._report,previous)

    def test_import_checks_actual_partition_and_expressions(self):
        for change in ('missing axiom','wrong expression','later support','wrong constructor'):
            with self.subTest(change=change):
                report=copy.deepcopy(self.report)
                row=report['definitions'][0]
                if change=='missing axiom':report['base_axioms'].pop()
                if change=='wrong expression':row['expression']='|- A = A'
                if change=='later support':row['elimination_support']=[row['label']]
                if change=='wrong constructor':row['constructor']='ax-refl'
                with self.assertRaises(ValueError):local.import_report(json.dumps(report))
                self.assertIsNone(local._report)

    def test_failed_restriction_check_prevents_restore(self):
        spec=self.report['definitions'][0]['restricted_proof']
        self.assertTrue(spec['premises'])
        spec['premises']=[]
        with self.assertRaisesRegex(ValueError,'restricted comparison'):
            local.import_report(json.dumps(self.report))
        self.assertIsNone(local._report)

    def test_published_browser_reports_must_name_the_actual_main_file(self):
        version=local.implementation_info()
        publication=dict(compatibility=version,backend='browser',source_main='personal.mm',**version)
        report=copy.deepcopy(self.report)
        del report['source_main']
        with self.assertRaisesRegex(ValueError,'does not match'):
            local.import_report(json.dumps(report),published=publication)
        publication['source_main']='another.mm'
        with self.assertRaisesRegex(ValueError,'does not match'):
            local.import_report(json.dumps(self.report),published=publication)
        self.assertIsNone(local._report)

    def test_published_discovery_and_export(self):
        from build_static_site import export,MODULES,SUPPORT_MODULES
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp)/'project';root.mkdir();(root/'web').mkdir();(root/'web/index.html').write_text('site')
            for name,content in self.files.items():(root/name).write_text(content,encoding='utf-8',newline='')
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
        hashes={'metamath.exe':'native','mmj2.jar':'grammar'}
        report['audit_implementation']='native-checker';report['verifier_hashes']=hashes
        publication=dict(backend='native',compatibility=local.implementation_info(),source_main='personal.mm',
                         audit_implementation='native-checker',verifier_hashes=hashes)
        result=local.dispatch({'action':'published_audit','json':json.dumps(report),'publication':publication})
        self.assertIn('Published audit loaded.',result['html'])
        saved=local.dispatch({'action':'json'})['json'];local.load_database(self.files,'personal.mm')
        self.assertTrue(local.dispatch({'action':'import_audit','json':saved})['verified'])
        altered=json.loads(saved)
        altered['audit_implementation']='another-native-checker'
        with self.assertRaisesRegex(ValueError,'different checker'):local.import_report(json.dumps(altered))
        report['sources']['second.mm']='hash'
        self.assertIsNone(local.report_main(report,'native'))

    def test_windows_source_paths_can_restore_in_browser(self):
        files={'personal.mm':'$[ includes/part.data $]','includes/part.data':self.files['part.data']}
        local.load_database(files,'personal.mm');report=local.run_audit()
        report['sources']={name.replace('/','\\'):value for name,value in report['sources'].items()}
        local.load_database(files,'personal.mm')
        self.assertTrue(local.dispatch({'action':'import_audit','json':json.dumps(report)})['verified'])

if __name__=='__main__':unittest.main()
