"""Private imports use the real certificate kernel and fail closed."""
from pathlib import Path
import json,sys,tempfile,unittest
ROOT=Path(__file__).parent
sys.path[:0]=[str(ROOT/'web/vendor'),str(ROOT/'web/vendor/lark.whl')]
import browser_runtime as local
from build_static_site import database_bundle,export,MODULES,SUPPORT_MODULES
import test_certificates


class PrivateImports(unittest.TestCase):
    def test_loading_reports_parser_and_render_preparation_progress(self):
        source='$c wff |- X $. wx $a wff X $. '+''.join('a'+str(i)+' $a |- X $. ' for i in range(3000))
        messages=[]
        info=local.load_database({'loading.mm':source},'loading.mm',progress=messages.append)
        self.assertEqual(info['assertions'],3001)
        self.assertTrue(any('tokens,' in message and 'statements read' in message for message in messages))
        self.assertTrue(any('Collecting typesetting' in message for message in messages))
        self.assertTrue(any('Writing rendering copy' in message for message in messages))

    def test_staged_database_loads_includes_without_rewriting_source(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / 'main.mm').write_bytes(b'$[ part.mm $]\r\n')
            included = self.good().encode('utf-8')
            (root / 'part.mm').write_bytes(included)
            result = local.dispatch({'action': 'load', 'main': 'main.mm', 'staged_root': directory})
            self.assertIn('birefl', result['assertion_labels'])
            self.assertEqual((root / 'main.mm').read_bytes(), b'$[ part.mm $]\r\n')
            self.assertEqual((root / 'part.mm').read_bytes(), included)
            self.assertEqual(local.native_plan('statement', label='birefl')['native_page'], 'birefl.html')
    def test_bare_import_inherits_standard_symbols_without_changing_source(self):
        source=self.good()
        from native_html import catalog
        donors=catalog({'donor.mm':"""$( $t althtmldef 'A.' as '&forall;'; althtmldef '<->' as '&harr;'; althtmldef 'ph' as '&#x1D711;'; $)"""})
        info=local.load_database({'bare.mm':source},'bare.mm',donors)
        prepared=Path(info['render_source_path']).read_text()
        self.assertIn('&forall;',prepared);self.assertIn('&harr;',prepared)
        self.assertIn('&#x1D711;',prepared)
        self.assertEqual(local._db.path.read_text(),source)

    def test_authors_html_symbol_wins_over_standard_fallback(self):
        source=self.good()+'''\n$( $t htmldef 'ph' as '<IMG SRC="own.gif">'; $)'''
        info=local.load_database({'own.mm':source},'own.mm')
        from native_html import commands
        from browser import TOKEN
        definitions=[raw for match in TOKEN.finditer(Path(info['render_source_path']).read_text())
                     if match.group().startswith('$(') for parts,raw in commands(match.group())
                     if parts[0]=='althtmldef' and parts[1] in ("'ph'",'"ph"')]
        self.assertEqual(len(definitions),1);self.assertIn('own.gif',definitions[0])

    def test_native_render_input_preserves_typesetting_and_private_source(self):
        source=self.good()+'''\n$( $t althtmldef 'ph' as '<SPAN CLASS="custom">&#x3C6;</SPAN>'; $)'''
        info=local.load_database({'main.mm':source},'main.mm')
        prepared=Path(info['render_source_path'])
        self.assertFalse(prepared.is_relative_to(local._db.root))
        self.assertIn('<SPAN CLASS="custom">&#x3C6;</SPAN>',prepared.read_text())
        self.assertEqual(local._db.path.read_text(),source)

    def test_statement_plan_uses_native_html_and_exact_label_search(self):
        local.load_database({'main.mm':self.good()},'main.mm')
        local._db.statements['ax-refl'].description='Earlier mention of birefl'
        self.assertEqual(local.native_plan('index','birefl')['native_page'],'birefl.html')
        plan=local.dispatch({'action':'statement','label':'birefl'})
        self.assertEqual(plan['native_page'],'birefl.html')
        self.assertNotIn('html',plan)

    def test_native_page_plan_does_not_accept_commands_or_paths(self):
        local.load_database({'main.mm':self.good()},'main.mm')
        for filename in ('../birefl.html','mmtheorems.html\nquit','".html','birefl.html'):
            with self.subTest(filename=filename),self.assertRaises(ValueError):
                local.native_plan('native_page',filename=filename)

    def test_compatibility_view_can_browse_and_expand_a_loaded_proof(self):
        from compact_pages import page
        source = '$(\n#*#*#*#*#*#*\nLogic\n#*#*#*#*#*#*\n$)\n' + self.good()
        local.load_database({'main.mm': source}, 'main.mm')
        contents = page(local._db, 'mmtheorems.html')
        self.assertIn('Table of Contents', contents)
        self.assertIn('Logic', contents)
        self.assertIn('mmtheorems1.html#', contents)
        self.assertIn('<strong>1</strong>', contents)
        self.assertIn(f'href="{local._db.assertions[0].label}.html">1 {local._db.assertions[0].label}</a>', contents)
        self.assertIn('birefl.html', page(local._db, 'mmtheorems1.html'))
        theorem = page(local._db, 'birefl.html')
        self.assertIn('Proof of Theorem', theorem)
        self.assertIn('Conclusion at step', theorem)
        self.assertIn('ax-birefl.html', theorem)

    def test_compact_load_uses_typesetting_without_a_native_source_copy(self):
        source = self.good() + "\n$( $t htmldef 'ph' as '&#x3C6;'; $)"
        result = local.dispatch({'action': 'load', 'main': 'main.mm', 'compact': True,
                                 'files': {'main.mm': source}})
        self.assertIn('birefl', result['assertion_labels'])
        self.assertNotIn('render_source_path', result)
        self.assertIsNone(local._render_temporary)
        self.assertEqual(local._db.symbols['ph'], 'φ')

    def good(self):
        fixture=test_certificates.Certificates();fixture.setUp();fixture.wrap(True)
        self.addCleanup(fixture.doCleanups)
        return fixture.source
    def test_imported_file_has_its_own_live_certificate(self):
        local.load_database({'main.mm':'$[ part.data $]','part.data':self.good()},'main.mm')
        report=local.run_audit()
        self.assertTrue(report['certificate_verified'],report['verification_obligations'])
        row=next(x for x in report['definitions'] if x['label']=='df-new')
        self.assertEqual(set(row['definition_specific_support_theorems']),{'rename','arbitrary-name'})
        self.assertEqual(report['execution'],'visitor browser only')
    def test_bad_proof_cannot_receive_a_certificate(self):
        source=self.good().replace('wph ax-birefl','wph ax-refl')
        local.load_database({'bad.mm':source},'bad.mm')
        report=local.run_audit()
        self.assertEqual(report['proof_verification']['status'],'FAILED')
        self.assertFalse(report['certificate_verified'])
    def test_unused_ambiguous_grammar_is_rejected(self):
        source=self.good()+' amb $a wff ph -> ps $.'
        local.load_database({'ambiguous.mm':source},'ambiguous.mm')
        report=local.run_audit()
        self.assertEqual(report['grammar_verification']['status'],'FAILED')
        self.assertFalse(report['certificate_verified'])
    def test_type_conversion_labels_are_not_special(self):
        local.load_database({'main.mm':self.good().replace('cv ','different-cast ')},'main.mm')
        self.assertGreater(local.verify_grammar(local._db),0)
    def test_ambiguous_type_conversion_paths_are_rejected(self):
        source=self.good()+' wfromx $a wff x $. cfromph $a class ph $.'
        local.load_database({'main.mm':source},'main.mm')
        with self.assertRaisesRegex(ValueError,'Ambiguous type-conversion'):local.verify_grammar(local._db)
    def test_cyclic_type_conversion_is_rejected(self):
        source=self.good()+' wfromA $a wff A $. cfromph $a class ph $.'
        local.load_database({'main.mm':source},'main.mm')
        with self.assertRaisesRegex(ValueError,'Cyclic type-conversion'):local.verify_grammar(local._db)
    def test_later_syntax_cannot_parse_an_earlier_statement(self):
        source=self.good()+' ax-early $a |- K A = A $. later $a class K A $.'
        # K A already has syntax in the positive fixture; use a new literal instead.
        source=source.replace('ax-early $a |- K A','ax-early $a |- G A').replace('later $a class K A','later $a class G A')
        local.load_database({'main.mm':source},'main.mm')
        with self.assertRaisesRegex(ValueError,'Syntax used before'):local.verify_grammar(local._db)
    def test_shared_tuple_and_binder_prefix_is_checked_generically(self):
        source=self.good()+''' $c <. >. , $. $v z $. vz $f setvar z $.
          pair $a class <. A , B >. $.
          pairbody $a class { <. x , y >. | ph } $.
          triplebody $a class { <. <. x , y >. , z >. | ph } $.
        '''
        local.load_database({'main.mm':source},'main.mm')
        self.assertGreater(local.verify_grammar(local._db),0)
    def test_indexed_compiler_agrees_with_unmodified_lark(self):
        from lark.grammar import Rule,NonTerminal,Terminal
        from lark.common import ParserConf
        from lark.parsers.lalr_analysis import LALR_Analyzer
        from browser_lalr import analyzer_class
        s,a=NonTerminal('s'),NonTerminal('a');x,y=Terminal('X'),Terminal('Y')
        families=[[(s,[a]),(a,[x])],[(s,[x,a,y]),(a,[]),(a,[x])],
                  [(s,[a]),(a,[x,a]),(a,[y])],[(s,[a,a]),(a,[]),(a,[x])]]
        for forms in families:
            with self.subTest(forms=forms):
                rules=[Rule(lhs,rhs,order=i) for i,(lhs,rhs) in enumerate(forms)]
                conf=ParserConf(rules,{},['s']);results=[]
                for kind in (LALR_Analyzer,analyzer_class()):
                    compiler=kind(conf,debug=True,strict=True)
                    try:
                        compiler.compute_lalr();results.append(compiler.parse_table.states)
                    except Exception:results.append(None)
                self.assertEqual(results[0],results[1])
    def test_file_switch_cannot_reuse_previous_report(self):
        local.load_database({'one.mm':self.good()},'one.mm');local.run_audit()
        local.load_database({'two.mm':self.good().replace('arbitrary-name','second-helper')},'two.mm')
        self.assertIsNone(local._report)
        report=local.run_audit()
        self.assertIn('second-helper',report['support_theorems'])
        self.assertNotIn('arbitrary-name',report['support_theorems'])
    def test_import_cannot_write_outside_its_private_directory(self):
        for name in ('../browser.py','/browser.py','C:/browser.py','folder/../browser.py'):
            with self.subTest(name=name),self.assertRaises(ValueError):local.load_database({name:'bad'},name)
    def test_missing_include_is_an_error(self):
        with self.assertRaises(FileNotFoundError):local.load_database({'main.mm':'$[ missing.data $]'},'main.mm')
    def test_original_counterexample_fails_in_the_browser_checker(self):
        source=(ROOT/'fixtures/counterexample.mm').read_text()
        local.load_database({'counterexample.mm':source},'counterexample.mm')
        report=local.run_audit()
        self.assertEqual(report['proof_verification']['status'],'passed')
        self.assertEqual(report['grammar_verification']['status'],'passed')
        row=next(r for r in report['definitions'] if r['label']=='zz-df-foo')
        self.assertNotEqual(row['status'],'certified')
        self.assertTrue(any('extra parameter $d x y' in x for x in row['rejected_justifications']))
    def test_export_keeps_all_folder_databases_and_includes(self):
        with tempfile.TemporaryDirectory() as temp:
            root=Path(temp)/'project';root.mkdir();(root/'web').mkdir()
            (root/'web/index.html').write_text('browser')
            for name in MODULES+SUPPORT_MODULES:(root/name).write_text('module')
            (root/'first.mm').write_text('$[ part.data $]');(root/'part.data').write_text(self.good())
            (root/'second.mm').write_text(self.good())
            (root/'THIRD.MM').write_text(self.good())
            items=export(root,Path(temp)/'published')
            self.assertCountEqual([x['name'] for x in items],['THIRD.MM','first.mm','second.mm'])
            first=next(item for item in items if item['name']=='first.mm')
            bundle=json.loads((Path(temp)/'published'/first['bundle']).read_text())
            self.assertEqual(set(bundle['files']),{'first.mm','part.data'})
            self.assertEqual((root/'first.mm').read_text(),'$[ part.data $]')
