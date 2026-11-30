"""Usage follows executed compressed instructions, not the label table."""
from types import SimpleNamespace
import unittest
from definition_usage import references,annotate


class DefinitionUsage(unittest.TestCase):
    def statement(self,proof,hypotheses=()):
        return SimpleNamespace(label='result',kind='$p',proof=tuple(proof.split()),hypotheses=tuple(hypotheses))

    def test_ordinary_proof(self):
        s=self.statement('hyp used combine')
        self.assertEqual(references(s,{'used','unused','combine'}),{'used','combine'})

    def test_unused_compressed_header_entry_and_saved_subproof(self):
        # A builds a result, Z saves it, D reuses it, C combines both copies.
        s=self.statement('( used unused combine ) AZDC')
        self.assertEqual(references(s,{'used','unused','combine'}),{'used','combine'})

    def test_mandatory_hypotheses_shift_label_numbers(self):
        s=self.statement('( used unused combine ) BZED',('hyp',))
        self.assertEqual(references(s,{'used','unused','combine'}),{'used','combine'})

    def test_multiletter_numbers_and_split_blocks(self):
        # With 20 mandatory hypotheses: used=21, unused=22, combine=23, saved=24.
        s=self.statement('( used unused combine ) U AZU DUC',range(20))
        self.assertEqual(references(s,{'used','unused','combine'}),{'used','combine'})

    def test_incomplete_encoding_does_not_hide_header_references(self):
        s=self.statement('( used unused ) A?')
        self.assertEqual(references(s,{'used','unused'}),{'used','unused'})

    def test_annotation_keeps_certification_result_and_records_users(self):
        report={'definitions':[{'label':'used','status':'exception'},{'label':'unused','status':'blocked'}]}
        db=SimpleNamespace(assertions=[self.statement('( used unused combine ) AZDC')])
        annotate(report,db);a,b=report['definitions']
        self.assertTrue(a['used_in_proofs']);self.assertEqual(a['proof_users'],['result'])
        self.assertFalse(b['used_in_proofs']);self.assertEqual(b['status'],'blocked')


if __name__=='__main__':unittest.main()
