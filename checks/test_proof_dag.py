"""Small proof-stack tests for the independent certificate compiler."""
from types import SimpleNamespace
import unittest

from browser import Statement
from restricted import decode


class ProofDag(unittest.TestCase):
    def setUp(self):
        self.db = SimpleNamespace(statements={})
        for label, kind, hyps in (
            ('wp', '$f', ()), ('h', '$e', ()), ('k', '$e', ()),
            ('constant', '$a', ()), ('ax', '$a', ('wp',)),
            ('combine', '$p', ('wp', 'h', 'k')),
            ('goal', '$p', ('wp',)), ('later', '$a', ()),
        ):
            self.db.statements[label] = Statement(
                label, kind, (), hypotheses=hyps, order=len(self.db.statements))
        self.goal = self.db.statements['goal']

    def parse(self, proof):
        self.goal.proof = tuple(proof.split())
        return decode(self.db, self.goal)

    def test_uncompressed_argument_order(self):
        self.assertEqual(self.parse('wp h wp ax combine'), [
            ('wp', ()), ('h', ()), ('wp', ()), ('ax', (2,)),
            ('combine', (0, 1, 3))])

    def test_compressed_implicit_hypotheses(self):
        self.goal.hypotheses = ('wp', 'h')
        self.assertEqual(self.parse('( combine ) ABBC'), [
            ('wp', ()), ('h', ()), ('h', ()), ('combine', (0, 1, 2))])

    def test_shared_nodes_and_nullary_axiom(self):
        self.goal.hypotheses = ()
        self.assertEqual(self.parse('( constant ax combine ) AABZ DC'), [
            ('constant', ()), ('constant', ()), ('ax', (1,)),
            ('combine', (0, 2, 2))])

    def test_reference_crossing_token_boundary(self):
        # Implicit wp, 19 explicit labels, then constant as number 21.
        proof = '( ' + 'ax ' * 19 + 'constant ) U A'
        self.assertEqual(self.parse(proof), [('constant', ())])

    def test_invalid_proofs(self):
        for proof in ('', '?', 'goal', 'later', 'unknown', 'wp combine',
                      'wp wp', '( )', '( ax', '( later ) A', '( ) B',
                      '( ) AZC', '( ) A?', '( ) AU', '( ) Z', '( ) AZZ',
                      '( ) AUZ', '( ) Aa', '( combine ) AB', '( ) AA'):
            with self.subTest(proof=proof), self.assertRaises(ValueError):
                self.parse(proof)
