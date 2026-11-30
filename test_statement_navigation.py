import unittest
import browser_runtime as runtime


class NavigationTests(unittest.TestCase):
    def test_crosses_hundred_statement_blocks_in_both_directions(self):
        source='$c wff |- X $. wx $a wff X $. ax $a |- X $. '
        source+=' '.join('t'+str(i)+' $p |- X $= ax $.' for i in range(205))
        runtime.load_database({'main.mm':source},'main.mm')
        for number in (99,100,101,199,200,201):
            statement=runtime._db.assertions[number-1]
            nav=runtime.native_plan('statement',label=statement.label)['navigation']
            self.assertEqual(runtime._db.statements[nav['previous']].number,number-1)
            self.assertEqual(runtime._db.statements[nav['next']].number,number+1)
    def test_numbered_neighbors_and_boundaries(self):
        runtime.load_database({'main.mm':'$c wff |- X $. wx $a wff X $. ax $a |- X $. th $p |- X $= ax $.'},'main.mm')
        for index,statement in enumerate(runtime._db.assertions):
            nav=runtime.native_plan('statement',label=statement.label)['navigation']
            self.assertEqual(nav['number'],index+1)
            self.assertEqual(nav['previous'],runtime._db.assertions[index-1].label if index else None)
            self.assertEqual(nav['next'],runtime._db.assertions[index+1].label if index+1<len(runtime._db.assertions) else None)
        self.assertEqual(runtime.native_plan('index','th')['navigation']['previous'],'ax')
