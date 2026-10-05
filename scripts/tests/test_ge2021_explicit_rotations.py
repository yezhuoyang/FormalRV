"""Matrix checks of the actual OCaml-parsed emitted Clifford+T circuit."""
import cmath
import json
import math
from pathlib import Path
import subprocess
import tempfile
import unittest
from scripts.tests.test_ge2021_workspace import EXPORTER,flatten,channel
from scripts.generators.ge2021_synthesis import CUTOFF,error_budget,MANIFEST
from FormalRV.Audit.GidneyEkera2021.Resource.Tools.check_ge2021_physical_candidate import STAGED,stage


class ExplicitRotations(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        stage()
        with tempfile.TemporaryDirectory() as directory:
            out=Path(directory)/'parsed.json'
            subprocess.run([str(EXPORTER),str(STAGED/'GE2021.prog'),str(out)],check=True)
            cls.parsed=json.loads(out.read_text(encoding='utf-8'))

    def test_all_controlled_angles_and_complex_spectator(self):
        initial={s:complex(s+1,7-s)/math.sqrt(344) for s in range(8)}
        self.assertAlmostEqual(sum(abs(a)**2 for a in initial.values()),1)
        for gap in range(1,CUTOFF+1):
            ops=flatten(self.parsed['gadgets'],'geSynthCP'+str(gap),dict(c=0,q=1),{})
            self.assertTrue(all(op in ('h','x','z','phase','cx') for op,_,_ in ops))
            self.assertTrue(all(w[-1]<=2 for op,w,_ in ops if op=='phase'))
            out=channel(ops,initial)[0][0]
            expected={s:a*(cmath.exp(-1j*math.pi/2**gap) if s%4==3 else 1) for s,a in initial.items()}
            phase=out[0]/expected[0];phase/=abs(phase)
            error=math.sqrt(sum(abs(out.get(s,0)-phase*a)**2 for s,a in expected.items()))
            self.assertLess(error,6e-11,(gap,error))

    def test_malformed_sequence_and_wrong_angle_are_detectable(self):
        from scripts.generators.ge2021_synthesis import check
        row=json.loads(MANIFEST.read_text())['rows'][0]
        for sequence in (row['product_order']+'T',row['product_order']+'H'):
            with self.assertRaises(ValueError): check(sequence,row['gap'])
        with self.assertRaises(ValueError): check(row['product_order'],row['gap']+1)

    def test_full_feedback_error_budget_and_boundary_guards(self):
        self.assertLess(float(error_budget()['total_operator_norm_bound']),0.000039)
        # At the first bit of either register every rotation is skipped.
        for m,i in [(0,0),(405,1)]:
            # Inspect just the i=0 loop trip by using a one-bit window and the
            # corresponding absolute bit position.
            position=m*5+i
            ops=flatten(self.parsed['gadgets'],'geSemiclassicalWindow',
                dict(wExp=1,expWire=1,recBase=2,addrZone=0,m=position,nA=2026,nE=3029,cb=100),{})
            branches=channel(ops,{0:1})
            self.assertEqual(len(branches),2)
            for state,records in branches:
                expected=records[100+position] << (2+position)
                self.assertAlmostEqual(abs(state.get(expected,0))**2,0.5,places=9)
                self.assertLess(sum(abs(a)**2 for s,a in state.items() if s!=expected),1e-15)


if __name__=='__main__': unittest.main()
