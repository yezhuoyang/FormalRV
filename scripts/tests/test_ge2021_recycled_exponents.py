"""Compare parsed measured-window feedback with a direct whole-register IQFT.

Multiplications here are independent exact modular oracles. Padded arithmetic
and lookup channels have separate tests; this is not a whole-paper simulation.
"""
import cmath
import json
import math
from pathlib import Path
import subprocess
import tempfile
import unittest

from scripts.generators.ge2021_tables import Parameters, multiplier, reverse_bits
from scripts.tests.test_ge2021_workspace import EXPORTER, flatten, channel
from FormalRV.Audit.GidneyEkera2021.Resource.Tools.check_ge2021_full_candidate import stage, STAGED


class RecycledExponents(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        stage()
        with tempfile.TemporaryDirectory() as folder:
            output = Path(folder) / 'parsed.json'
            subprocess.run([str(EXPORTER), str(STAGED / 'GE2021.prog'), str(output)], check=True)
            cls.parsed = json.loads(output.read_text(encoding='utf-8'))

    def compare(self, n_a, n_e, window):
        n, g, gi, data_bits = 7, 2, 4, 3
        data_base, memory, cb = window, window+data_bits+2, 100
        p = Parameters(n, g, gi, data_bits, window, 1, data_bits, data_bits, data_bits,
                       n_a, (n_e+window-1)//window, exponent_bits=n_e)
        initial = {1: 1/math.sqrt(3), 3: 1j*math.sqrt(2/3)}
        branches = [({x << data_base:a for x,a in initial.items()}, {})]
        for m in range(p.num_mults):
            next_branches = []
            prep = flatten(self.parsed['gadgets'], 'hadamards',
                           dict(base=0, n=min(window,n_e-m*window)), {})
            feedback = flatten(self.parsed['gadgets'], 'geSemiclassicalWindow',
                dict(wExp=window, expWire=0, recBase=memory, m=m, nA=n_a, nE=n_e, cb=cb), {})
            for state, records in branches:
                prepared = channel(prep, state, records)[0][0]
                out = {}
                for basis, a in prepared.items():
                    digit = basis % (1 << window)
                    x = (basis >> data_base) % (1 << data_bits)
                    result = x * multiplier(p, m, digit) % n
                    target = (basis & ~(((1 << data_bits)-1) << data_base)) | result << data_base
                    out[target] = out.get(target, 0) + a
                next_branches += channel(feedback, out, records)
            branches = next_branches
        actual = {}
        for state, records in branches:
            self.assertEqual(set(records), set(range(cb,cb+n_e)))
            measured = sum(records[cb+i] << i for i in range(n_e))
            self.assertNotIn(measured, actual)
            for basis in state:
                self.assertEqual(basis % (1 << window), 0)
                self.assertEqual(basis >> memory, measured)
            actual[measured] = {(s >> data_base) % (1 << data_bits):a for s,a in state.items()}
        expected = {y:{} for y in range(1 << n_e)}
        for e in range(1 << n_e):
            first = reverse_bits(e % (1 << n_a), n_a)
            second = reverse_bits(e >> n_a, n_e-n_a)
            factor = pow(g, first, n) * pow(gi, (n+1)*second, n) % n
            for y in expected:
                a, b = y % (1 << n_a), y >> n_a
                phase = cmath.exp(-2j*math.pi*(first*a/2**n_a + second*b/2**(n_e-n_a)))
                for x, amplitude in initial.items():
                    out = x*factor % n
                    expected[y][out] = expected[y].get(out,0) + amplitude*phase/2**n_e
        self.assertAlmostEqual(sum(abs(a)**2 for state in actual.values() for a in state.values()), 1)
        for y in expected:
            lhs, rhs = actual.get(y,{}), expected[y]
            for a in lhs.keys() | rhs.keys():
                for b in lhs.keys() | rhs.keys():
                    self.assertLess(abs(lhs.get(a,0)*lhs.get(b,0).conjugate()
                                        - rhs.get(a,0)*rhs.get(b,0).conjugate()), 1e-12)

    def test_aligned_windows(self):
        self.compare(4,6,2)

    def test_crossing_and_final_partial_windows(self):
        self.compare(3,5,2)

    def test_both_registers_inside_one_window(self):
        self.compare(2,3,5)

    def test_paper_window_reuses_only_five_exponent_wires(self):
        for m in (0,404,405,605):
            ops = flatten(self.parsed['gadgets'], 'geSemiclassicalWindow',
                dict(wExp=5,expWire=10,recBase=20,m=m,nA=2026,nE=3029,cb=100), {})
            measurements = [w for op,w,_ in ops if op=='measure']
            self.assertEqual([w[0] for w in measurements], list(range(10,10+min(5,3029-5*m))))
            self.assertEqual([w[1] for w in measurements], list(range(100+5*m,100+min(5*(m+1),3029))))


if __name__ == '__main__':
    unittest.main()
