"""Audit lexical SysProg call environments independently of OCaml and Lean."""
from pathlib import Path
import unittest
from ftq_vm.sysprog import execute, expand, parse_source

SOURCE = Path(__file__).resolve().parents[1] / 'FormalRV/Examples/CallScopeIntegrity/global_and_explicit.sysprog'

class CallScopeIntegrityTests(unittest.TestCase):
    def test_globals_and_explicit_actuals_are_distinct(self):
        source = parse_source(SOURCE)
        ops, calls = expand(source)
        self.assertEqual(len(calls), 3)
        self.assertEqual([op.qubits for op in ops], [(('data', 0),), (('data', 1),)])
        self.assertEqual([op.start for op in ops], [0, 100])
        result = execute(source)
        self.assertEqual((result['peak_qubits'], result['final_time_ns']), (2, 200))

if __name__ == '__main__':
    unittest.main()
