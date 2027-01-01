"""Independent execution of listings on which a walk over the records would stop early."""
from pathlib import Path
import unittest
from ftq_vm.sysprog import VMError, execute, parse_source

EXAMPLES = Path(__file__).resolve().parents[1] / 'FormalRV/Examples/CompilerSSAIntegrity'

class SSAIntegrityTests(unittest.TestCase):
    def test_complete_valid_trace(self):
        result = execute(parse_source(EXAMPLES / 'distinct.sysprog'))
        self.assertEqual((result['peak_qubits'], result['final_time_ns']), (1, 3500))

    def test_no_success_from_a_valid_prefix(self):
        for name, code in [('duplicate', 'RECORD_OVERWRITE'),
                           ('overflow', 'EXECUTION_LIMIT'), ('recursive', 'RECURSION')]:
            with self.subTest(name=name), self.assertRaises(VMError) as caught:
                execute(parse_source(EXAMPLES / (name + '.sysprog')), max_ops=100)
            self.assertEqual(caught.exception.info['code'], code)

if __name__ == '__main__':
    unittest.main()
