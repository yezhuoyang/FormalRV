"""Independent execution of the scheduler's compact nested-gadget output."""
from pathlib import Path
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, parse_source
from scripts.program_sources import read_program

EXAMPLES = Path(__file__).resolve().parents[1] / 'FormalRV/Examples/LocalGadgetScaling'


class LocalGadgetScalingTests(unittest.TestCase):
    def test_nested_parallel_calls(self):
        result = execute(parse_source(EXAMPLES / 'nested_pair.sysprog'))
        self.assertEqual((result['peak_qubits'], result['final_time_ns']), (2, 1600))
        self.assertEqual(result['service_peaks'], {
            'factories': 0, 'max_parallel_gates': 2, 'decoders': 0,
            'classical_data_bandwidth': 0, 'qubit_routing_bandwidth': 0,
            'ancilla_bandwidth': 0})

    def refuse(self, old, new, code):
        source = read_program(EXAMPLES / 'nested_pair.sysprog').replace('\r\n', '\n')
        self.assertIn(old, source)
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'mutated.sysprog'
            path.write_text(source.replace(old, new, 1), encoding='utf-8')
            with self.assertRaises(VMError) as caught:
                execute(parse_source(path))
        self.assertEqual(caught.exception.info['code'], code, caught.exception.info)

    def test_cache_does_not_authorize_shared_qubits(self):
        self.refuse('@0 ns  call layer4(1)', '@0 ns  call layer4(0)', 'DEPENDENCY_ORDER')

    def test_parent_reservation_is_checked(self):
        self.refuse('max_parallel_gates: 2 total', 'max_parallel_gates: 1 total',
                    'SERVICE_CAPACITY')

    def test_deadline_is_checked(self):
        self.refuse('qubits: 2 total, runtime: 1600 ns',
                    'qubits: 2 total, runtime: 1599 ns', 'PROGRAM_BUDGET')


if __name__ == '__main__':
    unittest.main()
