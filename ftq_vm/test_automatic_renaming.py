"""Independent audit of an actual compiler output with a renamed nested loop."""
from pathlib import Path
import unittest
from ftq_vm.sysprog import parse_source, execute

SOURCE = Path(__file__).resolve().parents[1] / 'FormalRV/Examples/AutomaticRenaming/nested.sysprog'

class AutomaticRenamingTests(unittest.TestCase):
    def test_complete_compiled_schedule(self):
        result = execute(parse_source(SOURCE))
        self.assertEqual((result['peak_qubits'], result['final_time_ns']), (7, 18800))
        self.assertEqual(result['service_peaks'], {
            'factories': 0, 'max_parallel_gates': 1, 'decoders': 1,
            'classical_data_bandwidth': 2, 'qubit_routing_bandwidth': 3,
            'ancilla_bandwidth': 2})

if __name__ == '__main__':
    unittest.main()
