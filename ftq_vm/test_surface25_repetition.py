"""Independent execution and machine/SSA controls for the large reused gadget."""
from pathlib import Path
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, parse_source
from scripts.program_sources import read_program

DIRECTORY = (Path(__file__).resolve().parents[1] /
             'FormalRV/Audit/Resource/PaperInputs/components/Gidney2025Surface25Fast')
SOURCE = DIRECTORY / 'repeat21.sysprog'


class Surface25RepetitionTests(unittest.TestCase):
    def run_text(self, text):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'repeat.sysprog'
            path.write_text(text, encoding='utf-8')
            return execute(parse_source(path))

    def reject(self, text, code):
        with self.assertRaises(VMError) as caught:
            self.run_text(text)
        self.assertEqual(caught.exception.info['code'], code)

    def two_calls(self):
        return (read_program(SOURCE).replace('\r\n', '\n')
                .replace('i < 21', 'i < 2')
                .replace('runtime_min: 3969000 ns', 'runtime_min: 378000 ns')
                .replace('runtime: 4455675 ns', 'runtime: 424350 ns'))

    def test_over_100000_operations_exact_resources(self):
        result = execute(parse_source(SOURCE))
        self.assertEqual(result['operations'], 109389)
        self.assertEqual(result['peak_qubits'], 1133)
        self.assertEqual(result['final_time_ns'], 4455675)
        self.assertEqual(result['reserved_peak_qubits'], 1133)
        self.assertEqual(result['reserved_until_ns'], 4455675)
        self.assertEqual(result['lower_bound_evidence']['time_ns'], 3969000)
        self.assertEqual(len(result['calls']), 21)
        self.assertTrue(all(call['returned_ancilla_qubits'] == 0 for call in result['calls']))
        self.assertEqual(result['service_peaks'], {
            'factories': 0, 'max_parallel_gates': 4, 'decoders': 1,
            'classical_data_bandwidth': 63, 'qubit_routing_bandwidth': 16,
            'ancilla_bandwidth': 16})

    def test_saved_gadget_bodies_are_unchanged(self):
        original = read_program(DIRECTORY / 'one.sysprog').replace('\r\n', '\n')
        repeated = read_program(SOURCE).replace('\r\n', '\n')
        self.assertEqual(original.split('\ngadget ', 1)[1].split('\nprogram[', 1)[0],
                         repeated.split('\ngadget ', 1)[1].split('\nprogram[', 1)[0])

    def test_empty_loop_keeps_only_declared_data(self):
        text = (read_program(SOURCE).replace('\r\n', '\n').replace('i < 21', 'i < 0')
                .replace('runtime_min: 3969000 ns', 'runtime_min: 0 ns')
                .replace('runtime: 4455675 ns', 'runtime: 0 ns'))
        result = self.run_text(text)
        self.assertEqual(result['operations'], 0)
        self.assertEqual(result['peak_qubits'], 625)
        self.assertEqual(result['reserved_peak_qubits'], 625)
        self.assertEqual(result['final_time_ns'], 0)
        self.assertEqual(result['reserved_until_ns'], 0)
        self.assertEqual(result['calls'], [])

    def test_ancilla_bandwidth_limit(self):
        self.reject(self.two_calls().replace('ancilla_bandwidth: 16 qubits/us',
                                            'ancilla_bandwidth: 15 qubits/us', 1),
                    'SERVICE_CAPACITY')

    def test_routing_bandwidth_limit(self):
        self.reject(self.two_calls().replace('qubit_routing_bandwidth: 16 qubits/us',
                                            'qubit_routing_bandwidth: 15 qubits/us', 1),
                    'SERVICE_CAPACITY')

    def test_classical_envelope_limit(self):
        self.reject(self.two_calls().replace('classical_data_bandwidth: 128 bits/us',
                                            'classical_data_bandwidth: 127 bits/us', 1),
                    'CALL_SERVICE_CAPACITY')

    def test_decoder_count_limit(self):
        self.reject(self.two_calls().replace('decoders: 8 total', 'decoders: 0 total', 1),
                    'SERVICE_CAPACITY')

    def test_retired_ancilla_ssa_names_cannot_be_reused(self):
        self.reject(self.two_calls().replace('surfaceRound(0, 624 * i, 624 * i)',
                                            'surfaceRound(0, 0, 624 * i)'), 'SSA_REALLOCATION')

    def test_borrowed_qubits_are_exclusive_for_entire_call(self):
        self.reject(self.two_calls().replace('every 212175 ns:', 'every 202174 ns:'),
                    'CALL_OWNERSHIP')

    def test_exact_peak_suffices_after_releasing_private_ancillas(self):
        text = (self.two_calls().replace('qubits: 1000000 total', 'qubits: 1133 total', 1)
                .replace('qubits: 1352 total', 'qubits: 1133 total'))
        result = self.run_text(text)
        self.assertEqual(result['peak_qubits'], 1133)
        self.assertEqual(result['reserved_peak_qubits'], 1133)
        self.assertEqual(result['final_time_ns'], 424350)

    def test_one_qubit_below_peak_is_rejected(self):
        self.reject(self.two_calls().replace('qubits: 1000000 total', 'qubits: 1132 total', 1),
                    'QUBIT_CAPACITY')

    def test_decoder_overlap_respects_whole_call_classical_reservation(self):
        self.reject(self.two_calls().replace('every 212175 ns:', 'every 212174 ns:'),
                    'CALL_SERVICE_CAPACITY')


if __name__ == '__main__':
    unittest.main()
