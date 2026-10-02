"""Independent hand calculations for compiler-emitted fixed-duration preparation batches."""
from pathlib import Path
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, parse_source
from scripts.program_sources import read_program

ROOT = Path(__file__).resolve().parents[1]
CASES = ROOT / 'FormalRV/Examples/AncillaPreparation'


class AncillaPreparationTests(unittest.TestCase):
    def run_text(self, text):
        with tempfile.TemporaryDirectory(prefix='ancilla_vm_') as directory:
            path = Path(directory) / 'case.sysprog'
            path.write_text(text, encoding='utf-8')
            return execute(parse_source(path))

    def test_parameter_and_bandwidth_matrix(self):
        for bandwidth in (5, 20, 40):
            source = read_program(CASES / f'bandwidth{bandwidth}.sysprog').replace('\r\n', '\n')
            # Each request has fixed 400 ns latency. Full batches use floor(B*D/1000).
            capacity = bandwidth * 400 // 1000
            for n in range(66):
                with self.subTest(bandwidth=bandwidth, n=n):
                    result = self.run_text(source.replace('witness n=17', f'witness n={n}'))
                    batches = (n + capacity - 1) // capacity
                    self.assertEqual(result['peak_qubits'], n)
                    self.assertEqual(result['final_time_ns'], batches * 400 + n * 40)
                    self.assertEqual(result['operations'], batches + n + int(n > 0))
                    self.assertEqual(result['lower_bound_evidence']['qubits'], n)
                    self.assertLessEqual(result['service_peaks']['ancilla_bandwidth'], bandwidth)

    def test_ge2021_physical_block(self):
        result = execute(parse_source(CASES / 'ge2021_block.sysprog'))
        self.assertEqual((result['operations'], result['peak_qubits'], result['final_time_ns']),
                         (93, 729, 36800))
        self.assertEqual(result['lower_bound_evidence']['release_qubits'], 729)
        self.assertEqual(result['lower_bound_evidence']['time_ns'], 36460)

    def test_invalid_bandwidth_and_lifetimes(self):
        source = read_program(CASES / 'ge2021_block.sysprog').replace('\r\n', '\n')
        controls = [
            ('ancilla_bandwidth: 20 qubits/us', 'ancilla_bandwidth: 19 qubits/us',
             'SERVICE_CAPACITY'),
            ('@400 ns  request_ancilla', '@200 ns  request_ancilla', 'SERVICE_CAPACITY'),
            ('@36800 ns  release_ancilla', '@36400 ns  release_ancilla', 'QUBIT_BUSY'),
            ('qubits_min: 729 total', 'qubits_min: 730 total', 'LOWER_BOUND_UNSUPPORTED'),
        ]
        for old, new, code in controls:
            with self.subTest(control=old):
                self.assertIn(old, source)
                with self.assertRaises(VMError) as caught:
                    self.run_text(source.replace(old, new, 1))
                self.assertEqual(caught.exception.info['code'], code, caught.exception.info)

    def test_lower_evidence_ignores_selected_idle_time(self):
        source = read_program(CASES / 'ge2021_block.sysprog').replace('\r\n', '\n')
        baseline = self.run_text(source)
        delayed = self.run_text(source.replace('@36800 ns  release_ancilla',
                                               '@40000 ns  release_ancilla')
                               .replace('runtime: 36800 ns', 'runtime: 40000 ns'))
        self.assertEqual(delayed['lower_bound_evidence'], baseline['lower_bound_evidence'])
        self.assertEqual(delayed['final_time_ns'], 40000)

    def test_peak_is_not_a_universal_lower_bound(self):
        # Two independent preparations happen to overlap in this schedule. Each is returned
        # separately, so the observed peak of two cannot justify a universal floor of two.
        source = read_program(CASES / 'ge2021_block.sysprog').replace('\r\n', '\n').split('params  n')[0]
        source = source.replace('qubits_min: 729 total, qubits: 729 total, '
                                'runtime_min: 36450 ns, runtime: 36800 ns',
                                'qubits_min: 2 total, qubits: 2 total, '
                                'runtime_min: 400 ns, runtime: 400 ns')
        source += ('program[data: 0, ancilla: 2, c: 0, syndrome: 0]:\n'
                   '  @0 ns request_ancilla count=1 ancilla[0]\n'
                   '  @0 ns request_ancilla count=1 ancilla[1]\n'
                   '  @400 ns release_ancilla count=1 ancilla[0]\n'
                   '  @400 ns release_ancilla count=1 ancilla[1]\n')
        with self.assertRaises(VMError) as caught:
            self.run_text(source)
        self.assertEqual(caught.exception.info['code'], 'LOWER_BOUND_UNSUPPORTED')
        accepted = self.run_text(source.replace('qubits_min: 2 total', 'qubits_min: 1 total'))
        self.assertEqual(accepted['peak_qubits'], 2)
        self.assertEqual(accepted['lower_bound_evidence']['qubits'], 1)


if __name__ == '__main__':
    unittest.main()
