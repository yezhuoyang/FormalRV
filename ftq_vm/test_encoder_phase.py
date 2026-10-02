"""Actual encoded-Y preparation followed by explicit positive check maintenance."""
from pathlib import Path
import tempfile
import unittest
from ftq_vm.sysprog import VMError, execute, expand, parse_source
from scripts.program_sources import read_program

ROOT = Path(__file__).resolve().parents[1] / 'FormalRV/Examples/EncoderPhase'
CASES = [('baseline', 3100), ('slow_route', 4100), ('slow_decode', 3800),
         ('slow_prepare', 3200)]


class EncoderPhaseTests(unittest.TestCase):
    def test_exact_resources_and_complete_maintenance(self):
        for name, time in CASES:
            with self.subTest(profile=name):
                source = parse_source(ROOT / f'{name}.sysprog')
                result = execute(source)
                self.assertEqual((result['final_time_ns'], result['peak_qubits']), (time, 3))
                self.assertEqual(result['reserved_peak_qubits'], 3)
                ops, _ = expand(source)
                self.assertEqual([o.kind for o in ops[:6]],
                                 ['request_ancilla', 'request_ancilla', 'H', 'S', 'route', 'CNOT'])
                self.assertEqual(ops[5].qubits, (('ancilla', 0), ('ancilla', 1)))
                measured = next(o for o in ops if o.kind == 'measure')
                decoded = next(o for o in ops if o.kind == 'decode_syndrome')
                self.assertGreaterEqual(decoded.start, measured.start + measured.duration)
                self.assertEqual(sorted(q for o in ops if o.kind == 'release_ancilla'
                                        for q in o.qubits),
                                 [('ancilla', 0), ('ancilla', 1), ('ancilla', 2)])

    def refuse(self, replacements):
        text = read_program(ROOT / 'baseline.sysprog').replace('\r\n', '\n')
        for before, after in replacements:
            self.assertIn(before, text)
            text = text.replace(before, after, 1)
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'mutated.sysprog'
            path.write_text(text, encoding='utf-8')
            with self.assertRaises(VMError) as caught:
                execute(parse_source(path))
            return caught.exception.info['code']

    def test_all_used_service_capacities(self):
        for before, after in [
                ('ancilla_bandwidth: 14 qubits/us', 'ancilla_bandwidth: 2 qubits/us'),
                ('qubit_routing_bandwidth: 6 qubits/us', 'qubit_routing_bandwidth: 5 qubits/us'),
                ('classical_data_bandwidth: 10 bits/us', 'classical_data_bandwidth: 9 bits/us'),
                ('decoders: 1 total', 'decoders: 0 total'),
                ('max_parallel_gates: 2 total', 'max_parallel_gates: 0 total')]:
            with self.subTest(parameter=before):
                self.assertEqual(self.refuse([(before, after)]), 'SERVICE_CAPACITY')
        self.assertEqual(self.refuse([('qubits: 3 total', 'qubits: 2 total')]), 'QUBIT_CAPACITY')

    def test_instruction_latencies_prevent_early_reuse(self):
        for field, old, new in [('gate1q_ns', 100, 200), ('gate2q_ns', 200, 300),
                                ('route_latency_ns', 500, 600), ('measure_ns', 100, 200),
                                ('reset_ns', 1000, 1100)]:
            with self.subTest(parameter=field):
                code = self.refuse([(f'{field}: {old} ns', f'{field}: {new} ns')])
                self.assertEqual(code, 'QUBIT_BUSY')

    def test_decoder_duration_changes_program_bound(self):
        self.assertEqual(self.refuse([('decoder_latency_ns: 200 ns', 'decoder_latency_ns: 900 ns')]),
                         'PROGRAM_BUDGET')

    def test_required_routes_and_returns(self):
        self.assertEqual(self.refuse([('  @1200 ns  route  ancilla[0:1]\n', '')]),
                         'ROUTE_REQUIRED')
        self.assertEqual(self.refuse([
            ('  @2900 ns  syndrome[0] -> decode_syndrome  rounds=1\n', '')]),
            'PENDING_SYNDROME')
        for line in ['  @2800 ns  release_ancilla  count=2  ancilla[0:1]\n',
                     '  @2900 ns  release_ancilla  count=1  ancilla[2]\n']:
            self.assertEqual(self.refuse([(line, '')]), 'ANCILLA_LEAK')


if __name__ == '__main__':
    unittest.main()
