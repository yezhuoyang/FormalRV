"""Audit actual OCaml public frames, opaque service profiles, and explicit releases."""
from pathlib import Path
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, expand, parse_source
from scripts.program_sources import read_program

ROOT = Path(__file__).resolve().parents[1] / 'FormalRV/Examples/PublicFrames'


class PublicFrameTests(unittest.TestCase):
    def test_exact_protocol_and_machine_sensitivity(self):
        for name, runtime, peak, starts in [
            ('parallel', 2000, 4, [0, 0]),
            ('decoder_limited', 4000, 2, [0, 2000]),
            ('slow_decoder', 2500, 4, [0, 0]),
        ]:
            with self.subTest(name=name):
                source = parse_source(ROOT / f'{name}.sysprog')
                result = execute(source)
                self.assertEqual(result['final_time_ns'], runtime)
                self.assertEqual(result['peak_qubits'], peak)
                self.assertEqual(result['reserved_peak_qubits'], peak)
                self.assertEqual(sorted(c['start_ns'] for c in result['calls']), starts)
                ops, _ = expand(source)
                allocated = {q for o in ops if o.kind == 'request_ancilla' for q in o.qubits}
                released = {q for o in ops if o.kind == 'release_ancilla' for q in o.qubits}
                self.assertEqual(allocated, {('ancilla', i) for i in [0, 1, 10, 11]})
                self.assertEqual(released, allocated)
                self.assertTrue(all(c['returned_ancilla_qubits'] == 0 for c in result['calls']))

    def refused(self, old, new, companions=()):
        text = read_program(ROOT / 'parallel.sysprog').replace('\r\n', '\n')
        self.assertIn(old, text)
        text = text.replace(old, new, 1)
        for before, after in companions:
            self.assertIn(before, text)
            text = text.replace(before, after, 1)
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'mutation.sysprog'
            path.write_text(text, encoding='utf-8')
            with self.assertRaises(VMError) as caught:
                execute(parse_source(path))
        self.assertNotEqual(caught.exception.info['code'], 'HEADER_MISMATCH')
        return caught.exception.info['code']

    def test_every_used_capacity_matters(self):
        for old, new in [
            ('qubits: 4 total', 'qubits: 3 total'),
            ('decoders: 2 total', 'decoders: 1 total'),
            ('max_parallel_gates: 2 total', 'max_parallel_gates: 1 total'),
            ('classical_data_bandwidth: 40 bits/us', 'classical_data_bandwidth: 39 bits/us'),
            ('qubit_routing_bandwidth: 8 qubits/us', 'qubit_routing_bandwidth: 7 qubits/us'),
            ('ancilla_bandwidth: 4 qubits/us', 'ancilla_bandwidth: 3 qubits/us'),
        ]:
            with self.subTest(parameter=old):
                self.refused(old, new)

    def test_every_used_latency_matters(self):
        for key, before in [('gate2q_ns', 200), ('measure_ns', 100), ('reset_ns', 1000),
                            ('route_latency_ns', 500), ('decoder_latency_ns', 200)]:
            with self.subTest(parameter=key):
                code = self.refused(f'{key}: {before} ns', f'{key}: {before + 1} ns')
                expected = {'measure_ns': 'RECORD_NOT_READY', 'decoder_latency_ns': 'CALL_SPAN'}
                self.assertEqual(code, expected.get(key, 'QUBIT_BUSY'))

    def test_aliasing_and_missing_protocol_steps(self):
        self.refused('probe(20, 77, 10)', 'probe(0, 77, 10)')
        self.refused('probe(20, 77, 10)', 'probe(20, 77, 0)')
        text = read_program(ROOT / 'parallel.sysprog').replace('\r\n', '\n')
        for marker in ['  route ', ' -> decode_syndrome ', '  request_ancilla ',
                       '  release_ancilla ']:
            with self.subTest(removed=marker):
                line = next(line for line in text.splitlines(keepends=True) if marker in line)
                self.refused(line, '')


if __name__ == '__main__':
    unittest.main()
