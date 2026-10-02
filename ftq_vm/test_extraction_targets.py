"""Resource audits for direct encoded-ancilla extraction with no data register."""
from pathlib import Path
from dataclasses import replace
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, expand, parse_source
from ftq_vm.test_maintenance_quantum import branch
from scripts.program_sources import read_program

EXAMPLES = Path(__file__).resolve().parents[1] / 'FormalRV/Examples/ExtractionTargets'


class ExtractionTargetTests(unittest.TestCase):
    def test_actual_yy_projector(self):
        # A bijective local coordinate map, not a change to the resource execution.
        targets = {('ancilla', 0): ('data', 0), ('ancilla', 1): ('data', 1)}
        for reset in (1000, 2000):
            source = parse_source(EXAMPLES / f'ancilla{reset}.sysprog')
            raw = expand(source)[0]
            self.assertEqual(len(raw), 10)
            ops = [replace(op, qubits=tuple(targets.get(key, key) for key in op.qubits))
                   for op in raw[1:8]]
            inputs = [[complex(i == j) for i in range(4)] for j in range(4)]
            inputs.append([0.5, 0.5j, -0.5, -0.5j])
            for initial in inputs:
                yy = [0j] * 4
                for i, amplitude in enumerate(initial):
                    yy[i ^ 3] = amplitude * (1 if i in (1, 2) else -1)
                for outcome in (False, True):
                    actual = branch(ops, 2, initial, [outcome])
                    expected = [(a + (-1 if outcome else 1) * p) / 2
                                for a, p in zip(initial, yy)]
                    self.assertLess(max(abs(a - b) for a, b in zip(actual, expected)), 1e-12)
            # A wrong Pauli can satisfy resource admission. Quantum validation must catch it.
            wrong = [replace(op, kind='CNOT') if op.kind == 'CY' else op for op in ops]
            self.assertGreater(max(abs(a - b) for a, b in zip(
                branch(wrong, 2, inputs[0], [False]),
                branch(ops, 2, inputs[0], [False]))), 0.4)
            with tempfile.TemporaryDirectory() as directory:
                mutant = Path(directory) / 'wrong_pauli.sysprog'
                text = read_program(EXAMPLES / f'ancilla{reset}.sysprog').replace('\r\n', '\n')
                mutant.write_text(text.replace('CY ', 'CNOT '), encoding='utf-8')
                admitted = execute(parse_source(mutant))
                self.assertEqual(admitted['final_time_ns'], 5500 if reset == 1000 else 9500)

    def test_hand_resources(self):
        for reset, expected in ((1000, 5500), (2000, 9500)):
            with self.subTest(reset=reset):
                result = execute(parse_source(EXAMPLES / f'ancilla{reset}.sysprog'))
                self.assertEqual((result['peak_qubits'], result['final_time_ns']), (3, expected))

    def test_machine_and_target_mutations(self):
        source = read_program(EXAMPLES / 'ancilla1000.sysprog').replace('\r\n', '\n')
        changes = [
            ('qubits: 3 total', 'qubits: 2 total'),
            ('decoders: 1 total', 'decoders: 0 total'),
            ('max_parallel_gates: 1 total', 'max_parallel_gates: 0 total'),
            ('classical_data_bandwidth: 4 bits/us', 'classical_data_bandwidth: 1 bits/us'),
            ('qubit_routing_bandwidth: 6 qubits/us', 'qubit_routing_bandwidth: 5 qubits/us'),
            ('ancilla_bandwidth: 2 qubits/us', 'ancilla_bandwidth: 1 qubits/us'),
            ('gate1q_ns: 100 ns', 'gate1q_ns: 101 ns'),
            ('gate2q_ns: 200 ns', 'gate2q_ns: 201 ns'),
            ('measure_ns: 500 ns', 'measure_ns: 501 ns'),
            ('reset_ns: 1000 ns', 'reset_ns: 1001 ns'),
            ('route_latency_ns: 500 ns', 'route_latency_ns: 501 ns'),
            ('decoder_latency_ns: 2000 ns', 'decoder_latency_ns: 2001 ns'),
            ('call surfaceRoundLogicalAncilla(0, 2, 0)', 'call surfaceRound(0, 2, 0)'),
        ]
        with tempfile.TemporaryDirectory() as directory:
            for old, new in changes:
                with self.subTest(parameter=old):
                    path = Path(directory) / 'mutant.sysprog'
                    self.assertIn(old, source)
                    path.write_text(source.replace(old, new, 1), encoding='utf-8')
                    with self.assertRaises(VMError):
                        execute(parse_source(path))


if __name__ == '__main__':
    unittest.main()
