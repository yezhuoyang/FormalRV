"""Independent execution of the nested-call/loop proof fixture and hostile variants."""
import math
from pathlib import Path
import re
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, expand, parse_source
from ftq_vm.test_physical_instrument_transport import replay
from scripts.program_sources import read_program


FIXTURE = Path(__file__).resolve().parents[1] / (
    'FormalRV/Examples/EncoderPhase/nested_readout.sysprog')


def retimed(reset=600, gate=75, route=400, cnot=125, measure=250, decode=850):
    text = read_program(FIXTURE).replace('\r\n', '\n')
    times = (reset, reset + gate, reset + gate + route,
             reset + gate + route + cnot, reset + gate + route + cnot + measure)
    span = times[-1] + decode
    fields = (('gate1q', 'gate1q_ns', gate), ('gate2q', 'gate2q_ns', cnot),
              ('measure', 'measure_ns', measure), ('transit', 'route_latency_ns', route),
              ('request_ancilla', 'reset_ns', reset),
              ('decode_syndrome', 'decoder_latency_ns', decode))
    for hold, machine, value in fields:
        text = re.sub(rf'\b{hold}=\d+', f'{hold}={value}', text)
        text = re.sub(rf'\b{machine}: \d+ ns', f'{machine}: {value} ns', text)
    text = re.sub(r'react=\d+', f'react={decode}', text)
    starts = {600: times[0], 675: times[1], 1075: times[2],
              1200: times[3], 1450: times[4]}
    text = re.sub(r'@(600|675|1075|1200|1450) ns',
                  lambda m: f'@{starts[int(m[1])]} ns', text)
    text = text.replace('2300 ns', f'{span} ns').replace('4600 ns', f'{2 * span} ns')
    return text


def sparse_replay(ops):
    # Zero Kraus vectors may be discarded for this numerical density audit. All sixteen
    # public record combinations in this fixture have positive mass and must remain.
    branches = [({0: 1 / math.sqrt(2), 1 << 8: 1j / math.sqrt(2)}, {})]
    for op in ops:
        branches = [out for vector, records in branches
                    for out in replay([op], vector, records)[-1]
                    if sum(abs(x) ** 2 for x in out[0].values()) > 1e-25]
    result = {}
    for vector, records in branches:
        rho = result.setdefault(tuple(sorted(records.items())), {})
        for i, x in vector.items():
            for j, y in vector.items():
                rho[i, j] = rho.get((i, j), 0j) + x * y.conjugate()
    return result


class NestedReadoutTests(unittest.TestCase):
    def evaluate(self, text):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / 'nested.sysprog'
            path.write_text(text, encoding='utf-8')
            source = parse_source(path)
            return execute(source), expand(source)[0]

    def test_manual_schedule_and_shadowed_caller_binders(self):
        result, ops = self.evaluate(retimed())
        self.assertEqual((result['final_time_ns'], result['peak_qubits'],
                          result['reserved_peak_qubits']), (4600, 5, 5))
        self.assertEqual(len(ops), 28)
        requests = [op for op in ops if op.kind == 'request_ancilla']
        self.assertEqual([op.qubits for op in requests],
                         [(('ancilla', q), ('ancilla', q + 1)) for q in (0, 2, 4, 6)])
        self.assertEqual([op.writes for op in ops if op.kind == 'measure'],
                         [(('syndrome', i),) for i in range(4)])
        self.assertEqual([op.start for op in requests], [0, 2300, 0, 2300])

    def test_all_used_capacity_limits_are_sensitive(self):
        for before, after in (
                ('qubits: 5 total', 'qubits: 4 total'),
                ('decoders: 2 total', 'decoders: 1 total'),
                ('max_parallel_gates: 2 total', 'max_parallel_gates: 1 total'),
                ('classical_data_bandwidth: 8 bits/us', 'classical_data_bandwidth: 7 bits/us'),
                ('qubit_routing_bandwidth: 10 qubits/us',
                 'qubit_routing_bandwidth: 9 qubits/us'),
                ('ancilla_bandwidth: 8 qubits/us', 'ancilla_bandwidth: 7 qubits/us')):
            with self.subTest(parameter=before), self.assertRaises(VMError):
                self.evaluate(retimed().replace(before, after, 1))

    def test_each_latency_changes_the_concrete_upper_bound(self):
        for params, expected in (({'reset': 900}, 5200), ({'gate': 150}, 4750),
                                 ({'route': 800}, 5400), ({'cnot': 200}, 4750),
                                 ({'measure': 500}, 5100), ({'decode': 1250}, 5400)):
            with self.subTest(parameters=params):
                result, _ = self.evaluate(retimed(**params))
                self.assertEqual(result['final_time_ns'], expected)
                self.assertEqual(result['reserved_peak_qubits'], 5)

    def test_conflicts_and_incomplete_protocol_are_rejected(self):
        for before, after in (
                ('@675 ns  route', '@600 ns  route'),
                ('@1450 ns  syndrome', '@1200 ns  syndrome'),
                ('call batch(4*lane, 2*lane)', 'call batch(2*lane, 2*lane)'),
                ('call batch(4*lane, 2*lane)', 'call batch(4*lane, 0)'),
                ('@1450 ns  release_ancilla  count=count  ancilla[base]', ''),
                ('@675 ns  route  ancilla[base:base + count - 1]', ''),
                ('call sample(base + 2*lane, rec + lane, 2)',
                 'call sample(base + 2*lane, rec + lane, 1)')):
            with self.subTest(mutation=after), self.assertRaises(VMError):
                self.evaluate(retimed().replace(before, after))

    def test_complete_quantum_density_and_all_four_records(self):
        _, ops = self.evaluate(retimed())
        source = sparse_replay(ops)
        scheduled = sparse_replay(sorted(ops, key=lambda op: (op.start, op.order)))
        self.assertEqual(set(source), set(scheduled))
        self.assertEqual(len(source), 16)
        expected = {(0, 0): 1 / 32, (256, 256): 1 / 32,
                    (0, 256): -1j / 32, (256, 0): 1j / 32}
        for records in source:
            self.assertEqual({key for key, _ in records}, {('syndrome', i) for i in range(4)})
            for ij in set(source[records]) | set(scheduled[records]) | set(expected):
                self.assertAlmostEqual(source[records].get(ij, 0), expected.get(ij, 0))
                self.assertAlmostEqual(scheduled[records].get(ij, 0), expected.get(ij, 0))


if __name__ == '__main__':
    unittest.main()
