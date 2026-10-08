"""Batched encoded outputs and independently charged factory workspace/services."""
from pathlib import Path
import tempfile
import unittest
from ftq_vm.sysprog import execute, expand, parse_source, VMError
from scripts.program_sources import read_program

ROOT = Path(__file__).resolve().parents[1] / 'FormalRV/Examples/DeliveryPorts'
CASES = [('t_serial', 2000, 16, 7), ('t_parallel', 1500, 18, 7),
         ('t_slow_prepare', 3000, 16, 7), ('t_slow_factory', 3000, 16, 7),
         ('ccz_serial', 2000, 44, 21)]


class DeliveryPortTests(unittest.TestCase):
    def test_machine_sensitive_batches_and_explicit_returns(self):
        for name, time, peak, width in CASES:
            with self.subTest(name=name):
                source = parse_source(ROOT / f'{name}.sysprog')
                result = execute(source)
                self.assertEqual((result['final_time_ns'], result['peak_qubits']), (time, peak))
                self.assertEqual(result['reserved_peak_qubits'], peak)
                ops, _ = expand(source)
                draws = [o for o in ops if o.kind == 'request_magic']
                self.assertEqual(len(draws), 2)
                self.assertEqual([o.qubits for o in draws],
                                 [tuple(('ancilla', i) for i in range(j*width, (j+1)*width))
                                  for j in range(2)])
                workspace = [q for o in draws for q in o.work]
                self.assertEqual(len(workspace), len(set(workspace)))
                self.assertEqual(len(workspace), 4)
                returns = [o for o in ops if o.kind == 'release_ancilla']
                for draw in draws:
                    self.assertTrue(any(r.qubits == draw.work and
                                        r.start >= draw.start + draw.duration for r in returns))
                self.assertEqual(set(q for r in returns for q in r.qubits),
                                 set(q for o in draws for q in o.qubits + o.work))

    def refuse(self, before, after, name='t_parallel', replacements=()):
        text = read_program(ROOT / f'{name}.sysprog').replace('\r\n', '\n')
        for old, new in [(before, after), *replacements]:
            self.assertIn(old, text)
            text = text.replace(old, new, 1)
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'mutation.sysprog'
            path.write_text(text, encoding='utf-8')
            with self.assertRaises(VMError) as caught:
                execute(parse_source(path))
            return caught.exception.info['code']

    def test_factory_count_and_workspace_capacity(self):
        self.assertEqual(self.refuse('factories: 2 total', 'factories: 1 total'),
                         'SERVICE_CAPACITY')
        self.assertEqual(self.refuse('qubits: 18 total', 'qubits: 17 total'), 'QUBIT_CAPACITY')

    def test_ancilla_bandwidth_is_per_entire_request(self):
        self.assertEqual(self.refuse('ancilla_bandwidth: 14 qubits/us',
                                    'ancilla_bandwidth: 13 qubits/us'), 'SERVICE_CAPACITY')

    def test_declared_factory_services_are_all_charged(self):
        for before, after in [('gates: 0 total', 'gates: 2 total'),
                              ('decoders: 0 total', 'decoders: 1 total'),
                              ('classical_data_bandwidth: 0 bits/us',
                               'classical_data_bandwidth: 6 bits/us'),
                              ('qubit_routing_bandwidth: 0 qubits/us',
                               'qubit_routing_bandwidth: 3 qubits/us')]:
            with self.subTest(service=before):
                self.assertEqual(self.refuse(before, after), 'SERVICE_CAPACITY')

    def test_factory_latency_and_missing_workspace_release(self):
        # Factory holds (owner decision 2026-10-07): the request is held for the factory's own
        # 600 ns, so the listing scheduled for 500 ns collides on the workspace.
        self.assertEqual(self.refuse('latency: 500 ns', 'latency: 600 ns'), 'QUBIT_BUSY')
        self.assertEqual(self.refuse('  @1500 ns  release_ancilla  count=2  ancilla[14:15]\n', ''),
                         'ANCILLA_LEAK')


if __name__ == '__main__':
    unittest.main()
