"""Independent small audits of nested returned-syndrome scheduling contracts."""
from pathlib import Path
import tempfile
import unittest

from ftq_vm.decode_response import compare, responses
from ftq_vm.sysprog import VMError, execute, expand, parse_source
from scripts.program_sources import read_program

ROOT = Path(__file__).resolve().parents[1]
DEST = ROOT / 'FormalRV/Examples/DecoderPorts'


def load(name):
    return parse_source(DEST / f'{name}.sysprog')


class DecoderPortTests(unittest.TestCase):
    def test_nested_machine_dependent_schedules(self):
        for latency, finish in [(1000, 3500), (1700, 4200)]:
            with self.subTest(measurement_ns=latency):
                result = compare(load(f'nested_{latency}_source'),
                                 load(f'nested_{latency}_checked'))
                self.assertEqual(result['source_time_ns'], 2 * finish)
                self.assertEqual(result['scheduled_time_ns'], finish)
                self.assertEqual(result['peak_qubits'], 2)
                self.assertEqual(result['dependencies'], 2)
                self.assertEqual(result['maximum_response_ns'], 2000)

    def test_queued_candidate_passes_resources_but_breaks_response(self):
        candidate = load('queued_unsafe')
        self.assertEqual(execute(candidate)['final_time_ns'], 5500)
        self.assertEqual(sorted(age for age, _ in responses(expand(candidate)[0]).values()),
                         [2000, 4000])
        with self.assertRaises(VMError) as caught:
            compare(load('queued_source'), candidate)
        self.assertEqual(caught.exception.info['code'], 'RESPONSE_BOUND')

    def test_pairing_delays_the_gadget_without_queuing_its_output(self):
        result = compare(load('queued_source'), load('queued_checked'))
        self.assertEqual(result['scheduled_time_ns'], 5500)
        self.assertEqual(result['maximum_response_ns'], 2000)
        text = read_program(DEST / 'queued_checked.sysprog').replace('\r\n', '\n')
        self.assertIn('@2000 ns  call wrapped(1, 1)', text)
        self.assertIn('@3500 ns  syndrome[1]', text)
        self.assertEqual(text.count('call sample('), 1)

    def test_opaque_calls_are_still_present(self):
        for latency in [1000, 1700]:
            source = read_program(DEST / f'nested_{latency}_source.sysprog').replace('\r\n', '\n')
            checked = read_program(DEST / f'nested_{latency}_checked.sysprog').replace('\r\n', '\n')
            self.assertEqual(source.split('gadget sample', 1)[1].split('program[', 1)[0],
                             checked.split('gadget sample', 1)[1].split('program[', 1)[0])
            self.assertEqual(checked.count('call wrapped('), 2)
            self.assertEqual(checked.count('call sample('), 1)

    def test_machine_and_whole_call_ownership_rejections(self):
        text = read_program(DEST / 'nested_1000_checked.sysprog').replace('\r\n', '\n')
        changes = [('decoders: 2 total', 'decoders: 1 total'),
                   ('classical_data_bandwidth: 4 bits/us',
                    'classical_data_bandwidth: 1 bits/us'),
                   ('qubits: 2 total', 'qubits: 1 total'),
                   ('@0 ns  call wrapped(1, 1)', '@0 ns  call wrapped(0, 1)'),
                   ('@1500 ns  syndrome[0]', '@1499 ns  syndrome[0]')]
        for old, new in changes:
            with self.subTest(mutation=old), tempfile.TemporaryDirectory() as folder:
                self.assertIn(old, text)
                path = Path(folder) / 'bad.sysprog'
                path.write_text(text.replace(old, new, 1), encoding='utf-8')
                with self.assertRaises(VMError):
                    execute(parse_source(path))


if __name__ == '__main__':
    unittest.main()
