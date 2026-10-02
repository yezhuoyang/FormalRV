"""Resource/protocol controls for explicit decoded maintenance and nested calls."""
import json
from pathlib import Path
import tempfile
import unittest

from ftq_vm.idle_maintenance_cases import CASES, DEST
from ftq_vm.sysprog import VMError, execute, expand, parse_source
from scripts.program_sources import read_program


class IdleMaintenanceTests(unittest.TestCase):
    def run_text(self, text):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'maintenance.sysprog'
            path.write_text(text, encoding='utf-8')
            return execute(parse_source(path))

    def test_manual_round_times_and_released_private_space(self):
        for name, rounds, blocks, peak, finish in CASES:
            with self.subTest(name=name):
                result = execute(parse_source(DEST / (name + '.sysprog')))
                self.assertEqual((result['peak_qubits'], result['final_time_ns']), (peak, finish))
                self.assertEqual(result['reserved_peak_qubits'], peak)
                self.assertEqual(result['operations'], 19 * rounds * blocks)

    def test_every_declared_round_has_both_checks_and_decoders(self):
        for name, rounds, blocks, _, _ in CASES:
            with self.subTest(name=name):
                ops, _ = expand(parse_source(DEST / (name + '.sysprog')))
                self.assertFalse(any(op.kind == 'idle_extract' for op in ops))
                measured = [key for op in ops if op.kind == 'measure' for key in op.writes]
                decoded = [key for op in ops if op.kind == 'decode_syndrome' for key in op.reads]
                expected = [('syndrome', i) for i in range(2 * rounds * blocks)]
                self.assertEqual(sorted(measured), expected)
                self.assertEqual(sorted(decoded), expected)
                self.assertEqual(sum(op.kind == 'request_ancilla' for op in ops), len(expected))
                self.assertEqual(sum(op.kind == 'release_ancilla' for op in ops), len(expected))

    def test_protocol_and_ownership_controls(self):
        rows = json.loads((DEST / 'controls/expected.json').read_text(encoding='utf-8'))
        for row in rows:
            with self.subTest(name=row['name']):
                with self.assertRaises(VMError) as caught:
                    execute(parse_source(DEST / 'controls' / (row['name'] + '.sysprog')))
                self.assertEqual(caught.exception.info['code'], row['code'])

    def test_whole_call_decoder_reservation_cannot_use_internal_gaps(self):
        text = read_program(DEST / 'parallel_nested.sysprog').replace('\r\n', '\n')
        text = text.replace('@0 ns  call maintain(4, 4, 4)', '@2000 ns  call maintain(4, 4, 4)')
        text = text.replace('runtime: 23400 ns', 'runtime: 25400 ns')
        result = self.run_text(text)
        self.assertEqual(result['service_peaks']['decoders'], 1)
        self.assertEqual(result['reserved_service_peaks']['decoders'], 2)
        with self.assertRaises(VMError) as caught:
            self.run_text(text.replace('decoders: 2 total', 'decoders: 1 total', 1))
        self.assertEqual(caught.exception.info['resource'], 'decoders')

    def test_borrowed_data_is_not_charged_again_at_each_nesting_level(self):
        result = execute(parse_source(DEST / 'parallel_nested.sysprog'))
        self.assertEqual(len(result['calls']), 14)
        self.assertEqual(result['reserved_peak_qubits'], 10)
        for call in result['calls']:
            self.assertEqual(call['private_reservation_qubits'], 1)
            self.assertEqual(call['returned_ancilla_qubits'], 0)


if __name__ == '__main__':
    unittest.main()
