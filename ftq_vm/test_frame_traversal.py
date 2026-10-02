"""Independent audit of complete-table relocation, including nested loops and call scopes."""
from pathlib import Path
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, expand, parse_source
from scripts.program_sources import read_program

ROOT = Path(__file__).resolve().parents[1] / 'FormalRV/Examples'


class FrameTraversalTests(unittest.TestCase):
    def test_every_expanded_operand_and_record_is_relocated_once(self):
        for name in ['parallel', 'decoder_limited', 'slow_decoder']:
            with self.subTest(name=name):
                before = parse_source(ROOT / 'PublicCalls' / f'{name}.sysprog')
                after = parse_source(ROOT / 'FrameTraversal' / f'{name}.sysprog')
                old, _ = expand(before)
                new, _ = expand(after)
                self.assertEqual(len(old), 28)
                self.assertEqual(len(new), len(old))
                for left, right in zip(old, new):
                    self.assertEqual((left.kind, left.start, left.duration),
                                     (right.kind, right.start, right.duration))
                    for field in ['qubits', 'work']:
                        expected = tuple((reg, index + (7 if reg == 'ancilla' else 0))
                                         for reg, index in getattr(left, field))
                        self.assertEqual(getattr(right, field), expected)
                    for field in ['reads', 'writes']:
                        expected = tuple((reg, index + 11) for reg, index in getattr(left, field))
                        self.assertEqual(getattr(right, field), expected)

    def test_machine_and_all_resource_totals_are_preserved(self):
        for name in ['parallel', 'decoder_limited', 'slow_decoder']:
            with self.subTest(name=name):
                before = execute(parse_source(ROOT / 'PublicCalls' / f'{name}.sysprog'))
                after = execute(parse_source(ROOT / 'FrameTraversal' / f'{name}.sysprog'))
                for field in ['machine', 'final_time_ns', 'peak_qubits', 'reserved_peak_qubits',
                              'service_peaks', 'reserved_service_peaks', 'calls', 'operations']:
                    self.assertEqual(after[field], before[field])

    def test_declarations_must_move_with_the_addresses(self):
        text = read_program(ROOT / 'FrameTraversal/parallel.sysprog').replace('\r\n', '\n')
        header = next(line for line in text.splitlines() if line.startswith('program['))
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'wrong_declaration.sysprog'
            path.write_text(text.replace(header, 'program[data: 0, ancilla: 14, c: 22, syndrome: 24]:'),
                            encoding='utf-8')
            with self.assertRaises(VMError) as caught:
                execute(parse_source(path))
        self.assertEqual(caught.exception.info['code'], 'REGISTER_BOUNDS')


if __name__ == '__main__':
    unittest.main()
