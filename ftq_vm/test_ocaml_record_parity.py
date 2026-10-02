"""OCaml resource VM: the record-parity instruction (docs/design/RECORD_PARITY_GUARD.md §6).

`c[hull] -> parity  bits=N  XOR i < n . (...)  -> c[d]` is a classical
instruction: it reads N record bits inside its hull, writes exactly one record
bit, takes the Pauli-frame update latency and has no quantum operands.
"""
from pathlib import Path
import tempfile
import unittest

from ftq_vm.small_cases import HEADER
from ftq_vm.symbolic import build, run
from ftq_vm.sysprog import execute, parse_source, VMError

WIDE = HEADER.replace('classical_data_bandwidth: 32 bits/us', 'classical_data_bandwidth: 1000 bits/us')


def program(body, *, records=4, header=WIDE):
    return header + f'''spec program:
  resource {{ qubits: 8 total, runtime: 100000 ns }}
program[data: 3, ancilla: 0, c: {records}, syndrome: 0]:
''' + body


MEASURED = '''  @0 ns  measure  basis=Z  data[0]  -> c[0]
  @0 ns  measure  basis=Z  data[1]  -> c[1]
  @0 ns  measure  basis=Z  data[2]  -> c[2]
'''
PARITY = '  @300 ns  c[0:2] -> parity  bits=3  ⊕ rv_parity < 3 . (c[rv_parity:rv_parity] ∧ 1)  -> c[3]\n'
GUARDED = '  @350 ns  c[3] -> pauli_frame_update  X data[0]\n'
# The source record register: a store is a one-trip parity into a cell named by its
# source index. Cells have no declared width, and a later store overwrites a cell.
DECODED = '  @300 ns  c[0:2] -> decode_syndrome  rounds=1\n'
STORES = ('  @2300 ns  c[0] -> parity  bits=1  ⊕ rv_parity < 1 . (c[0] ∧ 1)  -> source c[7]\n'
          '  @2350 ns  c[1] -> parity  bits=1  ⊕ rv_parity < 1 . (c[1] ∧ 1)  -> source c[7]\n')
SOURCE_READ = '  @2400 ns  source c[7] -> pauli_frame_update  X data[0]\n'


class OCamlRecordParityTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.exe = build()

    def audit(self, text):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / 'case.sysprog'
            path.write_text(text, encoding='utf-8')
            return run(path, self.exe)

    def test_parity_then_guard(self):
        report, code = self.audit(program(MEASURED + PARITY + GUARDED))
        self.assertEqual(code, 0, report)
        # 300 ns measurements, 50 ns parity, 50 ns guarded frame update.
        self.assertEqual(report['runtime_upper_bound_ns'], 400)
        self.assertEqual(report['peak_qubits_upper_bound'], 3)
        # Four record bits (three read, one written) in 50 ns.
        self.assertEqual(report['service_reservations']['classical_data_bandwidth'], 80)

    def test_record_bandwidth_is_charged(self):
        report, code = self.audit(program(MEASURED + PARITY + GUARDED, header=HEADER))
        self.assertNotEqual(code, 0)
        self.assertEqual(report['code'], 'CAPACITY_NOT_ADMITTED', report)

    def test_refusals(self):
        cases = {
            'two record outputs': (PARITY.replace('-> c[3]', '-> c[3:4]'), 5),
            'more bits than the hull': (PARITY.replace('bits=3', 'bits=4'), 4),
            'no bit count': (PARITY.replace('bits=3  ', ''), 4),
            'zero bits': (PARITY.replace('bits=3', 'bits=0'), 4),
        }
        for name, (line, records) in cases.items():
            with self.subTest(name=name):
                report, code = self.audit(program(MEASURED + line, records=records))
                self.assertNotEqual(code, 0, name)
                self.assertEqual(report['code'], 'PARITY', report)

    def test_source_register_store_overwrite_and_read(self):
        text = program(MEASURED + DECODED + STORES + SOURCE_READ, records=3)
        report, code = self.audit(text)
        self.assertEqual(code, 0, report)
        self.assertEqual(report['runtime_upper_bound_ns'], 2450)
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / 'source.sysprog'
            path.write_text(text, encoding='utf-8')
            self.assertEqual(execute(parse_source(path))['final_time_ns'], 2450)
            # The literal VM reads a cell only after a store has completed.
            path.write_text(program(MEASURED + DECODED + SOURCE_READ, records=3), encoding='utf-8')
            with self.assertRaises(VMError) as refused:
                execute(parse_source(path))
            self.assertEqual(refused.exception.info['code'], 'RECORD_NOT_READY')
            # A measured record bit is still written once.
            path.write_text(program(MEASURED + DECODED + STORES.replace('source c[7]', 'c[2]'),
                                    records=3), encoding='utf-8')
            with self.assertRaises(VMError) as refused:
                execute(parse_source(path))
            self.assertEqual(refused.exception.info['code'], 'RECORD_OVERWRITE')

    def test_source_register_names_only_record_registers(self):
        text = program(MEASURED + DECODED + STORES.replace('source c[7]', 'source data[7]'), records=3)
        report, code = self.audit(text)
        self.assertNotEqual(code, 0)
        self.assertEqual(report['code'], 'REGISTER_KIND', report)
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / 'source.sysprog'
            path.write_text(text, encoding='utf-8')
            with self.assertRaises(VMError) as refused:
                execute(parse_source(path))
            self.assertEqual(refused.exception.info['code'], 'OPERAND')


if __name__ == '__main__':
    unittest.main()
