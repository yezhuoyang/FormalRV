import tempfile
import unittest
from pathlib import Path
from ftq_vm.call_readiness_cases import CASES, DEST
from ftq_vm.sysprog import execute, parse_source, VMError
from scripts.program_sources import read_program

class CallReadinessTests(unittest.TestCase):
    def test_hand_bounds(self):
        for name, (_, _, _, peak, finish, _, _) in CASES.items():
            with self.subTest(name=name):
                result = execute(parse_source(DEST/(name+'.sysprog')))
                self.assertEqual(tuple(result[k] for k in ('peak_qubits',
                    'reserved_peak_qubits', 'final_time_ns', 'reserved_until_ns')),
                    (peak, peak, finish, finish))

    def test_early_entry_refused(self):
        for name, (_, _, entry, _, _, _, _) in CASES.items():
            if not entry: continue
            with self.subTest(name=name), tempfile.TemporaryDirectory() as directory:
                source = read_program(DEST/(name+'.sysprog')).replace('\r\n', '\n')
                original = f'@{entry} ns  call work(0, 0)'
                self.assertIn(original, source)
                path = Path(directory)/'early.sysprog'
                path.write_text(source.replace(original,
                    f'@{entry-1} ns  call work(0, 0)'), encoding='utf-8')
                with self.assertRaises(VMError) as caught: execute(parse_source(path))
                self.assertEqual(caught.exception.info['code'], 'CALL_OWNERSHIP')

    def test_history_is_not_erased_by_call(self):
        result = execute(parse_source(DEST/'history_peak.sysprog'))
        self.assertEqual(result['peak_qubits'], 4)
        self.assertEqual(result['calls'][0]['peak_qubits'], 2)



class EncapsulationSeparationTests(unittest.TestCase):
    def run_text(self, source):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory)/'separation.sysprog'
            path.write_text(source, encoding='utf-8')
            return execute(parse_source(path))

    def test_disjoint_gate_times_do_not_allow_shared_call_input(self):
        source = read_program(DEST/'two_calls.sysprog').replace('\r\n', '\n')
        source = source.replace('runtime: 1200 ns', 'runtime: 1300 ns')
        source = source.replace('@100 ns  call work(1, 1)', '@200 ns  call work(0, 1)')
        source = source.replace('@1100 ns  H  data[0]', '@1200 ns  H  data[0]')
        with self.assertRaises(VMError) as caught:
            self.run_text(source)
        self.assertEqual(caught.exception.info['code'], 'CALL_OWNERSHIP')

    def test_corresponding_primitive_schedule_is_feasible(self):
        source = read_program(DEST/'two_calls.sysprog').replace('\r\n', '\n')
        header = source[:source.index('spec program:')]
        program = """spec program:
  resource { qubits: 4 total, runtime: 1300 ns }
program[data: 2, ancilla: 2, c: 0, syndrome: 0]:
  @0 ns  H  data[0]
  @0 ns  H  data[1]
  @100 ns  H  data[0]
  @100 ns  request_ancilla  count=1  ancilla[0]
  @200 ns  H  data[0]
  @200 ns  request_ancilla  count=1  ancilla[1]
  @1100 ns  release_ancilla  count=1  ancilla[0]
  @1100 ns  H  data[1]
  @1200 ns  release_ancilla  count=1  ancilla[1]
  @1200 ns  H  data[0]
"""
        result = self.run_text(header + program)
        self.assertEqual((result['peak_qubits'], result['final_time_ns']), (4, 1300))

    def test_released_private_identity_stays_reserved_until_return(self):
        source = read_program(DEST/'two_calls.sysprog').replace('\r\n', '\n')
        source = source.replace('runtime: 1000 ns', 'runtime: 2000 ns')
        source = source.replace('spans 1000 ns:', 'spans 2000 ns:')
        source = source.replace('runtime: 1200 ns', 'runtime: 3200 ns')
        source = source.replace('@100 ns  call work(1, 1)', '@1100 ns  call work(1, 0)')
        source = source.replace('@1100 ns  H  data[0]', '@2100 ns  H  data[0]')
        source = source.replace('@1100 ns  H  data[1]', '@3100 ns  H  data[1]')
        with self.assertRaises(VMError) as caught:
            self.run_text(source)
        self.assertEqual(caught.exception.info['code'], 'CALL_OWNERSHIP')

    def test_caller_cannot_use_finished_gate_before_gadget_return(self):
        source = read_program(DEST/'two_calls.sysprog').replace('\r\n', '\n')
        source = source.replace('@1100 ns  H  data[0]', '@200 ns  H  data[0]')
        with self.assertRaises(VMError) as caught:
            self.run_text(source)
        self.assertEqual(caught.exception.info['code'], 'CALL_OWNERSHIP')

if __name__ == '__main__': unittest.main()
