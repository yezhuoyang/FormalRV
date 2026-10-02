"""Independent controls for moving complete opaque gadget boundaries in time."""
import unittest

from ftq_vm.gadget_service_cases import CASES, DEST
from ftq_vm.sysprog import VMError, execute, parse_source
from ftq_vm import test_guarded_clock as clock_cases
from scripts.program_sources import read_program

move_program = clock_cases.move_program


class GuardedEpochTests(unittest.TestCase):
    run_text = clock_cases.GuardedClockTests.run_text

    def test_moved_boundaries_preserve_private_workspace_and_service_peaks(self):
        for name in CASES:
            path = DEST / f'{name}.sysprog'
            text = read_program(path).replace('\r\n', '\n')
            original = execute(parse_source(path))
            for delta in (137, 10003):
                with self.subTest(case=name, delta=delta):
                    moved = self.run_text(move_program(text, delta), execute)
                    self.assertEqual(moved['peak_qubits'], original['peak_qubits'])
                    self.assertEqual(moved['reserved_service_peaks'],
                                     original['reserved_service_peaks'])
                    self.assertEqual(moved['final_time_ns'], original['final_time_ns'] + delta)
                    self.assertEqual(moved['reserved_until_ns'],
                                     original['reserved_until_ns'] + delta)

    def test_moved_factory_requires_every_declared_axis(self):
        text = read_program(DEST / 'factory.sysprog').replace('\r\n', '\n')
        clause = text.split('spec makeState:')[1].split('gadget makeState')[0]
        for field, unit in [('gates', 'total'), ('factories', 'total'), ('decoders', 'total'),
                            ('classical_data_bandwidth', 'bits/us'),
                            ('qubit_routing_bandwidth', 'qubits/us'),
                            ('ancilla_bandwidth', 'qubits/us')]:
            for delta in (137, 10003):
                with self.subTest(axis=field, delta=delta):
                    changed = clause.replace(f'{field}: 1 {unit}', f'{field}: 0 {unit}', 1)
                    self.assertNotEqual(changed, clause)
                    with self.assertRaises(VMError) as error:
                        self.run_text(move_program(text.replace(clause, changed, 1), delta),
                                      execute)
                    self.assertEqual(error.exception.info['code'], 'GADGET_SERVICE_BUDGET')

    def test_moved_parent_still_pays_child_reservations(self):
        text = read_program(DEST / 'nested.sysprog').replace('\r\n', '\n')
        changed = text.replace('runtime: 1500 ns, gates: 2',
                               'runtime: 1500 ns, gates: 1', 1)
        self.assertNotEqual(changed, text)
        for delta in (137, 10003):
            with self.subTest(delta=delta):
                with self.assertRaises(VMError) as error:
                    self.run_text(move_program(changed, delta), execute)
                self.assertEqual(error.exception.info['code'], 'GADGET_SERVICE_BUDGET')


if __name__ == '__main__':
    unittest.main()
