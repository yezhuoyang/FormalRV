import tempfile
import unittest
from pathlib import Path
from ftq_vm.gadget_service_cases import CASES, DEST, MACHINE, LEAF
from ftq_vm.sysprog import execute, parse_source, VMError
from scripts.program_sources import read_program


class GadgetServicesTests(unittest.TestCase):
    def test_hand_contracts(self):
        for name, (_, _, peak, finish, horizon, gates) in CASES.items():
            with self.subTest(name=name):
                result = execute(parse_source(DEST / f'{name}.sysprog'))
                self.assertEqual((result['peak_qubits'], result['final_time_ns'],
                                  result['reserved_until_ns']), (peak, finish, horizon))
                self.assertEqual(result['reserved_service_peaks']['max_parallel_gates'], gates)
                self.assertTrue(result['gadget_service_profiles_complete'])

    def reject(self, name, before, after, code):
        text = read_program(DEST / f'{name}.sysprog').replace('\r\n', '\n')
        self.assertIn(before, text)
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'control.sysprog'
            path.write_text(text.replace(before, after, 1), encoding='utf-8')
            with self.assertRaises(VMError) as error:
                execute(parse_source(path))
        self.assertEqual(error.exception.info['code'], code, error.exception.info)

    def test_idle_gaps_cannot_share_a_reserved_gate_slot(self):
        self.reject('disjoint', 'max_parallel_gates: 2', 'max_parallel_gates: 1',
                    'CALL_SERVICE_CAPACITY')

    def test_parent_pays_child_reservations(self):
        self.reject('nested', 'runtime: 1500 ns, gates: 2', 'runtime: 1500 ns, gates: 1',
                    'GADGET_SERVICE_BUDGET')

    def test_all_six_factory_axes_are_explicit_and_checked(self):
        for field, unit in [('gates', 'total'), ('factories', 'total'), ('decoders', 'total'),
                            ('classical_data_bandwidth', 'bits/us'),
                            ('qubit_routing_bandwidth', 'qubits/us'),
                            ('ancilla_bandwidth', 'qubits/us')]:
            # Target only makeState's clause, not the machine/factory declaration.
            clause = read_program(DEST / 'factory.sysprog').replace('\r\n', '\n').split('spec makeState:')[1]
            clause = clause.split('gadget makeState')[0]
            with self.subTest(axis=field):
                self.reject('factory', clause, clause.replace(f'{field}: 1 {unit}',
                            f'{field}: 0 {unit}', 1), 'GADGET_SERVICE_BUDGET')

    def test_missing_profile_is_not_defaulted(self):
        self.reject('disjoint', ', gates: 1 total, factories: 0 total, decoders: 0 total, '
                    'classical_data_bandwidth: 0 bits/us, qubit_routing_bandwidth: 0 qubits/us, '
                    'ancilla_bandwidth: 0 qubits/us', '', 'GADGET_PROFILE')

    def test_partial_profile_is_not_defaulted(self):
        self.reject('disjoint', ', ancilla_bandwidth: 0 qubits/us', '', 'GADGET_PROFILE')

    def test_profile_units_are_required(self):
        self.reject('disjoint', 'runtime: 1000 ns, gates: 1 total',
                    'runtime: 1000 ns, gates: 1', 'UNIT')

    def test_larger_repeated_call_loops_reuse_services(self):
        for count in (0, 1, 2, 17, 129):
            with self.subTest(count=count), tempfile.TemporaryDirectory() as directory:
                source = MACHINE + LEAF + f'''spec program:
  resource {{ qubits: 1 total, runtime: {count * 1000} ns }}
program[data: 1, ancilla: 0, c: 0, syndrome: 0]:
  for 3 <= i < {3 + count} every 1000 ns:
    @0 ns  call pulse(0)
'''
                path = Path(directory) / 'repeated.sysprog'
                path.write_text(source, encoding='utf-8')
                result = execute(parse_source(path))
                self.assertEqual(len(result['calls']), count)
                self.assertEqual(result['peak_qubits'], 1)
                self.assertEqual(result['final_time_ns'], (count - 1) * 1000 + 100 if count else 0)
                self.assertEqual(result['reserved_until_ns'], count * 1000)
                self.assertEqual(result['reserved_service_peaks']['max_parallel_gates'],
                                 1 if count else 0)
                self.assertTrue(result['gadget_service_profiles_complete'])


if __name__ == '__main__':
    unittest.main()
