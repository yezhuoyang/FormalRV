"""The native VM on nested loops that allocate ancillas at addresses computed from the loop binders."""
from pathlib import Path
import tempfile
import unittest

from ftq_vm.symbolic import build, run
from ftq_vm.sysprog import execute, parse_source, VMError
from ftq_vm.small_cases import program


class LoopAddressPartitionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.native_executable = build()

    def test_exact_small_nonlinear_address_partitions(self):
        with tempfile.TemporaryDirectory(prefix='formalrv_partition_') as directory:
            path = Path(directory) / 'partition.sysprog'
            def text(count, address='i*100+j*(i+1)', released=None):
                return program(
                    f'  for 0 <= i < {count} every 10000 ns:\n'
                    '    for 0 <= j < 2 every 5000 ns:\n'
                    f'      @0 ns request_ancilla count=1 ancilla[{address}]\n'
                    f'      @1000 ns release_ancilla count=1 ancilla[{released or address}]\n',
                    ancilla=10000, time=1000000)
            for count in [1, 2, 3, 32]:
                path.write_text(text(count), encoding='utf-8')
                report, code = run(path, self.native_executable, validate_resources=True)
                self.assertEqual(code, 0, report)
                reference = execute(parse_source(path))
                self.assertEqual(report['peak_qubits_upper_bound'], reference['peak_qubits'])
                self.assertEqual(report['runtime_upper_bound_ns'], reference['reserved_until_ns'])
            for address, released in [('j*(i+1)', None), ('i*100+j*(i+1)', 'i*100+j*(i+1)+1')]:
                path.write_text(text(3, address, released), encoding='utf-8')
                report, code = run(path, self.native_executable, validate_resources=True)
                self.assertNotEqual(code, 0, report)
                with self.assertRaises(VMError):
                    execute(parse_source(path))
            # Both dimensions exceed the bounded exact fallback.
            path.write_text(text(33).replace('j < 2 ', 'j < 33 '), encoding='utf-8')
            report, code = run(path, self.native_executable, validate_resources=True)
            self.assertNotEqual(code, 0, report)
            self.assertEqual(report['code'], 'NONUNIFORM_LOOP', report)

    def test_small_dependent_loop_bounds_keep_exact_resource_checks(self):
        executable = self.native_executable
        with tempfile.TemporaryDirectory(prefix='formalrv_dependent_loop_') as directory:
            path = Path(directory) / 'dependent.sysprog'
            def text(count, lower, upper, release='i*100+j'):
                return program(
                    f'  for 0 <= i < {count} every 200000 ns:\n'
                    f'    for {lower} <= j < {upper} every 5000 ns:\n'
                    '      @0 ns request_ancilla count=1 ancilla[i*100+j]\n'
                    f'      @2000 ns release_ancilla count=1 ancilla[{release}]\n',
                    ancilla=10000, time=8000000)
            for count in [0, 1, 2, 3, 32]:
                for lower, upper in [('0', 'i'), ('i', str(count)), ('i', 'i')]:
                    with self.subTest(count=count, lower=lower, upper=upper):
                        path.write_text(text(count, lower, upper), encoding='utf-8')
                        report, code = run(path, executable, validate_resources=True)
                        self.assertEqual(code, 0, report)
                        self.assertTrue(report['full_resource_validation'], report)
                        reference = execute(parse_source(path))
                        self.assertEqual(report['peak_qubits_upper_bound'], reference['peak_qubits'])
                        if lower == upper:
                            # Empty repeated bodies retain the symbolic loop's
                            # scheduled horizon, although the literal VM has no event.
                            self.assertEqual(reference['reserved_until_ns'], 0)
                            self.assertEqual(report['runtime_upper_bound_ns'], max(0, count-1)*200000)
                        else:
                            self.assertEqual(report['runtime_upper_bound_ns'], reference['reserved_until_ns'])
                        self.assertEqual(report['service_reservations'], reference['service_peaks'])
            path.write_text(text(3, '0', 'i', 'i*100+j+1'), encoding='utf-8')
            report, code = run(path, executable, validate_resources=True)
            self.assertNotEqual(code, 0, report)
            with self.assertRaises(VMError):
                execute(parse_source(path))
            # More than 32 trips: the native VM sums the triangular loop symbolically; it must equal
            # the literal VM.
            path.write_text(text(33, '0', 'i'), encoding='utf-8')
            report, code = run(path, executable, validate_resources=True)
            self.assertEqual(code, 0, report)
            reference = execute(parse_source(path))
            self.assertEqual(report['peak_qubits_upper_bound'], reference['peak_qubits'])
            self.assertEqual(report['runtime_upper_bound_ns'], reference['reserved_until_ns'])
            self.assertEqual(report['service_reservations'], reference['service_peaks'])


if __name__ == '__main__':
    unittest.main()
