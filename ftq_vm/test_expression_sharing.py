"""Existing singleton loops must preserve both execution and strict admission."""
from pathlib import Path
import tempfile
import unittest

from ftq_vm.symbolic import build, run
from ftq_vm.sysprog import execute, parse_source, VMError
from ftq_vm.test_ocaml_symbolic import program


class ExpressionSharingTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.exe = build()

    def evaluate(self, text, literal=True):
        with tempfile.TemporaryDirectory(prefix='formalrv_sharing_') as directory:
            path = Path(directory) / 'test.sysprog'
            path.write_text(text, encoding='utf-8')
            report, code = run(path, self.exe, validate_resources=True)
            if literal:
                if code:
                    with self.assertRaises(VMError):
                        execute(parse_source(path))
                else:
                    reference = execute(parse_source(path))
                    self.assertEqual(report['peak_qubits_upper_bound'], reference['peak_qubits'])
                    self.assertEqual(report['runtime_upper_bound_ns'], reference['reserved_until_ns'])
            return report, code

    def compare(self, plain, shared):
        a, code = self.evaluate(plain)
        self.assertEqual(code, 0, a)
        b, code = self.evaluate(shared)
        self.assertEqual(code, 0, b)
        for key in ['peak_qubits_upper_bound', 'runtime_upper_bound_ns',
                    'service_reservations', 'dynamic_instruction_count',
                    'full_resource_validation']:
            self.assertEqual(a[key], b[key], key)

    def test_symbolic_singletons_inside_an_outer_loop(self):
        plain = ('  for 0 <= i < 100 every 0 ns:\n'
                 '    @i*2000 ns request_ancilla count=1 ancilla[i]\n'
                 '    @i*2000+1000 ns H ancilla[i]\n'
                 '    @i*2000+1100 ns release_ancilla count=1 ancilla[i]\n')
        shared = ('  for 0 <= i < 100 every 0 ns:\n'
                  '    for i*2000 <= clock < 1+i*2000 every 0 ns:\n'
                  '      for i <= address < i+1 every 0 ns:\n'
                  '        @clock ns request_ancilla count=1 ancilla[address]\n'
                  '        @clock+1000 ns H ancilla[address]\n'
                  '        @clock+1100 ns release_ancilla count=1 ancilla[address]\n')
        # Native repeated regions deliberately reserve the whole outer envelope.
        # Keep the outer time in the period so its resource peak remains exact.
        plain = plain.replace('every 0 ns:', 'every 2000 ns:').replace('i*2000', '0')
        shared = shared.replace('i < 100 every 0 ns:', 'i < 100 every 2000 ns:')
        shared = shared.replace('i*2000 <= clock < 1+i*2000', 'i*0 <= clock < 1+i*0')
        self.compare(program(plain, ancilla=100, time=200000),
                     program(shared, ancilla=100, time=200000))
        # A genuinely symbolic lower bound still stays affine and exact.
        self.compare(program('  for 0 <= i < 100 every 2000 ns:\n'
                             '    @1000 ns H data[i]\n', data=100, peak=100, time=200000)
                     .replace('qubits: 8 total', 'qubits: 100 total'),
                     program('  for 0 <= i < 100 every 2000 ns:\n'
                             '    for i <= clock < i+1 every 0 ns:\n'
                             '      @clock-i+1000 ns H data[i]\n', data=100, peak=100, time=200000)
                     .replace('qubits: 8 total', 'qubits: 100 total'))

    def test_missing_tables_do_not_misdiagnose_balanced_parentheses(self):
        for width in ['(T[0]+1)', 'tablemax(T, 3)', '(tablemax(T, 3)+1)']:
            with self.subTest(width=width):
                report, code = self.evaluate(program('  skip\n', data=width), literal=False)
                self.assertNotEqual(code, 0)
                self.assertEqual(report['code'], 'TABLE_INPUT', report)
                self.assertNotIn('missing closing', report['message'])
        # The function spelling remains a legal ordinary scalar name.
        text = program('  @0 ns H data[0]\n', data='tablemax')
        text = text.replace('spec program:', 'params tablemax\nwitness tablemax=1\nspec program:')
        report, code = self.evaluate(text)
        self.assertEqual(code, 0, report)

    def test_flat_frame_and_lifetime_controls_are_not_weakened(self):
        good = ('  @0 ns request_ancilla count=1 ancilla[0]\n'
                '  @1000 ns H ancilla[0]\n'
                '  @1100 ns release_ancilla count=1 ancilla[0]\n')
        def shared(body):
            return '  for 0 <= epoch < 1 every 0 ns:\n' + ''.join(
                '  '+line.replace('@0 ns', '@epoch ns') for line in body.splitlines(True))
        self.compare(program(good, ancilla=2), program(shared(good), ancilla=2))
        invalid = [good.replace('@1000 ns H', '@500 ns H'),
                   good.replace('@1100 ns release', '@1050 ns release'),
                   good.replace('count=1 ancilla[0]\n', 'count=1 ancilla[1]\n', 1),
                   good + '  @1200 ns request_ancilla count=1 ancilla[0]\n'
                          '  @2200 ns release_ancilla count=1 ancilla[0]\n',
                   good + '  @1000 ns X ancilla[0]\n']
        for body in invalid:
            with self.subTest(body=body):
                a, code = self.evaluate(program(body, ancilla=2))
                self.assertNotEqual(code, 0, a)
                b, code = self.evaluate(program(shared(body), ancilla=2))
                self.assertNotEqual(code, 0, b)
                self.assertEqual(a['code'], b['code'])

    def test_large_natural_singleton_uses_exact_endpoint_difference(self):
        value = 2**128
        self.compare(program('  @0 ns H data[0]\n', data=1),
                     program(f'  for {value} <= large < {value}+1 every 0 ns:\n'
                             f'    @0 ns H data[large/{value}-1]\n', data=1))

    def test_large_expression_refusal_keeps_diagnostic_bounded(self):
        report, code = self.evaluate(program('  @0 ' + 'x'*6000 + ' ns H data[0]\n', data=1),
                                     literal=False)
        self.assertNotEqual(code, 0, report)
        self.assertEqual(report['code'], 'EXPRESSION')
        self.assertLess(len(report['message'].encode('utf-8')), 2200)
        self.assertTrue(report['message'].endswith('[diagnostic truncated]'))

    def test_zero_two_and_nonzero_period_are_not_singleton_bindings(self):
        zero = program('  for 7 <= k < 7 every 0 ns:\n    @0 ns H ancilla[0]\n', ancilla=1)
        report, code = self.evaluate(zero)
        self.assertEqual(code, 0, report)
        self.assertEqual(report['dynamic_instruction_count'], 0)
        descending = zero.replace('k < 7 ', 'k < 3 ')
        report, code = self.evaluate(descending)
        self.assertEqual(code, 0, report)
        self.assertEqual(report['dynamic_instruction_count'], 0)
        for period in [0, 100]:
            text = program(f'  for 5 <= k < 7 every {period} ns:\n'
                           '    @0 ns request_ancilla count=1 ancilla[0]\n'
                           '    @1000 ns release_ancilla count=1 ancilla[0]\n', ancilla=1)
            report, code = self.evaluate(text)
            self.assertNotEqual(code, 0, report)
        self.compare(program('  @100 ns H data[0]\n', data=1),
                     program('  for 100 <= clock < 101 every 500 ns:\n'
                             '    @clock ns H data[0]\n', data=1))


if __name__ == '__main__':
    unittest.main()
