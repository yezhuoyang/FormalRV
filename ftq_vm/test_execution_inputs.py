"""Explicit VM inputs and existing table arithmetic, with a literal VM oracle."""
import hashlib
from pathlib import Path
import random
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from ftq_vm.symbolic import build, file_sha256, run
from ftq_vm.sysprog import execute, parse_source
from ftq_vm.test_ocaml_symbolic import program


class ExecutionInputTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.exe = build()

    def evaluate(self, text, inputs='', reference=None):
        with tempfile.TemporaryDirectory(prefix='formalrv_tables_') as directory:
            source = Path(directory) / 'case.sysprog'
            values = Path(directory) / 'execution.witness'
            source.write_text(text, encoding='utf-8')
            values.write_text(inputs, encoding='utf-8')
            before = source.read_bytes()
            report, code = run(source, self.exe, inputs=values, validate_resources=True)
            self.assertEqual(source.read_bytes(), before)
            self.assertEqual(report.get('execution_inputs_sha256'), file_sha256(values))
            if reference is not None:
                self.assertEqual(code, 0, report)
                oracle = Path(directory) / 'literal.sysprog'
                oracle.write_text(reference, encoding='utf-8')
                literal = execute(parse_source(oracle))
                self.assertGreaterEqual(report['peak_qubits_upper_bound'], literal['peak_qubits'])
                self.assertEqual(report['runtime_upper_bound_ns'], literal['reserved_until_ns'])
                for name, value in literal['service_peaks'].items():
                    self.assertGreaterEqual(report['service_reservations'][name], value)
            return report, code

    def test_scalars_bind_without_changing_compiled_source(self):
        text = program('  @0 ns H data[n-1]\n', data='n')
        text = text.replace('spec program:', 'params n\nspec program:')
        report, code = self.evaluate(text, 'n=3\n',
                                    program('  @0 ns H data[2]\n', data=3))
        self.assertEqual(code, 0, report)
        for inputs in ['', 'm=3\n', 'n=3\nm=1\n']:
            report, code = self.evaluate(text, inputs)
            self.assertEqual(report['code'], 'WITNESS', report)
            self.assertNotEqual(code, 0)
        report, code = self.evaluate(text.replace('params n', 'params n\nwitness n=3'), 'n=3')
        self.assertEqual(report['code'], 'WITNESS', report)

    def test_partial_inputs_can_reject_known_initial_capacity_but_never_admit(self):
        text = program('  @0 ns H data[missing_table[unused]]\n', data='width')
        text = text.replace('spec program:', 'params width, unused\nspec program:')
        for width in [7, 8, 9]:
            with self.subTest(width=width):
                report, code = self.evaluate(text, f'width={width}')
                self.assertEqual(code, 2, report)
                self.assertEqual(report['code'], 'QUBIT_CAPACITY' if width > 8 else 'WITNESS', report)
                self.assertNotIn('peak_qubits_upper_bound', report)
                self.assertFalse(report.get('full_resource_validation', False))
                if width > 8:
                    self.assertIn('not a complete execution witness', report['message'])
        # A complete execution input cannot rescue the same initial register.
        report, code = self.evaluate(text, 'width=9\nunused=0\nmissing_table=[0]')
        self.assertEqual((code, report['code']), (2, 'QUBIT_CAPACITY'), report)

    def test_partial_capacity_check_never_guesses_or_accepts_bad_bindings(self):
        text = program('  skip\n', data='width')
        text = text.replace('spec program:', 'params width, unused\nspec program:')
        cases = [(text, ''), (text, 'width=9\nextra=0'),
                 (text.replace('width, unused', 'width, unused, unused'), 'width=9'),
                 (text.replace('data: width,', 'data: width-unknown,'), 'width=9'),
                 (text.replace('data: width,', 'data: tablemax(absent, width),'), 'width=9')]
        for source, inputs in cases:
            with self.subTest(inputs=inputs, header=source[-100:]):
                report, code = self.evaluate(source, inputs)
                self.assertEqual((code, report['code']), (2, 'WITNESS'), report)

    def test_nonmonotone_nested_maxima_and_empty_prefix(self):
        text = program('  @0 ns H data[T[U[1]]-1]\n',
                       data='tablemax(T, tablemax(U, 3))')
        self.evaluate(text, 'T=[2,7,3]\nU=[1,1,3]\n',
                      program('  @0 ns H data[6]\n', data=7))
        self.evaluate(program('  skip\n', data='tablemax(absent, 0)'), '',
                      program('  skip\n'))
        self.evaluate(program('  skip\n', data='tablemax(empty, 0)'), 'empty=[]',
                      program('  skip\n'))

    def test_large_table_values_remain_exact(self):
        huge = 2**128
        text = program(f'  @0 ns H data[T[0]/{huge}-1]\n',
                       data=f'tablemax(T, 2)/{huge}')
        self.evaluate(text, f'T=[{huge},{huge*3}]',
                      program('  @0 ns H data[0]\n', data=3))

    def test_missing_or_short_tables_never_supply_default_values(self):
        cases = [('T[0]', '', 'TABLE_INPUT'), ('T[0]', 'T=[]', 'TABLE_BOUNDS'),
                 ('T[2]', 'T=[1,2]', 'TABLE_BOUNDS'),
                 ('tablemax(T, 3)', 'T=[1,2]', 'TABLE_BOUNDS'),
                 ('T[18446744073709551616]', 'T=[1]', 'ARITHMETIC_OVERFLOW')]
        for expr, inputs, expected in cases:
            with self.subTest(expr=expr, inputs=inputs):
                report, code = self.evaluate(program('  skip\n', data=expr), inputs)
                self.assertNotEqual(code, 0)
                self.assertEqual(report['code'], expected, report)

    def test_invalid_inputs_and_table_syntax_refuse(self):
        for inputs in ['T=[1,-1]', 'T=[1,]', 'T=[1,,3]', 'T=[1', 'T=[n]', '1x=3',
                       'T=[1]\nT=[1]', 'T=[1]\nT=1', 'n=1\nn=1', 'n=1+2', 'n=',
                       'n=+', 'n=0x', 'n=0x1', 'T=[+]']:
            with self.subTest(inputs=inputs):
                report, code = self.evaluate(program('  skip\n'), inputs)
                self.assertNotEqual(code, 0, report)
        for expression in ['tablemax(T+1, 2)', 'tablemax(T)', 'T[0',
                           'tablemax(T, 2, 3)', 'T[]']:
            with self.subTest(expression=expression):
                report, code = self.evaluate(program('  skip\n', data=expression), 'T=[1,2]')
                self.assertNotEqual(code, 0, report)

    def test_affine_and_nonuniform_tables_match_expanded_execution(self):
        for values in [[0,1,2,3], [3,2,1,0], [2,2,2,2], [1,3,0,2], [0,1,0,3]]:
            with self.subTest(values=values):
                source = program('  for 0 <= i < 4 every 1000 ns:\n'
                                 '    @0 ns H data[T[i]]\n', data=4)
                concrete = program(''.join(f'  @{i*1000} ns H data[{n}]\n'
                                            for i, n in enumerate(values)), data=4)
                report, code = self.evaluate(source, 'T='+str(values), concrete)
                self.assertEqual(report['dynamic_instruction_count'], 4)

    def test_seeded_tables_match_literal_oracle_at_every_iteration(self):
        rng = random.Random(31807)
        for trial in range(30):
            values = [rng.randrange(8) for _ in range(7)]
            reverse = trial % 2
            index = '6-2*i' if reverse else '2*i'
            source = program(f'  for 0 <= i < 4 every 1000 ns:\n'
                             f'    @0 ns H data[T[{index}]]\n', data=8)
            concrete = program(''.join(f'  @{i*1000} ns H data[{values[6-2*i if reverse else 2*i]}]\n'
                                       for i in range(4)), data=8)
            with self.subTest(trial=trial):
                self.evaluate(source, 'T='+str(values), concrete)

    def test_unused_loop_tables_remain_lazy_and_partition_limit_refuses(self):
        self.evaluate(program('  for 0 <= i < 0 every 1000 ns:\n'
                              '    @0 ns H data[missing[i]]\n', data=1), '',
                      program('  skip\n', data=1))
        # 600 trips reading a nonuniform table: the engine VM needs no per-region split (the
        # earlier VM refused PARTITION_LIMIT); it must equal the written-out listing on the literal VM.
        values = [i % 3 for i in range(600)]
        self.evaluate(program('  for 0 <= i < 600 every 1000 ns:\n'
                              '    @0 ns H data[T[i]]\n', data=3, time=600000),
                      'T='+str(values),
                      program(''.join(f'  @{i*1000} ns H data[{values[i]}]\n' for i in range(600)),
                              data=3, time=600000))

    def test_symbolic_prefix_maxima_check_every_entry(self):
        values = [2,1,4,3]
        source = program('  for 0 <= i < 4 every 1000 ns:\n'
                         '    @0 ns H data[tablemax(T, i+1)-1]\n', data=4)
        concrete = program(''.join(f'  @{i*1000} ns H data[{max(values[:i+1])-1}]\n'
                                   for i in range(4)), data=4)
        self.evaluate(source, 'T='+str(values), concrete)

    def test_nonuniform_table_partition_retains_capacity_and_bounds_checks(self):
        text = program('  for 0 <= i < 4 every 1000 ns:\n'
                       '    @0 ns H data[T[i]]\n', data=4)
        for values in [[1,3,0], [1,3,0,4]]:
            report, code = self.evaluate(text, 'T='+str(values))
            self.assertNotEqual(code, 0, report)
        report, code = self.evaluate(text.replace('qubits: 8 total', 'qubits: 3 total', 1),
                                    'T=[1,3,0,2]')
        self.assertNotEqual(code, 0, report)
        self.assertEqual(report['code'], 'QUBIT_CAPACITY', report)

    def test_table_values_cross_calls_and_singleton_sharing(self):
        gadget = ('gadget step[](x) spans 100 ns:\n'
                  '  @0 ns H data[T[x]]\n')
        source = program('  for tablemax(T, 3) <= peak < tablemax(T, 3)+1 every 0 ns:\n'
                         '    @0 ns call step(peak-1)\n', data=3, gadgets=gadget)
        self.evaluate(source, 'T=[2,0,1]', program('  @0 ns H data[0]\n', data=3))

    def test_optional_table_guard_has_conservative_execution_bound(self):
        source = program('  for 0 <= i < 3 every 1000 ns:\n'
                         '    for 0 <= j < T[i] every 0 ns:\n'
                         '      @0 ns H data[i]\n', data=3)
        reference = program('  @0 ns H data[0]\n  @2000 ns H data[2]\n', data=3)
        report, code = self.evaluate(source, 'T=[1,0,1]', reference)
        self.assertGreaterEqual(report['dynamic_instruction_count'], 2)

    def test_launcher_cli_passes_inputs_and_hashes(self):
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / 'case.sysprog'
            values = Path(directory) / 'execution.witness'
            source.write_text(program('  @0 ns H data[T[0]]\n', data=1), encoding='utf-8')
            values.write_text('T=[0]', encoding='utf-8')
            result = subprocess.run([sys.executable, '-m', 'ftq_vm', 'run-symbolic',
                                     str(source), '--inputs', str(values), '--json'],
                                    capture_output=True, text=True, timeout=120)
            self.assertEqual(result.returncode, 0, result.stdout[-1500:]+result.stderr[-1500:])
            self.assertIn(file_sha256(values), result.stdout)

    def test_hashing_is_streamed_and_input_change_is_detected(self):
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / 'case.sysprog'
            values = Path(directory) / 'execution.witness'
            source.write_text(program('  skip\n'), encoding='utf-8')
            values.write_text('', encoding='utf-8')
            expected = hashlib.sha256(source.read_bytes()).hexdigest()
            with patch.object(Path, 'read_bytes', side_effect=AssertionError('whole-file read')):
                self.assertEqual(file_sha256(source), expected)
                result, code = run(source, self.exe, inputs=values, validate_resources=True)
                self.assertEqual(code, 0, result)
            original_run = subprocess.run
            def mutate(*args, **kwargs):
                result = original_run(*args, **kwargs)
                values.write_text('T=[0]', encoding='utf-8')
                return result
            with patch('ftq_vm.symbolic.subprocess.run', side_effect=mutate):
                result, code = run(source, self.exe, inputs=values, validate_resources=True)
            self.assertEqual(code, 2)
            self.assertEqual(result['code'], 'SOURCE_CHANGED', result)


if __name__ == '__main__':
    unittest.main()
