"""Independent text audits for the executable Lean call-proof family."""
from pathlib import Path
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, parse_source
from scripts.program_sources import read_program

SOURCE = Path(__file__).resolve().parents[1] / (
    'FormalRV/Examples/GadgetServices/parametric_calls.sysprog')


class ParametricCallTests(unittest.TestCase):
    def run_text(self, text):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'call.sysprog'
            path.write_text(text, encoding='utf-8')
            return execute(parse_source(path))

    def test_parallel_calls(self):
        result = execute(parse_source(SOURCE))
        self.assertEqual(result['operations'], 2)
        self.assertEqual(result['peak_qubits'], 2)
        self.assertEqual(result['reserved_peak_qubits'], 2)
        self.assertEqual(result['final_time_ns'], 100)
        self.assertEqual(result['reserved_until_ns'], 1000)
        self.assertEqual(result['reserved_service_peaks']['max_parallel_gates'], 2)

    def test_positive_period_mixed_calls_and_ancilla(self):
        result = execute(parse_source(SOURCE.with_name('timed_parametric_loop.sysprog')))
        self.assertEqual(result['operations'], 9)
        self.assertEqual(result['peak_qubits'], 2)
        self.assertEqual(result['reserved_peak_qubits'], 2)
        self.assertEqual(result['final_time_ns'], 3000)
        self.assertEqual(result['reserved_until_ns'], 3000)
        self.assertEqual([(c['start_ns'], c['end_ns']) for c in result['calls']],
                         [(0, 1000), (1000, 2000), (2000, 3000)])
        self.assertEqual(result['reserved_service_peaks']['ancilla_bandwidth'], 1)
        self.assertEqual(result['reserved_service_peaks']['max_parallel_gates'], 1)

    def test_mixed_loop_timing_and_capacity_controls(self):
        original = read_program(SOURCE.with_name('timed_parametric_loop.sysprog')).replace('\r\n', '\n')
        for before, after, code in (
            ('ancilla_bandwidth: 1 qubits/us', 'ancilla_bandwidth: 0 qubits/us',
             'SERVICE_CAPACITY'),
            ('qubits: 2 total', 'qubits: 1 total', 'QUBIT_CAPACITY'),
            ('runtime: 3000 ns', 'runtime: 2999 ns', 'PROGRAM_BUDGET'),
        ):
            with self.subTest(change=after):
                with self.assertRaises(VMError) as caught:
                    self.run_text(original.replace(before, after, 1))
                self.assertEqual(caught.exception.info['code'], code)

    def test_machine_latency_is_an_input_to_the_local_proof(self):
        original = read_program(SOURCE.with_name('timed_parametric_loop.sysprog')).replace('\r\n', '\n')
        for latency in (1, 250, 1000):
            with self.subTest(latency=latency):
                text = original.replace('gate1q=100 ', f'gate1q={latency} ')
                text = text.replace('gate1q_ns: 100 ns', f'gate1q_ns: {latency} ns')
                result = self.run_text(text)
                self.assertEqual([c['execution_time_ns'] for c in result['calls']],
                                 [latency] * 3)
                self.assertEqual(result['reserved_until_ns'], 3000)
        text = original.replace('gate1q=100 ', 'gate1q=1100 ')
        text = text.replace('gate1q_ns: 100 ns', 'gate1q_ns: 1100 ns')
        with self.assertRaises(VMError) as caught:
            self.run_text(text)
        self.assertEqual(caught.exception.info['code'], 'CALL_SPAN')

    def test_loop_bindings_match_literal_calls(self):
        literal = execute(parse_source(SOURCE))
        loop = execute(parse_source(SOURCE.with_name('parametric_loop.sysprog')))
        for key in ('operations', 'peak_qubits', 'reserved_peak_qubits',
                    'final_time_ns', 'reserved_until_ns', 'reserved_service_peaks'):
            self.assertEqual(loop[key], literal[key], key)

    def test_retiming_cannot_finish_before_the_opaque_span(self):
        original = read_program(SOURCE).replace('\r\n', '\n')
        for first, second in ((0, 0), (0, 500), (500, 0), (1250, 7)):
            with self.subTest(first=first, second=second):
                horizon = max(first, second) + 1000
                text = original.replace('@0 ns  call pulse(0)', f'@{first} ns  call pulse(0)')
                text = text.replace('@0 ns  call pulse(1)', f'@{second} ns  call pulse(1)')
                text = text.replace('runtime: 1500 ns', f'runtime: {horizon} ns')
                result = self.run_text(text)
                self.assertEqual(result['final_time_ns'], max(first, second) + 100)
                self.assertEqual(result['reserved_until_ns'], horizon)
                self.assertGreaterEqual(result['reserved_until_ns'], 1000)

    def test_large_identity_requires_real_caller_storage(self):
        original = read_program(SOURCE).replace('\r\n', '\n')
        for index in (0, 7, 99999):
            with self.subTest(index=index):
                count = index + 1
                text = original.replace('qubits: 8 total', f'qubits: {count} total')
                text = text.replace('qubits: 2 total', f'qubits: {count} total')
                text = text.replace('program[data: 2,', f'program[data: {count},')
                prefix = text.split('  @0 ns  call pulse(0)')[0]
                result = self.run_text(prefix + f'  @0 ns  call pulse({index})\n')
                self.assertEqual(result['peak_qubits'], count)
                self.assertEqual(result['reserved_peak_qubits'], count)
                self.assertEqual(result['final_time_ns'], 100)
                self.assertEqual(result['reserved_until_ns'], 1000)

    def test_local_proof_cannot_authorize_invalid_callers(self):
        original = read_program(SOURCE).replace('\r\n', '\n')
        for before, after, code in (
            ('max_parallel_gates: 2', 'max_parallel_gates: 1', 'SERVICE_CAPACITY'),
            ('call pulse(1)', 'call pulse(0)', 'CALL_OWNERSHIP'),
            ('call pulse(1)', 'call pulse(2)', 'REGISTER_BOUNDS'),
            ('runtime: 1500 ns', 'runtime: 999 ns', 'PROGRAM_BUDGET'),
        ):
            with self.subTest(change=after):
                with self.assertRaises(VMError) as caught:
                    self.run_text(original.replace(before, after, 1))
                self.assertEqual(caught.exception.info['code'], code)

    def test_deadline_error_reports_the_occupied_call_horizon(self):
        text = read_program(SOURCE).replace('\r\n', '\n').replace('runtime: 1500 ns', 'runtime: 999 ns')
        with self.assertRaises(VMError) as caught:
            self.run_text(text)
        error = caught.exception.info
        self.assertEqual(error['code'], 'PROGRAM_BUDGET')
        self.assertEqual(error['final_time_ns'], 100)
        self.assertEqual(error['time_ns'], 1000)
        self.assertEqual(error['reserved_until_ns'], 1000)
        self.assertIn('horizon 1000 ns exceeds program runtime 999 ns', error['message'])


if __name__ == '__main__':
    unittest.main()
