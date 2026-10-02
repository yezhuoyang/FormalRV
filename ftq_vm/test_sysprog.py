"""Independent hand expectations, actual emitted inputs, and diagnostic mutation controls."""
from pathlib import Path
import json
import subprocess
import sys
import tempfile
import unittest

from ftq_vm.small_cases import ROOT, DEST, CASES
from ftq_vm.sysprog import VMError, execute, expr, parse_source
from scripts.program_sources import read_program


class TextVMTests(unittest.TestCase):
    def run_text(self, text):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'case.sysprog'
            path.write_text(text, encoding='utf-8')
            return execute(parse_source(path))

    def mutation(self, name, old, new, code, resource=None):
        text = read_program(DEST / (name + '.sysprog')).replace('\r\n', '\n')
        self.assertIn(old, text, 'mutation must change the intended input')
        with self.assertRaises(VMError) as caught:
            self.run_text(text.replace(old, new, 1))
        self.assertEqual(caught.exception.info['code'], code, caught.exception.info)
        if resource: self.assertEqual(caught.exception.info['resource'], resource)

    def test_hand_calculated_examples(self):
        for name, _, _, peak, end, _, _ in CASES:
            with self.subTest(name=name):
                result = execute(parse_source(DEST / (name + '.sysprog')))
                self.assertEqual((result['peak_qubits'], result['final_time_ns']), (peak, end))

    def test_all_service_capacity_axes(self):
        controls = [
            ('gates_decode_frame', 'max_parallel_gates', 2, 1),
            ('parallel_factories', 'factories', 2, 1),
            ('parallel_decoders', 'decoders', 2, 1),
            ('parallel_decoders', 'classical_data_bandwidth', 32, 7),
            ('parallel_routes', 'qubit_routing_bandwidth', 4, 3),
            ('overlap_preparation', 'ancilla_bandwidth', 10, 6),
        ]
        for name, key, old, new in controls:
            with self.subTest(key=key):
                text = read_program(DEST / (name + '.sysprog')).replace('\r\n', '\n')
                text = text.replace(f'{key}: {old} ', f'{key}: {new} ', 1)
                if key == 'factories': text = text.replace('factories=2', 'factories=1', 1)
                with self.assertRaises(VMError) as caught: self.run_text(text)
                self.assertEqual(caught.exception.info['code'], 'SERVICE_CAPACITY')
                self.assertEqual(caught.exception.info['resource'], key)
                self.assertTrue(caught.exception.info['contributors'])

    def test_overlapping_bandwidth_is_not_whole_program_average(self):
        self.mutation('overlap_preparation', 'ancilla_bandwidth: 10', 'ancilla_bandwidth: 6',
                      'SERVICE_CAPACITY', 'ancilla_bandwidth')
        # 7/1.5 = 4.67 qubits/us < 6, but the overlapping interval needs 7.

    def test_qubit_capacity(self):
        self.mutation('overlap_preparation', 'qubits: 8 total', 'qubits: 6 total', 'QUBIT_CAPACITY')

    def test_initial_data_counts(self):
        self.mutation('empty_loop', 'qubits: 8 total', 'qubits: 0 total', 'QUBIT_CAPACITY')

    def test_lifetime_controls(self):
        for old, new, code in [
            ('@1000 ns  H', '@999 ns  H', 'QUBIT_BUSY'),
            ('@1100 ns  release_ancilla', '@1099 ns  release_ancilla', 'QUBIT_BUSY'),
            ('  @1100 ns  release_ancilla  count=3  ancilla[0:2]\n', '', 'ANCILLA_LEAK'),
            ('count=3  ancilla[0:2]', 'count=2  ancilla[0:2]', 'ALLOCATION_SHAPE'),
            ('H  ancilla[0]', 'H  ancilla[3]', 'REGISTER_BOUNDS'),
            ('  @1000 ns  H', '  @1000 ns  request_ancilla  count=1  ancilla[0]\n  @1000 ns  H',
             'DOUBLE_ALLOCATION'),
        ]:
            with self.subTest(code=code): self.mutation('prepare_release', old, new, code)
        self.mutation('reuse', '@2000 ns  release_ancilla  count=4  ancilla[4:7]',
                      '@2000 ns  release_ancilla  count=4  ancilla[4:7]\n  @2000 ns  H  ancilla[4]',
                      'USE_BEFORE_ALLOCATION')

    def test_route_controls(self):
        self.mutation('gates_decode_frame', '  @100 ns  route  data[0:1]\n', '', 'ROUTE_REQUIRED')
        self.mutation('gates_decode_frame', '@1100 ns  CNOT', '@1099 ns  CNOT', 'QUBIT_BUSY')
        self.mutation('parallel_routes',
                      '  @1000 ns  CZ  data[0], data[1]\n'
                      '  @1000 ns  CY  data[2], data[3]',
                      '  @1000 ns  route  data[1:2]\n'
                      '  @2000 ns  CZ  data[0], data[1]\n'
                      '  @2000 ns  CY  data[2], data[3]', 'ROUTE_REQUIRED')

    def test_record_controls(self):
        self.mutation('gates_decode_frame', '  @1600 ns  c[0] -> decode_syndrome  rounds=1\n',
                      '', 'DECODE_REQUIRED')
        self.mutation('gates_decode_frame', '@3600 ns  c[0]', '@3599 ns  c[0]', 'DECODE_REQUIRED')
        self.mutation('gates_decode_frame', '@1600 ns  c[0]', '@1599 ns  c[0]', 'RECORD_NOT_READY')
        self.mutation('parallel_decoders', '  @300 ns  syndrome[1] -> decode_syndrome  rounds=1\n',
                      '', 'PENDING_SYNDROME')
        self.mutation('parallel_decoders', '-> syndrome[1]', '-> syndrome[0]', 'RECORD_OVERWRITE')
        self.mutation('parallel_decoders', '  -> syndrome[0]', '', 'MEASUREMENT_OUTPUT')

    def test_factory_controls(self):
        for old, new, code in [
            ('  @6000 ns  release_ancilla  count=2  ancilla[1:2]\n', '', 'ANCILLA_LEAK'),
            ('@6000 ns  release_ancilla  count=2', '@5999 ns  release_ancilla  count=2', 'QUBIT_BUSY'),
            ('with ancilla[1:2]', 'with ancilla[0:1]', 'DOUBLE_ALLOCATION'),
            ('with ancilla[1:2]', 'with ancilla[1]', 'FACTORY_WORKSPACE'),
            ('latency: 5000 ns', 'latency: 5001 ns', 'FACTORY_LATENCY'),
            ('output_qubits: 1 total', 'output_qubits: 2 total', 'FACTORY_OUTPUT'),
        ]:
            with self.subTest(code=code): self.mutation('factory', old, new, code)
        self.mutation('factory', 'ancilla_bandwidth: 10', 'ancilla_bandwidth: 0', 'SERVICE_CAPACITY')

    def test_units_and_required_fields(self):
        for key in ('ancilla_bandwidth', 'gate1q_ns', 'qubits'):
            text = read_program(DEST / 'prepare_release.sysprog').replace('\r\n', '\n')
            import re
            text = re.sub(r'\b' + key + r': \d+ \S+, ', '', text, count=1)
            with self.assertRaises(VMError) as caught: self.run_text(text)
            self.assertEqual(caught.exception.info['code'], 'MISSING_SPEC')
        self.mutation('prepare_release', 'ancilla_bandwidth: 10 qubits/us',
                      'ancilla_bandwidth: 10 bits/us', 'UNIT')
        self.mutation('prepare_release', 'reset_ns: 1000 ns', 'reset_ns: 1000', 'UNIT')
        self.mutation('prepare_release', 'machine {', 'machine { cycle_ns: 1000 ns,', 'SPEC_FIELD')

    def test_every_primitive_timing_is_an_execution_constraint(self):
        for fixture, key, value, code in [
                ('gates_decode_frame', 'gate1q_ns', 100, 'QUBIT_BUSY'),
                ('gates_decode_frame', 'gate2q_ns', 200, 'QUBIT_BUSY'),
                ('gates_decode_frame', 'measure_ns', 300, 'RECORD_NOT_READY'),
                ('prepare_release', 'reset_ns', 1000, 'QUBIT_BUSY'),
                ('gates_decode_frame', 'route_latency_ns', 1000, 'QUBIT_BUSY'),
                ('gates_decode_frame', 'decoder_latency_ns', 2000, 'DECODE_REQUIRED'),
                ('factory', 'magic_state_latency_ns', 5000, 'QUBIT_BUSY'),
                ('gates_decode_frame', 'pauli_frame_update_ns', 50, 'PROGRAM_BUDGET')]:
            with self.subTest(key=key):
                self.mutation(fixture, f'{key}: {value} ns', f'{key}: {value+1} ns', code)

    def test_program_and_gadget_budgets(self):
        self.mutation('prepare_release', 'runtime: 1100 ns', 'runtime: 1099 ns', 'PROGRAM_BUDGET')
        self.mutation('prepare_release', 'resource { qubits: 3 total',
                      'resource { qubits: 2 total', 'PROGRAM_BUDGET')
        self.mutation('parallel_calls', 'resource { qubits: 1 total',
                      'resource { qubits: 0 total', 'GADGET_BUDGET')
        self.mutation('parallel_calls', 'runtime: 100 ns', 'runtime: 99 ns', 'GADGET_BUDGET')
        self.mutation('parallel_calls', 'spans 100 ns', 'spans 99 ns', 'CALL_SPAN')

    def test_encapsulation_forbids_sharing_in_inactive_gap(self):
        self.mutation('parallel_calls', 'call pulse(1)', 'call pulse(0)', 'CALL_OWNERSHIP')
        text = read_program(DEST / 'parallel_calls.sysprog').replace('\r\n', '\n')
        text = text.replace('spans 100 ns', 'spans 300 ns').replace(
            '@0 ns  call pulse(1)', '@150 ns  call pulse(0)')
        with self.assertRaises(VMError) as caught: self.run_text(text)
        self.assertEqual(caught.exception.info['code'], 'CALL_OWNERSHIP')

    def test_no_silent_control_erasure(self):
        self.mutation('nested_calls', 'pulse(0)', 'missing(0)', 'UNKNOWN_GADGET')
        self.mutation('nested_calls', 'pulse(0)', 'pulse()', 'ARITY')
        self.mutation('nested_calls', 'H  data[q]', 'call pulse(q)', 'RECURSION')
        self.mutation('prepare_release', 'H  ancilla[0]',
                      'idle_extract  patches=1  rounds=1', 'IMPLEMENTATION_REQUIRED')
        self.mutation('prepare_release', 'H  ancilla[0]',
                      'ppm_rotate angle=pi/2^3 magic=1 rounds=1 bits=1', 'IMPLEMENTATION_REQUIRED')
        self.mutation('prepare_release', 'H  ancilla[0]', 'TYPO ancilla[0]', 'OPCODE')
        self.mutation('prepare_release', '@1000 ns', '@undefined ns', 'UNBOUND_PARAMETER')

    def test_call_boundaries_and_local_declarations(self):
        self.mutation('parallel_calls', 'gadget pulse[data: 2', 'gadget pulse[data: 0',
                      'GADGET_BOUNDS')
        self.mutation('parallel_calls', 'spans 100 ns', 'spans 101 ns', 'PROGRAM_BUDGET')
        text = read_program(DEST/'private_calls.sysprog').replace('\r\n', '\n')
        with self.assertRaises(VMError) as caught:
            self.run_text(text.replace('privatePair(2)', 'privatePair(0)'))
        self.assertEqual(caught.exception.info['code'], 'SSA_REALLOCATION')
        # A caller cannot free the child's private allocation during a gap in its execution.
        text = text.replace('spans 1100 ns', 'spans 1500 ns').replace(
            '  @1100 ns  call privatePair(2)',
            '  @1200 ns  release_ancilla  count=2  ancilla[0:1]')
        with self.assertRaises(VMError) as caught: self.run_text(text)
        self.assertEqual(caught.exception.info['code'], 'CALL_OWNERSHIP')

    def test_parser_diagnostics_and_return_contract(self):
        self.mutation('prepare_release', 'machine { qubits: 8 total',
                      'machine { qubits: invalid total', 'UNIT')
        self.mutation('prepare_release', 'runtime: 1100 ns',
                      'runtime: 1100 ns, returned_ancilla_qubits: 1 total', 'PROGRAM_RETURN')
        self.mutation('parallel_factories', 'state=|CCZ>', 'state=|Y>', 'OPCODE')
        self.assertEqual(expr('2\u00b73', {}), 6)
        text = read_program(DEST/'parallel_calls.sysprog').replace('\r\n', '\n')
        self.assertEqual(self.run_text(text.replace('pulse', '!rev!pulse'))['final_time_ns'], 100)
        self.mutation('factory', 'state=|T>', 'state=|T> ancilla[0]', 'OPERAND')

    def test_natural_arithmetic_and_limits(self):
        self.assertEqual(expr('5 - 7 + 3*2^3/4%5', {}), 1)
        self.assertEqual(expr('7/0 + 7%0', {}), 7)
        with self.assertRaises(VMError): expr('__import__(os)', {})
        with self.assertRaises(VMError): execute(parse_source(DEST / 'nested_calls.sysprog'), 2)

    def test_existing_compiler_corpus(self):
        # At n=1, base=0: merge preparation, two parent extractions (three 15,700 ns
        # rounds each), no maintenance for the two protected parents,
        # two 10,000 ns decoders, the split measurement, and the final frame update.
        # These are concrete upper times, not universal scheduling lower bounds.
        loop_finish = 11175 + 2 * 3 * 15700 + 2 * 10000 + 550 + 25
        cases = [('Pauli/Pauli',36,25), ('PauliSeq/PauliSeq',36,50),
                 ('PauliLoop/PauliLoop',36,100), ('PauliCond/PauliCond',36,75),
                 ('PauliCall/PauliCall',36,75), ('QParamPPM/DJ',17,78400),
                 ('QParamPPM/ZZmerge',26,125950), ('QParamPPM/LoopMerge',26,loop_finish),
                 ('QParamPPM/GadgetLoop',26,loop_finish)]
        for name, peak, finish in cases:
            with self.subTest(name=name):
                result = execute(parse_source(ROOT / 'FormalRV/Examples' / (name + '.sysprog')))
                self.assertEqual((result['peak_qubits'], result['final_time_ns']), (peak, finish))

    def test_cli_and_json_error(self):
        result = subprocess.run([sys.executable, '-m', 'ftq_vm', 'run-sysprog',
                                 str(DEST/'factory.sysprog'), '--json'], cwd=ROOT,
                                capture_output=True, text=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(json.loads(result.stdout)['peak_qubits'], 4)
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory)/'bad.sysprog'
            path.write_text(read_program(DEST/'prepare_release.sysprog').replace('\r\n', '\n').replace(
                '@1000 ns  H', '@999 ns  H'))
            result = subprocess.run([sys.executable, '-m', 'ftq_vm', str(path), '--json'],
                                    cwd=ROOT, capture_output=True, text=True)
            self.assertEqual(result.returncode, 1)
            error = json.loads(result.stdout)
            self.assertEqual(error['code'], 'QUBIT_BUSY')
            self.assertEqual(error['time_ns'], 999)
            self.assertGreater(error['line'], 0)


if __name__ == '__main__': unittest.main()
