"""OCaml resource VM: independent oracle, machine mutations, and huge loops.

The strict Python interpreter is used only as a small-instance test oracle.
Neither evaluator imports the other's resource accounting implementation.
"""
from pathlib import Path
import tempfile
import unittest

from ftq_vm.small_cases import CASES, DEST, HEADER, PRIVATE, PULSE, ROOT
from ftq_vm.symbolic import build, run
from ftq_vm.sysprog import execute, parse_source
from scripts.program_sources import read_program


def program(body, *, data=0, ancilla=0, records=0, peak=8, time=100000, gadgets=''):
    return HEADER + gadgets + f'''spec program:
  resource {{ qubits: {peak} total, runtime: {time} ns }}
program[data: {data}, ancilla: {ancilla}, c: {records}, syndrome: 0]:
''' + body


class OCamlSymbolicTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.exe = build()

    def audit(self, text, *, oracle=False):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / 'case.sysprog'
            path.write_text(text, encoding='utf-8')
            report, code = run(path, self.exe)
            if oracle:
                reference = execute(parse_source(path))
                self.assertEqual(code, 0, report)
                self.assertGreaterEqual(report['peak_qubits_upper_bound'], reference['peak_qubits'])
                self.assertEqual(report['runtime_upper_bound_ns'], reference['reserved_until_ns'])
                for key, demand in reference['service_peaks'].items():
                    self.assertGreaterEqual(report['service_reservations'][key], demand)
            return report

    def test_all_hand_calculations_and_independent_vm(self):
        for name, _, _, peak, end, _, _ in CASES:
            with self.subTest(name=name):
                result = self.audit(read_program(DEST / f'{name}.sysprog').replace('\r\n', '\n'), oracle=True)
                self.assertEqual((result['peak_qubits_upper_bound'], result['runtime_upper_bound_ns']),
                                 (peak, end))

    def test_all_seven_machine_capacity_dimensions(self):
        controls = [
            ('gates_decode_frame', 'max_parallel_gates', 2, 1),
            ('parallel_factories', 'factories', 2, 1),
            ('parallel_decoders', 'decoders', 2, 1),
            ('parallel_decoders', 'classical_data_bandwidth', 32, 7),
            ('parallel_routes', 'qubit_routing_bandwidth', 4, 3),
            ('overlap_preparation', 'ancilla_bandwidth', 10, 6),
            ('overlap_preparation', 'qubits', 8, 6),
        ]
        for name, field, old, new in controls:
            with self.subTest(field=field):
                text = read_program(DEST / f'{name}.sysprog').replace('\r\n', '\n')
                result = self.audit(text.replace(f'{field}: {old} ', f'{field}: {new} ', 1))
                self.assertEqual(result['code'], 'CAPACITY_NOT_ADMITTED', result)
                self.assertIn(field, result['message'])

    def test_interval_bandwidth_ceiling_not_average(self):
        text = program('  @0 ns  request_ancilla count=3 ancilla[0:2]\n'
                       '  @1100 ns  release_ancilla count=3 ancilla[0:2]\n', ancilla=3)
        text = text.replace('reset_ns: 1000 ns', 'reset_ns: 1100 ns')
        result = self.audit(text)
        self.assertEqual(result['service_reservations']['ancilla_bandwidth'], 3)
        self.assertEqual(self.audit(text.replace('ancilla_bandwidth: 10', 'ancilla_bandwidth: 2'))['code'],
                         'CAPACITY_NOT_ADMITTED')

    def test_all_primitive_latencies_change_observation(self):
        cases = [
            ('gate1q_ns', 100, 170, '  @0 ns H data[0]\n', 170),
            ('gate2q_ns', 200, 230, '  @0 ns CNOT data[0:1]\n', 230),
            ('measure_ns', 300, 700, '  @0 ns measure basis=Z data[0] -> c[0]\n', 700),
            ('route_latency_ns', 1000, 1200, '  @0 ns route data[0:1]\n', 1200),
            ('decoder_latency_ns', 2000, 3000, '  @0 ns c[0:9] -> decode_syndrome rounds=1\n', 3000),
            ('pauli_frame_update_ns', 50, 70, '  @0 ns c[0] -> pauli_frame_update X data[0]\n', 70),
            ('reset_ns', 1000, 1700, '  @0 ns request_ancilla count=1 ancilla[0]\n'
             '  @1700 ns release_ancilla count=1 ancilla[0]\n', 1700),
            ('magic_state_latency_ns', 5000, 7000,
             '  @0 ns request_ancilla count=1 ancilla[0]\n'
             '  @1000 ns ancilla[0] request_magic state=|T> with ancilla[1:2]\n'
             '  @8000 ns release_ancilla count=3 ancilla[0:2]\n', 8000),
        ]
        for key, old, new, body, finish in cases:
            with self.subTest(key=key):
                text = program(body, data=2, ancilla=3, records=10)
                result = self.audit(text.replace(f'{key}: {old} ns', f'{key}: {new} ns'))
                self.assertEqual(result['runtime_upper_bound_ns'], finish, result)

    def test_sized_decoder_transfer_and_compute_occupancy(self):
        body = ('  @0 ns c[0:19] -> decode_syndrome rounds=1 input_ns=3000 ns\n'
                '  @3000 ns c[20:39] -> decode_syndrome rounds=1 input_ns=3000 ns\n')
        result = self.audit(program(body, records=40))
        self.assertEqual(result['runtime_upper_bound_ns'], 8000)
        self.assertEqual(result['service_reservations']['classical_data_bandwidth'], 14)
        self.assertEqual(result['service_reservations']['decoders'], 2)
        bad = self.audit(program(body, records=40).replace('decoders: 2 total', 'decoders: 1 total'))
        self.assertEqual(bad['code'], 'CAPACITY_NOT_ADMITTED')

    def test_unbounded_decoder_size_is_not_materialized(self):
        text = program('  @0 ns c[0:999999999999] -> decode_syndrome rounds=1 input_ns=1000000000000000 ns\n',
                       records=10**12, time=10**15+2000)
        result = self.audit(text)
        self.assertEqual(result['dynamic_instruction_count'], 1)
        self.assertEqual(result['service_reservations']['classical_data_bandwidth'], 1)
        self.assertEqual(result['runtime_upper_bound_ns'], 10**15+2000)

    def test_nested_trillion_calls_do_not_expand(self):
        text = read_program(ROOT / 'FormalRV/Examples/SystemSymbolic/trillion_nested.sysprog').replace('\r\n', '\n')
        result = self.audit(text)
        self.assertEqual(result['status'], 'RESOURCE_BOUND', result)
        self.assertFalse(result['full_resource_validation'])
        self.assertEqual(result['peak_qubits_upper_bound'], 2)
        self.assertEqual(result['runtime_upper_bound_ns'], 3_300_000_000_000_000)
        self.assertEqual(result['dynamic_instruction_count'], 9_000_000_000_000)
        self.assertEqual(result['dynamic_call_count'], 4_000_000_000_000)
        self.assertLess(result['summary_nodes_visited'], 30)

    def test_overlap_rule_and_zero_period(self):
        for period, gates, finish in [(100, 1, 300), (50, 2, 200), (0, 3, 100)]:
            text = program(f'  for 0 <= i < 3 every {period} ns:\n    @0 ns call pulse(i)\n',
                           data=3, gadgets=PULSE, time=finish)
            text = text.replace('max_parallel_gates: 2 total', 'max_parallel_gates: 3 total')
            result = self.audit(text)
            self.assertEqual(result['runtime_upper_bound_ns'], finish, result)
            self.assertEqual(result['service_reservations']['max_parallel_gates'], gates)

    def test_conservative_envelope_never_reports_a_false_exact_violation(self):
        # A two-pulse body has a gap. Repetitions interleave in that gap, so the
        # full-body envelope overestimates gates. The result is NOT an assertion
        # that the actual schedule violates the machine.
        text = program('  for 0 <= i < 3 every 100 ns:\n'
                       '    @0 ns H data[0]\n    @200 ns H data[1]\n', data=2)
        result = self.audit(text.replace('max_parallel_gates: 2', 'max_parallel_gates: 1'))
        self.assertEqual(result['code'], 'CAPACITY_NOT_ADMITTED')

    def test_cache_same_parameter_instance(self):
        text = program('  @0 ns call pulse(0)\n  @100 ns call pulse(0)\n', data=1, gadgets=PULSE)
        result = self.audit(text, oracle=True)
        self.assertEqual(result['cached_gadget_instances'], 1)
        self.assertEqual(result['summary_cache_hits'], 1)

    def test_returned_storage_stays_live_at_call_return(self):
        gadget = '''gadget prepare[data: 0, ancilla: 1, c: 0, syndrome: 0](a) spans 1000 ns:
  @0 ns request_ancilla count=1 ancilla[a]
'''
        body = ('  @0 ns call prepare(0)\n  @1000 ns call prepare(1)\n'
                '  @2000 ns release_ancilla count=2 ancilla[0:1]\n')
        result = self.audit(program(body, ancilla=2, gadgets=gadget))
        self.assertEqual(result['peak_qubits_upper_bound'], 2, result)
        result = self.audit(program('  @0 ns call prepare(0)\n'
                                    '  @1000 ns release_ancilla count=1 ancilla[0]\n',
                                    ancilla=1, gadgets=gadget))
        self.assertEqual(result['peak_qubits_upper_bound'], 1, result)

    def test_factory_workspace_must_be_released_and_slots_reusable(self):
        base = read_program(DEST / 'factory.sysprog').replace('\r\n', '\n')
        self.assertEqual(self.audit(base.replace('  @6000 ns  release_ancilla  count=2  ancilla[1:2]\n', ''))['code'],
                         'ANCILLA_LEAK')
        body = ('  @0 ns request_ancilla count=1 ancilla[0]\n'
                '  @1000 ns ancilla[0] request_magic state=|T> with ancilla[1:2]\n'
                '  @6000 ns release_ancilla count=3 ancilla[0:2]\n'
                '  @6000 ns request_ancilla count=1 ancilla[3]\n'
                '  @7000 ns ancilla[3] request_magic state=|T> with ancilla[4:5]\n'
                '  @12000 ns release_ancilla count=3 ancilla[3:5]\n')
        text = program(body, ancilla=6).replace('factories: 2 total', 'factories: 1 total')
        result = self.audit(text)
        self.assertEqual(result['peak_qubits_upper_bound'], 3)
        self.assertEqual(result['service_reservations']['factories'], 1)

    def test_closed_guards_take_worst_case_not_false(self):
        text = program('  when c[0]:\n    @0 ns call privatePair(0)\n',
                       ancilla=2, records=1, gadgets=PRIVATE)
        result = self.audit(text)
        self.assertEqual(result['peak_qubits_upper_bound'], 2)
        self.assertEqual(result['runtime_upper_bound_ns'], 1100)

    def test_incomplete_or_nonuniform_resources_fail_explicitly(self):
        cases = [
            ('  @0 ns idle_extract patches=1 rounds=3 data[0]\n', 'IMPLEMENTATION_REQUIRED'),
            ('  @0 ns ppm_rotate data[0]\n', 'IMPLEMENTATION_REQUIRED'),
            # The varying count is summed; the program's real defect (never released) is reported.
            ('  for 0 <= i < 10 every 1000 ns:\n    @0 ns request_ancilla count=i+1 ancilla[0:i]\n', 'ANCILLA_LEAK'),
            ('  for 0 <= i < 10 every 1000 ns:\n    @0 ns request_ancilla count=1 ancilla[i]\n', 'ANCILLA_LEAK'),
            ('  @0 ns release_ancilla count=1 ancilla[0]\n', 'USE_BEFORE_ALLOCATION'),
            ('  @missing ns H data[0]\n', 'UNBOUND_PARAMETER'),
            # Exact big-integer time: the timestamp is represented and refused by the runtime budget.
            ('  @4611686018427387903 ns H data[0]\n', 'PROGRAM_BUDGET'),
        ]
        for body, code in cases:
            with self.subTest(code=code):
                self.assertEqual(self.audit(program(body, data=1, ancilla=20))['code'], code)

    def test_piecewise_preparation_and_release_loop(self):
        text = program('  for 0 <= i < 92 every 1000 ns:\n'
                       '    @0 ns request_ancilla count=8-(8-(729-i*8)) ancilla[i*8:i*8+(8-(8-(729-i*8)))-1]\n'
                       '  for 0 <= j < 729 every 0 ns:\n'
                       '    @92000 ns release_ancilla count=1 ancilla[j]\n',
                       ancilla=729, peak=729, time=92000).replace('qubits: 8 total', 'qubits: 729 total')
        result = self.audit(text, oracle=True)
        self.assertEqual(result['peak_qubits_upper_bound'], 729, result)
        self.assertEqual(result['service_reservations']['ancilla_bandwidth'], 8)
        self.assertLess(result['summary_nodes_visited'], 15)

    def test_units_required_and_initial_data_checked_early(self):
        text = program('  @0 ns ppm_rotate data[0]\n', data=9)
        self.assertEqual(self.audit(text)['code'], 'QUBIT_CAPACITY')
        self.assertEqual(self.audit(text.replace('qubits: 8 total', 'qubits: 8'))['code'], 'UNIT')

    def test_late_loop_offsets_do_not_inflate_concurrency(self):
        text = program('  for 0 <= i < 3 every 100 ns:\n'
                       '    @100000 ns H data[i]\n', data=3, time=100300)
        result = self.audit(text, oracle=True)
        self.assertEqual(result['service_reservations']['max_parallel_gates'], 1)

    def test_resource_envelopes_dominate_small_overlapping_calls(self):
        for count, period in [(2, 0), (3, 350), (5, 800), (7, 1100), (4, 2000)]:
            with self.subTest(count=count, period=period):
                text = program(f'  for 0 <= i < {count} every {period} ns:\n'
                               '    @0 ns call privatePair(i*2)\n',
                               ancilla=count*2, peak=32, gadgets=PRIVATE)
                text = text.replace('qubits: 8 total', 'qubits: 32 total')
                text = text.replace('max_parallel_gates: 2 total', 'max_parallel_gates: 32 total')
                text = text.replace('ancilla_bandwidth: 10 qubits/us', 'ancilla_bandwidth: 32 qubits/us')
                self.audit(text, oracle=True)

    def test_real_masked_component_matches_existing_independent_audit(self):
        import json
        folder = ROOT / 'FormalRV/Examples/GE2021Masked'
        expected = json.loads((folder / 'CONTRACTED_VM_AUDIT.json').read_text(encoding='utf-8'))['vm']
        report, code = run(folder / 'contracted.sysprog', self.exe)
        self.assertEqual(code, 0, report)
        self.assertEqual(report['source_sha256'], expected['source_sha256'])
        self.assertEqual(report['peak_qubits_upper_bound'], expected['peak_qubits'])
        self.assertEqual(report['runtime_upper_bound_ns'], expected['reserved_until_ns'])
        self.assertEqual(report['dynamic_instruction_count'], expected['operations'])
        self.assertEqual(report['dynamic_call_count'], sum(expected['dynamic_calls'].values()))


if __name__ == '__main__':
    unittest.main()
