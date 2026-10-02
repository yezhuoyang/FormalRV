"""Exact branch returns: optional capabilities cannot escape their producing branch."""
from pathlib import Path
import tempfile
import unittest

from ftq_vm.guard_paths import audit_guard_paths
from ftq_vm.sysprog import VMError, parse_source
from scripts.program_sources import read_program

ROOT = Path(__file__).resolve().parents[1] / 'FormalRV/Examples/GuardedInstrument'


class GuardPathTests(unittest.TestCase):
    def audit(self, text, **limits):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / 'branches.sysprog'
            path.write_text(text, encoding='utf-8')
            return audit_guard_paths(parse_source(path), **limits)

    def base(self):
        return read_program(ROOT / 'guard_read.sysprog').replace('\r\n', '\n')

    def allocation(self):
        return read_program(ROOT / 'guard_allocate.sysprog').replace('\r\n', '\n')

    def rejected(self, text, code):
        with self.assertRaises(VMError) as caught:
            self.audit(text)
        self.assertEqual(caught.exception.info['code'], code, caught.exception.info)
        return caught.exception.info

    def test_original_retained_guard_all_resources(self):
        result = self.audit(self.base())
        self.assertTrue(result['resource_admitted'])
        self.assertEqual(result['paths_checked'], 2)
        self.assertEqual([(p['final_time_ns'], p['peak_qubits']) for p in result['paths']],
                         [(4500, 2), (6500, 2)])

    def test_conditional_allocation_is_retired_and_changes_peak(self):
        result = self.audit(self.allocation())
        self.assertEqual([(p['final_time_ns'], p['peak_qubits']) for p in result['paths']],
                         [(4500, 2), (5600, 3)])

    def test_skipped_allocation_cannot_be_used_by_caller(self):
        text = self.allocation().replace('    @5500', '  @5500').replace('    @5600', '  @5600')
        error = self.rejected(text, 'USE_BEFORE_ALLOCATION')
        self.assertFalse(error['guard_choices'][0][1])

    def test_branch_local_write_history_cannot_be_forgotten(self):
        text = self.base().replace('c: 2', 'c: 3').replace(
            '    @4500 ns  c[1] -> decode_syndrome  rounds=1',
            '    @4500 ns  measure  basis=Z  data[1]  -> c[2]\n'
            '  @5500 ns  measure  basis=Z  data[0]  -> c[2]')
        error = self.rejected(text, 'RECORD_OVERWRITE')
        self.assertTrue(error['guard_choices'][0][1])

    def test_skipped_record_cannot_be_decoded(self):
        text = self.base().replace('runtime: 6500', 'runtime: 8000').replace('c: 2', 'c: 3')
        text = text.replace('    @4500 ns  c[1] -> decode_syndrome  rounds=1',
                            '    @4500 ns  measure  basis=Z  data[1]  -> c[2]\n'
                            '  @5500 ns  c[2] -> decode_syndrome  rounds=1')
        self.rejected(text, 'RECORD_NOT_READY')

    def test_skipped_route_cannot_authorize_cnot(self):
        text = self.base().replace('    @4500 ns  c[1] -> decode_syndrome  rounds=1',
                                  '    @4500 ns  route  data[0], data[1]\n'
                                  '  @5500 ns  CNOT  data[0], data[1]')
        self.rejected(text, 'ROUTE_REQUIRED')

    def test_machine_variants_reject_the_relevant_path(self):
        self.rejected(self.base().replace('decoders: 1 total', 'decoders: 0 total'),
                      'SERVICE_CAPACITY')
        self.rejected(self.base().replace('classical_data_bandwidth: 2 bits/us',
                                         'classical_data_bandwidth: 1 bits/us'), 'SERVICE_CAPACITY')
        self.rejected(self.allocation().replace('ancilla_bandwidth: 1 qubits/us',
                                               'ancilla_bandwidth: 0 qubits/us'), 'SERVICE_CAPACITY')
        self.rejected(self.allocation().replace('machine { qubits: 3 total',
                                               'machine { qubits: 2 total'), 'QUBIT_CAPACITY')
        self.rejected(self.allocation().replace('max_parallel_gates: 1 total',
                                               'max_parallel_gates: 0 total'), 'SERVICE_CAPACITY')
        routed = self.base().replace('    @4500 ns  c[1] -> decode_syndrome  rounds=1',
                                     '    @4500 ns  route  data[0], data[1]')
        self.rejected(routed.replace('qubit_routing_bandwidth: 5 qubits/us',
                                      'qubit_routing_bandwidth: 1 qubits/us'), 'SERVICE_CAPACITY')

    def test_dependency_floor_is_checked_before_path_admission(self):
        text = self.base().replace('classical_data_bandwidth: 2 bits/us',
                                   'classical_data_bandwidth: 3 bits/us').replace('@4500', '@4000')
        self.rejected(text, 'GUARD_NOT_READY')

    def test_excessive_path_enumeration_is_explicitly_refused(self):
        with self.assertRaises(VMError) as caught:
            self.audit(self.base(), max_paths=1)
        self.assertEqual(caught.exception.info['code'], 'EXECUTION_LIMIT')

    def test_nested_guard_uses_the_exact_outer_return(self):
        text = self.base().replace('runtime: 6500 ns', 'runtime: 7100 ns')
        text += ('    @6500 ns  c[1] -> pauli_frame_update\n'
                 '    when c[1]:\n'
                 '      @7000 ns  H  data[0]\n')
        result = self.audit(text)
        self.assertEqual([p['final_time_ns'] for p in result['paths']], [4500, 7000, 7100])

    def test_loop_guard_is_not_specialized_once_for_every_iteration(self):
        result = self.audit(read_program(ROOT / 'guard_loop.sysprog').replace('\r\n', '\n'))
        self.assertEqual([[bit for _, bit in p['guard_choices']] for p in result['paths']],
                         [[False, False], [False, True], [True, False], [True, True]])
        self.assertEqual([p['final_time_ns'] for p in result['paths']], [3750, 3900, 3750, 3900])
        for path in result['paths']:
            self.assertEqual([g['scope']['i'] for g in path['guard_occurrences']], [0, 1])

    def test_callee_guards_choose_per_instance_and_reserve_full_windows(self):
        result = self.audit(read_program(ROOT / 'guard_loop_calls.sysprog').replace('\r\n', '\n'))
        self.assertEqual(result['paths_checked'], 4)
        self.assertEqual([p['final_time_ns'] for p in result['paths']], [3750, 3900, 3750, 3900])
        self.assertEqual([p['reserved_until_ns'] for p in result['paths']], [4000] * 4)
        for path in result['paths']:
            self.assertEqual([g['scope']['q'] for g in path['guard_occurrences']], [0, 1])
            self.assertTrue(all('i' not in g['scope'] for g in path['guard_occurrences']))

    def test_callee_service_reservation_survives_skipped_inner_guard(self):
        text = read_program(ROOT / 'guard_loop_calls.sysprog').replace('\r\n', '\n')
        text = text.replace('machine { qubits: 2 total', 'machine { qubits: 3 total')
        text = text.replace('resource { qubits: 2 total', 'resource { qubits: 3 total')
        text = text.replace('program[data: 2, ancilla: 0, c: 2',
                            'program[data: 3, ancilla: 0, c: 3')
        text += '  @2900 ns  measure  basis=Z  data[2]  -> c[2]\n'
        error = self.rejected(text, 'CALL_SERVICE_CAPACITY')
        self.assertFalse(error['guard_choices'][0][1])

    def test_potential_borrow_conflict_is_not_admitted_by_skipping_a_guard(self):
        text = read_program(ROOT / 'guard_loop_calls.sysprog').replace('\r\n', '\n')
        text = text.replace('max_parallel_gates: 1 total', 'max_parallel_gates: 2 total')
        text += '  @2900 ns  H  data[0]\n'
        error = self.rejected(text, 'CALL_OWNERSHIP')
        self.assertEqual([bit for _, bit in error['guard_choices']], [False, False])

    def test_private_slots_are_fixed_even_when_every_preparation_is_skipped(self):
        text = read_program(ROOT / 'guard_private_calls.sysprog').replace('\r\n', '\n')
        result = self.audit(text)
        self.assertEqual(result['paths'][0]['peak_qubits'], 2)
        self.assertEqual([path['reserved_peak_qubits'] for path in result['paths']], [3] * 4)
        self.assertEqual([path['reserved_until_ns'] for path in result['paths']], [6000] * 4)

    def test_caller_cannot_reclaim_skipped_private_reservation(self):
        text = read_program(ROOT / 'guard_private_calls.sysprog').replace('\r\n', '\n')
        text = text.replace('ancilla_bandwidth: 1 qubits/us',
                            'ancilla_bandwidth: 2 qubits/us', 1)
        text += ('  @3000 ns  request_ancilla  count=1  ancilla[2]\n'
                 '  @4000 ns  release_ancilla  count=1  ancilla[2]\n')
        error = self.rejected(text, 'CALL_QUBIT_CAPACITY')
        self.assertEqual([bit for _, bit in error['guard_choices']], [False, False])

    def test_every_physical_outcome_has_its_own_scoped_audit_path(self):
        from ftq_vm.sysprog import _expand
        from ftq_vm.test_guarded_instrument import ideal_control
        from ftq_vm.test_channel_schedule import complex_input
        for name in ('guard_loop', 'guard_loop_calls'):
            source = parse_source(ROOT / f'{name}.sysprog')
            actual = ideal_control(source, complex_input(3))
            self.assertEqual(len(actual), 4)
            for branch in actual:
                decisions = iter([branch.records[('c', i)] for i in range(2)])
                ops, _ = _expand(source, choose_guard=lambda *_: next(decisions))
                self.assertEqual(branch.events, [(op.kind, op.qubits, op.start) for op in ops])

    def test_parallel_guarded_calls_match_hand_calculation(self):
        result = self.audit(read_program(ROOT / 'parallel_calls.sysprog').replace('\r\n', '\n'))
        self.assertEqual(result['paths_checked'], 4)
        self.assertEqual([p['final_time_ns'] for p in result['paths']], [2250, 2400, 2400, 2400])
        self.assertEqual([p['peak_qubits'] for p in result['paths']], [2] * 4)
        self.assertEqual([p['reserved_peak_qubits'] for p in result['paths']], [2] * 4)
        self.assertEqual([p['reserved_until_ns'] for p in result['paths']], [2400] * 4)

    def test_parallel_guarded_calls_reject_machine_shortfalls(self):
        text = read_program(ROOT / 'parallel_calls.sysprog').replace('\r\n', '\n')
        for field, old, new, code in (
            ('decoders', '2 total', '1 total', 'SERVICE_CAPACITY'),
            ('max_parallel_gates', '2 total', '1 total', 'CALL_SERVICE_CAPACITY'),
            ('classical_data_bandwidth', '8 bits/us', '7 bits/us', 'SERVICE_CAPACITY'),
            ('qubits', '2 total', '1 total', 'QUBIT_CAPACITY'),
        ):
            with self.subTest(field=field):
                self.rejected(text.replace(f'{field}: {old}', f'{field}: {new}', 1), code)

    def test_parallel_call_borrow_stays_locked_while_only_decoder_is_busy(self):
        text = read_program(ROOT / 'parallel_calls.sysprog').replace('\r\n', '\n')
        error = self.rejected(text + '  @800 ns  H  data[0]\n', 'CALL_OWNERSHIP')
        self.assertEqual([bit for _, bit in error['guard_choices']], [False, False])

    def test_parallel_guarded_calls_can_be_serialized_for_one_decoder(self):
        text = read_program(ROOT / 'parallel_calls.sysprog').replace('\r\n', '\n')
        text = text.replace('decoders: 2 total', 'decoders: 1 total', 1)
        text = text.replace('max_parallel_gates: 2 total', 'max_parallel_gates: 1 total', 1)
        text = text.replace('classical_data_bandwidth: 8 bits/us',
                            'classical_data_bandwidth: 4 bits/us', 1)
        text = text.replace('@0 ns  call probe(1)', '@2400 ns  call probe(1)')
        text = text.replace('resource { qubits: 2 total, runtime: 2400 ns }',
                            'resource { qubits: 2 total, runtime: 4800 ns }')
        result = self.audit(text)
        self.assertEqual(result['maximum_path_time_ns'], 4800)
        self.assertEqual([p['reserved_until_ns'] for p in result['paths']], [4800] * 4)

    def test_parallel_scheduled_quantum_branches_match_source_with_spectator(self):
        from ftq_vm.sysprog import _expand
        from ftq_vm.test_guarded_instrument import ideal_control
        from ftq_vm.test_channel_schedule import complex_input, max_error
        from ftq_vm.test_maintenance_quantum import primitive, norm2
        from ftq_vm.test_split_binding import project
        source = parse_source(ROOT / 'parallel_calls.sysprog')
        initial = complex_input(3)  # Two borrowed wires and an entangled spectator.
        branches = ideal_control(source, initial)
        self.assertEqual(len(branches), 4)
        self.assertAlmostEqual(sum(norm2(branch.quantum) for branch in branches), norm2(initial))
        for branch in branches:
            choices = iter(branch.records[('c', q)] for q in range(2))
            ops, _ = _expand(source, choose_guard=lambda *_: next(choices))
            ordered = sorted(ops, key=lambda op: op.start)
            self.assertNotEqual([op.start for op in ops], [op.start for op in ordered])
            quantum = list(initial)
            records = {}
            for op in ordered:
                if op.kind == 'measure':
                    bit = branch.records[op.writes[0]]
                    quantum = project(quantum, op.qubits[0][1], bit)
                    records[op.writes[0]] = bit
                elif op.kind == 'H':
                    quantum = primitive(quantum, 'H', [op.qubits[0][1]])
                else:
                    self.assertIn(op.kind, ('decode_syndrome', 'pauli_frame_update'))
            self.assertEqual(records, branch.records)
            self.assertLess(max_error(quantum, branch.quantum), 1e-12)

    def test_interleaved_guarded_text_preserves_all_source_outcomes(self):
        from ftq_vm.test_guarded_instrument import ideal_control
        from ftq_vm.test_channel_schedule import complex_input, max_error
        original = parse_source(ROOT / 'parallel_calls.sysprog')
        scheduled = parse_source(ROOT / 'parallel_inlined.sysprog')
        for width in (2, 3, 4):
            initial = complex_input(width)
            before = ideal_control(original, initial)
            after = ideal_control(scheduled, initial)
            self.assertEqual(len(before), 4)
            self.assertEqual(len(after), 4)
            for left, right in zip(before, after):
                self.assertEqual(left.records, right.records)
                self.assertLess(max_error(left.quantum, right.quantum), 1e-12)
        report = audit_guard_paths(scheduled)
        self.assertEqual([p['final_time_ns'] for p in report['paths']], [2250, 2400, 2400, 2400])
        self.assertEqual(report['maximum_path_qubits'], 2)

    def test_selector_writer_changes_number_of_physical_outcomes(self):
        from ftq_vm.test_guarded_instrument import ideal_control
        from ftq_vm.test_channel_schedule import complex_input
        from ftq_vm.test_maintenance_quantum import norm2
        text = read_program(ROOT / 'parallel_inlined.sysprog').replace('\r\n', '\n')
        header = text[:text.index('program[')] + 'program[data: 2, ancilla: 0, c: 2, syndrome: 0]:\n'
        guarded = '  when c[0]:\n    @0 ns measure basis=Z data[1] -> c[1]\n'
        writer = '  @0 ns measure basis=Z data[0] -> c[0]\n'
        initial = complex_input(3)
        counts = []
        with tempfile.TemporaryDirectory() as folder:
            for name, body in (('before', guarded + writer), ('after', writer + guarded)):
                path = Path(folder) / f'{name}.sysprog'
                path.write_text(header + body, encoding='utf-8')
                # Deliberately only a quantum/control counterexample: these texts have no
                # decoded selector service and must not be used as resource certificates.
                source = parse_source(path)
                with self.assertRaises(VMError) as caught:
                    audit_guard_paths(source)
                self.assertEqual(caught.exception.info['code'], 'GUARD_SELECTOR_SERVICE')
                outcomes = ideal_control(source, initial)
                counts.append(len(outcomes))
                self.assertAlmostEqual(sum(norm2(b.quantum) for b in outcomes), norm2(initial))
        self.assertEqual(counts, [2, 3])

    def test_symbolic_state_loop_counts_match_hand_calculation(self):
        text = read_program(ROOT / 'symbolic_state_loop.sysprog').replace('\r\n', '\n')
        for count in (0, 1, 3, 6):
            with self.subTest(count=count):
                instance = text.replace('witness n=3', f'witness n={count}')
                instance = instance.replace('runtime: 4100 ns', f'runtime: {2000 + count * 700} ns')
                result = self.audit(instance)
                self.assertEqual(result['paths_checked'], 2 ** count)
                self.assertEqual(result['maximum_path_qubits'], 1)
                expected = 2000 if count == 0 else 2400 + (count - 1) * 700
                self.assertEqual(result['maximum_path_time_ns'], expected)
                self.assertEqual(result['paths'][0]['final_time_ns'],
                                 2000 if count == 0 else expected - 150)

    def test_symbolic_state_loop_latency_changes_observed_time(self):
        text = read_program(ROOT / 'symbolic_state_loop.sysprog').replace('\r\n', '\n')
        text = text.replace('gate1q=150', 'gate1q=300').replace('gate1q_ns: 150 ns',
                                                            'gate1q_ns: 300 ns')
        result = self.audit(text)
        self.assertEqual(result['maximum_path_time_ns'], 3950)
        self.assertEqual(result['paths'][0]['final_time_ns'], 3650)

    def test_symbolic_state_loop_bandwidth_duration_tradeoff(self):
        text = read_program(ROOT / 'symbolic_state_loop.sysprog').replace('\r\n', '\n')
        text = text.replace('classical_data_bandwidth: 4 bits/us',
                            'classical_data_bandwidth: 2 bits/us')
        self.rejected(text, 'SERVICE_CAPACITY')
        text = text.replace('pauli_frame_update=250', 'pauli_frame_update=500')
        text = text.replace('pauli_frame_update_ns: 250 ns', 'pauli_frame_update_ns: 500 ns')
        text = text.replace('@2250 ns', '@2500 ns').replace('every 700 ns', 'every 900 ns')
        text = text.replace('runtime: 4100 ns', 'runtime: 4700 ns')
        result = self.audit(text)
        self.assertEqual(result['maximum_path_time_ns'], 4450)

    def test_symbolic_state_loop_decoder_latency_is_a_real_dependency(self):
        text = read_program(ROOT / 'symbolic_state_loop.sysprog').replace('\r\n', '\n')
        text = text.replace('decode_syndrome=1500', 'decode_syndrome=1600')
        text = text.replace('react=1500', 'react=1600')
        text = text.replace('decoder_latency_ns: 1500 ns', 'decoder_latency_ns: 1600 ns')
        self.rejected(text, 'DECODE_REQUIRED')

    def test_symbolic_loop_distinct_legal_schedules_preserve_transfer_volume(self):
        from ftq_vm.sysprog import _expand
        text = read_program(ROOT / 'symbolic_state_loop.sysprog').replace('\r\n', '\n')
        for period, longest in ((700, 3800), (400, 3200), (250, 2900)):
            with self.subTest(period=period):
                instance = text.replace('every 700 ns', f'every {period} ns')
                with tempfile.TemporaryDirectory() as folder:
                    path = Path(folder) / 'retimed.sysprog'
                    path.write_text(instance, encoding='utf-8')
                    source = parse_source(path)
                    report = audit_guard_paths(source)
                    self.assertEqual(report['maximum_path_time_ns'], longest)
                    for result in report['paths']:
                        choices = iter(bit for _, bit in result['guard_choices'])
                        ops, _ = _expand(source, choose_guard=lambda *_: next(choices))
                        bits = sum(len(op.reads) + len(op.writes) for op in ops)
                        self.assertEqual(bits, 5)
                        self.assertLessEqual(bits * 1000, 4 * result['final_time_ns'])


if __name__ == '__main__':
    unittest.main()
