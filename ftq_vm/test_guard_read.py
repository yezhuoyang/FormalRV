"""Compiler-emitted selector service, including the skipped branch and authored latency."""
from pathlib import Path
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, expand, parse_source
from ftq_vm.test_guarded_instrument import ideal_control, ROOT
from ftq_vm.test_channel_schedule import complex_input, max_error
from ftq_vm.test_split_binding import project
from ftq_vm.guard_paths import audit_guard_paths
from scripts.program_sources import read_program


class GuardReadTests(unittest.TestCase):
    def evaluate(self, text):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / 'guard_read.sysprog'
            path.write_text(text, encoding='utf-8')
            source = parse_source(path)
            return execute(source), expand(source)[0]

    def test_both_actual_branch_snapshots_pay_for_selection(self):
        for branch, finish, count in (('taken', 6500, 5), ('skipped', 4500, 4)):
            source = parse_source(ROOT / f'guard_read_{branch}.sysprog')
            result, ops = execute(source), expand(source)[0]
            self.assertEqual((result['final_time_ns'], result['peak_qubits']), (finish, 2))
            self.assertEqual(len(ops), count)
            self.assertEqual((ops[3].kind, ops[3].start, ops[3].duration, ops[3].qubits,
                              ops[3].reads), ('pauli_frame_update', 4000, 500, (), (('c', 0),)))

    def test_latency_and_bandwidth_are_both_sensitive(self):
        text = read_program(ROOT / 'guard_read_skipped.sysprog').replace('\r\n', '\n')
        for latency, bandwidth in ((100, 10), (500, 2), (1000, 1), (1500, 1)):
            changed = text.replace('pauli_frame_update_ns: 500 ns',
                                   f'pauli_frame_update_ns: {latency} ns')
            changed = changed.replace('pauli_frame_update=500', f'pauli_frame_update={latency}')
            changed = changed.replace('classical_data_bandwidth: 2 bits/us',
                                      f'classical_data_bandwidth: {bandwidth} bits/us')
            result, _ = self.evaluate(changed)
            self.assertEqual(result['final_time_ns'], 4000+latency)
        with self.assertRaises(VMError) as caught:
            self.evaluate(text.replace('classical_data_bandwidth: 2 bits/us',
                                       'classical_data_bandwidth: 1 bits/us'))
        self.assertEqual(caught.exception.info['code'], 'SERVICE_CAPACITY')

    def test_selector_requires_completed_decoder_even_if_body_is_skipped(self):
        text = read_program(ROOT / 'guard_read_skipped.sysprog').replace('\r\n', '\n')
        for changed in (text.replace('@4000 ns', '@3999 ns'),
                        '\n'.join(line for line in text.splitlines()
                                  if not line.strip().startswith('@2000 ns'))):
            with self.assertRaises(VMError) as caught:
                self.evaluate(changed)
            self.assertEqual(caught.exception.info['code'], 'DECODE_REQUIRED')

    def test_actual_guard_quantum_execution_selects_the_correct_snapshot(self):
        source = parse_source(ROOT / 'guard_read.sysprog')
        initial = complex_input(3)  # Two data wires and an entangled spectator.
        outcomes = ideal_control(source, initial)
        self.assertEqual(len(outcomes), 4)
        for branch in outcomes:
            chosen = branch.records[('c', 0)]
            actual = parse_source(ROOT / f'guard_read_{"taken" if chosen else "skipped"}.sysprog')
            ops = expand(actual)[0]
            self.assertEqual(branch.events, [(op.kind, op.qubits, op.start) for op in ops])
            manual = project(project(initial, 0, chosen), 1, branch.records[('c', 1)])
            self.assertLess(max_error(branch.quantum, manual), 1e-12)

    def test_path_capacity_cannot_replace_selector_dependency(self):
        text = read_program(ROOT / 'guard_read_taken.sysprog').replace('\r\n', '\n')
        # With extra bandwidth, this flat trace is physically admissible although
        # its conditional decoder starts before the original guard's read finishes.
        # A future guarded source certificate must reject this missing dependency.
        text = text.replace('@4500 ns', '@4000 ns').replace(
            'classical_data_bandwidth: 2 bits/us', 'classical_data_bandwidth: 3 bits/us')
        result, ops = self.evaluate(text)
        self.assertEqual(result['final_time_ns'], 6000)
        self.assertLess(ops[-1].start, ops[-2].end)
        with self.assertRaises(VMError) as caught:
            execute(parse_source(ROOT / 'guard_read.sysprog'))
        self.assertEqual(caught.exception.info['code'], 'UNSUPPORTED_CONTROL')

    def test_compiled_empty_group_still_pays_for_nonempty_selector(self):
        source = parse_source(ROOT / 'guard_read_empty_group.sysprog')
        result = audit_guard_paths(source)
        # The reference audit deliberately covers conservative syntactic paths;
        # quantum execution below proves the taken one is unreachable here.
        self.assertEqual([(p['final_time_ns'], p['peak_qubits']) for p in result['paths']],
                         [(4500, 2), (6500, 2)])
        for width in (2, 3, 4):
            initial = complex_input(width)
            actual = ideal_control(source, initial)
            skipped = ideal_control(parse_source(ROOT / 'guard_read_skipped.sysprog'), initial)
            self.assertEqual(len(actual), 4)
            for left, right in zip(actual, skipped):
                self.assertEqual(left.records, right.records)
                self.assertEqual(left.events, right.events)
                self.assertLess(max_error(left.quantum, right.quantum), 1e-12)
                self.assertEqual(left.events[-1][2], 4000)

    def test_false_guard_does_not_erase_decoding_or_payload_obligations(self):
        text = read_program(ROOT / 'guard_read_empty_group.sysprog').replace('\r\n', '\n')
        cases = [
            (text.replace('@4000 ns', '@3999 ns'), 'DECODE_REQUIRED'),
            (text.replace('classical_data_bandwidth: 2 bits/us',
                          'classical_data_bandwidth: 1 bits/us'), 'SERVICE_CAPACITY'),
            (text.replace('c[0] -> pauli_frame_update', 'pauli_frame_update'),
             'GUARD_SELECTOR_SERVICE'),
        ]
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / 'guard.sysprog'
            for variant, code in cases:
                with self.subTest(code=code):
                    path.write_text(variant, encoding='utf-8')
                    with self.assertRaises(VMError) as caught:
                        audit_guard_paths(parse_source(path))
                    self.assertEqual(caught.exception.info['code'], code)

    def test_source_predicate_mutation_is_not_detected_by_resource_audit(self):
        text = read_program(ROOT / 'guard_read_empty_group.sysprog').replace('\r\n', '\n')
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / 'changed.sysprog'
            path.write_text(text.replace('when c[1:0], c[0]:', 'when c[0]:'), encoding='utf-8')
            changed = parse_source(path)
            self.assertTrue(audit_guard_paths(changed)['resource_admitted'])
            outcomes = ideal_control(changed, complex_input(2))
            self.assertEqual([len(branch.events) for branch in outcomes], [4, 4, 5, 5])
            # Lean's source-linked checker rejects this exact deletion despite
            # unchanged transfer keys and resource-valid target paths.

    def test_empty_group_latencies_and_bandwidths_are_not_hardcoded(self):
        text = read_program(ROOT / 'guard_read_empty_group.sysprog').replace('\r\n', '\n')
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / 'varied.sysprog'
            for latency, bandwidth in ((125, 8), (400, 3), (800, 2), (2000, 1)):
                changed = text.replace('pauli_frame_update_ns: 500 ns',
                                       f'pauli_frame_update_ns: {latency} ns')
                changed = changed.replace('pauli_frame_update=500',
                                          f'pauli_frame_update={latency}')
                changed = changed.replace('classical_data_bandwidth: 2 bits/us',
                                          f'classical_data_bandwidth: {bandwidth} bits/us')
                changed = changed.replace('@4500 ns', f'@{4000+latency} ns')
                changed = changed.replace('runtime: 6500 ns', f'runtime: {6000+latency} ns')
                with self.subTest(latency=latency, bandwidth=bandwidth):
                    path.write_text(changed, encoding='utf-8')
                    result = audit_guard_paths(parse_source(path))
                    self.assertEqual([p['final_time_ns'] for p in result['paths']],
                                     [4000+latency, 6000+latency])


if __name__ == '__main__':
    unittest.main()
