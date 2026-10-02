"""Audit retained records and quantum branches across actual instruction-ID inversions."""
from itertools import product
from dataclasses import replace
from pathlib import Path
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, expand, parse_source
from ftq_vm.test_channel_schedule import complex_input, max_error
from ftq_vm.test_maintenance_quantum import norm2, primitive
from ftq_vm.test_split_binding import project
from scripts.program_sources import read_program

ROOT = Path(__file__).resolve().parents[1] / 'FormalRV/Examples/RecordScheduling'
CASES = {'fast': 800, 'slow': 1800}


def selected_branch(ops, initial, outcomes, initial_records):
    state, records = list(initial), dict(initial_records)
    for op in ops:
        if op.kind == 'H':
            state = primitive(state, 'H', [op.qubits[0][1]])
        elif op.kind == 'measure':
            assert op.arg == 'Z' and len(op.writes) == 1
            bit = outcomes[op.writes[0]]
            state = project(state, op.qubits[0][1], bit)
            records[op.writes[0]] = bit
        elif op.kind == 'pauli_frame_update':
            assert op.reads == (('c', 0),) and len(op.qubits) == 1 and op.qubits[0][0] == 'data'
            if records[op.reads[0]]:
                state = primitive(state, 'X', [op.qubits[0][1]])
        else:
            assert op.kind == 'decode_syndrome'
    return state, records


def audit_record_schedule(source):
    resources = execute(source)
    ops = expand(source)[0]
    assert len(ops) == 7
    # The resource parser does not retain Pauli labels. Check the actual text before
    # interpreting this fixture's frame; never infer its axis merely from the opcode.
    lines = read_program(source.path).replace('\r\n', '\n').splitlines()
    assert lines[ops[5].line - 1].split('pauli_frame_update', 1)[1].strip() == 'X data[0]'
    assert ops[5].qubits == (('data', 0),)
    scheduled = sorted(ops, key=lambda op: (op.start, op.uid))
    assert [op.uid for op in scheduled] == [0, 1, 2, 4, 5, 3, 6]
    initial = complex_input(3)  # Two data wires entangled with an untouched reference.
    branches = []
    for initial_bits in product((False, True), repeat=2):
        initial_records = dict(zip((('c', 0), ('syndrome', 0)), initial_bits))
        total = 0
        for bits in product((False, True), repeat=2):
            outcomes = dict(zip((('c', 0), ('syndrome', 0)), bits))
            original, original_records = selected_branch(ops, initial, outcomes, initial_records)
            reordered, reordered_records = selected_branch(scheduled, initial, outcomes, initial_records)
            assert original_records == reordered_records == outcomes
            error = max_error(original, reordered)
            assert error < 1e-12
            weight = norm2(original)
            total += weight
            branches.append(dict(initial_records=initial_bits, outcomes=bits,
                                 probability=weight, max_amplitude_error=error))
        assert abs(total - 1) < 1e-12
    return dict(resources=resources, original_ids=[op.uid for op in ops],
                scheduled_ids=[op.uid for op in scheduled], branches=branches)


class RecordScheduleTests(unittest.TestCase):
    def test_full_branch_state_on_distinct_machines(self):
        for name, runtime in CASES.items():
            with self.subTest(machine=name):
                result = audit_record_schedule(parse_source(ROOT / f'{name}.sysprog'))
                self.assertEqual(result['resources']['final_time_ns'], runtime)
                self.assertEqual(result['resources']['peak_qubits'], 2)
                self.assertEqual(result['resources']['service_peaks']['decoders'], 1)
                self.assertEqual(result['resources']['service_peaks']['classical_data_bandwidth'], 10)

    def test_ignoring_classical_dependency_changes_the_quantum_branch(self):
        ops = expand(parse_source(ROOT / 'fast.sysprog'))[0]
        initial = complex_input(3)
        outcomes = {('c', 0): True, ('syndrome', 0): False}
        records = {('c', 0): False, ('syndrome', 0): True}
        # The quantum operators act on different wires and commute. Only the record
        # dependency distinguishes the two orders; this isolated mutation is not admitted.
        measured = ops[2]
        controlled = replace(ops[5], qubits=(('data', 1),))
        correct, correct_records = selected_branch([measured, controlled], initial, outcomes, records)
        wrong, wrong_records = selected_branch([controlled, measured], initial, outcomes, records)
        self.assertEqual(correct_records, wrong_records)
        self.assertGreater(max_error(correct, wrong), 0.01)

    def test_admission_refuses_bad_machine_or_record_dependencies(self):
        original = read_program(ROOT / 'fast.sysprog').replace('\r\n', '\n')
        mutations = [
            ('classical_data_bandwidth: 10 bits/us', 'classical_data_bandwidth: 9 bits/us',
             'SERVICE_CAPACITY'),
            ('decoders: 1 total', 'decoders: 0 total', 'SERVICE_CAPACITY'),
            ('max_parallel_gates: 2 total', 'max_parallel_gates: 1 total', 'SERVICE_CAPACITY'),
            ('@400 ns  c[0]', '@300 ns  c[0]', 'DECODE_REQUIRED'),
            ('@400 ns  c[0]', '@400 ns  syndrome[0]', 'DEPENDENCY_ORDER'),
            ('pauli_frame_update  X data[0]', 'pauli_frame_update  X data[0]  adaptive',
             'LEGACY_ADAPTIVE'),
        ]
        for old, new, expected in mutations:
            with self.subTest(expected=expected), tempfile.TemporaryDirectory() as directory:
                path = Path(directory) / 'mutated.sysprog'
                self.assertIn(old, original)
                path.write_text(original.replace(old, new), encoding='utf-8')
                with self.assertRaises(VMError) as caught:
                    execute(parse_source(path))
                self.assertEqual(caught.exception.info['code'], expected)


if __name__ == '__main__':
    unittest.main()
