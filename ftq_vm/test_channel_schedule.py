"""Independent branch-sensitive audit of the Lean scheduling commutation rules.

The actual compiled seven-operation seam slice is compared in canonical check order
and scheduled order, on a dense complex entangled input with an untouched reference.
These numerical checks are regression evidence, never premises of a Lean theorem.
"""
from itertools import product
from math import sqrt
import unittest

from ftq_vm.sysprog import execute, expand, parse_source
from ftq_vm.test_maintenance_quantum import norm2, primitive
from ftq_vm.test_split_binding import CASES, EXAMPLES, project, discard


def complex_input(width):
    state = [complex((7*i + 3) % 13 - 6, (5*i + 2) % 11 - 5)
             for i in range(1 << width)]
    scale = sqrt(norm2(state))
    return [z / scale for z in state]


def density(branches):
    size = len(branches[0])
    return [sum(state[i] * state[j].conjugate() for state in branches)
            for i in range(size) for j in range(size)]


def max_error(left, right):
    assert len(left) == len(right)
    return max(abs(a-b) for a, b in zip(left, right))


def reset_branches(state, wire):
    """Keep both old basis branches; never assume the reset input is separable or zero."""
    return [project(state, wire, False),
            primitive(project(state, wire, True), 'X', [wire])]


def seam_branch(ops, initial, outcomes):
    state = list(initial)
    for op in ops:
        wires = [index if reg == 'data' else 2 + index for reg, index in op.qubits]
        if op.kind == 'measure':
            assert op.arg == 'X' and op.writes in ((('c', 0),), (('c', 1),))
            bit = outcomes[op.writes[0][1]]
            state = primitive(project(primitive(state, 'H', wires), wires[0], bit), 'H', wires)
        else:
            assert op.kind in ('H', 'CZ', 'CNOT')
            state = primitive(state, op.kind, wires)
    return state


def audit_seam(source):
    observed = execute(source)
    ops = expand(source)[0]
    canonical = [ops[i] for i in (3, 6, 7, 9, 5, 10, 11)]
    scheduled = sorted(canonical, key=lambda op: (op.start, op.uid))
    initial = complex_input(7)
    branches = []
    for outcomes in product((False, True), repeat=2):
        original = seam_branch(canonical, initial, outcomes)
        actual = seam_branch(scheduled, initial, outcomes)
        branches.append(dict(outcomes=list(outcomes), probability=norm2(actual),
                             max_density_error=max_error(density([original]), density([actual]))))
    return dict(resources=observed, canonical_ids=[op.uid for op in canonical],
                scheduled_ids=[op.uid for op in scheduled], branches=branches,
                total_probability=sum(branch['probability'] for branch in branches))


class ChannelScheduleTests(unittest.TestCase):
    def test_actual_joint_instrument_on_three_machines(self):
        for name, runtime in CASES.items():
            with self.subTest(machine=name):
                source = parse_source(EXAMPLES / f'{name}.sysprog')
                audit = audit_seam(source)
                observed = audit['resources']
                self.assertEqual((observed['peak_qubits'], observed['final_time_ns']), (5, runtime))
                self.assertEqual(audit['scheduled_ids'], [3, 5, 6, 7, 9, 10, 11])
                for branch in audit['branches']:
                    self.assertLess(branch['max_density_error'], 1e-12)
                self.assertAlmostEqual(audit['total_probability'], 1.0)

    def test_shared_wire_swap_changes_joint_instrument(self):
        ops = expand(parse_source(EXAMPLES / 'split1000.sysprog'))[0]
        canonical = [ops[i] for i in (3, 6, 7, 9, 5, 10, 11)]
        wrong = [ops[i] for i in (6, 3, 7, 9, 5, 10, 11)]
        initial = complex_input(7)
        error = max(max_error(density([seam_branch(canonical, initial, outcomes)]),
                              density([seam_branch(wrong, initial, outcomes)]))
                    for outcomes in product((False, True), repeat=2))
        self.assertGreater(error, 1e-4)

    def test_reset_crosses_disjoint_controlled_gates(self):
        initial = complex_input(4)
        for gate in ('CNOT', 'CZ', 'CY'):
            with self.subTest(gate=gate):
                left = reset_branches(primitive(initial, gate, [0, 1]), 2)
                right = [primitive(branch, gate, [0, 1]) for branch in reset_branches(initial, 2)]
                self.assertLess(max_error(density(left), density(right)), 1e-12)
                # Moving reset across its gate's target violates the premise and changes state.
                wrong_left = reset_branches(primitive(initial, gate, [0, 1]), 1)
                wrong_right = [primitive(branch, gate, [0, 1])
                               for branch in reset_branches(initial, 1)]
                self.assertGreater(max_error(density(wrong_left), density(wrong_right)), 1e-4)

    def test_averaging_outcomes_hides_wrong_swap(self):
        initial = [1 + 0j, 0j]
        before_x = [primitive(project(initial, 0, bit), 'X', [0]) for bit in (False, True)]
        after_x = [project(primitive(initial, 'X', [0]), 0, bit) for bit in (False, True)]
        self.assertEqual(density(before_x), density(after_x))
        self.assertEqual(max_error(density([before_x[0]]), density([after_x[0]])), 1)

    def test_release_crosses_local_reset_and_retained_readout(self):
        initial = complex_input(4)

        def gadget(state, bit):
            prepared = primitive(primitive(state, 'H', [0]), 'CY', [0, 1])
            return [primitive(project(primitive(branch, 'H', [1]), 1, bit), 'H', [1])
                    for branch in reset_branches(prepared, 2)]

        total_probability = 0.0
        for bit in (False, True):
            release_after = [discard(branch, 3, old) for branch in gadget(initial, bit)
                             for old in (False, True)]
            release_before = [branch for old in (False, True)
                              for branch in gadget(discard(initial, 3, old), bit)]
            self.assertLess(max_error(density(release_after), density(release_before)), 1e-12)
            self.assertEqual(len(release_after[0]), 8)  # Release really removes the port.
            total_probability += sum(norm2(branch) for branch in release_after)
        self.assertAlmostEqual(total_probability, 1.0)


if __name__ == '__main__':
    unittest.main()
