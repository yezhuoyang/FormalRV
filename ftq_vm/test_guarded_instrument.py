"""Independent ideal control/quantum audit, NOT guarded resource admission.

Uses the real SysProg text parser and existing dense-vector primitives. Decoder effects are
ideal identities; decoder costs, guard costs and resource admissibility are not inferred here.
The production resource VM must continue refusing retained guards until those costs are settled.
"""
from dataclasses import dataclass
from pathlib import Path
import re
import unittest

from ftq_vm.sysprog import (
    Node, VMError, execute, expr, fail, parse_op, parse_source, sites, split, time_expr,
)
from ftq_vm.test_channel_schedule import complex_input, max_error
from ftq_vm.test_maintenance_quantum import norm2, primitive
from ftq_vm.test_split_binding import project

ROOT = Path(__file__).resolve().parents[1] / 'FormalRV/Examples/GuardedInstrument'


@dataclass
class Branch:
    quantum: list
    records: dict
    events: list


def ideal_control(source, initial, records=None, fuel=64, max_steps=10000, max_branches=1024):
    """Bounded independent interpreter of the tested physical control subset.

    Guards snapshot grouped parities on entry. Only reached measurements branch. Zero-weight
    branches are kept, matching the exact Lean instrument semantics. Calls use globals and
    evaluated formals; caller locals never leak into a callee.
    """
    visited = 0

    def walk(nodes, scope, offset, branches, depth):
        nonlocal visited
        for node in nodes:
            next_branches = []
            for branch in branches:
                visited += 1
                if visited > max_steps:
                    fail('EXECUTION_LIMIT', 'ideal control step limit', node.line)
                if node.text == 'skip' and not node.children:
                    next_branches.append(branch)
                elif node.text.startswith('when ') and node.text.endswith(':'):
                    if not node.children:
                        fail('EMPTY_BODY', 'guard requires a body', node.line)
                    bands = [sites(band, scope, node.line, records=True, allow_empty=True)
                             for band in split(node.text[5:-1])]
                    if not bands:
                        fail('OPERAND', 'empty guard selector', node.line)
                    # Snapshot once, before any write in the body.
                    enabled = all(sum(branch.records.get(key, False) for key in band) % 2
                                  for band in bands)
                    next_branches.extend(walk(node.children, scope, offset, [branch], depth)
                                         if enabled else [branch])
                else:
                    loop = re.fullmatch(
                        r'for\s+(.+?)\s*(?:<=|≤)\s*(\w+)\s*<\s*(.+?)\s+every\s+(.+):',
                        node.text)
                    if loop:
                        lo = expr(loop[1], scope, node.line)
                        hi = expr(loop[3], scope, node.line)
                        period = time_expr(loop[4], scope, node.line)
                        if hi - lo > max_steps or not node.children:
                            fail('EXECUTION_LIMIT', 'invalid or excessive ideal loop', node.line)
                        result = [branch]
                        for index in range(lo, hi):
                            result = walk(node.children, {**scope, loop[2]: index},
                                          offset + (index - lo) * period, result, depth)
                        next_branches.extend(result)
                    else:
                        match = re.fullmatch(r'@(.+?\s+(?:ns|us|µs|ms|s))\s+(.+)', node.text)
                        if not match or node.children:
                            fail('UNSUPPORTED_CONTROL', node.text, node.line)
                        start = offset + time_expr(match[1], scope, node.line)
                        call = re.fullmatch(r'call\s+([^\s:\[\](),]+)\((.*)\)', match[2])
                        if call:
                            if depth == 0:
                                fail('CALL_FUEL', call[1], node.line)
                            if call[1] not in source.gadgets:
                                fail('UNKNOWN_GADGET', call[1], node.line)
                            gadget = source.gadgets[call[1]]
                            args = [expr(arg, scope, node.line) for arg in split(call[2])]
                            if len(args) != len(gadget.formals):
                                fail('ARITY', call[1], node.line)
                            local = {**source.witness, **dict(zip(gadget.formals, args))}
                            next_branches.extend(walk(gadget.body, local, start, [branch], depth-1))
                        else:
                            op = parse_op(match[2], start, source, scope, node, (), (), visited)
                            event = (op.kind, tuple(op.qubits), start)
                            history = branch.events + [event]
                            if op.kind in ('H', 'X') and len(op.qubits) == 1:
                                if op.qubits[0][0] != 'data':
                                    fail('IDEAL_UNSUPPORTED', 'only data wires', node.line)
                                next_branches.append(Branch(
                                    primitive(branch.quantum, op.kind, [op.qubits[0][1]]),
                                    dict(branch.records), history))
                            elif (op.kind == 'measure' and op.arg == 'Z'
                                  and len(op.qubits) == len(op.writes) == 1
                                  and op.qubits[0][0] == 'data'):
                                for bit in (False, True):
                                    next_branches.append(Branch(
                                        project(branch.quantum, op.qubits[0][1], bit),
                                        {**branch.records, op.writes[0]: bit}, history))
                            elif op.kind == 'decode_syndrome':
                                next_branches.append(Branch(
                                    list(branch.quantum), dict(branch.records), history))
                            elif (op.kind == 'pauli_frame_update' and not op.qubits
                                  and not op.work and not op.writes):
                                # Empty Pauli product: explicit classical-only selector read.
                                # The production resource checker verifies its input readiness.
                                next_branches.append(Branch(
                                    list(branch.quantum), dict(branch.records), history))
                            elif (op.kind == 'pauli_frame_update' and not op.reads
                                  and op.qubits and all(reg == 'data' for reg, _ in op.qubits)
                                  and re.fullmatch(
                                      r'pauli_frame_update\s+X\s+data\[[^]]+\]', match[2])):
                                updated = branch.quantum
                                for _, wire in op.qubits:
                                    updated = primitive(updated, 'X', [wire])
                                next_branches.append(Branch(
                                    updated,
                                    dict(branch.records), history))
                            else:
                                fail('IDEAL_UNSUPPORTED', op.kind, node.line)
                if len(next_branches) > max_branches:
                    fail('EXECUTION_LIMIT', 'ideal branch limit', node.line)
            branches = next_branches
        return branches

    return walk(source.body, source.witness, 0,
                [Branch(list(initial), dict(records or {}), [])], fuel)


class GuardedInstrumentTests(unittest.TestCase):
    def test_nested_measurements_match_manual_physical_branches(self):
        source = parse_source(ROOT / 'branching.sysprog')
        initial = complex_input(4)  # Three data wires entangled with a spectator.
        branches = ideal_control(source, initial)
        expected = [
            project(initial, 0, False),
            primitive(project(project(initial, 0, True), 1, False), 'H', [2]),
            primitive(primitive(project(project(initial, 0, True), 1, True), 'X', [2]), 'H', [2]),
        ]
        self.assertEqual(len(branches), 3)
        self.assertEqual([len(b.events) for b in branches], [2, 5, 6])
        for branch, manual in zip(branches, expected):
            self.assertLess(max_error(branch.quantum, manual), 1e-12)
        self.assertNotIn(('c', 1), branches[0].records)
        self.assertAlmostEqual(sum(norm2(b.quantum) for b in branches), 1)

    def test_nested_calls_and_loop_offsets(self):
        source = parse_source(ROOT / 'calls.sysprog')
        initial = complex_input(5)
        branches = ideal_control(source, initial, fuel=2)
        self.assertEqual(len(branches), 2)
        self.assertEqual(branches[1].events[2:],
                         [('H', (('data', 2),), 350), ('H', (('data', 3),), 850)])
        expected = primitive(primitive(project(initial, 0, True), 'H', [2]), 'H', [3])
        self.assertLess(max_error(branches[1].quantum, expected), 1e-12)
        self.assertAlmostEqual(sum(norm2(b.quantum) for b in branches), 1)
        with self.assertRaises(VMError) as caught:
            ideal_control(source, initial, fuel=1)
        self.assertEqual(caught.exception.info['code'], 'CALL_FUEL')

    def test_exact_branch_traces_include_zero_weight_outcomes(self):
        source = parse_source(ROOT / 'branching.sysprog')
        # |0000> takes only the first branch physically. The exact instrument still
        # represents both zero-weight reached outcomes, as the Lean trace does.
        initial = [1 + 0j] + [0j] * 15
        branches = ideal_control(source, initial)
        self.assertEqual([[event[2] for event in b.events] for b in branches], [
            [0, 100], [0, 100, 300, 400, 700], [0, 100, 300, 400, 600, 700]])
        self.assertEqual([norm2(b.quantum) for b in branches], [1, 0, 0])
        self.assertEqual([set(b.records) for b in branches], [
            {('c', 0)}, {('c', 0), ('c', 1)}, {('c', 0), ('c', 1)}])

    def test_callee_trace_appends_to_existing_caller_history(self):
        source = parse_source(ROOT / 'calls.sysprog')
        initial = complex_input(5)
        prepared = primitive(initial, 'X', [1])
        local = ideal_control(source, prepared, fuel=2)
        source.body.insert(0, Node('@0 ns  X  data[1]', 1))
        caller = ideal_control(source, initial, fuel=2)
        self.assertEqual(len(caller), len(local))
        for actual, child in zip(caller, local):
            self.assertEqual(actual.events, [('X', (('data', 1),), 0)] + child.events)
            self.assertEqual(actual.records, child.records)
            self.assertLess(max_error(actual.quantum, child.quantum), 1e-12)

    def test_enclosing_guard_snapshot_and_nested_reread(self):
        source = parse_source(ROOT / 'branching.sysprog')
        measured = Node('@0 ns  measure  basis=Z  data[0]  -> c[0]', 1)
        flipped = Node('@100 ns  X  data[1]', 2)
        initial = complex_input(3)
        # Deliberate non-SSA mutation tests control semantics, not machine admission.
        source.body = [Node('when c[0]:', 1, [measured, flipped])]
        snapshot = ideal_control(source, initial, {('c', 0): True})
        self.assertEqual([len(b.events) for b in snapshot], [2, 2])
        source.body = [Node('when c[0]:', 1,
                            [measured, Node('when c[0]:', 2, [flipped])])]
        nested = ideal_control(source, initial, {('c', 0): True})
        self.assertEqual([len(b.events) for b in nested], [1, 2])
        self.assertGreater(max_error(snapshot[0].quantum, nested[0].quantum), 0.01)
        skipped = ideal_control(source, initial, {('c', 0): False})
        self.assertEqual(len(skipped), 1)
        self.assertEqual(skipped[0].quantum, initial)
        self.assertAlmostEqual(norm2(skipped[0].quantum), 1)

    def test_grouping_and_skipped_call(self):
        source = parse_source(ROOT / 'branching.sysprog')
        initial = complex_input(3)
        flipped = Node('@0 ns  X  data[0]', 2)
        records = {('c', 0): True, ('c', 1): True}
        source.body = [Node('when c[0:1]:', 1, [flipped])]
        self.assertEqual(len(ideal_control(source, initial, records)[0].events), 0)
        source.body = [Node('when c[0], c[1]:', 1, [flipped])]
        self.assertEqual(len(ideal_control(source, initial, records)[0].events), 1)
        source.body = [Node('when c[0]:', 1, [Node('@0 ns  call missing()', 2)])]
        self.assertEqual(len(ideal_control(source, initial, fuel=0)), 1)

    def test_resource_auditor_still_refuses_unaccounted_guards(self):
        for name in ('branching', 'calls'):
            with self.subTest(name=name), self.assertRaises(VMError) as caught:
                execute(parse_source(ROOT / f'{name}.sysprog'))
            self.assertEqual(caught.exception.info['code'], 'UNSUPPORTED_CONTROL')


if __name__ == '__main__':
    unittest.main()
