"""Compare the interval audit with the independent all-pairs ownership specification."""
import random
import unittest

from ftq_vm.ownership import check_call_ownership
from ftq_vm.sysprog import Call, Op, VMError, fail


def pairwise_accepts(ops, calls):
    footprints = {c.uid: {key for op in c.ops for key in op.qubits + op.work} for c in calls}
    for call in calls:
        for op in ops:
            if call.uid in op.frames:
                continue
            overlaps = (max(call.start, op.start) < min(call.end, op.end) if op.duration
                        else call.start <= op.start < call.end)
            if (not op.duration and op.start == call.start and call.ops
                    and op.uid < call.ops[0].uid):
                overlaps = False
            if overlaps and footprints[call.uid].intersection(op.qubits + op.work):
                return False
        for other in calls[:call.uid]:
            if other.uid in call.parents or call.uid in other.parents:
                continue
            if (max(call.start, other.start) < min(call.end, other.end)
                    and footprints[call.uid] & footprints[other.uid]):
                return False
    return True


def operation(uid, start, duration, keys, frames=()):
    return Op('H' if duration else 'release_ancilla', start, duration, tuple(keys),
              (), (), (), None, False, uid + 1, (), frames, uid)


class OwnershipSweepTests(unittest.TestCase):
    def accepted(self, ops, calls):
        try:
            check_call_ownership(ops, calls, fail)
            return True
        except VMError as error:
            self.assertEqual(error.info['code'], 'CALL_OWNERSHIP')
            return False

    def test_all_pairs_equivalence(self):
        rng = random.Random(20260908)
        for trial in range(2500):
            calls = []
            for uid in range(rng.randrange(7)):
                start = rng.randrange(7)
                parents = tuple(i for i in range(uid) if rng.randrange(5) == 0)
                calls.append(Call(uid, f'g{uid}', start, start + rng.randrange(5), uid + 1,
                                  parents, []))
            ops = []
            for uid in range(rng.randrange(14)):
                frames = tuple(c.uid for c in calls if rng.randrange(4) == 0)
                op = operation(uid, rng.randrange(10), rng.randrange(4),
                               [('data', k) for k in range(4) if rng.randrange(3) == 0], frames)
                ops.append(op)
                for cid in frames:
                    calls[cid].ops.append(op)
            with self.subTest(trial=trial):
                self.assertEqual(self.accepted(ops, calls), pairwise_accepts(ops, calls))

    def test_opaque_gap_is_reserved(self):
        first = operation(0, 0, 1, [('data', 0)], (0,))
        gap = operation(1, 4, 1, [('data', 0)])
        call = Call(0, 'opaque', 0, 10, 1, (), [first])
        self.assertFalse(self.accepted([first, gap], [call]))

    def test_release_boundary_order(self):
        release = operation(0, 5, 0, [('data', 0)])
        body = operation(1, 6, 1, [('data', 0)], (0,))
        call = Call(0, 'next', 5, 10, 1, (), [body])
        self.assertTrue(self.accepted([release, body], [call]))
        release.uid = 2
        self.assertFalse(self.accepted([release, body], [call]))

    def test_many_sequential_calls(self):
        ops = [operation(i, i * 100, 100, [('data', 0)], (i,)) for i in range(10000)]
        calls = [Call(i, 'pulse', op.start, op.end, i + 1, (), [op]) for i, op in enumerate(ops)]
        self.assertTrue(self.accepted(ops, calls))
