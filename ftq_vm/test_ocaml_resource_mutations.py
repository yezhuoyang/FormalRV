"""Adversarial controls for the native evaluator, separate from hand examples.

Every mutation is deliberately invalid. Positive controls ensure rejection is
not achieved by rejecting all inputs. No Lean and no compiler implementation
participate in these expectations.
"""
from pathlib import Path
import random
import tempfile
import unittest

from ftq_vm.symbolic import build, run
from ftq_vm.test_ocaml_symbolic import program
from ftq_vm.sysprog import execute, parse_source


class ResourceMutationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.exe = build()

    def audit(self, text):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'mutation.sysprog'
            path.write_text(text, encoding='utf-8')
            return run(path, self.exe)[0]

    def test_malformed_instructions_cannot_silently_erase_cost(self):
        cases = [
            ('  @0 ns measure basis=Z data[0] -> nonsense[0]\n', 'REGISTER_KIND'),
            ('  @0 ns measure basis=Z data[0]\n', 'MEASUREMENT_OUTPUT'),
            ('  @0 ns measure basis=TYPO data[0] -> c[0]\n', 'MEASUREMENT_BASIS'),
            ('  @0 ns c[0] -> decode_syndrome rounds=0\n', 'COUNT'),
            ('  @0 ns c[0] -> decode_syndrome rounds=1 trailing\n', 'EXPRESSION'),
            ('  @0 ns H c[0]\n', 'REGISTER_KIND'),
            ('  @0 ns H data[0] garbage\n', 'OPERAND'),
            ('  @0 ns route data[0], nonsense[1]\n', 'REGISTER_KIND'),
            ('  @0 ns route data[0], data[0]\n', 'DUPLICATE_OPERAND'),
            ('  @0 ns c[0] -> decode_syndrome rounds=1 input_ns=1000\n', 'UNIT'),
            ('  @0 ns H data[9]\n', 'REGISTER_BOUNDS'),
        ]
        for body, code in cases:
            with self.subTest(body=body):
                report = self.audit(program(body, data=2, ancilla=10, records=10))
                self.assertEqual(report.get('code'), code, report)
        self.assertEqual(self.audit(program('  skip\n').replace('pauli_frame_update_ns: 50 ns }',
            'pauli_frame_update_ns: 50 ns } trailing'))['code'], 'SPEC_SYNTAX')

    def test_allocation_identity_and_readiness_mutations(self):
        cases = [
            ('  @0 ns H ancilla[0]\n', 'USE_BEFORE_ALLOCATION'),
            ('  @0 ns request_ancilla count=1 ancilla[0]\n'
             '  @1000 ns release_ancilla count=1 ancilla[1]\n', 'USE_BEFORE_ALLOCATION'),
            ('  @0 ns request_ancilla count=1 ancilla[0]\n'
             '  @500 ns release_ancilla count=1 ancilla[0]\n', 'QUBIT_BUSY'),
            ('  @0 ns request_ancilla count=1 ancilla[0]\n'
             '  @1000 ns request_ancilla count=1 ancilla[0]\n', 'DOUBLE_ALLOCATION'),
            ('  @0 ns request_ancilla count=1 ancilla[0]\n'
             '  @1000 ns release_ancilla count=1 ancilla[0]\n'
             '  @1000 ns request_ancilla count=1 ancilla[0]\n', 'SSA_REALLOCATION'),
            ('  @0 ns H data[0]\n  @50 ns H data[0]\n', 'QUBIT_BUSY'),
        ]
        for body, code in cases:
            with self.subTest(code=code):
                report = self.audit(program(body, data=1, ancilla=4))
                self.assertEqual(report.get('code'), code, report)

    def test_factories_charge_and_validate_both_output_and_workspace(self):
        body = ('  @0 ns request_ancilla count=1 ancilla[0]\n'
                '  @1000 ns ancilla[0] request_magic state=|T> with ancilla[1:2]\n'
                '  @6000 ns release_ancilla count=3 ancilla[0:2]\n')
        text = program(body, ancilla=3)
        good = self.audit(text)
        self.assertEqual(good['peak_qubits_upper_bound'], 3)
        self.assertEqual(good['allocation_lifetimes'], 'checked_straight_line')
        cases = [
            ('state=|T>', 'state=typo', 'MAGIC_STATE'),
            ('with ancilla[1:2]', 'with ancilla[0:1]', 'DOUBLE_ALLOCATION'),
            ('with ancilla[1:2]', 'with ancilla[1]', 'FACTORY_WORKSPACE'),
            ('  @0 ns request_ancilla count=1 ancilla[0]\n', '', 'USE_BEFORE_ALLOCATION'),
            ('  @6000 ns release_ancilla count=3 ancilla[0:2]\n', '', 'ANCILLA_LEAK'),
        ]
        for old, new, code in cases:
            with self.subTest(code=code):
                self.assertEqual(self.audit(text.replace(old, new))['code'], code)

    def test_split_and_join_allocations_work_without_enumerating_qubits(self):
        text = program('  @0 ns request_ancilla count=3 ancilla[0:2]\n'
                       '  @1000 ns release_ancilla count=1 ancilla[1]\n'
                       '  @1000 ns H ancilla[0]\n'
                       '  @1100 ns release_ancilla count=1 ancilla[0]\n'
                       '  @1100 ns release_ancilla count=1 ancilla[2]\n', ancilla=3)
        result = self.audit(text)
        self.assertEqual(result['peak_qubits_upper_bound'], 3)
        self.assertEqual(result['allocation_lifetimes'], 'checked_straight_line')

    def test_allocation_before_release_at_same_time_is_not_undercounted(self):
        body = ('  @0 ns request_ancilla count=3 ancilla[0:2]\n'
                '  @1000 ns request_ancilla count=3 ancilla[3:5]\n'
                '  @1000 ns release_ancilla count=3 ancilla[0:2]\n'
                '  @2000 ns release_ancilla count=3 ancilla[3:5]\n')
        text = program(body, ancilla=6)
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'boundary.sysprog'
            path.write_text(text, encoding='utf-8')
            reference = execute(parse_source(path))
            bound, _ = run(path, self.exe)
        self.assertEqual(reference['peak_qubits'], 6)
        self.assertEqual(bound['peak_qubits_upper_bound'], 6)
        # Preparation jobs only touch at the boundary: bandwidth remains 3.
        self.assertEqual(bound['service_reservations']['ancilla_bandwidth'], 3)
        rejected = self.audit(text.replace('qubits: 8 total', 'qubits: 5 total', 1))
        self.assertEqual(rejected['code'], 'CAPACITY_NOT_ADMITTED')

    def test_unchecked_call_ownership_cannot_be_reported_as_pass(self):
        gadget = ('gadget pulse[data: 1, ancilla: 0, c: 0, syndrome: 0]() spans 100 ns:\n'
                  '  @0 ns H data[0]\n')
        report = self.audit(program('  @0 ns call pulse()\n  @0 ns call pulse()\n', data=1, gadgets=gadget))
        self.assertEqual(report['status'], 'RESOURCE_BOUND')
        self.assertFalse(report['full_resource_validation'])
        self.assertEqual(report['allocation_lifetimes'], 'not_validated_structured')

    def test_optional_nested_loops_bound_every_taken_instance(self):
        for n in [2, 3, 5]:
            body = (f'  for 0 <= i < {n} every 1000 ns:\n'
                    f'    for 0 <= j < {n} every 100 ns:\n'
                    '      for 0 <= present < 1-(1-(i-j+(j-i))) every 100 ns:\n'
                    '        @0 ns H data[j]\n')
            text = program(body, data=n)
            with tempfile.TemporaryDirectory() as directory:
                path = Path(directory) / 'guard.sysprog'
                path.write_text(text, encoding='utf-8')
                reference = execute(parse_source(path))
                bound, _ = run(path, self.exe)
            self.assertEqual(bound['status'], 'RESOURCE_BOUND')
            self.assertGreaterEqual(bound['runtime_upper_bound_ns'], reference['reserved_until_ns'])
            self.assertGreaterEqual(bound['dynamic_instruction_count'], reference['operations'])
            self.assertLess(bound['summary_nodes_visited'], 30)

    def test_random_independent_allocation_schedules(self):
        # Different allocation sizes, overlap patterns and simultaneous boundaries.
        # Expectations come from both a literal event sweep and the strict VM.
        rng = random.Random(20260920)
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'random.sysprog'
            for trial in range(35):
                events, body, cursor = [], [], 0
                for _ in range(rng.randint(1, 9)):
                    count = rng.randint(1, 5)
                    start = rng.randrange(0, 8) * 500
                    stop = start + rng.randrange(2, 7) * 500
                    body += [f'  @{start} ns request_ancilla count={count} ancilla[{cursor}:{cursor+count-1}]\n',
                             f'  @{stop} ns release_ancilla count={count} ancilla[{cursor}:{cursor+count-1}]\n']
                    events += [(start, count), (stop, -count)]
                    cursor += count
                text = program(''.join(body), ancilla=cursor, peak=64)
                text = text.replace('qubits: 8 total', 'qubits: 64 total')
                text = text.replace('ancilla_bandwidth: 10 qubits/us', 'ancilla_bandwidth: 64 qubits/us')
                # Source order must be chronological for the independent strict VM.
                prefix, statements = text.split('program[', 1)
                header, *instructions = statements.splitlines()
                allocate_first = bool(trial % 2)
                instructions.sort(key=lambda x: (int(x.split('ns', 1)[0].strip()[1:]),
                                                ('request_ancilla' in x) != allocate_first))
                text = prefix + 'program[' + header + '\n' + '\n'.join(instructions) + '\n'
                path.write_text(text, encoding='utf-8')
                result, code = run(path, self.exe)
                reference = execute(parse_source(path))
                live = peak = 0
                for _, delta in sorted(events, key=lambda event: (event[0], -event[1] if allocate_first else event[1])):
                    live += delta
                    peak = max(peak, live)
                self.assertEqual(code, 0, (trial, result))
                self.assertEqual(result['peak_qubits_upper_bound'], peak)
                self.assertEqual(result['peak_qubits_upper_bound'], reference['peak_qubits'])
                self.assertEqual(result['service_reservations'], reference['service_peaks'])


if __name__ == '__main__':
    unittest.main()
