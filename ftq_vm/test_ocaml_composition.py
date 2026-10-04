"""Resource ownership through native call/loop summaries, against the literal VM."""
from pathlib import Path
import random
import tempfile
import unittest

from ftq_vm.symbolic import build, run
from ftq_vm.sysprog import execute, parse_source
from ftq_vm.test_ocaml_symbolic import program
from ftq_vm.small_cases import DEST
from scripts.program_sources import iter_programs, read_program


def services(gates=1, ancillas=0):
    return (f'gates: {gates} total, factories: 0 total, decoders: 0 total, '
            f'classical_data_bandwidth: 0 bits/us, qubit_routing_bandwidth: 0 qubits/us, '
            f'ancilla_bandwidth: {ancillas} qubits/us')


class CompositionalResourceTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.exe = build()

    def audit(self, text, oracle=False):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / 'case.sysprog'
            path.write_text(text, encoding='utf-8')
            result, code = run(path, self.exe, validate_resources=True)
            if oracle:
                literal = execute(parse_source(path))
                self.assertEqual(code, 0, result)
                self.assertEqual(result['status'], 'RESOURCE_VALIDATED')
                self.assertGreaterEqual(result['peak_qubits_upper_bound'], literal['peak_qubits'])
                self.assertGreaterEqual(result['runtime_upper_bound_ns'], literal['reserved_until_ns'])
                for field, value in literal['service_peaks'].items():
                    self.assertGreaterEqual(result['service_reservations'][field], value)
            return result

    def test_hand_calculated_examples_are_admitted(self):
        for path in iter_programs(DEST, '*.sysprog'):
            with self.subTest(path=path.name):
                self.audit(read_program(path).replace('\r\n', '\n'), oracle=True)

    def test_overlapping_borrowed_inputs_are_rejected(self):
        gadget = ('spec pulse:\n  resource { qubits: 1 total, runtime: 100 ns, '+services()+' }\n'
                  'gadget pulse[data: 2, ancilla: 0, c: 0, syndrome: 0](q) spans 100 ns:\n'
                  '  @0 ns H data[q]\n')
        good = program('  @0 ns call pulse(0)\n  @0 ns call pulse(1)\n', data=2, gadgets=gadget)
        self.audit(good, oracle=True)
        self.assertEqual(self.audit(good.replace('call pulse(1)', 'call pulse(0)'))['code'], 'QUBIT_BUSY')

    def test_returned_storage_is_checked_at_the_caller(self):
        gadget = ('spec prepare:\n  resource { qubits: 2 total, runtime: 1000 ns, returned_ancilla_qubits: 2 total, '+services(0,2)+' }\n'
                  'gadget prepare[data: 0, ancilla: 2, c: 0, syndrome: 0](base) spans 1000 ns:\n'
                  '  @0 ns request_ancilla count=2 ancilla[base:base+1]\n')
        text = program('  @0 ns call prepare(0)\n  @1000 ns H ancilla[1]\n'
                       '  @1100 ns release_ancilla count=2 ancilla[0:1]\n', ancilla=4, gadgets=gadget)
        self.audit(text, oracle=True)
        for old, new in [('H ancilla[1]', 'H ancilla[2]'), ('count=2 ancilla[0:1]', 'count=2 ancilla[2:3]'),
                         ('@1000 ns H', '@900 ns H'), ('returned_ancilla_qubits: 2', 'returned_ancilla_qubits: 1')]:
            with self.subTest(mutation=new):
                self.assertEqual(self.audit(text.replace(old, new))['status'], 'ERROR')

    def test_release_loop_consumes_exact_caller_ports(self):
        text = program('  @0 ns request_ancilla count=4 ancilla[0:3]\n'
                       '  for 0 <= i < 4 every 0 ns:\n'
                       '    @1000 ns release_ancilla count=1 ancilla[i]\n', ancilla=5)
        self.audit(text, oracle=True)
        self.assertEqual(self.audit(text.replace('ancilla[i]', 'ancilla[i+1]'))['status'], 'ERROR')

    def test_release_call_cannot_hide_private_memory(self):
        gadget = ('gadget replace[data: 0, ancilla: 5, c: 0, syndrome: 0]() spans 1000 ns:\n'
                  '  @0 ns release_ancilla count=3 ancilla[0:2]\n'
                  '  @0 ns request_ancilla count=2 ancilla[3:4]\n')
        text = program('  @0 ns request_ancilla count=3 ancilla[0:2]\n'
                       '  @1000 ns call replace()\n'
                       '  @2000 ns release_ancilla count=2 ancilla[3:4]\n', ancilla=5, gadgets=gadget)
        result = self.audit(text)
        self.assertEqual(result['status'], 'RESOURCE_VALIDATED', result)
        self.assertGreaterEqual(result['peak_qubits_upper_bound'], 5)

    def test_guard_cannot_exchange_allocations_with_zero_net_storage(self):
        # The false branch leaves ancilla[0] live and ancilla[1] unallocated.
        # Net qubit counts alone cannot justify the identity change at the join.
        text = program('  @0 ns request_ancilla count=1 ancilla[0]\n'
                       '  when c[0]:\n'
                       '    @1000 ns release_ancilla count=1 ancilla[0]\n'
                       '    @1000 ns request_ancilla count=1 ancilla[1]\n'
                       '  @2000 ns H ancilla[1]\n'
                       '  @2100 ns release_ancilla count=1 ancilla[1]\n',
                       ancilla=2, records=1)
        self.assertEqual(self.audit(text)['code'], 'GUARD_RETURNS_STORAGE')

    def test_private_loop_identities_and_gadget_budget_are_checked(self):
        g = ('spec worker:\n  resource { qubits: 3 total, runtime: 1200 ns, '+services(1,2)+' }\n'
             'gadget worker[data: 1, ancilla: 2, c: 0, syndrome: 0](a) spans 1100 ns:\n'
             '  @0 ns request_ancilla count=2 ancilla[a:a+1]\n'
             '  @1000 ns H ancilla[a]\n'
             '  @1100 ns H data[0]\n'
             '  @1200 ns release_ancilla count=2 ancilla[a:a+1]\n').replace('spans 1100', 'spans 1200')
        text = program('  for 0 <= i < 3 every 1200 ns:\n'
                       '    @0 ns call worker(i*2)\n', data=1, ancilla=6, gadgets=g)
        self.audit(text, oracle=True)
        for old, new in [('worker(i*2)', 'worker(0)'), ('every 1200', 'every 50'),
                         ('qubits: 3 total', 'qubits: 2 total')]:
            with self.subTest(mutation=new):
                self.assertEqual(self.audit(text.replace(old, new))['status'], 'ERROR')
        # Overlapping trips that use data[0] at disjoint times (period 1100, H 100 ns) are
        # admitted by time-resolved borrowing; period 50 above uses it twice at once.
        self.assertEqual(self.audit(text.replace('every 1200', 'every 1100'))['status'], 'RESOURCE_VALIDATED')

    def test_random_nested_calls_against_literal_vm(self):
        rng = random.Random(9192026)
        for trial in range(30):
            n, width = rng.randint(1, 5), rng.randint(1, 4)
            # No body expansion in the native checker. The reference executes
            # every concrete request/use/release, independently of its summaries.
            g = (f'spec worker:\n  resource {{ qubits: {width+1} total, runtime: 1200 ns, '+services(1,width)+' }\n'+
                 f'gadget worker[data: {n}, ancilla: {n*width}, c: 0, syndrome: 0](a,q) spans 1200 ns:\n'
                 f'  @0 ns request_ancilla count={width} ancilla[a:a+{width-1}]\n'
                 '  @1000 ns H ancilla[a]\n'
                 '  @1100 ns H data[q]\n'
                 f'  @1200 ns release_ancilla count={width} ancilla[a:a+{width-1}]\n')
            period = 1200 + rng.randint(0, 5)*100
            text = program(f'  for 0 <= i < {n} every {period} ns:\n'
                           f'    @0 ns call worker(i*{width},i)\n', data=n, ancilla=n*width,
                           gadgets=g, peak=n+width).replace('qubits: 8 total', 'qubits: 20 total', 1)
            with self.subTest(trial=trial):
                self.audit(text, oracle=True)
                self.assertEqual(self.audit(text.replace(f'ancilla[a:a+{width-1}]\n',
                    f'ancilla[a+1:a+{width}]\n', 1))['status'], 'ERROR')


if __name__ == '__main__':
    unittest.main()
