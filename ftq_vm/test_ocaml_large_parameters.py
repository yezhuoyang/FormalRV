"""Exact RSA-size parameter arithmetic, independently checked against Python integers."""
from pathlib import Path
import random
import tempfile
import unittest

from ftq_vm.symbolic import build, run
from ftq_vm.test_ocaml_symbolic import program
from ftq_vm.sysprog import execute, parse_source


class LargeParameterTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.exe = build()

    def audit(self, text, oracle=False):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / 'large.sysprog'
            path.write_text(text, encoding='utf-8')
            result, code = run(path, self.exe, validate_resources=True)
            if oracle:
                reference = execute(parse_source(path))
                self.assertEqual(code, 0, result)
                self.assertGreaterEqual(result['dynamic_instruction_count'], reference['operations'])
                self.assertGreaterEqual(result['peak_qubits_upper_bound'], reference['peak_qubits'])
                self.assertGreaterEqual(result['runtime_upper_bound_ns'], reference['reserved_until_ns'])
            return result

    def test_rsa_parameters_cross_call_boundaries_exactly(self):
        rng = random.Random(20260921)
        expression = '((x*x-x)/3)%8'
        gadget = ('gadget touch[data: 8, ancilla: 0, c: 0, syndrome: 0](x) spans 100 ns:\n'
                  f'  @0 ns H data[{expression}]\n')
        for bits in [64, 128, 1024, 2048, 4096]:
            for _ in range(4):
                n = (1 << (bits-1)) | rng.getrandbits(bits-1)
                index = ((n*n-n)//3) % 8
                prefix = f'params N\nwitness N={n}\n'
                text = prefix + program('  @0 ns call touch(N)\n', data=8, gadgets=gadget)
                self.assertEqual(self.audit(text)['status'], 'RESOURCE_VALIDATED')
                # A second simultaneous use of the independently calculated
                # physical index must collide. This checks the numeric result.
                self.assertEqual(self.audit(text + f'  @0 ns H data[{index}]\n')['code'], 'QUBIT_BUSY')

    def test_large_intermediate_reduces_to_small_resource_value(self):
        q = ((1 << 2048) + 17) % 7
        text = program('  @0 ns H data[(2^2048+17)%7]\n', data=8)
        self.audit(text, oracle=True)
        self.assertEqual(self.audit(text+f'  @0 ns H data[{q}]\n')['code'], 'QUBIT_BUSY')

    def test_rsa_bit_mask_loop_is_summarized_without_expansion(self):
        n = (1 << 2047) | (1 << 1001) | 1
        text = f'params N\nwitness N={n}\n' + program(
            '  for 0 <= i < 2048 every 100 ns:\n'
            '    for 0 <= present < (N/2^i)%2 every 0 ns:\n'
            '      @0 ns H data[0]\n', data=1, time=204800)
        result = self.audit(text, oracle=True)
        self.assertEqual(result['runtime_upper_bound_ns'], 204800)
        self.assertLess(result['summary_nodes_visited'], 10)

    def test_resource_overflow_and_absurd_power_refuse(self):
        # Exact big-integer time: 2^2048 ns is represented and refused by the runtime budget.
        self.assertEqual(self.audit(program('  @2^2048 ns H data[0]\n', data=1))['code'],
                         'PROGRAM_BUDGET')
        self.assertEqual(self.audit(program('  @0 ns H data[(2^2000000)%2]\n', data=1))['code'],
                         'ARITHMETIC_LIMIT')


if __name__ == '__main__':
    unittest.main()
