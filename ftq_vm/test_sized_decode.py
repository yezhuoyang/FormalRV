"""Explicit decoder transfer: size, units, readiness and shared-service controls."""
from pathlib import Path
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, expand, parse_source
from scripts.program_sources import read_program

ROOT = Path(__file__).resolve().parents[1]
CASES = ROOT / 'FormalRV/Examples/SizedDecode'


class SizedDecodeTests(unittest.TestCase):
    def run_text(self, text):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / 'case.sysprog'
            path.write_text(text, encoding='utf-8')
            source = parse_source(path)
            return execute(source), expand(source)[0]

    def test_compiler_outputs_match_hand_times(self):
        for name, transfer, latency, finish, bandwidth in [
            ('fast', 1500, 700, 5200, 2), ('slow', 3000, 1300, 7300, 1)
        ]:
            with self.subTest(name=name):
                result, ops = self.run_text(read_program(CASES / f'{name}.sysprog').replace('\r\n', '\n'))
                self.assertEqual((result['final_time_ns'], result['peak_qubits']), (finish, 3))
                self.assertEqual(ops[-1].input_ns, transfer)
                self.assertEqual(ops[-1].duration, transfer + latency)
                self.assertEqual(ops[-1].arg, 27)
                self.assertEqual(ops[-1].reads, tuple(('c', i) for i in range(7, 10)))
                self.assertEqual(result['service_peaks']['decoders'], 1)
                self.assertEqual(result['service_peaks']['classical_data_bandwidth'], bandwidth)

    def test_compute_time_cannot_hide_transfer_overload(self):
        text = read_program(CASES / 'fast.sysprog').replace('\r\n', '\n').replace('input_ns=1500 ns', 'input_ns=1499 ns')
        with self.assertRaises(VMError) as caught:
            self.run_text(text)
        self.assertEqual(caught.exception.info['code'], 'SERVICE_CAPACITY')
        self.assertEqual(caught.exception.info['resource'], 'classical_data_bandwidth')

    def test_compiler_uses_available_parallel_measurements(self):
        result, ops = self.run_text(read_program(CASES / 'fast_scheduled.sysprog').replace('\r\n', '\n'))
        self.assertEqual(result['final_time_ns'], 4200)
        self.assertEqual([op.start for op in ops], [0, 0, 1000, 2000])

    def test_zero_or_unitless_transfer_is_rejected(self):
        text = read_program(CASES / 'fast.sysprog').replace('\r\n', '\n')
        for bad in ['input_ns=0 ns', 'input_ns=1500', 'input_ns=1500 us']:
            with self.subTest(bad=bad), self.assertRaises(VMError):
                self.run_text(text.replace('input_ns=1500 ns', bad))

    def test_decoder_slot_is_required(self):
        text = read_program(CASES / 'fast.sysprog').replace('\r\n', '\n').replace('decoders: 2 total', 'decoders: 0 total')
        with self.assertRaises(VMError) as caught:
            self.run_text(text)
        self.assertEqual(caught.exception.info['resource'], 'decoders')

    def test_raw_transfer_completion_does_not_mean_decoded(self):
        text = read_program(CASES / 'fast.sysprog').replace('\r\n', '\n')
        text += '  @4500 ns  c[7] -> pauli_frame_update\n'
        with self.assertRaises(VMError) as caught:
            self.run_text(text)
        self.assertEqual(caught.exception.info['code'], 'DECODE_REQUIRED')

    def test_parameterized_transfer_uses_the_actual_scope(self):
        text = read_program(CASES / 'fast.sysprog').replace('\r\n', '\n')
        text = text.replace('program[', 'params transfer\nwitness transfer=1500\nprogram[')
        text = text.replace('input_ns=1500 ns', 'input_ns=transfer ns')
        result, _ = self.run_text(text)
        self.assertEqual(result['final_time_ns'], 5200)
        with self.assertRaises(VMError):
            self.run_text(text.replace('transfer=1500', 'transfer=1499'))

    def test_explicit_qubit_operands_after_input_unit_are_preserved(self):
        text = read_program(CASES / 'fast.sysprog').replace('\r\n', '\n')
        text = text.replace('input_ns=1500 ns', 'input_ns=1500 ns  data[0]')
        result, ops = self.run_text(text)
        self.assertEqual(result['final_time_ns'], 5200)
        self.assertEqual(ops[-1].qubits, (('data', 0),))

    def test_overlapping_jobs_obey_both_shared_limits(self):
        text = read_program(CASES / 'parallel.sysprog').replace('\r\n', '\n')
        result, _ = self.run_text(text)
        self.assertEqual((result['final_time_ns'], result['peak_qubits']), (6700, 6))
        self.assertEqual(result['service_peaks']['decoders'], 2)
        self.assertEqual(result['service_peaks']['classical_data_bandwidth'], 2)
        with self.assertRaises(VMError) as caught:
            self.run_text(text.replace('decoders: 2 total', 'decoders: 1 total'))
        self.assertEqual(caught.exception.info['resource'], 'decoders')
        # Increasing just one job's transfer rate also exceeds the shared limit.
        with self.assertRaises(VMError) as caught:
            self.run_text(text.replace('input_ns=3000 ns', 'input_ns=1500 ns', 1))
        self.assertEqual(caught.exception.info['resource'], 'classical_data_bandwidth')

    def test_arbitrarily_large_symbolic_input_parses_without_execution(self):
        text = read_program(CASES / 'fast.sysprog').replace('\r\n', '\n')
        text = text.replace('program[', 'params n\nwitness n=1000000000000000000\nprogram[')
        text = text.replace('c[7:9] ->', 'c[7:7+n-1] ->')
        text = text.replace('input_ns=1500 ns', 'input_ns=(1000*n+1)/2 ns')
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / 'large.sysprog'
            path.write_text(text, encoding='utf-8')
            parsed = parse_source(path)
            self.assertEqual(parsed.witness['n'], 10**18)


if __name__ == '__main__':
    unittest.main()
