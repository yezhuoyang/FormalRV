"""OCaml resource VM: the decoder's latency as a function of a decode's input bits.

`decoder_latency_model: F ns` (owner decision 2026-10-10) makes a decode last F(n) after its input
phase, n the record bits it reads; without the field a decode lasts the constant
`decoder_latency_ns`.  A streamed decode is decoded in jobs of `decoder_window_rounds` rounds: it
lasts F of the last job's bits after its last round, and holds enough decoders for the jobs to keep
pace.  The staged compiler computes the same numbers (Sysc_machine.decode_latency and
streamed_decode; compiler/test/decoder_latency.ml asserts the cases below).
"""
from pathlib import Path
import tempfile
import unittest

from ftq_vm.symbolic import build, run
from ftq_vm.test_ocaml_symbolic import program


def machine(text, model=None, extra=''):
    tail = (f', decoder_latency_model: {model} ns' if model else '') + extra
    return text.replace('pauli_frame_update_ns: 50 ns }', f'pauli_frame_update_ns: 50 ns{tail} }}', 1)


BATCH10 = '  @0 ns c[0:9] -> decode_syndrome rounds=1\n'
BATCH20 = '  @0 ns c[0:19] -> decode_syndrome rounds=1\n'
INPUT20 = '  @0 ns c[0:19] -> decode_syndrome rounds=1 input_ns=3000 ns\n'
STREAM = '  @30000 ns c[0:99] -> decode_syndrome rounds=10 bits=100 streamed window_ns=30000 ns\n'


class DecoderLatencyTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.exe = build()

    def audit(self, text):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / 'case.sysprog'
            path.write_text(text, encoding='utf-8')
            return run(path, self.exe)[0]

    def runtime(self, body, model=None, extra='', records=100):
        result = self.audit(machine(program(body, records=records), model, extra))
        self.assertNotIn('code', result, result)
        return result['runtime_upper_bound_ns']

    def test_without_a_model_the_constant(self):
        self.assertEqual(self.runtime(BATCH10), 2000)
        self.assertEqual(self.runtime(BATCH20), 2000)

    def test_batch_decode_lasts_the_model_at_its_width(self):
        self.assertEqual(self.runtime(BATCH10, '2000 + 100*n'), 3000)
        self.assertEqual(self.runtime(BATCH20, '2000 + 100*n'), 4000)
        self.assertEqual(self.runtime(BATCH20, '2000 + n^2/4'), 2100)

    def test_log2_is_the_ceiling(self):
        self.assertEqual(self.runtime(BATCH10, '1000*log2[n]'), 4000)
        self.assertEqual(self.runtime(BATCH20, '10*n*log2[n]'), 1000)

    def test_input_phase_comes_before_the_latency(self):
        self.assertEqual(self.runtime(INPUT20), 5000)
        self.assertEqual(self.runtime(INPUT20, '2000 + 100*n'), 7000)

    def test_a_decreasing_or_unknown_model_is_refused(self):
        for model in ['2000 - n', '2000 + n % 7', '2000 + 100/n', '2^n', '2000 + m']:
            with self.subTest(model=model):
                result = self.audit(machine(program(BATCH10, records=100), model))
                self.assertEqual(result.get('code'), 'DECODER_MODEL', result)

    def test_streamed_decode_takes_its_last_job(self):
        # rounds 10, windows of 2 rounds: the last job reads 20 bits; jobs arrive every 6000 ns
        extra = ', decoder_window_rounds: 2 total'
        self.assertEqual(self.runtime(STREAM, None, extra), 32000)
        self.assertEqual(self.runtime(STREAM, '1000 + 100*n', extra), 33000)
        # without a window the last job is the whole stream
        self.assertEqual(self.runtime(STREAM, '1000 + 100*n'), 11000 + 30000)

    def test_streamed_decoders_keep_pace(self):
        # F(20) = 21000 ns against an arrival every 6000 ns: four decoders over the window
        extra = ', decoder_window_rounds: 2 total'
        text = machine(program(STREAM, records=100), '1000 + 1000*n', extra).replace('decoders: 2 total', 'decoders: 8 total', 1)
        result = self.audit(text)
        self.assertEqual(result['runtime_upper_bound_ns'], 51000, result)
        self.assertEqual(result['service_reservations']['decoders'], 4, result)
        refused = self.audit(machine(program(STREAM, records=100), '1000 + 1000*n', extra))
        self.assertEqual(refused.get('code'), 'CAPACITY_NOT_ADMITTED', refused)


if __name__ == '__main__':
    unittest.main()
