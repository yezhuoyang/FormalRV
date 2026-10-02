"""Independent feasible retimings that attain the measurement/decoder work floor."""
from pathlib import Path
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, parse_source


class DecoderReleaseFloorTests(unittest.TestCase):
    def run_case(self, *, delay=0, decoders=1, lower=None):
        # Two measurements in parallel, then two decoder jobs. With one decoder
        # the tight floor is 500+2*1100; with two it is 500+1100.
        finish = 2700 if decoders == 1 else 1600
        second = 1600 if decoders == 1 else 500
        lower = finish if lower is None else lower
        text = f'''machine {{ qubits: 2 total, factories: 0 total, max_parallel_gates: 2 total, decoders: {decoders} total, classical_data_bandwidth: 4 bits/us, qubit_routing_bandwidth: 3 qubits/us, ancilla_bandwidth: 5 qubits/us, gate1q_ns: 170 ns, gate2q_ns: 300 ns, measure_ns: 500 ns, reset_ns: 650 ns, route_latency_ns: 700 ns, decoder_latency_ns: 1100 ns, magic_state_latency_ns: 4700 ns, pauli_frame_update_ns: 60 ns }}
spec program:
  resource {{ qubits_min: 2 total, qubits: 2 total, runtime_min: {lower} ns, runtime: {delay+finish+100} ns }}
program[data: 2, ancilla: 0, c: 2, syndrome: 0]:
  @{delay} ns measure basis=Z data[0] -> c[0]
  @{delay} ns measure basis=Z data[1] -> c[1]
  @{delay+500} ns c[0] -> decode_syndrome rounds=1
  @{delay+second} ns c[1] -> decode_syndrome rounds=1
'''
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'decoder.sysprog'
            path.write_text(text, encoding='utf-8')
            return execute(parse_source(path))

    def test_feasible_schedules_attain_the_floor(self):
        for decoders, expected in [(1, 2700), (2, 1600)]:
            with self.subTest(decoders=decoders):
                result = self.run_case(decoders=decoders)
                self.assertEqual(result['final_time_ns'], expected)
                evidence = result['lower_bound_evidence']
                self.assertEqual(evidence['time_ns'], expected)
                self.assertEqual(evidence['service_release_ns']['decoders'], 500)

    def test_idle_prefix_is_not_lower_evidence(self):
        result = self.run_case(delay=1000000)
        self.assertEqual(result['final_time_ns'], 1002700)
        self.assertEqual(result['lower_bound_evidence']['time_ns'], 2700)

    def test_one_ns_above_attainable_floor_is_rejected(self):
        for decoders, lower in [(1, 2701), (2, 1601)]:
            with self.subTest(decoders=decoders), self.assertRaises(VMError) as caught:
                self.run_case(decoders=decoders, lower=lower)
            self.assertEqual(caught.exception.info['code'], 'LOWER_BOUND_UNSUPPORTED')


if __name__ == '__main__':
    unittest.main()
