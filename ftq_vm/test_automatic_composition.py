"""Independent controls for a decoded record crossing a gadget return boundary."""
from pathlib import Path
import dataclasses
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, expand, parse_source
from scripts.program_sources import read_program

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / 'FormalRV/Examples/MixedSystemCalls/classical_return.sysprog'


class AutomaticCompositionTests(unittest.TestCase):
    def run_text(self, text):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'return.sysprog'
            path.write_text(text, encoding='utf-8')
            return execute(parse_source(path))

    def test_returned_decoded_record(self):
        result = execute(parse_source(SOURCE))
        # Measurement (1000), decoder (2000), then frame update (50).
        self.assertEqual(result['final_time_ns'], 1000 + 2000 + 50)
        self.assertEqual(result['peak_qubits'], 1)
        self.assertEqual(result['reserved_peak_qubits'], 1)

    def test_classical_interfaces_across_loop_calls(self):
        result = execute(parse_source(SOURCE.with_name('classical_loop.sysprog')))
        self.assertEqual(result['final_time_ns'], 3 * (1000 + 2000 + 50 + 100))
        self.assertEqual(result['peak_qubits'], 1)
        self.assertEqual(result['reserved_peak_qubits'], 1)

    def test_classical_loop_cannot_invent_decoder_output(self):
        text = read_program(SOURCE.with_name('classical_loop.sysprog')).replace('\r\n', '\n')
        instruction = '  @1000 ns  c[bit] -> decode_syndrome  rounds=1\n'
        self.assertIn(instruction, text)
        with self.assertRaises(VMError) as caught:
            self.run_text(text.replace(instruction, '', 1))
        self.assertEqual(caught.exception.info['code'], 'DECODE_REQUIRED')

    def test_classical_loop_uses_fresh_record_ids(self):
        text = read_program(SOURCE.with_name('classical_loop.sysprog')).replace('\r\n', '\n')
        with self.assertRaises(VMError) as caught:
            self.run_text(text.replace('call readout(i)', 'call readout(0)'))
        self.assertEqual(caught.exception.info['code'], 'RECORD_OVERWRITE')

    def test_classical_loop_communication_is_not_free(self):
        text = read_program(SOURCE.with_name('classical_loop.sysprog')).replace('\r\n', '\n')
        with self.assertRaises(VMError) as caught:
            self.run_text(text.replace('classical_data_bandwidth: 20 bits/us',
                                       'classical_data_bandwidth: 19 bits/us', 1))
        self.assertEqual(caught.exception.info['code'], 'SERVICE_CAPACITY')

    def test_large_classical_namespace_is_not_live_storage(self):
        text = read_program(SOURCE).replace('\r\n', '\n')
        text = text.replace('program[data: 1, ancilla: 0, c: 1, syndrome: 0]',
                            'program[data: 1, ancilla: 0, c: 1000000000001, syndrome: 0]')
        text = text.replace('c[0]', 'c[1000000000000]')
        result = self.run_text(text)
        self.assertEqual((result['peak_qubits'], result['final_time_ns']), (1, 3050))

    def test_large_ancilla_namespace_is_not_a_physical_peak(self):
        path = ROOT / 'FormalRV/Examples/CallMemory/loop.sysprog'
        text = read_program(path).replace('\r\n', '\n')
        text = text.replace('program[data: 0, ancilla: 6, c: 0, syndrome: 0]',
                            'program[data: 0, ancilla: 1000000000006, c: 0, syndrome: 0]')
        text = text.replace('call delayedPair(2*i)', 'call delayedPair(1000000000000 + 2*i)')
        result = self.run_text(text)
        self.assertEqual(result['peak_qubits'], 2)
        self.assertEqual(result['reserved_peak_qubits'], 4)
        self.assertEqual(result['reserved_until_ns'], 4000)

    def test_return_does_not_decode_a_record(self):
        text = read_program(SOURCE).replace('\r\n', '\n')
        instruction = '  @1000 ns  c[0] -> decode_syndrome  rounds=1\n'
        self.assertIn(instruction, text)
        with self.assertRaises(VMError) as caught:
            self.run_text(text.replace(instruction, '', 1))
        self.assertEqual(caught.exception.info['code'], 'DECODE_REQUIRED')

    def test_returned_record_traffic_still_uses_bandwidth(self):
        text = read_program(SOURCE).replace('\r\n', '\n')
        self.assertIn('classical_data_bandwidth: 20 bits/us', text)
        with self.assertRaises(VMError) as caught:
            self.run_text(text.replace('classical_data_bandwidth: 20 bits/us',
                                       'classical_data_bandwidth: 19 bits/us', 1))
        self.assertEqual(caught.exception.info['code'], 'SERVICE_CAPACITY')
        self.assertEqual(caught.exception.info['resource'], 'classical_data_bandwidth')

    def test_compiled_positive_maintenance(self):
        for name in ('LoopMerge', 'GadgetLoop'):
            with self.subTest(name=name):
                source = parse_source(ROOT / 'FormalRV/Examples/QParamPPM' / (name + '.sysprog'))
                source = dataclasses.replace(source, witness={'n': 1, 'base': 1})
                result = execute(source)
                # 27 persistent data qubits plus the eight-qubit surgery/check peak.
                self.assertEqual(result['peak_qubits'], 27 + 8)
                # The one unprotected block adds 3 extraction rounds and one decoder.
                self.assertEqual(result['final_time_ns'], 125950 + 3 * 15700 + 10000)

    def test_compiled_call_frames_are_fresh(self):
        for n, base in ((2, 0), (3, 1)):
            with self.subTest(n=n, base=base):
                source = parse_source(ROOT / 'FormalRV/Examples/QParamPPM/GadgetLoop.sysprog')
                source = dataclasses.replace(source, witness={'n': n, 'base': base})
                execute(source)  # Includes record freshness, routes, decoders and every service.
                ops, _ = expand(source)
                allocations = [key for op in ops if op.kind == 'request_ancilla' for key in op.qubits]
                self.assertEqual(len(allocations), len(set(allocations)))
