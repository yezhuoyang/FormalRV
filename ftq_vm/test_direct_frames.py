"""Independent hand arithmetic for source-linked frame lowering and contract inputs."""
from pathlib import Path
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, parse_source
from scripts.program_sources import read_program

ROOT = Path(__file__).resolve().parents[1]
CASES = [('steane_x', 14, 50), ('steane_y', 14, 125),
         ('five_y', 10, 80), ('negative_x', 14, 75)]
DEST = ROOT / 'FormalRV/Examples/DirectFrames'


class DirectFrameTests(unittest.TestCase):
    def run_text(self, text):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'case.sysprog'
            path.write_text(text, encoding='utf-8')
            return execute(parse_source(path))

    def test_hand_calculated_parallel_frames(self):
        for name, peak, duration in CASES:
            with self.subTest(name=name):
                result = execute(parse_source(DEST / (name + '.sysprog')))
                self.assertEqual((result['peak_qubits'], result['final_time_ns']), (peak, duration))
                self.assertEqual(result['operations'], 2)
                self.assertEqual([call['start_ns'] for call in result['calls']], [0, 0])
                self.assertTrue(all(value == 0 for value in result['service_peaks'].values()))

    def test_machine_frame_latency_is_not_ignored(self):
        for name, _, duration in CASES:
            with self.subTest(name=name):
                text = read_program(DEST / (name + '.sysprog')).replace('\r\n', '\n')
                # Change both timing declarations, leaving the scheduled contract unchanged.
                text = text.replace(f'pauli_frame_update={duration}', f'pauli_frame_update={duration + 1}')
                text = text.replace(f'pauli_frame_update_ns: {duration} ns',
                                    f'pauli_frame_update_ns: {duration + 1} ns')
                with self.assertRaises(VMError) as caught:
                    self.run_text(text)
                self.assertEqual(caught.exception.info['code'], 'CALL_SPAN')

    def test_live_data_capacity(self):
        text = read_program(DEST / 'steane_x.sysprog').replace('\r\n', '\n')
        with self.assertRaises(VMError) as caught:
            self.run_text(text.replace('qubits: 32 total', 'qubits: 13 total', 1))
        self.assertEqual(caught.exception.info['code'], 'QUBIT_CAPACITY')

    def test_opaque_calls_cannot_share_data(self):
        text = read_program(DEST / 'steane_x.sysprog').replace('\r\n', '\n')
        with self.assertRaises(VMError) as caught:
            self.run_text(text.replace('call flip(1,', 'call flip(0,', 1))
        self.assertEqual(caught.exception.info['code'], 'CALL_OWNERSHIP')

    def test_authored_contract_input(self):
        result = execute(parse_source(ROOT / 'FormalRV/Examples/ContractInputs/parallel_frames.sysprog'))
        self.assertEqual((result['peak_qubits'], result['final_time_ns']), (14, 50))


if __name__ == '__main__':
    unittest.main()
