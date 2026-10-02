"""Independent caller-coordinate audit of mixed measurement/decoder/frame harnesses."""
from math import sqrt
from pathlib import Path
import re
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, parse_source
from ftq_vm.guard_paths import audit_guard_paths
from ftq_vm.test_guarded_instrument import ideal_control
from ftq_vm.test_frame_execution import act
from ftq_vm.test_split_binding import project
from scripts.program_sources import read_program

ROOT = Path(__file__).resolve().parents[1] / 'FormalRV/Examples/FrameNativeChart'


class FrameNativeChartTests(unittest.TestCase):
    def test_mixed_axes_at_nonzero_data_base(self):
        text = read_program(ROOT / 'fast.sysprog').replace('\r\n', '\n')
        header = text.split('program[')[0]
        instruction = 'pauli_frame_update Y data[4:5], Z data[6]'
        changed = header + 'program[data: 9, ancilla: 2, c: 2, syndrome: 0]:\n'
        changed += f'  @0 ns {instruction}\n'
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / 'mixed.sysprog'
            path.write_text(changed, encoding='utf-8')
            result = execute(parse_source(path))
            self.assertEqual((result['peak_qubits'], result['final_time_ns']), (9, 500))
        values = [complex((i*5) % 23 - 11, (i*7) % 17 - 8) for i in range(2048)]
        norm = sqrt(sum(abs(z)**2 for z in values))
        initial = [z/norm for z in values]
        def native_index(index):
            return ((index & 511) << 2) | (index >> 9)
        reordered = [initial[native_index(i)] for i in range(2048)]
        annotations = re.findall(r'([XYZ]) data\[(\d+)(?::(\d+))?\]', instruction)
        local_axes = [(wire, axis) for axis, lo, hi in annotations
                      for wire in range(int(lo), int(hi or lo)+1)]
        local_result = act(reordered, local_axes)
        actual = [0j]*2048
        for i, amplitude in enumerate(local_result):
            actual[native_index(i)] = amplitude
        expected = act(initial, [(6, 'Y'), (7, 'Y'), (8, 'Z')])
        self.assertLess(max(abs(a-b) for a, b in zip(actual, expected)), 1e-12)
        wrong = act(initial, [(4, 'Y'), (5, 'Y'), (6, 'Z')])
        self.assertGreater(max(abs(a-b) for a, b in zip(actual, wrong)), 1e-4)

    def test_billion_unused_ancilla_names_do_not_allocate_qubits(self):
        for profile, data, ancilla in [('slow', 8, 1), ('fast', 9, 2)]:
            text = read_program(ROOT / f'{profile}.sysprog').replace('\r\n', '\n')
            enlarged = read_program(ROOT / f'sparse_{profile}.sysprog').replace('\r\n', '\n')
            self.assertNotEqual(enlarged, text)
            self.assertIn('ancilla: 1000000000,', enlarged)
            with self.subTest(profile=profile), tempfile.TemporaryDirectory() as folder:
                path = Path(folder) / 'large_namespace.sysprog'
                path.write_text(enlarged, encoding='utf-8')
                original = audit_guard_paths(parse_source(ROOT / f'{profile}.sysprog'))['paths']
                actual = audit_guard_paths(parse_source(path))['paths']
                self.assertEqual([(p['peak_qubits'], p['final_time_ns']) for p in actual],
                                 [(p['peak_qubits'], p['final_time_ns']) for p in original])
                self.assertTrue(all(p['peak_qubits'] == data for p in actual))
                # This audits symbolic identities and live resources, not a 2^N vector.

    def test_native_offsets_and_complete_quantum_branches(self):
        for profile, data, ancilla in [('slow', 8, 1), ('fast', 9, 2)]:
            text = read_program(ROOT / f'{profile}.sysprog').replace('\r\n', '\n')
            values = [complex((i*7) % 19 - 8, (i*3) % 11 - 4)
                      for i in range(1 << (data + ancilla))]
            norm = sqrt(sum(abs(z)**2 for z in values))
            initial = [z/norm for z in values]
            # The ideal test interpreter names data bits first. The native Lean
            # layout names ancilla bits first; retain every spectator in this bijection.
            def native_index(index):
                return ((index & ((1 << data)-1)) << ancilla) | (index >> data)
            self.assertEqual(len({native_index(i) for i in range(len(initial))}), len(initial))
            reordered = [initial[native_index(i)] for i in range(len(initial))]
            detected_bad_offset = False
            for count in range(3):
                with self.subTest(profile=profile, count=count), tempfile.TemporaryDirectory() as folder:
                    path = Path(folder) / 'caller.sysprog'
                    path.write_text(text.replace('witness n=2', f'witness n={count}'), encoding='utf-8')
                    source = parse_source(path)
                    paths = audit_guard_paths(source)['paths']
                    self.assertTrue(paths)
                    self.assertTrue(all(p['peak_qubits'] == data for p in paths))
                    branches = ideal_control(source, reordered)
                    self.assertEqual(len(branches), 4)
                    for branch in branches:
                        actual = [0j]*len(initial)
                        for i, amplitude in enumerate(branch.quantum):
                            actual[native_index(i)] = amplitude
                        b0, b1 = branch.records[('c', 0)], branch.records[('c', 1)]
                        expected = project(project(initial, ancilla, b0), ancilla+1, b1)
                        selected = (sum([b0, b1][:count]) % 2 == 1) and b1
                        if selected:
                            expected = act(expected, [(ancilla+i, 'X') for i in range(3)])
                        self.assertLess(max(abs(a-b) for a, b in zip(actual, expected)), 1e-12)
                        wrong = project(project(initial, 0, b0), 1, b1)
                        if selected:
                            wrong = act(wrong, [(i, 'X') for i in range(3)])
                        detected_bad_offset |= max(abs(a-b) for a, b in zip(actual, wrong)) > 1e-4
            self.assertTrue(detected_bad_offset)

    def test_live_spectator_resources_and_individual_machine_controls(self):
        for profile, data, bandwidth, taken, skipped in [
                ('slow', 8, 2, 7500, 5500), ('fast', 9, 6, 4500, 4000)]:
            for suffix, duration in [('_taken', taken), ('_skipped', skipped)]:
                result = execute(parse_source(ROOT / f'{profile}{suffix}.sysprog'))
                self.assertEqual((result['peak_qubits'], result['final_time_ns']), (data, duration))
            text = read_program(ROOT / f'{profile}.sysprog').replace('\r\n', '\n')
            mutations = {
                'live qubits': text.replace(f'qubits: {data} total', f'qubits: {data-1} total', 1),
                'decoder count': text.replace('decoders: 2 total', 'decoders: 0 total'),
                'classical bandwidth': text.replace(f'classical_data_bandwidth: {bandwidth} bits/us',
                                                   f'classical_data_bandwidth: {bandwidth-1} bits/us'),
                'decoder latency': (text.replace('react=1500', 'react=1501')
                                   .replace('decode_syndrome=1500', 'decode_syndrome=1501')
                                   .replace('decoder_latency_ns: 1500 ns',
                                            'decoder_latency_ns: 1501 ns')),
            }
            for parameter, changed in mutations.items():
                with self.subTest(profile=profile, parameter=parameter), tempfile.TemporaryDirectory() as folder:
                    path = Path(folder) / 'invalid.sysprog'
                    path.write_text(changed, encoding='utf-8')
                    with self.assertRaises(VMError) as caught:
                        audit_guard_paths(parse_source(path))
                    self.assertNotEqual(caught.exception.info['code'], 'HEADER_MISMATCH')


if __name__ == '__main__':
    unittest.main()
