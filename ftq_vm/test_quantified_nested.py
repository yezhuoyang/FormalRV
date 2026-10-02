"""Independent checks of parameter-dependent nested gadget work and full reservations."""
from pathlib import Path
import re
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, parse_source
from scripts.program_sources import read_program

SOURCE = Path(__file__).resolve().parents[1] / (
    'FormalRV/Examples/GadgetServices/quantified_nested.sysprog')


class QuantifiedNestedTests(unittest.TestCase):
    def run_text(self, text):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'case.sysprog'
            path.write_text(text, encoding='utf-8')
            return execute(parse_source(path))

    def text(self):
        return read_program(SOURCE).replace('\r\n', '\n')

    def assert_refused(self, text, code):
        with self.assertRaises(VMError) as caught:
            self.run_text(text)
        self.assertEqual(caught.exception.info['code'], code)

    def test_nested_counts_and_epochs(self):
        for n, m, epoch in [(0, 0, 700), (0, 2, 700), (3, 0, 700),
                            (1, 1, 0), (3, 2, 700), (8, 5, 31), (1000, 2, 900)]:
            with self.subTest(n=n, m=m, epoch=epoch):
                text = self.text().replace('witness n=3, m=2, epoch=700',
                                          f'witness n={n}, m={m}, epoch={epoch}')
                result = self.run_text(text)
                self.assertEqual(result['operations'], 3 * (n + m))
                self.assertEqual(result['peak_qubits'], 2 if n + m else 1)
                self.assertEqual(result['reserved_peak_qubits'], 2 if n + m else 1)
                self.assertEqual(result['final_time_ns'], epoch + (n + m) * 1000 if n + m else 0)
                self.assertEqual(result['reserved_until_ns'], epoch + (n + m) * 1000)
                self.assertEqual(result['service_peaks']['ancilla_bandwidth'], 1 if n + m else 0)

    def test_zero_epoch_attains_the_work_floor(self):
        result = execute(parse_source(SOURCE.with_name('quantified_nested_zero.sysprog')))
        self.assertEqual(result['peak_qubits'], 2)
        self.assertEqual(result['reserved_peak_qubits'], 2)
        self.assertEqual(result['final_time_ns'], 5000)
        self.assertEqual(result['reserved_until_ns'], 5000)

    def test_release_is_required_even_with_spare_qubits(self):
        text = '\n'.join(line for line in self.text().splitlines()
                         if 'release_ancilla' not in line)
        self.assert_refused(text.replace('qubits: 2 total', 'qubits: 100 total'), 'ANCILLA_LEAK')

    def test_release_one_nanosecond_before_preparation_finishes_is_refused(self):
        self.assert_refused(self.text().replace('@1000 ns  release_ancilla',
                                               '@999 ns  release_ancilla'), 'QUBIT_BUSY')

    def test_slower_preparation_invalidates_the_batch_span(self):
        text = self.text().replace('reset_ns: 1000 ns', 'reset_ns: 1001 ns').replace(
            'request_ancilla=1000', 'request_ancilla=1001')
        self.assert_refused(text, 'CALL_SPAN')

    def test_parent_must_contain_child_return(self):
        self.assert_refused(self.text().replace('spans count*1000 ns:',
                                               'spans count*1000 - 1 ns:'), 'CALL_SPAN')

    def test_bandwidth_not_just_qubits(self):
        text = self.text()
        machine = re.search(r'machine \{[^}]+\}', text)
        changed = machine[0].replace('ancilla_bandwidth: 1 qubits/us',
                                     'ancilla_bandwidth: 0 qubits/us')
        self.assert_refused(text[:machine.start()] + changed + text[machine.end():],
                            'SERVICE_CAPACITY')

    def test_shared_borrow_forbidden_even_when_internal_gates_do_not_overlap(self):
        text = self.text().replace('witness n=3, m=2, epoch=700',
                                   'witness n=1, m=1, epoch=700')
        text = text.replace('@left*1000 ns  call batch', '@100 ns  call batch')
        text = text.replace('qubits: 2 total', 'qubits: 3 total')
        text = text.replace('max_parallel_gates: 1 total', 'max_parallel_gates: 2 total')
        start, end = text.index('spec wrapper:'), text.index('spec program:')
        wrapper = text[start:end].replace('gates: 1 total', 'gates: 2 total').replace(
            'ancilla_bandwidth: 1 qubits/us', 'ancilla_bandwidth: 2 qubits/us')
        text = text[:start] + wrapper + text[end:]
        machine = re.search(r'machine \{[^}]+\}', text)
        changed = machine[0].replace('ancilla_bandwidth: 1 qubits/us',
                                     'ancilla_bandwidth: 2 qubits/us')
        text = text[:machine.start()] + changed + text[machine.end():]
        self.assert_refused(text, 'CALL_OWNERSHIP')


if __name__ == '__main__':
    unittest.main()
