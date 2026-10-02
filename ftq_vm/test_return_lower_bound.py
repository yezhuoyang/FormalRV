"""Schedule-independent space floors from actual retained gadget outputs."""
from pathlib import Path
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, parse_source
from scripts.program_sources import read_program

EXAMPLE = Path(__file__).resolve().parents[1] / 'FormalRV/Examples/PublicGadgetInterface/parallel_returns.sysprog'


class ReturnLowerBoundTests(unittest.TestCase):
    def source(self):
        text = read_program(EXAMPLE).replace('\r\n', '\n')
        # One gadget allocates two outputs at different times, and never releases
        # either internally. A release-width heuristic alone sees no space floor.
        text = text.replace('spec prepareReturn:\n  resource { qubits: 1 total, runtime: 1000 ns,',
            'spec prepareReturn:\n  resource { qubits_min: 2 total, runtime_min: 1000 ns, qubits: 2 total, runtime: 2000 ns,')
        text = text.replace('returned_ancilla_qubits: 1 total', 'returned_ancilla_qubits: 2 total')
        text = text.replace('private: ancilla[base]; returns: ancilla[base]; private_qubits: 1 total',
            'private: ancilla[base:base+1]; returns: ancilla[base:base+1]; private_qubits: 2 total')
        text = text.replace('ancilla: 1, c: 0, syndrome: 0](base) spans 1000 ns:',
            'ancilla: 2, c: 0, syndrome: 0](base) spans 2000 ns:')
        text = text.replace('  @0 ns  request_ancilla  count=1  ancilla[base]',
            '  @0 ns  request_ancilla  count=1  ancilla[base]\n'
            '  @1000 ns  request_ancilla  count=1  ancilla[base+1]')
        text = text.split('program[data:', 1)[0] + '''program[data: 0, ancilla: 2, c: 0, syndrome: 0]:
  @0 ns  call prepareReturn(0)
  @2000 ns  release_ancilla  count=2  ancilla[0:1]
'''
        return text.replace('runtime: 1100 ns', 'runtime: 2000 ns')

    def run_text(self, text):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'returned.sysprog'
            path.write_text(text, encoding='utf-8')
            return execute(parse_source(path))

    def test_retained_outputs_supply_space_floor(self):
        result = self.run_text(self.source())
        self.assertEqual(result['peak_qubits'], 2)
        self.assertEqual(result['calls'][0]['returned_ancilla_qubits'], 2)

    def test_output_claim_does_not_create_lower_evidence(self):
        text = self.source().replace('qubits_min: 2 total', 'qubits_min: 3 total')
        with self.assertRaises(VMError) as caught:
            self.run_text(text)
        self.assertEqual(caught.exception.info['code'], 'LOWER_BOUND_UNSUPPORTED')

    def test_wrong_return_count_is_rejected(self):
        text = self.source().replace('returned_ancilla_qubits: 2 total',
                                    'returned_ancilla_qubits: 3 total')
        with self.assertRaises(VMError) as caught:
            self.run_text(text)
        self.assertEqual(caught.exception.info['code'], 'GADGET_RETURN')

    def test_releasing_output_removes_it_from_return_floor(self):
        text = self.source().replace('  @1000 ns  request_ancilla  count=1  ancilla[base+1]',
            '  @1000 ns  release_ancilla  count=1  ancilla[base]\n'
            '  @1000 ns  request_ancilla  count=1  ancilla[base+1]')
        text = text.replace('count=2  ancilla[0:1]', 'count=1  ancilla[1]')
        with self.assertRaises(VMError) as caught:
            self.run_text(text)
        self.assertEqual(caught.exception.info['code'], 'LOWER_BOUND_UNSUPPORTED')

    def test_observed_intermediate_peak_is_not_lower_evidence(self):
        text = self.source().replace('  @1000 ns  request_ancilla  count=1  ancilla[base+1]',
            '  @1000 ns  request_ancilla  count=1  ancilla[base+1]\n'
            '  @2000 ns  release_ancilla  count=1  ancilla[base]')
        text = text.replace('count=2  ancilla[0:1]', 'count=1  ancilla[1]')
        # This concrete trace reaches two live qubits, but the return boundary
        # proves only one and every individual release also proves only one.
        with self.assertRaises(VMError) as caught:
            self.run_text(text)
        self.assertEqual(caught.exception.info['code'], 'LOWER_BOUND_UNSUPPORTED')


if __name__ == '__main__':
    unittest.main()
