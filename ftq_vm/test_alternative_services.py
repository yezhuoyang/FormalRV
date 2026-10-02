"""Independent full-call reservation audit of both concrete scheduling alternatives."""
from pathlib import Path
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, parse_source
from scripts.program_sources import read_program

ROOT = Path(__file__).resolve().parents[1] / 'FormalRV/Examples/IdleMaintenance'


def wrapped(fast):
    name = 'atomic_decode_scheduled.sysprog' if fast else 'atomic_decode.sysprog'
    text = read_program(ROOT / name).replace('\r\n', '\n')
    header, body = text.split('program[data: 4, ancilla: 0, c: 11, syndrome: 0]:')
    header = header.replace('runtime: 4000 ns', 'runtime: 6000 ns')
    return header + ("spec readBlock:\n"
        "  resource { qubits: 4 total, runtime: 6000 ns, gates: 0 total, factories: 0 total, "
        "decoders: 1 total, classical_data_bandwidth: 2 bits/us, "
        "qubit_routing_bandwidth: 0 qubits/us, ancilla_bandwidth: 0 qubits/us }\n"
        "gadget readBlock[data: 4, ancilla: 0, c: 11, syndrome: 0]() spans 6000 ns:") + body + (
        "\nprogram[data: 4, ancilla: 0, c: 11, syndrome: 0]:\n"
        "  @0 ns  call readBlock()\n")


class AlternativeServicesTests(unittest.TestCase):
    def evaluate(self, text):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / 'alternative.sysprog'
            path.write_text(text, encoding='utf-8')
            return execute(parse_source(path))

    def test_each_implementation_reserves_full_opaque_window(self):
        for fast, expected in ((False, 6000), (True, 4000)):
            with self.subTest(fast=fast):
                result = self.evaluate(wrapped(fast))
                self.assertEqual(result['final_time_ns'], expected)
                self.assertEqual(result['reserved_until_ns'], 6000)
                self.assertEqual(result['reserved_peak_qubits'], 4)

    def test_spare_physical_tail_cannot_be_reclaimed_from_caller(self):
        text = wrapped(True)
        text = text.replace('qubits: 4 total', 'qubits: 5 total', 2)
        text = text.replace('program[data: 4, ancilla: 0, c: 11',
                            'program[data: 5, ancilla: 0, c: 12')
        text += '  @4500 ns  measure  basis=Z  data[4]  -> c[11]\n'
        with self.assertRaises(VMError):
            self.evaluate(text)
        admitted = text.replace('classical_data_bandwidth: 2 bits/us',
                                'classical_data_bandwidth: 3 bits/us', 1)
        self.assertEqual(self.evaluate(admitted)['reserved_until_ns'], 6000)

    def test_spare_services_do_not_allow_shared_borrowed_data(self):
        text = wrapped(True)
        text = text.replace('decoders: 1 total', 'decoders: 2 total', 1)
        text = text.replace('classical_data_bandwidth: 2 bits/us',
                            'classical_data_bandwidth: 4 bits/us', 1)
        text += '  @0 ns  call readBlock()\n'
        with self.assertRaises(VMError):
            self.evaluate(text)


if __name__ == '__main__':
    unittest.main()
