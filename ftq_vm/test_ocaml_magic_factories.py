"""OCaml resource VM: the factory contract follows the requested magic state.

`state=|T>` uses spec factory; `state=|CCZ>` uses spec factory_ccz when the listing declares one
(otherwise spec factory); `state=|AutoCCZ>` uses spec factory_autoccz and has no fallback.
The two CCZ contracts below differ only in their decoder reservation, which identifies the
contract the evaluator charged.
"""
from pathlib import Path
import tempfile
import unittest

from ftq_vm.symbolic import build, run
from ftq_vm.test_ocaml_symbolic import program

CCZ = ('spec factory_ccz:\n  resource { output_qubits: 3 total, workspace_qubits: 4 total, latency: 5000 ns, '
       'gates: 1 total, decoders: 1 total, classical_data_bandwidth: 1 bits/us, qubit_routing_bandwidth: 1 qubits/us }\n')
AUTO = CCZ.replace('factory_ccz', 'factory_autoccz').replace('decoders: 1 total', 'decoders: 2 total')


def request(state):
    return ('  @0 ns request_ancilla count=3 ancilla[0:2]\n'
            f'  @1000 ns ancilla[0:2] request_magic state=|{state}> with ancilla[3:6]\n'
            '  @8000 ns release_ancilla count=7 ancilla[0:6]\n')


class MagicFactoryTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.exe = build()

    def audit(self, text):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / 'case.sysprog'
            path.write_text(text, encoding='utf-8')
            return run(path, self.exe, validate_resources=True)[0]

    def test_autoccz_uses_its_own_contract(self):
        result = self.audit(program(request('AutoCCZ'), ancilla=7, gadgets=CCZ + AUTO))
        self.assertEqual(result['status'], 'RESOURCE_VALIDATED', result)
        self.assertEqual(result['service_reservations']['decoders'], 2)

    def test_autoccz_without_its_contract_is_refused(self):
        result = self.audit(program(request('AutoCCZ'), ancilla=7, gadgets=CCZ))
        self.assertEqual(result['code'], 'FACTORY_SPEC', result)

    def test_ccz_uses_factory_ccz_when_declared(self):
        result = self.audit(program(request('CCZ'), ancilla=7, gadgets=CCZ + AUTO))
        self.assertEqual(result['status'], 'RESOURCE_VALIDATED', result)
        self.assertEqual(result['service_reservations']['decoders'], 1)

    def test_ccz_without_factory_ccz_uses_the_t_factory(self):
        # spec factory delivers one qubit, so a three-qubit CCZ output does not fit it.
        result = self.audit(program(request('CCZ'), ancilla=7))
        self.assertEqual(result['code'], 'FACTORY_OUTPUT', result)

    def test_unknown_state_is_refused(self):
        result = self.audit(program(request('Toffoli'), ancilla=7, gadgets=CCZ + AUTO))
        self.assertEqual(result['code'], 'MAGIC_STATE', result)


if __name__ == '__main__':
    unittest.main()
