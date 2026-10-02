import tempfile
import unittest
from pathlib import Path
from ftq_vm.call_storage_cases import CASES, DEST
from ftq_vm.sysprog import VMError, execute, parse_source
from scripts.program_sources import read_program

class CallStorageTests(unittest.TestCase):
    def test_five_hand_calculations(self):
        for name,(_,_,peak,finish,horizon,callee,local,returned) in CASES.items():
            with self.subTest(name=name):
                result=execute(parse_source(DEST/(name+'.sysprog')))
                self.assertEqual((result['peak_qubits'],result['final_time_ns'],
                                  result['reserved_until_ns']), (peak,finish,horizon))
                call=next(call for call in result['calls'] if call['name']==callee)
                self.assertEqual(call['peak_qubits'],local)
                self.assertEqual(call['returned_ancilla_qubits'],returned)

    def reject(self,name,before,after,code,extra=()):
        text=read_program(DEST/(name+'.sysprog')).replace('\r\n', '\n')
        for old,new in [(before,after),*extra]:
            self.assertIn(old,text)
            text=text.replace(old,new,1)
        with tempfile.TemporaryDirectory() as directory:
            path=Path(directory)/'control.sysprog'
            path.write_text(text,encoding='utf-8')
            with self.assertRaises(VMError) as caught: execute(parse_source(path))
        self.assertEqual(caught.exception.info['code'],code,caught.exception.info)

    def test_local_qubit_budget_counts_factory_workspace(self):
        self.reject('returned_magic','spec produceMagic:\n  resource { qubits: 3 total',
                    'spec produceMagic:\n  resource { qubits: 1 total','GADGET_BUDGET')

    def test_private_qubit_budget_excludes_foreign_data(self):
        self.reject('private_pair','spec pair:\n  resource { qubits: 2 total',
                    'spec pair:\n  resource { qubits: 1 total','GADGET_BUDGET')

    def test_missing_return_transfer_is_not_free(self):
        self.reject('returned_ancilla',', returned_ancilla_qubits: 1 total','','GADGET_RETURN')

    def test_returned_count_is_exact(self):
        self.reject('returned_ancilla','returned_ancilla_qubits: 1 total',
                    'returned_ancilla_qubits: 2 total','GADGET_RETURN')

    def test_caller_cannot_hide_unreleased_factory_workspace(self):
        self.reject('returned_magic',
            '@6000 ns  release_ancilla  count=2  ancilla[base + 1:base + 2]',
            'skip','GADGET_RETURN',extra=[
                ('@6000 ns  release_ancilla  count=1  ancilla[0]',
                 '@6000 ns  release_ancilla  count=3  ancilla[0:2]')])

    def test_borrowed_release_and_reallocation_are_forbidden(self):
        for name in ['borrowed_release','borrowed_reallocation']:
            with self.subTest(name=name), self.assertRaises(VMError) as caught:
                execute(parse_source(DEST/'controls'/(name+'.sysprog')))
            self.assertEqual(caught.exception.info['code'],
                             'SSA_REALLOCATION' if name == 'borrowed_reallocation' else 'GADGET_BORROW')

    def test_private_return_cannot_be_used_before_call_return(self):
        self.reject('returned_ancilla','spans 1000 ns:','spans 2000 ns:',
            'CALL_OWNERSHIP',extra=[('runtime: 1000 ns','runtime: 2000 ns'),
                                  ('spec program:\n  resource { qubits: 1 total, runtime: 1000 ns',
                                   'spec program:\n  resource { qubits: 1 total, runtime: 2000 ns')])

if __name__=='__main__': unittest.main()
