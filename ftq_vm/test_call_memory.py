import tempfile
import unittest
from pathlib import Path
from ftq_vm.call_memory_cases import CASES, DEST
from ftq_vm.sysprog import VMError, execute, parse_source
from scripts.program_sources import read_program

class CallMemoryTests(unittest.TestCase):
    def test_hand_calculations(self):
        for name,(_,_,physical,reserved,finish,horizon) in CASES.items():
            with self.subTest(name=name):
                result=execute(parse_source(DEST/(name+'.sysprog')))
                self.assertEqual(tuple(result[k] for k in ('peak_qubits',
                    'reserved_peak_qubits','final_time_ns','reserved_until_ns')),
                    (physical,reserved,finish,horizon))

    def reject(self,name,before,after,code):
        text=read_program(DEST/(name+'.sysprog')).replace('\r\n', '\n')
        self.assertIn(before,text)
        with tempfile.TemporaryDirectory() as directory:
            path=Path(directory)/'control.sysprog'
            path.write_text(text.replace(before,after,1),encoding='utf-8')
            with self.assertRaises(VMError) as caught: execute(parse_source(path))
        self.assertEqual(caught.exception.info['code'],code,caught.exception.info)

    def test_machine_counts_full_call_memory(self):
        self.reject('overlap','machine { qubits: 4 total','machine { qubits: 2 total',
                    'CALL_QUBIT_CAPACITY')

    def test_program_counts_full_call_memory(self):
        self.reject('overlap','spec program:\n  resource { qubits: 4 total',
                    'spec program:\n  resource { qubits: 2 total','PROGRAM_MEMORY_BUDGET')

    def test_parent_counts_child_reservations(self):
        self.reject('nested','spec outer:\n  resource { qubits: 4 total',
                    'spec outer:\n  resource { qubits: 2 total','GADGET_MEMORY_BUDGET')

    def test_boundary_uses_return_not_internal_release(self):
        self.reject('touching','@2000 ns  call delayedPair(2)',
                    '@1999 ns  call delayedPair(2)','CALL_QUBIT_CAPACITY')

if __name__=='__main__': unittest.main()
