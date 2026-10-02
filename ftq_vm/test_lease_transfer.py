import tempfile
import unittest
from pathlib import Path
from ftq_vm.lease_transfer_cases import CASES, DEST
from ftq_vm.sysprog import execute, parse_source, VMError
from scripts.program_sources import read_program

class LeaseTransferTests(unittest.TestCase):
    def test_hand_bounds(self):
        for name,c in CASES.items():
            with self.subTest(name=name):
                r=execute(parse_source(DEST/(name+'.sysprog')))
                self.assertEqual(tuple(r[k] for k in ('peak_qubits','reserved_peak_qubits',
                    'final_time_ns','reserved_until_ns')),
                    (c['peak'],c['peak'],c['finish'],c['finish']))

    def test_wrong_output_count(self):
        for name,c in CASES.items():
            if not c['returned']: continue
            with self.subTest(name=name),tempfile.TemporaryDirectory() as directory:
                text=read_program(DEST/(name+'.sysprog')).replace('\r\n', '\n')
                head,body=text.split('spec work:',1)
                body=body.replace('returned_ancilla_qubits: 1 total',
                                  'returned_ancilla_qubits: 0 total',1)
                path=Path(directory)/'wrong.sysprog'
                path.write_text(head+'spec work:'+body,encoding='utf-8')
                with self.assertRaises(VMError) as caught: execute(parse_source(path))
                self.assertEqual(caught.exception.info['code'],'GADGET_RETURN')

    def test_factory_workspace_release_required(self):
        with tempfile.TemporaryDirectory() as directory:
            text=read_program(DEST/'returned_magic.sysprog').replace('\r\n', '\n')
            line='  @6000 ns  release_ancilla  count=2  ancilla[base + 1:base + 2]\n'
            self.assertIn(line,text)
            path=Path(directory)/'leak.sysprog'
            path.write_text(text.replace(line,''),encoding='utf-8')
            with self.assertRaises(VMError) as caught: execute(parse_source(path))
            self.assertEqual(caught.exception.info['code'],'ANCILLA_LEAK')

    def test_output_not_usable_before_return(self):
        for name,c in CASES.items():
            if not c['returned']: continue
            with self.subTest(name=name),tempfile.TemporaryDirectory() as directory:
                text=read_program(DEST/(name+'.sysprog')).replace('\r\n', '\n')
                time=c['entry']+c['span'];output=c.get('output',0)
                before=f'@{time} ns  H  ancilla[{output}]'
                self.assertIn(before,text)
                path=Path(directory)/'early.sysprog'
                path.write_text(text.replace(before,f'@{time-1} ns  H  ancilla[{output}]'),
                                encoding='utf-8')
                with self.assertRaises(VMError) as caught: execute(parse_source(path))
                self.assertEqual(caught.exception.info['code'],'CALL_OWNERSHIP')

if __name__=='__main__': unittest.main()
