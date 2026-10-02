import unittest
import tempfile
from pathlib import Path
from ftq_vm.call_return_cases import CASES, DEST
from ftq_vm.sysprog import execute,parse_source,VMError
from scripts.program_sources import read_program

class CallReturnTests(unittest.TestCase):
 def test_both_return_orders(self):
  for name in CASES:
   with self.subTest(name=name):
    result=execute(parse_source(DEST/(name+'.sysprog')))
    self.assertEqual(tuple(result[k] for k in ('peak_qubits','reserved_peak_qubits',
        'final_time_ns','reserved_until_ns')),(3,4,3100,3100))

 def test_other_call_still_owns_its_data(self):
  for name,(_,_,_,_,_,remaining) in CASES.items():
   with self.subTest(name=name),tempfile.TemporaryDirectory() as directory:
    text=read_program(DEST/(name+'.sysprog')).replace('\r\n', '\n')
    before=f'@3000 ns  H  data[{remaining}]'
    self.assertIn(before,text)
    path=Path(directory)/'early.sysprog'
    path.write_text(text.replace(before,f'@2000 ns  H  data[{remaining}]'),encoding='utf-8')
    with self.assertRaises(VMError) as caught: execute(parse_source(path))
    self.assertEqual(caught.exception.info['code'],'CALL_OWNERSHIP')

if __name__=='__main__': unittest.main()
