"""Universal table bounds apply only to closed optional operation regions."""
import itertools
from pathlib import Path
import tempfile
import unittest
from ftq_vm.symbolic import build,run
from ftq_vm.test_ocaml_symbolic import program


class BoundedTableInputs(unittest.TestCase):
    @classmethod
    def setUpClass(cls): cls.exe=build()

    def run_case(self,source,inputs):
        with tempfile.TemporaryDirectory() as directory:
            p=Path(directory)/'case.sysprog';v=Path(directory)/'case.inputs'
            p.write_text(source,encoding='utf-8');v.write_text(inputs,encoding='utf-8')
            return run(p,self.exe,inputs=v,validate_resources=True)

    def test_all_boolean_tables_are_bounded(self):
        source=program('  for 0 <= i < 5 every 1000 ns:\n'
                       '    for 0 <= guard < T[i] every 0 ns:\n'
                       '      @0 ns H data[i]\n',data=5,time=5000)
        bound,code=self.run_case(source,'T=bound[5,0,1]')
        self.assertEqual(code,0,bound)
        self.assertEqual(bound['universally_bounded_tables'],
            [dict(name='T',extent=5,lower_inclusive=0,upper_inclusive=1)])
        for cells in itertools.product((0,1),repeat=5):
            concrete,code=self.run_case(source,'T='+str(list(cells)))
            self.assertEqual(code,0,concrete)
            for key in ('runtime_upper_bound_ns','peak_qubits_upper_bound','dynamic_instruction_count'):
                self.assertGreaterEqual(bound[key],concrete[key])

    def test_rsa_width_values_and_huge_extents_are_lazy(self):
        source=program('  for 0 <= i < 5 every 1000 ns:\n'
                       '    for 0 <= guard < T[1000000000000+i]/2^2047%2 every 0 ns:\n'
                       '      @0 ns H data[i]\n',data=5,time=5000)
        report,code=self.run_case(source,f'T=bound[1000000000005,0,{2**2048-1}]')
        self.assertEqual(code,0,report)
        self.assertEqual(report['dynamic_instruction_count'],5)

    def test_exact_addresses_times_and_storage_cannot_be_invented(self):
        for body in ('  @0 ns H data[T[0]]\n','  @T[0] ns H data[0]\n',
                     '  for 0 <= i < 2 every T[0] ns:\n    @0 ns H data[0]\n'):
            report,code=self.run_case(program(body,data=2),'T=bound[1,0,1]')
            self.assertEqual(code,2,report)
            self.assertEqual(report['code'],'NONUNIFORM_LOOP',report)
        report,code=self.run_case(program('  skip\n',data='T[0]'),'T=bound[1,0,1]')
        self.assertEqual(code,2,report)

    def test_table_domain_and_malformed_bounds_refuse(self):
        source=program('  for 0 <= guard < T[5]%2 every 0 ns:\n    @0 ns H data[0]\n',data=1)
        for inputs in ('T=bound[5,0,1]','T=bound[0,0,1]','T=bound[6,2,1]',
                       'T=bound[6,0]','T=bound[6,-1,1]','T=bound[6,0,1]\nT=[1]'):
            report,code=self.run_case(source,inputs)
            self.assertEqual(code,2,report)

    def test_unbounded_repetition_and_resource_mutations_refuse(self):
        source=program('  for 0 <= guard < T[0] every 0 ns:\n    @0 ns H data[0]\n',data=1)
        report,code=self.run_case(source,'T=bound[1,0,2]')
        self.assertEqual(code,2,report)
        for broken in (source.replace('data[0]','data[1]'),
                       source.replace('max_parallel_gates: 2','max_parallel_gates: 0')):
            if broken==source: continue
            report,code=self.run_case(broken,'T=bound[1,0,1]')
            self.assertEqual(code,2,report)

    def test_optional_storage_return_is_not_admitted(self):
        source=program('  for 0 <= guard < T[0] every 0 ns:\n'
                       '    @0 ns request_ancilla count=1 ancilla[0]\n',ancilla=1)
        report,code=self.run_case(source,'T=bound[1,0,1]')
        self.assertEqual(code,2,report)
        self.assertEqual(report['code'],'GUARD_RETURNS_STORAGE',report)

    def test_optional_case_arm_storage_transfer_is_not_admitted(self):
        # An arm walked in place (one reachable arm, or every other arm a bare `skip`) that releases
        # the parent's ancilla: with T[0]=0 nothing releases it (ANCILLA_LEAK), so the bound refuses.
        parent='  @0 ns request_ancilla count=1 ancilla[0]\n'
        arm='    1:\n      @1500 ns release_ancilla count=1 ancilla[0]\n'
        after='  @2000 ns request_ancilla count=1 ancilla[1]\n  @4000 ns release_ancilla count=1 ancilla[1]\n'
        for arms in (arm, arm+'    0:\n      skip\n'):
            source=program(parent+'  case 1 - (1 - T[0]%2):\n'+arms+after,ancilla=2,peak=2,time=10000)
            report,code=self.run_case(source,'T=[0]')
            self.assertEqual((code,report['code']),(2,'ANCILLA_LEAK'),report)
            report,code=self.run_case(source,'T=[1]')
            self.assertEqual(code,0,report)
            report,code=self.run_case(source,'T=bound[1,0,1]')
            self.assertEqual((code,report['code']),(2,'CASE_RETURNS_STORAGE'),report)
        # an arm the selector's interval always takes may hand storage back: it is the only path
        source=program(parent+'  case T[0]:\n'+arm+after,ancilla=2,peak=2,time=10000)
        report,code=self.run_case(source,'T=bound[1,1,1]')
        self.assertEqual(code,0,report)


if __name__=='__main__': unittest.main()
