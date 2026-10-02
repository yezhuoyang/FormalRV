"""Hand-calculated staggered call returns, including a later-listed call returning first."""
import json
from ftq_vm.gadget_service_cases import ROOT, MACHINE, services
from scripts.program_sources import write_program
DEST=ROOT/'FormalRV/Examples/CallReturn'
CASES={
 'first_return': ('2000', 'q, base', 'mixed(0, 0)', 'mixed(1, 1)', 0, 1),
 'last_return': ('duration', 'q, base, duration', 'mixed(0, 0, 3000)',
                 'mixed(1, 1, 1000)', 1, 0),
}

def main():
 DEST.mkdir(parents=True,exist_ok=True)
 expected={}
 for name,(span,formals,left,right,returned,remaining) in CASES.items():
  text=MACHINE.replace('qubits: 8 total','qubits: 4 total',1)+f"""spec mixed:
  resource {{ qubits: 2 total, runtime: 3000 ns, {services(gates=1,ancilla=1)} }}
gadget mixed[data: 1, ancilla: 1, c: 0, syndrome: 0]({formals}) spans {span} ns:
  @0 ns  H  data[q]
  @0 ns  request_ancilla  count=1  ancilla[base]
  @1000 ns  release_ancilla  count=1  ancilla[base]
spec program:
  resource {{ qubits: 4 total, runtime: 3100 ns }}
program[data: 2, ancilla: 2, c: 0, syndrome: 0]:
  @0 ns  call {left}
  @1000 ns  call {right}
  @2000 ns  H  data[{returned}]
  @3000 ns  H  data[{remaining}]
"""
  write_program(DEST/(name+'.sysprog'), text)
  expected[name]=dict(peak_qubits=3,final_time_ns=3100,reserved_peak_qubits=4,
      reserved_until_ns=3100,returned_id=returned,remaining_id=remaining,
      demand_before=4,demand_after=3)
 (DEST/'expected.json').write_text(json.dumps(expected,indent=2)+'\n',encoding='utf-8')
if __name__=='__main__': main()
