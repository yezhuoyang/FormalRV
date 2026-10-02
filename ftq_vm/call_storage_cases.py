"""Hand-calculated local qubit and returned-ownership cases."""
from pathlib import Path
import json
from ftq_vm.gadget_service_cases import ROOT, MACHINE, LEAF, services
from scripts.program_sources import write_program
DEST = ROOT / 'FormalRV/Examples/CallStorage'
PRODUCER = f'''spec prepare:
  resource {{ qubits: 1 total, runtime: 1000 ns, returned_ancilla_qubits: 1 total, {services(ancilla=1)} }}
gadget prepare[data: 0, ancilla: 1, c: 0, syndrome: 0](base) spans 1000 ns:
  @0 ns  request_ancilla  count=1  ancilla[base]
'''
FACTORY = f'''spec produceMagic:
  resource {{ qubits: 3 total, runtime: 6000 ns, returned_ancilla_qubits: 1 total, {services(1,1,1,1,1,1)} }}
gadget produceMagic[data: 0, ancilla: 3, c: 0, syndrome: 0](base) spans 6000 ns:
  @0 ns  request_ancilla  count=1  ancilla[base]
  @1000 ns  ancilla[base] request_magic  state=|T>  with ancilla[base + 1:base + 2]
  @6000 ns  release_ancilla  count=2  ancilla[base + 1:base + 2]
'''
PAIR = f'''spec pair:
  resource {{ qubits: 2 total, runtime: 1000 ns, {services(ancilla=2)} }}
gadget pair[data: 0, ancilla: 2, c: 0, syndrome: 0](base) spans 1000 ns:
  @0 ns  request_ancilla  count=2  ancilla[base:base + 1]
  @1000 ns  release_ancilla  count=2  ancilla[base:base + 1]
'''
CASES = {
 'returned_ancilla': (PRODUCER, '''program[data: 0, ancilla: 1, c: 0, syndrome: 0]:
  @0 ns  call prepare(0)
  @1000 ns  release_ancilla  count=1  ancilla[0]
''', 1, 1000, 1000, 'prepare', 1, 1),
 'returned_magic': (FACTORY, '''program[data: 0, ancilla: 3, c: 0, syndrome: 0]:
  @0 ns  call produceMagic(0)
  @6000 ns  release_ancilla  count=1  ancilla[0]
''', 3, 6000, 6000, 'produceMagic', 3, 1),
 'private_pair': (PAIR, '''program[data: 2, ancilla: 2, c: 0, syndrome: 0]:
  @0 ns  call pair(0)
''', 4, 1000, 1000, 'pair', 2, 0),
 'borrowed_data': (LEAF, '''program[data: 3, ancilla: 0, c: 0, syndrome: 0]:
  @0 ns  call pulse(0)
''', 3, 100, 1000, 'pulse', 1, 0),
 'nested_return': (PRODUCER + f'''spec outer:
  resource {{ qubits: 1 total, runtime: 1100 ns, {services(gates=1,ancilla=1)} }}
gadget outer[data: 0, ancilla: 1, c: 0, syndrome: 0](base) spans 1100 ns:
  @0 ns  call prepare(base)
  @1000 ns  H  ancilla[base]
  @1100 ns  release_ancilla  count=1  ancilla[base]
''', '''program[data: 0, ancilla: 1, c: 0, syndrome: 0]:
  @0 ns  call outer(0)
''', 1, 1100, 1100, 'outer', 1, 0),
}
def main():
    DEST.mkdir(parents=True,exist_ok=True)
    manifest={}
    for name,(gadgets,body,peak,finish,horizon,callee,local,returned) in CASES.items():
        source=MACHINE+gadgets+f'spec program:\n  resource {{ qubits: {peak} total, runtime: {horizon} ns }}\n'+body
        write_program(DEST/(name+'.sysprog'), source)
        manifest[name]=dict(peak_qubits=peak,final_time_ns=finish,reserved_until_ns=horizon,
            callee=callee,local_peak=local,returned_qubits=returned)
    (DEST/'expected.json').write_text(json.dumps(manifest,indent=2)+'\n',encoding='utf-8')
if __name__=='__main__': main()
