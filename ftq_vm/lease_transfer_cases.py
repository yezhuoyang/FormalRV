"""Hand-calculated private output transfers with reordered and previously used inputs."""
import json
from ftq_vm.gadget_service_cases import ROOT, MACHINE, services
from scripts.program_sources import write_program
DEST = ROOT/'FormalRV/Examples/LeaseTransfer'
CASES = {
 'reversed_inputs': dict(data=2, anc=1, entry=200, span=1000, local=3, peak=3, finish=1300,
                        prefix=2, returned=0, reverse=True),
 'returned_ancilla': dict(data=1, anc=1, entry=100, span=1000, local=2, peak=2, finish=1200,
                         prefix=1, returned=1),
 'returned_magic': dict(data=1, anc=3, entry=100, span=6000, local=4, peak=4, finish=6200,
                       prefix=1, returned=1, magic=True),
 'historical_peak': dict(data=1, anc=6, entry=1100, span=1000, local=2, peak=6, finish=2200,
                        prefix=3, returned=1, history=True),
 'private_prefix': dict(data=2, anc=2, entry=200, span=1000, local=4, peak=4, finish=1300,
                       prefix=2, returned=1, reverse=True, pair=True, output=1),
 'nested_transfer': dict(data=1, anc=1, entry=100, span=1100, local=2, peak=2, finish=1300,
                        prefix=1, returned=1, nested=True),
}

def main():
 DEST.mkdir(parents=True, exist_ok=True)
 expected={}
 for name,c in CASES.items():
  data,anc,entry,span=c['data'],c['anc'],c['entry'],c['span']
  prior='  @0 ns  H  data[0]\n'
  if data==2: prior+='  @100 ns  H  data[1]\n'
  if c.get('history'):
   prior=('  @0 ns  request_ancilla  count=5  ancilla[1:5]\n'
          '  @1000 ns  release_ancilla  count=5  ancilla[1:5]\n'
          '  @1000 ns  H  data[0]\n')
  body='  @0 ns  H  data[q + 1]\n' if c.get('reverse') else '  @0 ns  H  data[q]\n'
  body+=('  @0 ns  request_ancilla  count=2  ancilla[base:base + 1]\n' if c.get('pair')
         else '  @0 ns  request_ancilla  count=1  ancilla[base]\n')
  if c.get('reverse'): body+='  @500 ns  H  data[q]\n'
  if c.get('magic'):
   body+=('  @1000 ns  ancilla[base] request_magic  state=|T>  with ancilla[base + 1:base + 2]\n'
          '  @6000 ns  release_ancilla  count=2  ancilla[base + 1:base + 2]\n')
  elif c.get('pair') or c['returned']==0:
   body+='  @1000 ns  release_ancilla  count=1  ancilla[base]\n'
  profile=services(gates=1, ancilla=2 if c.get('pair') else 1,
      factories=int(c.get('magic',False)),decoders=int(c.get('magic',False)),
      classical=int(c.get('magic',False)),routing=int(c.get('magic',False)))
  helpers=''
  if c.get('nested'):
   helpers=f"""spec leaf:
  resource {{ qubits: 2 total, runtime: 1000 ns, returned_ancilla_qubits: 1 total, {services(gates=1,ancilla=1)} }}
gadget leaf[data: 1, ancilla: 1, c: 0, syndrome: 0](q, base) spans 1000 ns:
  @0 ns  H  data[q]
  @0 ns  request_ancilla  count=1  ancilla[base]
"""
   body='  @0 ns  call leaf(q, base)\n  @1000 ns  H  ancilla[base]\n'
  call_end=entry+span
  caller=''
  if c['returned']:
   output=c.get('output',0)
   caller=f'  @{call_end} ns  H  ancilla[{output}]\n  @{call_end+100} ns  release_ancilla  count=1  ancilla[{output}]\n'
  else:
   caller=''.join(f'  @{call_end} ns  H  data[{q}]\n' for q in range(data))
  text=MACHINE.replace('qubits: 8 total',f"qubits: {c['peak']} total",1)+helpers+f"""spec work:
  resource {{ qubits: {c['local']} total, runtime: {span} ns, returned_ancilla_qubits: {c['returned']} total, {profile} }}
gadget work[data: {data}, ancilla: {3 if c.get('magic') else 2 if c.get('pair') else 1}, c: 0, syndrome: 0](q, base) spans {span} ns:
{body}spec program:
  resource {{ qubits: {c['peak']} total, runtime: {c['finish']} ns }}
program[data: {data}, ancilla: {anc}, c: 0, syndrome: 0]:
{prior}  @{entry} ns  call work(0, 0)
{caller}"""
  write_program(DEST/(name+'.sysprog'), text)
  expected[name]=dict(peak_qubits=c['peak'],final_time_ns=c['finish'],
      reserved_peak_qubits=c['peak'],reserved_until_ns=c['finish'],local_peak=c['local'],
      returned_qubits=c['returned'],entry_ns=entry,prefix_ops=c['prefix'])
 (DEST/'expected.json').write_text(json.dumps(expected,indent=2)+'\n',encoding='utf-8')
if __name__=='__main__': main()
