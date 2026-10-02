"""Hand calculations for full-call private memory, independent of primitive idle gaps."""
import json
from ftq_vm.gadget_service_cases import ROOT, MACHINE, LEAF, services
from scripts.program_sources import write_program
DEST = ROOT / 'FormalRV/Examples/CallMemory'
PAIR = f"""spec delayedPair:
  resource {{ qubits: 2 total, runtime: 2000 ns, {services(ancilla=2)} }}
gadget delayedPair[data: 0, ancilla: 2, c: 0, syndrome: 0](base) spans 2000 ns:
  @0 ns  request_ancilla  count=2  ancilla[base:base + 1]
  @1000 ns  release_ancilla  count=2  ancilla[base:base + 1]
"""
OUTER = PAIR + f"""spec outer:
  resource {{ qubits: 4 total, runtime: 3000 ns, {services(ancilla=4)} }}
gadget outer[data: 0, ancilla: 4, c: 0, syndrome: 0]() spans 3000 ns:
  @0 ns  call delayedPair(0)
  @1000 ns  call delayedPair(2)
"""
# Values: gadgets, body, physical peak, reservation peak, primitive finish, return horizon.
CASES = {
 'borrowed_private': (f"""spec mixed:
  resource {{ qubits: 2 total, runtime: 2000 ns, {services(gates=1,ancilla=1)} }}
gadget mixed[data: 1, ancilla: 1, c: 0, syndrome: 0](q, base) spans 2000 ns:
  @0 ns  H  data[q]
  @0 ns  request_ancilla  count=1  ancilla[base]
  @1000 ns  release_ancilla  count=1  ancilla[base]
""", """program[data: 2, ancilla: 2, c: 0, syndrome: 0]:
  @0 ns  call mixed(0, 0)
  @1000 ns  call mixed(1, 1)
""", 3, 4, 2000, 3000),
 'overlap': (PAIR, """program[data: 0, ancilla: 4, c: 0, syndrome: 0]:
  @0 ns  call delayedPair(0)
  @1000 ns  call delayedPair(2)
""", 2, 4, 2000, 3000),
 'touching': (PAIR, """program[data: 0, ancilla: 4, c: 0, syndrome: 0]:
  @0 ns  call delayedPair(0)
  @2000 ns  call delayedPair(2)
""", 2, 2, 3000, 4000),
 'reverse_touching': (PAIR, """program[data: 0, ancilla: 4, c: 0, syndrome: 0]:
  @2000 ns  call delayedPair(2)
  @0 ns  call delayedPair(0)
""", 2, 2, 3000, 4000),
 'outside': (PAIR, """program[data: 1, ancilla: 5, c: 0, syndrome: 0]:
  @0 ns  request_ancilla  count=1  ancilla[4]
  @1000 ns  call delayedPair(0)
  @2000 ns  call delayedPair(2)
  @4000 ns  release_ancilla  count=1  ancilla[4]
""", 4, 6, 4000, 4000),
 'borrowed': (LEAF, """program[data: 2, ancilla: 0, c: 0, syndrome: 0]:
  @0 ns  call pulse(0)
  @500 ns  call pulse(1)
""", 2, 2, 600, 1500),
 'nested': (OUTER, """program[data: 0, ancilla: 4, c: 0, syndrome: 0]:
  @0 ns  call outer()
""", 2, 4, 2000, 3000),
 'loop': (PAIR, """program[data: 0, ancilla: 6, c: 0, syndrome: 0]:
  for 0 <= i < 3 every 1000 ns:
    @0 ns  call delayedPair(2*i)
""", 2, 4, 3000, 4000),
}
# Same independent calls, with reverse source order at the shared 1000 ns boundary.
_mixed = CASES['borrowed_private']
CASES['borrowed_private_reverse'] = (_mixed[0], _mixed[1].replace(
    '  @0 ns  call mixed(0, 0)\n  @1000 ns  call mixed(1, 1)',
    '  @1000 ns  call mixed(1, 1)\n  @0 ns  call mixed(0, 0)'), 4, 4, 2000, 3000)


def main():
    DEST.mkdir(parents=True, exist_ok=True)
    expected = {}
    for name,(gadgets,body,physical,reserved,finish,horizon) in CASES.items():
        machine = MACHINE.replace('qubits: 8 total', f'qubits: {reserved} total', 1)
        text = machine + gadgets + f"spec program:\n  resource {{ qubits: {reserved} total, runtime: {horizon} ns }}\n" + body
        write_program(DEST/(name+'.sysprog'), text)
        expected[name] = dict(peak_qubits=physical, reserved_peak_qubits=reserved,
            final_time_ns=finish, reserved_until_ns=horizon)
    (DEST/'expected.json').write_text(json.dumps(expected,indent=2)+'\n',encoding='utf-8')
if __name__ == '__main__': main()
