"""Hand-derived call entry cases with nonzero input readiness and historical peaks."""
import json
from ftq_vm.gadget_service_cases import ROOT, MACHINE, services
from scripts.program_sources import write_program
DEST = ROOT / 'FormalRV/Examples/CallReadiness'
CASES = {
    'zero_entry': (1, 1, 0, 2, 1100, 0, ''),
    'after_gate': (1, 1, 100, 2, 1200, 1, '  @0 ns  H  data[0]\n'),
    'different_ready': (2, 1, 200, 3, 1300, 2,
                        '  @0 ns  H  data[0]\n  @100 ns  H  data[1]\n'),
    'history_peak': (1, 4, 1100, 4, 2200, 3,
                    '  @0 ns  request_ancilla  count=3  ancilla[1:3]\n'
                    '  @1000 ns  release_ancilla  count=3  ancilla[1:3]\n'
                    '  @1000 ns  H  data[0]\n'),
    'two_calls': (2, 2, 100, 4, 1200, 2,
                  '  @0 ns  H  data[0]\n  @0 ns  H  data[1]\n'),
}

def main():
    DEST.mkdir(parents=True, exist_ok=True)
    expected = {}
    for name, (data, anc, entry, peak, finish, prefix, prior) in CASES.items():
        width = 2 if name == 'different_ready' else 1
        second_gate = '  @0 ns  H  data[q + 1]\n' if width == 2 else ''
        calls = f'  @{entry} ns  call work(0, 0)\n'
        if name == 'two_calls': calls += f'  @{entry} ns  call work(1, 1)\n'
        caller = ''.join(f'  @{entry+1000} ns  H  data[{q}]\n' for q in range(data))
        text = MACHINE.replace('qubits: 8 total', f'qubits: {peak} total', 1) + f"""spec work:
  resource {{ qubits: {width+1} total, runtime: 1000 ns, {services(gates=width, ancilla=1)} }}
gadget work[data: {width}, ancilla: 1, c: 0, syndrome: 0](q, base) spans 1000 ns:
  @0 ns  H  data[q]
{second_gate}  @0 ns  request_ancilla  count=1  ancilla[base]
  @1000 ns  release_ancilla  count=1  ancilla[base]
spec program:
  resource {{ qubits: {peak} total, runtime: {finish} ns }}
program[data: {data}, ancilla: {anc}, c: 0, syndrome: 0]:
{prior}{calls}{caller}"""
        write_program(DEST / (name + '.sysprog'), text)
        expected[name] = dict(peak_qubits=peak, final_time_ns=finish,
            reserved_peak_qubits=peak, reserved_until_ns=finish, entry_ns=entry,
            prefix_ops=prefix, local_peak=width+1)
    (DEST/'expected.json').write_text(json.dumps(expected, indent=2)+'\n', encoding='utf-8')
if __name__ == '__main__': main()
