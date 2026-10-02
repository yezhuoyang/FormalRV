"""Hand-calculated source return horizons; empty calls deliberately emit no primitives."""
from pathlib import Path
import json
from ftq_vm.gadget_service_cases import MACHINE, LEAF, services
from scripts.program_sources import write_program

ROOT = Path(__file__).resolve().parents[1]
DEST = ROOT / 'FormalRV/Examples/CallCompletion'
EMPTY = f'''spec wait:
  resource {{ qubits: 0 total, runtime: 1000 ns, {services()} }}
gadget wait[data: 0, ancilla: 0, c: 0, syndrome: 0]() spans 1000 ns:
  skip
'''
CASES = {
    'empty_call': (EMPTY, '''program[data: 0, ancilla: 0, c: 0, syndrome: 0]:
  @500 ns  call wait()
''', 0, 0, 1500),
    'nested_empty': (EMPTY + f'''spec outer:
  resource {{ qubits: 0 total, runtime: 2000 ns, {services()} }}
gadget outer[data: 0, ancilla: 0, c: 0, syndrome: 0]() spans 2000 ns:
  @500 ns  call wait()
''', '''program[data: 0, ancilla: 0, c: 0, syndrome: 0]:
  @1000 ns  call outer()
''', 0, 0, 3000),
    'loop_empty': (EMPTY, '''program[data: 0, ancilla: 0, c: 0, syndrome: 0]:
  for 3 <= i < 7 every 1000 ns:
    @100 ns  call wait()
''', 0, 0, 4100),
    'parameter_span': (f'''spec wait:
  resource {{ qubits: 0 total, runtime: 2000 ns, {services()} }}
gadget wait[data: 0, ancilla: 0, c: 0, syndrome: 0](duration) spans duration ns:
  skip
''', '''program[data: 0, ancilla: 0, c: 0, syndrome: 0]:
  @200 ns  call wait(1500)
''', 0, 0, 1700),
    'late_return': (LEAF, '''program[data: 1, ancilla: 0, c: 0, syndrome: 0]:
  @500 ns  call pulse(0)
''', 1, 600, 1500),
}


def main():
    DEST.mkdir(parents=True, exist_ok=True)
    expected = {}
    for name, (gadgets, body, peak, finish, horizon) in CASES.items():
        text = MACHINE + gadgets + f'''spec program:
  resource {{ qubits: {peak} total, runtime: {horizon} ns }}
''' + body
        write_program(DEST / f'{name}.sysprog', text)
        expected[name] = dict(peak_qubits=peak, final_time_ns=finish, reserved_until_ns=horizon)
    (DEST / 'expected.json').write_text(json.dumps(expected, indent=2) + '\n', encoding='utf-8')


if __name__ == '__main__':
    main()
