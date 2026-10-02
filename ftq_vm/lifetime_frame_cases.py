"""Caller allocations and historical peaks, calculated independently of the compiler."""
from pathlib import Path
import json
from ftq_vm.gadget_service_cases import MACHINE, LEAF, CASES as GADGETS
from scripts.program_sources import write_program

ROOT = Path(__file__).resolve().parents[1]
DEST = ROOT / 'FormalRV/Examples/LifetimeFraming'
PRIVATE = GADGETS['private_calls'][0]
FACTORY = GADGETS['factory'][0]
CASES = {
    'data_frame': (LEAF, '''program[data: 3, ancilla: 0, c: 0, syndrome: 0]:
  @0 ns  call pulse(2)
''', 3, 100, 1000, 1),
    'private_frame': (PRIVATE, '''program[data: 3, ancilla: 2, c: 0, syndrome: 0]:
  @0 ns  call preparePair(0)
  @1100 ns  H  data[0]
''', 5, 1200, 1200, 2),
    'factory_frame': (FACTORY, '''program[data: 2, ancilla: 3, c: 0, syndrome: 0]:
  @0 ns  call makeState(0)
''', 5, 6000, 6000, 3),
    'retained_frame': (PRIVATE, '''program[data: 0, ancilla: 4, c: 0, syndrome: 0]:
  @0 ns  request_ancilla  count=2  ancilla[0:1]
  @1000 ns  call preparePair(2)
  @2100 ns  release_ancilla  count=2  ancilla[0:1]
''', 4, 2100, 2100, 2),
    'history_frame': (PRIVATE, '''program[data: 0, ancilla: 7, c: 0, syndrome: 0]:
  @0 ns  request_ancilla  count=5  ancilla[2:6]
  @1000 ns  release_ancilla  count=5  ancilla[2:6]
  @1000 ns  call preparePair(0)
''', 5, 2100, 2100, 2),
}


def main():
    DEST.mkdir(parents=True, exist_ok=True)
    expected = {}
    for name, (gadgets, body, peak, finish, horizon, local_peak) in CASES.items():
        text = MACHINE + gadgets + f'''spec program:
  resource {{ qubits: {peak} total, runtime: {horizon} ns }}
''' + body
        write_program(DEST / f'{name}.sysprog', text)
        expected[name] = dict(peak_qubits=peak, final_time_ns=finish,
                              reserved_until_ns=horizon, local_peak_qubits=local_peak)
    (DEST / 'expected.json').write_text(json.dumps(expected, indent=2) + '\n', encoding='utf-8')


if __name__ == '__main__':
    main()
