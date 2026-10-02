"""Hand calculations for concurrent gadget ownership; independent of compiler scheduling."""
from pathlib import Path
import json
from ftq_vm.gadget_service_cases import MACHINE, LEAF, CASES as GADGETS
from scripts.program_sources import write_program

ROOT = Path(__file__).resolve().parents[1]
DEST = ROOT / 'FormalRV/Examples/LifetimeInterleaving'
PRIVATE = GADGETS['private_calls'][0]
FACTORY = GADGETS['factory'][0]
CASES = {
    'private_parallel': (PRIVATE, 0, 4, 'preparePair(0)', 0, 'preparePair(2)', 0,
                         4, 1100, 1100, [2, 2]),
    'private_staggered': (PRIVATE, 0, 4, 'preparePair(0)', 0, 'preparePair(2)', 500,
                          4, 1600, 1600, [2, 2]),
    'factory_parallel': (FACTORY, 0, 6, 'makeState(0)', 0, 'makeState(3)', 0,
                         6, 6000, 6000, [3, 3]),
    'factory_private': (FACTORY + PRIVATE, 0, 5, 'makeState(0)', 0, 'preparePair(3)', 1500,
                        5, 6000, 6000, [3, 2]),
    'borrowed_parallel': (LEAF, 2, 0, 'pulse(1)', 0, 'pulse(0)', 500,
                          2, 600, 1500, [1, 1]),
}


def main():
    DEST.mkdir(parents=True, exist_ok=True)
    expected = {}
    for name, row in CASES.items():
        gadgets, data, anc, left, start, right, second, peak, finish, horizon, local = row
        source = MACHINE + gadgets + f'''spec program:
  resource {{ qubits: {peak} total, runtime: {horizon} ns }}
program[data: {data}, ancilla: {anc}, c: 0, syndrome: 0]:
  @{start} ns  call {left}
  @{second} ns  call {right}
'''
        write_program(DEST / f'{name}.sysprog', source)
        expected[name] = dict(peak_qubits=peak, final_time_ns=finish,
                              reserved_until_ns=horizon, local_peaks=local)
    (DEST / 'expected.json').write_text(json.dumps(expected, indent=2) + '\n', encoding='utf-8')


if __name__ == '__main__':
    main()
