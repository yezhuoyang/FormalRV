"""Preserve the saved compiled extraction gadgets and add a parametric batch caller."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
from scripts.program_sources import read_program


def render():
    source = read_program(HERE / 'round.sysprog').replace('\r\n', '\n')
    header, old_body = source.split('program[data: 729, ancilla: 728, c: 728, syndrome: 728]:', 1)
    assert old_body.strip() == ('@0 ns  call surfaceRound(0, 0, 0)\n'
        '  @353800 ns  syndrome[0:727] -> decode_syndrome  rounds=1')
    header = '\n'.join(line for line in header.splitlines()
        if not line.startswith(('resource {', '# resource scheduler:')))
    old_budget = 'qubits_min: 729 total, qubits: 1457 total, runtime_min: 351000 ns, runtime: 400000 ns'
    new_budget = ('qubits_min: 729 total, qubits: 1358 total, runtime_min: 351000*n ns, '
        'runtime: 353800*n+(728000*n+191)/192+12000 ns')
    assert header.count(old_budget) == 1
    header = header.replace(old_budget, new_budget)
    marker = '\ngadget surfaceRound['
    assert header.count(marker) == 1
    header = header.replace(marker, '\nparams  n\nwitness n=27\n' + marker, 1)
    return ('# Parametric caller fixture of the unchanged compiled GE2021 extraction gadgets.\n'
        '# Positive n; loops and calls remain in source.\n' + header.rstrip() + '\n\n'
        'program[data: 729, ancilla: 728*n, c: 728*n, syndrome: 728*n]:\n'
        '  for 0 <= i < n every 353800 ns:\n'
        '    @0 ns  call surfaceRound(0, 728*i, 728*i)\n'
        '  @353800*n ns  syndrome[0:728*n - 1] -> decode_syndrome  rounds=n  '
        'input_ns=(728000*n + 191)/192 ns\n')


if __name__ == '__main__':
    (HERE / 'repetition.sysprog').write_text(render(), encoding='utf-8')
