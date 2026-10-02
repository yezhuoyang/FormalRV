"""A readable two-call control for preparation with independent register bases.

Only the wrapper's operands and the typed arguments to the unchanged extraction
helper move. Loops, counts, timestamps and helper implementations are retained.
This is an explicit source refactoring control, not production QEC compilation.
"""
from pathlib import Path
import re

from retained_control import source as retained_source

HERE = Path(__file__).resolve().parent
QBASE, SBASE = 'prep_abase', 'prep_sbase'
SPAN, CALLER_SPAN = 11396320, 11396360


def split_arguments(value):
    parts, depth, start = [], 0, 0
    for i, char in enumerate(value):
        if char == '(':
            depth += 1
        elif char == ')':
            depth -= 1
        elif char == ',' and depth == 0:
            parts.append(value[start:i].strip())
            start = i + 1
        assert depth >= 0
    assert depth == 0
    return parts + [value[start:].strip()]


def wrapper_body(body):
    assert QBASE not in body and SBASE not in body

    def site(match):
        reg, indices = match.groups()
        base = QBASE if reg == 'ancilla' else SBASE
        # Add after the entire original expression: natural subtraction must
        # not absorb the base when an expression uses saturation at zero.
        return reg + '[' + ':'.join(f'({index}) + {base}'
                                   for index in indices.split(':')) + ']'

    changed = re.sub(r'(ancilla|syndrome)\[([^\]]+)\]', site, body)

    def call(match):
        args = split_arguments(match[1])
        assert len(args) == 3
        return 'call surfaceRoundLogicalAncilla(' + ', '.join(
            f'({arg}) + {base}' for arg, base in zip(args, (QBASE, QBASE, SBASE))) + ')'

    changed, count = re.subn(r'call surfaceRoundLogicalAncilla\(([^\n]+)\)', call, changed)
    assert count == 1, 'expected one symbolic extraction call under nested loops'
    assert changed.count('for ') == body.count('for ')
    return changed


def source():
    original = retained_source()
    header, rest = original.split('spec prepareYReturn:\n')
    contract, body = rest.split('gadget prepareYReturn[data: 0, ancilla: 20385, '
                               'c: 19656, syndrome: 19656]() spans 11396320 ns:\n')
    body, _ = body.split('\nprogram[data: 0, ancilla: 20385, c: 19656, syndrome: 19656]:\n')
    contract = contract.replace('ancilla[0:20384]', f'ancilla[{QBASE}:{QBASE}+20384]')
    contract = contract.replace('ancilla[0:728]', f'ancilla[{QBASE}:{QBASE}+728]')
    contract = contract.replace('syndrome[0:19655]', f'syndrome[{SBASE}:{SBASE}+19655]')
    header = header.replace('runtime_min: 9743500 ns, runtime: 11396360 ns',
                            'runtime_min: 19487000 ns, runtime: 22792727 ns')
    return header + '''# Two separate invocations; each returned block is used and released.
# The implementation and extraction helpers are written once; loops remain symbolic.
spec prepareYReturn:
''' + contract + f'''gadget prepareYReturn[data: 0, ancilla: {QBASE}+20385, c: 19656, syndrome: {SBASE}+19656]({QBASE}, {SBASE}) spans 11396320 ns:
''' + wrapper_body(body) + '''
program[data: 0, ancilla: 50385, c: 19656, syndrome: 59656]:
  @7 ns  call prepareYReturn(17, 13)
  @11396327 ns  H  ancilla[17]
  @11396367 ns  release_ancilla  count=729  ancilla[17:745]
  @11396367 ns  call prepareYReturn(30000, 40000)
  @22792687 ns  H  ancilla[30000]
  @22792727 ns  release_ancilla  count=729  ancilla[30000:30728]
'''


if __name__ == '__main__':
    (HERE / 'relocated.sysprog').write_text(source(), encoding='utf-8')
