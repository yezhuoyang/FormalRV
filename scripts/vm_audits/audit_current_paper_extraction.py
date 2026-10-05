"""Independent checks of the current compiler's paper extraction templates.

The borrowed-block harness is a system-level test, not a QEC program transcription.
Its complete helpers are copied from actual R2 output. Contracts are hand-calculated.
"""
from pathlib import Path
import hashlib
import json
import re
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from scripts.vm_audits.audit_paper_local_frames import run_text
from ftq_vm.sysprog import VMError
from scripts.program_sources import read_program_bytes, write_program

EXAMPLES = ROOT / 'FormalRV/Examples/PaperExtraction'


def stage_text(path):
    """`path.read_text(encoding='utf-8')` of a program stage that may be a folder (program_sources.py)."""
    return read_program_bytes(path).decode('utf-8').replace('\r\n', '\n').replace('\r', '\n')


def borrowed_harness(text):
    prefix = text[:text.index('program[')]
    prefix = prefix.replace('runtime: 41400 ns', 'runtime: 41650 ns')
    return (prefix + '''program[data: 0, ancilla: 25, c: 0, syndrome: 16]:
  @0 ns  request_ancilla  count=9  ancilla[0:8]
  @250 ns  call surfaceRoundLogicalAncilla(0, 9, 0)
  @15950 ns  call surfaceRoundLogicalAncilla(0, 17, 8)
  @31650 ns  syndrome[0:15] -> decode_syndrome  rounds=2
  @41650 ns  release_ancilla  count=9  ancilla[0:8]
''')


def machine_field(text, field, value):
    """Change hardware supply only, preserving local resource claims and instruction times."""
    return re.sub(r'(machine \{[^\n]*?\b' + re.escape(field) + r': )\d+',
                  lambda match: match[1] + str(value), text, count=1)


def inspect():
    one = stage_text(EXAMPLES / 'one.sysprog')
    two = stage_text(EXAMPLES / 'two.sysprog')
    borrowed = borrowed_harness(two)
    cases = []
    positive = [('one', one, (10, 25700)), ('two', two, (10, 41400)),
                ('borrowed', borrowed, (10, 41650))]
    for name, finish in [('one', 44820), ('two', 72640)]:
        text = stage_text(EXAMPLES / 'Slow' / f'{name}.sysprog')
        positive.append((f'slow_{name}', text, (10, finish)))
    for name, finish in [('one', 25750), ('two', 41500)]:
        text = stage_text(EXAMPLES / 'Signed' / f'{name}.sysprog')
        positive.append((f'signed_{name}', text, (10, finish)))
    for name, text, expected in positive:
        result = run_text(text)
        observed = result['peak_qubits'], result['final_time_ns']
        assert observed == expected, (name, observed, expected)
        cases.append(dict(case=name, status='PASS', peak_qubits=observed[0],
                          final_time_ns=observed[1], sha256=hashlib.sha256(text.encode()).hexdigest()))
    # Hand-derived thresholds: one ancilla / 250ns = 4/us, five routed qubits / 1000ns,
    # one measured bit / 550ns rounded up = 2/us; one gate and decoder at a time.
    for field, value in [('qubits', 9), ('max_parallel_gates', 0), ('decoders', 0),
                         ('ancilla_bandwidth', 3), ('qubit_routing_bandwidth', 4),
                         ('classical_data_bandwidth', 1)]:
        try:
            run_text(machine_field(one, field, value))
        except VMError as error:
            cases.append(dict(case=f'reduced_{field}', status='REFUSED', error=error.info))
        else:
            raise AssertionError(f'{field}: under-capacity machine accepted')
    for name, text in [
        ('reused_private_frame', two.replace('surfaceRound(0, 8, 8)', 'surfaceRound(0, 0, 8)')),
        ('private_borrowed_alias', borrowed.replace(
            'surfaceRoundLogicalAncilla(0, 9, 0)', 'surfaceRoundLogicalAncilla(0, 0, 0)')),
        ('premature_decoder', one.replace('@15700 ns  syndrome[0:7]',
                                         '@15699 ns  syndrome[0:7]')),
    ]:
        try:
            run_text(text)
        except VMError as error:
            cases.append(dict(case=name, status='REFUSED', error=error.info))
        else:
            raise AssertionError(f'{name}: invalid program accepted')
    return borrowed, {'scope': 'local extraction only; no complete paper resource theorem',
                      'cases': cases}


if __name__ == '__main__':
    borrowed, report = inspect()
    write_program(EXAMPLES / 'borrowed.sysprog', borrowed, newline='\n')
    (EXAMPLES / 'VM_AUDIT.json').write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    print(json.dumps(report, indent=2))
