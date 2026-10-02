"""Expose the saved preparation prefix as a returning gadget, without expanding loops.

This is a source refactoring control, not a new QEC compiler output. Lean separately
checks the parsed gadget body against the exact saved compiler prefix.
"""
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
from scripts.program_sources import read_program


def source():
    text = read_program(HERE / 'input.sysprog').replace('\r\n', '\n')
    header, body = text.split('program[data: 0, ancilla: 20385, c: 19656, syndrome: 19656]:\n')
    marker = '  for 0 <= rv_release_present < 1 every 0 ns:\n'
    preparation, release = body.rsplit(marker, 1)
    assert release.strip() == '@11396320 ns  release_ancilla  count=729  ancilla[0:728]'
    # The original diagnostic instruction counts describe the compiler output;
    # this wrapper adds one caller gate and a call boundary, so omit those counts.
    header = '\n'.join(line for line in header.splitlines()
                       if not line.startswith('resource {')) + '\n'
    header, count = re.subn(r'(spec program:\n)  resource \{[^\n]+\}',
        r'\g<1>  resource { qubits_min: 729 total, qubits: 1358 total, '
        r'runtime_min: 9743500 ns, runtime: 11396360 ns }', header)
    assert count == 1
    return header + '''# Ownership transfer: the caller receives a prepared 729-qubit block.
# Private identities are SSA names; private_qubits is the simultaneous reservation.
spec prepareYReturn:
  resource { qubits_min: 729 total, qubits: 1358 total, runtime_min: 9743500 ns, runtime: 11396320 ns, gates: 96 total, factories: 0 total, decoders: 12 total, classical_data_bandwidth: 192 bits/us, qubit_routing_bandwidth: 12 qubits/us, ancilla_bandwidth: 20 qubits/us, returned_ancilla_qubits: 729 total }
  resource_interface { borrows: none; private: ancilla[0:20384]; returns: ancilla[0:728]; private_qubits: 1358 total; reads: none; controls: none; writes: syndrome[0:19655]; pending: none; decodes: syndrome[0:19655]; routing: local }
gadget prepareYReturn[data: 0, ancilla: 20385, c: 19656, syndrome: 19656]() spans 11396320 ns:
''' + preparation + '''
program[data: 0, ancilla: 20385, c: 19656, syndrome: 19656]:
  @0 ns  call prepareYReturn()
  @11396320 ns  H  ancilla[0]
  @11396360 ns  release_ancilla  count=729  ancilla[0:728]
'''


if __name__ == '__main__':
    (HERE / 'retained.sysprog').write_text(source(), encoding='utf-8')
