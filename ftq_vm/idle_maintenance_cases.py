"""Explicit maintenance of the [[4,2,2]] code's XXXX and ZZZZ checks.

The expected costs below are hand calculations, not outputs of either verifier.
This is a resource/protocol test, not a claim about logical error probability.
"""
from pathlib import Path
import json
from scripts.program_sources import write_program

ROOT = Path(__file__).resolve().parents[1]
DEST = ROOT / 'FormalRV/Examples/IdleMaintenance'
CASES = [('one_round', 1, 1, 5, 11700), ('three_rounds', 3, 1, 5, 35100),
         ('parallel_nested', 2, 2, 10, 23400), ('staggered_nested', 2, 2, 10, 25400)]


def source(rounds, blocks, peak, finish, stagger=0):
    width, slots = 4 * blocks, 2 * rounds * blocks
    text = f'''# Declared maintained code: [[4,2,2]], stabilizers +XXXX and +ZZZZ.
# X check: 1000 + 100 + 1000 + 4*200 + 1000 + 2000 = 5900 ns.
# Z check: 1000 + 1000 + 4*200 + 1000 + 2000 = 5800 ns.
# schedule d=2 react=2000 factories=1
# holds gate1q=100 gate2q=200 measure=1000 transit=1000 request_ancilla=1000 request_magic=5000 decode_syndrome=2000 pauli_frame_update=50
machine {{ qubits: {peak} total, factories: 1 total, max_parallel_gates: {blocks} total, decoders: {blocks} total, classical_data_bandwidth: {blocks} bits/us, qubit_routing_bandwidth: {5*blocks} qubits/us, ancilla_bandwidth: {blocks} qubits/us, gate1q_ns: 100 ns, gate2q_ns: 200 ns, measure_ns: 1000 ns, reset_ns: 1000 ns, route_latency_ns: 1000 ns, decoder_latency_ns: 2000 ns, magic_state_latency_ns: 5000 ns, pauli_frame_update_ns: 50 ns }}
spec factory:
  resource {{ output_qubits: 1 total, workspace_qubits: 2 total, latency: 5000 ns, gates: 1 total, decoders: 1 total, classical_data_bandwidth: 1 bits/us, qubit_routing_bandwidth: 1 qubits/us }}
'''
    def gadget(name, span, body):
        return f'''spec {name}:
  resource {{ qubits: 5 total, runtime: {span} ns, gates: 1 total, factories: 0 total, decoders: 1 total, classical_data_bandwidth: 1 bits/us, qubit_routing_bandwidth: 5 qubits/us, ancilla_bandwidth: 1 qubits/us }}
gadget {name}[data: {width}, ancilla: {slots}, c: 0, syndrome: {slots}](d, a, s) spans {span} ns:
{body}
'''
    for axis, span, shift in [('X', 5900, 100), ('Z', 5800, 0)]:
        lines = ['  @0 ns  request_ancilla  count=1  ancilla[a]']
        if axis == 'X': lines.append('  @1000 ns  H  ancilla[a]')
        lines.append(f'  @{1000+shift} ns  route  ancilla[a], data[d:d + 3]')
        for i in range(4):
            operands = f'ancilla[a], data[d + {i}]' if axis == 'X' else f'data[d + {i}], ancilla[a]'
            lines.append(f'  @{2000+shift+200*i} ns  CNOT  {operands}')
        lines += [f'  @{2800+shift} ns  measure  basis={axis}  ancilla[a]  -> syndrome[s]',
                  f'  @{3800+shift} ns  release_ancilla  count=1  ancilla[a]',
                  f'  @{3800+shift} ns  syndrome[s] -> decode_syndrome  rounds=1']
        text += gadget('check' + axis, span, '\n'.join(lines))
    text += gadget('maintainRound', 11700,
                   '  @0 ns  call checkX(d, a, s)\n  @5900 ns  call checkZ(d, a + 1, s + 1)')
    text += gadget('maintain', 11700*rounds,
                   f'  for 0 <= i < {rounds} every 11700 ns:\n'
                   '    @0 ns  call maintainRound(d, a + 2*i, s + 2*i)')
    text += f'''spec program:
  resource {{ qubits: {peak} total, runtime: {finish} ns }}
program[data: {width}, ancilla: {slots}, c: 0, syndrome: {slots}]:
'''
    for block in range(blocks):
        text += (f'  @{stagger*block} ns  call maintain('
                 f'{4*block}, {2*rounds*block}, {2*rounds*block})\n')
    return text


def write_cases():
    DEST.mkdir(parents=True, exist_ok=True)
    rows = []
    for name, rounds, blocks, peak, finish in CASES:
        stagger = 2000 if name == 'staggered_nested' else 0
        write_program(DEST / (name + '.sysprog'), source(rounds, blocks, peak, finish, stagger))
        rows.append(dict(name=name, rounds=rounds, blocks=blocks, peak_qubits=peak,
                         final_time_ns=finish, measurements=2*rounds*blocks,
                         decodes=2*rounds*blocks, stagger_ns=stagger,
                         calculation='11700 ns per decoded round plus the last call start; '
                         'four borrowed data qubits and one private ancilla per concurrent block.'))
    (DEST / 'expected.json').write_text(json.dumps(rows, indent=2) + '\n', encoding='utf-8')


if __name__ == '__main__':
    write_cases()
