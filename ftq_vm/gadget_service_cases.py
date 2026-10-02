"""Hand-authored service-contract cases, independent of compiler scheduling."""
from pathlib import Path
import json
from scripts.program_sources import write_program

ROOT = Path(__file__).resolve().parents[1]
DEST = ROOT / 'FormalRV/Examples/GadgetServices'
MACHINE = '''# schedule d=1 react=2000 factories=2
# holds gate1q=100 gate2q=200 measure=300 transit=1000 request_ancilla=1000 request_magic=5000 decode_syndrome=2000 pauli_frame_update=50
machine { qubits: 8 total, factories: 2 total, max_parallel_gates: 2 total, decoders: 2 total, classical_data_bandwidth: 32 bits/us, qubit_routing_bandwidth: 4 qubits/us, ancilla_bandwidth: 10 qubits/us, gate1q_ns: 100 ns, gate2q_ns: 200 ns, measure_ns: 300 ns, reset_ns: 1000 ns, route_latency_ns: 1000 ns, decoder_latency_ns: 2000 ns, magic_state_latency_ns: 5000 ns, pauli_frame_update_ns: 50 ns }
spec factory:
  resource { output_qubits: 1 total, workspace_qubits: 2 total, latency: 5000 ns, gates: 1 total, decoders: 1 total, classical_data_bandwidth: 1 bits/us, qubit_routing_bandwidth: 1 qubits/us }
'''


def services(gates=0, factories=0, decoders=0, classical=0, routing=0, ancilla=0):
    return (f'gates: {gates} total, factories: {factories} total, decoders: {decoders} total, '
            f'classical_data_bandwidth: {classical} bits/us, '
            f'qubit_routing_bandwidth: {routing} qubits/us, ancilla_bandwidth: {ancilla} qubits/us')


LEAF = f'''spec pulse:
  resource {{ qubits: 1 total, runtime: 1000 ns, {services(gates=1)} }}
gadget pulse[data: 1, ancilla: 0, c: 0, syndrome: 0](q) spans 1000 ns:
  @0 ns  H  data[q]
'''
CASES = {
    'disjoint': (LEAF, '''program[data: 2, ancilla: 0, c: 0, syndrome: 0]:
  @0 ns  call pulse(0)
  @500 ns  call pulse(1)
''', 2, 600, 1500, 2),
    'sequential': (LEAF, '''program[data: 1, ancilla: 0, c: 0, syndrome: 0]:
  @0 ns  call pulse(0)
  @1000 ns  call pulse(0)
''', 1, 1100, 2000, 1),
    'nested': (LEAF + f'''spec outer:
  resource {{ qubits: 2 total, runtime: 1500 ns, {services(gates=2)} }}
gadget outer[data: 2, ancilla: 0, c: 0, syndrome: 0]() spans 1500 ns:
  @0 ns  call pulse(0)
  @500 ns  call pulse(1)
''', '''program[data: 2, ancilla: 0, c: 0, syndrome: 0]:
  @0 ns  call outer()
''', 2, 600, 1500, 2),
    'private_calls': (f'''spec preparePair:
  resource {{ qubits: 2 total, runtime: 1100 ns, {services(gates=1,ancilla=2)} }}
gadget preparePair[data: 0, ancilla: 2, c: 0, syndrome: 0](base) spans 1100 ns:
  @0 ns  request_ancilla  count=2  ancilla[base:base + 1]
  @1000 ns  H  ancilla[base]
  @1100 ns  release_ancilla  count=2  ancilla[base:base + 1]
''', '''program[data: 0, ancilla: 4, c: 0, syndrome: 0]:
  @0 ns  call preparePair(0)
  @0 ns  call preparePair(2)
''', 4, 1100, 1100, 2),
    'factory': (f'''spec makeState:
  resource {{ qubits: 3 total, runtime: 6000 ns, {services(1,1,1,1,1,1)} }}
gadget makeState[data: 0, ancilla: 3, c: 0, syndrome: 0](base) spans 6000 ns:
  @0 ns  request_ancilla  count=1  ancilla[base]
  @1000 ns  ancilla[base] request_magic  state=|T>  with ancilla[base + 1:base + 2]
  @6000 ns  release_ancilla  count=3  ancilla[base:base + 2]
''', '''program[data: 0, ancilla: 3, c: 0, syndrome: 0]:
  @0 ns  call makeState(0)
''', 3, 6000, 6000, 1),
}


def main():
    DEST.mkdir(parents=True, exist_ok=True)
    expected = {}
    for name, (gadgets, body, peak, finish, horizon, gates) in CASES.items():
        text = MACHINE + gadgets + f'''spec program:
  resource {{ qubits: {peak} total, runtime: {horizon} ns }}
''' + body
        write_program(DEST / f'{name}.sysprog', text)
        expected[name] = dict(peak_qubits=peak, final_time_ns=finish, reserved_until_ns=horizon,
                              reserved_gates=gates)
    (DEST / 'expected.json').write_text(json.dumps(expected, indent=2)+'\n', encoding='utf-8')


if __name__ == '__main__':
    main()
