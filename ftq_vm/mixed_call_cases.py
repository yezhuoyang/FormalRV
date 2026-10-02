"""Hand-calculated mixed caller/gadget/loop resource tests; no quantum algorithm claim."""
import json
from pathlib import Path
from scripts.program_sources import write_program

ROOT = Path(__file__).resolve().parents[1]
DEST = ROOT / 'FormalRV/Examples/MixedSystemCalls'
CASES = [('mixed_two', 2, 40, 11900), ('mixed_three', 3, 40, 11900),
         ('bandwidth_tradeoff', 2, 21, 11950)]


def source(iterations, bandwidth, period):
    frame = 10700 if bandwidth == 21 else 10200
    join = period - 1200
    return f'''machine {{ qubits: 6 total, factories: 1 total, max_parallel_gates: 2 total, decoders: 2 total, classical_data_bandwidth: {bandwidth} bits/us, qubit_routing_bandwidth: 4 qubits/us, ancilla_bandwidth: 2 qubits/us, gate1q_ns: 100 ns, gate2q_ns: 200 ns, measure_ns: 1000 ns, reset_ns: 1000 ns, route_latency_ns: 1000 ns, decoder_latency_ns: 2000 ns, magic_state_latency_ns: 5000 ns, pauli_frame_update_ns: 50 ns }}
spec factory:
  resource {{ output_qubits: 1 total, workspace_qubits: 2 total, latency: 5000 ns, gates: 1 total, decoders: 1 total, classical_data_bandwidth: 1 bits/us, qubit_routing_bandwidth: 1 qubits/us }}
spec probe:
  resource {{ qubits: 2 total, runtime: 5200 ns, gates: 1 total, factories: 0 total, decoders: 1 total, classical_data_bandwidth: 1 bits/us, qubit_routing_bandwidth: 2 qubits/us, ancilla_bandwidth: 1 qubits/us }}
gadget probe[data: 2, ancilla: {2*iterations}, c: 0, syndrome: {2*iterations}](d, a, s) spans 5200 ns:
  @0 ns  request_ancilla  count=1  ancilla[a]
  @1000 ns  route  ancilla[a], data[d]
  @2000 ns  CNOT  data[d], ancilla[a]
  @2200 ns  measure  basis=Z  ancilla[a]  -> syndrome[s]
  @3200 ns  release_ancilla  count=1  ancilla[a]
  @3200 ns  syndrome[s] -> decode_syndrome  rounds=1
spec checkedPair:
  resource {{ qubits: 2 total, runtime: 10700 ns, gates: 1 total, factories: 0 total, decoders: 1 total, classical_data_bandwidth: 20 bits/us, qubit_routing_bandwidth: 2 qubits/us, ancilla_bandwidth: 1 qubits/us }}
gadget checkedPair[data: 2, ancilla: {2*iterations}, c: 0, syndrome: {2*iterations}](d, a, s) spans 10700 ns:
  for 0 <= j < 2 every 5350 ns:
    @0 ns  call probe(d, a + j, s + j)
    @5200 ns  syndrome[s + j] -> pauli_frame_update  X data[d]
    @5250 ns  H  data[d]
spec program:
  resource {{ qubits: 6 total, runtime: {period*iterations} ns }}
program[data: 2, ancilla: {5*iterations}, c: {iterations}, syndrome: {2*iterations}]:
  for 0 <= i < {iterations} every {period} ns:
    @0 ns  call checkedPair(0, 2*i, 2*i)
    @0 ns  request_ancilla  count=1  ancilla[{2*iterations} + 3*i]
    @1000 ns  ancilla[{2*iterations} + 3*i] request_magic  state=|T>  with ancilla[{2*iterations+1} + 3*i:{2*iterations+2} + 3*i]
    @6000 ns  release_ancilla  count=2  ancilla[{2*iterations+1} + 3*i:{2*iterations+2} + 3*i]
    @6000 ns  route  data[1], ancilla[{2*iterations} + 3*i]
    @7000 ns  CNOT  data[1], ancilla[{2*iterations} + 3*i]
    @7200 ns  measure  basis=Z  ancilla[{2*iterations} + 3*i]  -> c[i]
    @8200 ns  release_ancilla  count=1  ancilla[{2*iterations} + 3*i]
    @8200 ns  c[i] -> decode_syndrome  rounds=1
    @{frame} ns  c[i] -> pauli_frame_update  X data[1]
    @{join} ns  route  data[0], data[1]
    @{join+1000} ns  CNOT  data[0], data[1]
'''


def write_cases():
    DEST.mkdir(parents=True, exist_ok=True)
    rows = []
    for name, iterations, bandwidth, period in CASES:
        write_program(DEST / (name + '.sysprog'), source(iterations, bandwidth, period))
        rows.append(dict(name=name, iterations=iterations, peak_qubits=6,
                         final_time_ns=iterations*period, period_ns=period,
                         bandwidth=bandwidth, operations=27*iterations, calls=3*iterations,
                         factory_time_floor_ns=5000*iterations,
                         calculation='Two data + one probe ancilla + one magic output + '
                                     'two factory workspace qubits; fixed span 10700 ns plus '
                                     'join route/gate, with a 50 ns bandwidth-saving delay.'))
    (DEST / 'expected.json').write_text(json.dumps(rows, indent=2) + '\n', encoding='utf-8')


if __name__ == '__main__':
    write_cases()
