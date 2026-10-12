"""Authored examples and hand calculations. Expected values are not computed by the VM."""
from pathlib import Path
import json
from scripts.program_sources import write_program

ROOT = Path(__file__).resolve().parents[1]
DEST = ROOT / 'FormalRV/Examples/SystemAudit'
HEADER = '''machine { qubits: 8 total, factories: 2 total, max_parallel_gates: 2 total, decoders: 2 total, classical_data_bandwidth: 32 bits/us, qubit_routing_bandwidth: 4 qubits/us, ancilla_bandwidth: 10 qubits/us, gate1q_ns: 100 ns, gate2q_ns: 200 ns, measure_ns: 300 ns, reset_ns: 1000 ns, route_latency_ns: 1000 ns, decoder_latency_ns: 2000 ns, magic_state_latency_ns: 5000 ns, pauli_frame_update_ns: 50 ns }
spec factory:
  resource { output_qubits: 1 total, workspace_qubits: 2 total, latency: 5000 ns, gates: 1 total, decoders: 1 total, classical_data_bandwidth: 1 bits/us, qubit_routing_bandwidth: 1 qubits/us }
'''


def program(body, *, data=0, ancilla=0, records=0, peak=8, time=100000, gadgets=''):
    """A listing on the small machine of HEADER: the given gadgets, the program's budget, the body."""
    return HEADER + gadgets + f'''spec program:
  resource {{ qubits: {peak} total, runtime: {time} ns }}
program[data: {data}, ancilla: {ancilla}, c: {records}, syndrome: 0]:
''' + body


PULSE = '''spec pulse:
  resource { qubits: 1 total, runtime: 100 ns, gates: 1 total, factories: 0 total, decoders: 0 total, classical_data_bandwidth: 0 bits/us, qubit_routing_bandwidth: 0 qubits/us, ancilla_bandwidth: 0 qubits/us }
gadget pulse[data: 2, ancilla: 0, c: 0, syndrome: 0](q) spans 100 ns:
  @0 ns  H  data[q]
'''
PRIVATE = '''spec privatePair:
  resource { qubits: 2 total, runtime: 1100 ns, gates: 1 total, factories: 0 total, decoders: 0 total, classical_data_bandwidth: 0 bits/us, qubit_routing_bandwidth: 0 qubits/us, ancilla_bandwidth: 2 qubits/us }
gadget privatePair[data: 0, ancilla: 2, c: 0, syndrome: 0](base) spans 1100 ns:
  @0 ns  request_ancilla  count=2  ancilla[base:base + 1]
  @1000 ns  H  ancilla[base]
  @1100 ns  release_ancilla  count=2  ancilla[base:base + 1]
'''

# name, declared registers, body, hand peak, hand completion, derivation, gadgets
CASES = [
    ('gates_decode_frame', (2, 0, 1, 0), '''  @0 ns  H  data[0]
  @0 ns  S  data[1]
  @100 ns  route  data[0:1]
  @1100 ns  CNOT  data[0], data[1]
  @1300 ns  measure  basis=Z  data[1]  -> c[0]
  @1600 ns  c[0] -> decode_syndrome  rounds=1
  @3600 ns  c[0] -> pauli_frame_update  X data[0]
''', 2, 3650, '100 + 1000 + 200 + 300 + 2000 + 50 = 3650 ns; two data qubits.', ''),
    ('prepare_release', (0, 3, 0, 0), '''  @0 ns  request_ancilla  count=3  ancilla[0:2]
  @1000 ns  H  ancilla[0]
  @1100 ns  release_ancilla  count=3  ancilla[0:2]
''', 3, 1100, 'Three ancillas for 1000 ns preparation plus one 100 ns gate; release costs 0.', ''),
    ('reuse', (0, 8, 0, 0), '''  @0 ns  request_ancilla  count=4  ancilla[0:3]
  @1000 ns  release_ancilla  count=4  ancilla[0:3]
  @1000 ns  request_ancilla  count=4  ancilla[4:7]
  @2000 ns  release_ancilla  count=4  ancilla[4:7]
''', 4, 2000, 'Two adjacent 1000 ns batches; eight fresh identities share four physical slots.', ''),
    ('overlap_preparation', (0, 7, 0, 0), '''  @0 ns  request_ancilla  count=4  ancilla[0:3]
  @500 ns  request_ancilla  count=3  ancilla[4:6]
  @1000 ns  release_ancilla  count=4  ancilla[0:3]
  @1500 ns  release_ancilla  count=3  ancilla[4:6]
''', 7, 1500, 'Seven live qubits from 500 to 1000 ns; bandwidth 4+3=7 qubits/us.', ''),
    ('factory', (1, 3, 0, 0), '''  @0 ns  request_ancilla  count=1  ancilla[0]
  @1000 ns  ancilla[0] request_magic  state=|T>  with ancilla[1:2]
  @1000 ns  H  data[0]
  @6000 ns  release_ancilla  count=2  ancilla[1:2]
  @6000 ns  release_ancilla  count=1  ancilla[0]
''', 4, 6000, '1 data + 1 output + 2 workspace = 4; 1000+5000 ns; internal+external gates=2.', ''),
    ('parallel_factories', (0, 6, 0, 0), '''  @0 ns  request_ancilla  count=2  ancilla[0:1]
  @1000 ns  ancilla[0] request_magic  state=|T>  with ancilla[2:3]
  @1000 ns  ancilla[1] request_magic  state=|CCZ>  with ancilla[4:5]
  @6000 ns  release_ancilla  count=4  ancilla[2:5]
  @6000 ns  release_ancilla  count=2  ancilla[0:1]
''', 6, 6000, '2 outputs + 2*2 workspace = 6; two concurrent 5000 ns jobs after preparation.', ''),
    ('parallel_decoders', (2, 0, 0, 2), '''  @0 ns  measure  basis=X  data[0]  -> syndrome[0]
  @0 ns  measure  basis=Z  data[1]  -> syndrome[1]
  @300 ns  syndrome[0] -> decode_syndrome  rounds=1
  @300 ns  syndrome[1] -> decode_syndrome  rounds=1
''', 2, 2300, 'Parallel 300 ns measurements, then parallel 2000 ns decodes; 8 bits/us readout peak.', ''),
    ('parallel_routes', (4, 0, 0, 0), '''  @0 ns  route  data[0:1]
  @0 ns  route  data[2:3]
  @1000 ns  CZ  data[0], data[1]
  @1000 ns  CY  data[2], data[3]
''', 4, 1200, 'Two routes each 2 qubits/us; parallel 200 ns gates after 1000 ns routing.', ''),
    ('nested_calls', (1, 0, 0, 0), '''  for 2 <= i < 4 every 200 ns:
    for 5 <= j < 7 every 100 ns:
      @0 ns  call pulse(0)
''', 1, 400, 'Four 100 ns calls at 0,100,200,300 ns; nonzero loop lower bounds.', PULSE),
    ('parallel_calls', (2, 0, 0, 0), '''  @0 ns  call pulse(0)
  @0 ns  call pulse(1)
''', 2, 100, 'Disjoint one-qubit calls overlap; two control channels, 100 ns total.', PULSE),
    ('time_units', (1, 0, 0, 0), '''  @1 µs  X  data[0]
  @1100 ns  Z  data[0]
  @1200 ns  Sdg  data[0]
''', 1, 1300, '1000 ns initial offset + three 100 ns gates.', ''),
    ('empty_loop', (1, 0, 0, 0), '''  for 5 <= i < 3 every 100 ns:
    @0 ns  H  data[0]
''', 1, 0, 'Empty natural range executes zero instructions; initial data still occupies one qubit.', ''),
]


CASES += [
    ('private_calls', (0, 4, 0, 0), '''  @0 ns  call privatePair(0)
  @1100 ns  call privatePair(2)
''', 2, 2200, 'Each call owns two private ancillas, prepares for 1000 ns, gates for 100 ns, '
     'then releases. Sequential calls use peak 2, despite four distinct addresses.', PRIVATE),
    ('parallel_private_calls', (0, 4, 0, 0), '''  @0 ns  call privatePair(0)
  @0 ns  call privatePair(2)
''', 4, 1100, 'Two disjoint calls each reserve two private ancillas; peak 4 and 4 qubits/us '
     'preparation bandwidth. Both release at 1100 ns.', PRIVATE),
]


def write_examples():
    DEST.mkdir(parents=True, exist_ok=True)
    manifest = []
    for name, widths, body, peak, time, calculation, gadgets in CASES:
        text = HEADER + gadgets
        text += f'spec program:\n  resource {{ qubits: {peak} total, runtime: {time} ns }}\n'
        text += 'program[' + ', '.join(f'{k}: {v}' for k, v in zip(
            ('data', 'ancilla', 'c', 'syndrome'), widths)) + ']:\n' + body
        write_program(DEST / f'{name}.sysprog', text)
        manifest.append(dict(name=name, peak_qubits=peak, final_time_ns=time, calculation=calculation))
    (DEST / 'expected.json').write_text(json.dumps(manifest, indent=2) + '\n', encoding='utf-8')


if __name__ == '__main__':
    write_examples()
