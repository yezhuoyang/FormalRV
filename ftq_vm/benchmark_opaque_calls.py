"""Generate and independently audit a large opaque-call text program.

This measures VM scalability, not Lean certification or quantum compiler correctness. The
manually calculated answer is one physical qubit and count * 100 ns. The full file, source hash,
VM result and measured wall time are retained for review.
"""
import argparse
import hashlib
import json
from pathlib import Path
import time

from ftq_vm.sysprog import execute, parse_source


def source_text(count):
    return '''# schedule d=1 react=2000 factories=1
# holds gate1q=100 gate2q=200 measure=1000 transit=1000 request_ancilla=1000 request_magic=5000 decode_syndrome=2000 pauli_frame_update=50
machine { qubits: 1 total, factories: 1 total, max_parallel_gates: 1 total, decoders: 1 total, classical_data_bandwidth: 20 bits/us, qubit_routing_bandwidth: 2 qubits/us, ancilla_bandwidth: 1 qubits/us, gate1q_ns: 100 ns, gate2q_ns: 200 ns, measure_ns: 1000 ns, reset_ns: 1000 ns, route_latency_ns: 1000 ns, decoder_latency_ns: 2000 ns, magic_state_latency_ns: 5000 ns, pauli_frame_update_ns: 50 ns }
spec pulse:
  resource { qubits: 1 total, runtime: 100 ns, gates: 1 total, factories: 0 total, decoders: 0 total, classical_data_bandwidth: 0 bits/us, qubit_routing_bandwidth: 0 qubits/us, ancilla_bandwidth: 0 qubits/us }
gadget pulse[data: 1, ancilla: 0, c: 0, syndrome: 0]() spans 100 ns:
  @0 ns  H  data[0]
spec program:
  resource { qubits: 1 total, runtime: ''' + str(count * 100) + ''' ns }
program[data: 1, ancilla: 0, c: 0, syndrome: 0]:
''' + ''.join(f'  @{i * 100} ns  call pulse()\n' for i in range(count))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--calls', type=int, default=100000)
    parser.add_argument('--directory', type=Path, required=True)
    args = parser.parse_args()
    if args.calls < 1:
        parser.error('--calls must be positive')
    args.directory.mkdir(parents=True, exist_ok=True)
    path = args.directory / f'opaque_{args.calls}.sysprog'
    path.write_text(source_text(args.calls), encoding='utf-8')
    started = time.perf_counter()
    result = execute(parse_source(path), max_ops=max(1000000, 3 * args.calls))
    elapsed = time.perf_counter() - started
    assert result['peak_qubits'] == result['reserved_peak_qubits'] == 1
    assert result['final_time_ns'] == 100 * args.calls
    report = dict(status='PASS', scope='VM scalability witness; not a Lean or compiler theorem',
                  calls=args.calls, lines=len(path.read_text(encoding='utf-8').splitlines()),
                  seconds=elapsed, source_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
                  final_time_ns=result['final_time_ns'], peak_qubits=result['peak_qubits'],
                  reserved_peak_qubits=result['reserved_peak_qubits'])
    report['implementation_sha256'] = {
        name: hashlib.sha256(Path(__file__).with_name(name).read_bytes()).hexdigest()
        for name in ('sysprog.py', 'ownership.py', 'benchmark_opaque_calls.py')}
    target = args.directory / f'opaque_{args.calls}.json'
    target.write_text(json.dumps(report, indent=2), encoding='utf-8')
    print(json.dumps(report))


if __name__ == '__main__':
    main()
