"""Compare local-batch composition against full VM expansion, including every physical field."""
from dataclasses import replace
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import sys
import time

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT))
from scripts.program_sources import read_program, read_program_bytes
from ftq_vm.test_streaming_maintenance import CASES, DEST, decoded_ages, observation


def digest(path):
    return hashlib.sha256(read_program_bytes(path)).hexdigest()


def physical(op):
    # Exclude only parser locations and execution bookkeeping, not operational fields.
    return (op.kind, op.start, op.duration, op.qubits, op.work, op.reads, op.writes,
            op.arg, op.adaptive)


def relocated(op, offset, epoch):
    def keys(values, register):
        return tuple((reg, index + (offset if reg == register else 0)) for reg, index in values)
    return replace(op, start=op.start + epoch, qubits=keys(op.qubits, 'ancilla'),
                   work=keys(op.work, 'ancilla'), reads=keys(op.reads, 'syndrome'),
                   writes=keys(op.writes, 'syndrome'))


def main():
    watched = [ROOT / 'ftq_vm/sysprog.py', ROOT / 'ftq_vm/ownership.py', Path(__file__),
               DEST / 'LocalBatches.lean', DEST / 'FamilyResources.lean']
    watched += [DEST / (name + '.sysprog') for name, *_ in CASES]
    before = {str(path.relative_to(ROOT)): digest(path) for path in watched}
    instances = []
    for name, latency, capacity, *_ in CASES:
        text = read_program(DEST / (name + '.sysprog')).replace('\r\n', '\n')
        def run(n):
            return observation(text.replace(f'witness {name}=5', f'witness {name}={n}'))
        batches = {size: run(size)[1] for size in range(1, capacity + 1)}
        counts = list(range(31)) + [63, 127, 257, 1025] + ([6000] if capacity == 3 else [])
        for n in counts:
            started = time.perf_counter()
            result, actual = run(n)
            assembled = []
            jobs = (n + capacity - 1) // capacity
            for i in range(jobs):
                size = min(capacity, n - i * capacity)
                assembled.extend(relocated(op, 2 * i * capacity,
                                           i * (capacity * 7700 + latency))
                                 for op in batches[size])
            assert len(actual) == len(assembled) == 17 * n + jobs, (name, n)
            assert [physical(op) for op in actual] == [physical(op) for op in assembled], (name, n)
            assert result['final_time_ns'] == 7700 * n + latency * jobs
            assert result['peak_qubits'] == (5 if n else 4)
            assert sum(op.duration for op in actual if op.kind in ('H', 'CNOT')) == 1700 * n
            assert max(decoded_ages(actual, 1000, latency), default=0) <= capacity * 7700 + latency
            instances.append(dict(machine=name, rounds=n, instructions=len(actual),
                                  finish_ns=result['final_time_ns'], peak_qubits=result['peak_qubits'],
                                  elapsed_seconds=round(time.perf_counter() - started, 4)))
    assert before == {str(path.relative_to(ROOT)): digest(path) for path in watched}
    report = dict(checked_at=datetime.now(timezone.utc).isoformat(), status='PASS',
                  source_sha256=before, instances=instances,
                  comparison='all physical fields; excludes source locations and VM bookkeeping',
                  scope=dict(vm_audit_is_not_a_universal_source_expansion_proof=True))
    (DEST / 'FAMILY_VM_AUDIT.json').write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    print(f'PASS: {len(instances)} complete expansions match relocated local batches; '
          f'maximum {max(x["instructions"] for x in instances)} instructions.')


if __name__ == '__main__':
    main()
