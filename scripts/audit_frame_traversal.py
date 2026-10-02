"""Hash and independently compare source and whole-table frame-relocated executions."""
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.program_sources import read_program_bytes
from ftq_vm.sysprog import execute, expand, parse_source


def audit():
    hashes, cases = {}, []
    for name in ['parallel', 'decoder_limited', 'slow_decoder']:
        paths = [ROOT / f'FormalRV/Examples/{folder}/{name}.sysprog'
                 for folder in ['PublicCalls', 'FrameTraversal']]
        for path in paths:
            hashes[path.relative_to(ROOT).as_posix()] = hashlib.sha256(read_program_bytes(path)).hexdigest()
        source, target = [parse_source(path) for path in paths]
        before, after = execute(source), execute(target)
        fields = ['machine', 'final_time_ns', 'peak_qubits', 'reserved_peak_qubits',
                  'service_peaks', 'reserved_service_peaks', 'calls', 'operations']
        assert all(before[field] == after[field] for field in fields)
        old, _ = expand(source)
        new, _ = expand(target)
        assert len(old) == len(new) == 28
        for left, right in zip(old, new):
            assert (left.kind, left.start, left.duration) == (right.kind, right.start, right.duration)
            for field in ['qubits', 'work']:
                assert getattr(right, field) == tuple((reg, i + (7 if reg == 'ancilla' else 0))
                                                      for reg, i in getattr(left, field))
            for field in ['reads', 'writes']:
                assert getattr(right, field) == tuple((reg, i + 11)
                                                      for reg, i in getattr(left, field))
        cases.append(dict(name=name, simulation=after, checked_operations=len(new)))
    for relative, digest in hashes.items():
        assert hashlib.sha256(read_program_bytes(ROOT / relative)).hexdigest() == digest
    return dict(scope='Formal whole-table relocation applied to actual compiler SysProg inputs; '
                'independent VM audit, not universal QEC quantum correctness.',
                artifacts=hashes, cases=cases)


if __name__ == '__main__':
    output = json.dumps(audit(), indent=2) + '\n'
    if len(sys.argv) == 2:
        Path(sys.argv[1]).write_text(output, encoding='utf-8')
    else:
        print(output, end='')
