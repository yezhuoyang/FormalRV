"""Hash-linked independent audit of declaration inference and optimized schedules."""
from collections import Counter
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from ftq_vm.sysprog import execute, expand, parse_source
from ftq_vm.test_declaration_loops import CASES, ROOT as EXAMPLES


def audit():
    paths = [EXAMPLES / f'{name}.sysprog' for name, *_ in CASES] + [EXAMPLES / 'Bounds.lean']
    digests = {str(p.relative_to(ROOT).as_posix()): hashlib.sha256(p.read_bytes()).hexdigest()
               for p in paths}
    results = []
    for name, qubits, runtime, parallel, indices in CASES:
        source = parse_source(EXAMPLES / f'{name}.sysprog')
        result = execute(source)
        assert result['peak_qubits'] == qubits
        assert result['final_time_ns'] == runtime
        assert result['service_peaks']['max_parallel_gates'] == parallel
        ops, _ = expand(source)
        assert all(op.kind == 'H' for op in ops)
        assert Counter(op.qubits for op in ops) == Counter((('data', i),) for i in indices)
        results.append(dict(name=name, expected=dict(qubits=qubits, runtime_ns=runtime,
                            parallel_gates=parallel, source_indices=indices), simulation=result))
    for p in paths:
        assert digests[p.relative_to(ROOT).as_posix()] == hashlib.sha256(p.read_bytes()).hexdigest()
    return dict(scope='Actual R2 declaration and scheduler pass outputs on physical loop ASTs. '
                'Not full QEC compilation examples. The audit checks hand-derived addresses and '
                'resources independently and supplies no Lean proof premise.',
                artifacts=digests, cases=results)


if __name__ == '__main__':
    output = json.dumps(audit(), indent=2) + '\n'
    if len(sys.argv) == 2:
        Path(sys.argv[1]).write_text(output, encoding='utf-8')
    else:
        print(output, end='')
