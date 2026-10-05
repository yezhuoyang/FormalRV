"""Independent audit of actual declaration/call-scheduler pass outputs."""
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from ftq_vm.sysprog import execute, expand, parse_source
from ftq_vm.test_declaration_calls import CASES, ROOT as EXAMPLES


def audit():
    paths = [EXAMPLES / f'{name}.sysprog' for name, *_ in CASES] + [EXAMPLES / 'Bindings.lean']
    digests = {str(p.relative_to(ROOT).as_posix()): hashlib.sha256(p.read_bytes()).hexdigest()
               for p in paths}
    results = []
    for name, runtime, actual, reserved, starts in CASES:
        source = parse_source(EXAMPLES / f'{name}.sysprog')
        result = execute(source)
        assert result['final_time_ns'] == runtime
        assert result['peak_qubits'] == actual
        assert result['reserved_peak_qubits'] == reserved
        assert sorted(call['start_ns'] for call in result['calls']) == starts
        ops, _ = expand(source)
        for kind in ('request_ancilla', 'release_ancilla'):
            keys = [key for op in ops if op.kind == kind for key in op.qubits]
            assert sorted(keys) == [('ancilla', i) for i in (0, 1, 10, 11, 12, 13)]
        results.append(dict(name=name, expected=dict(runtime_ns=runtime, peak_qubits=actual,
                            reserved_qubits=reserved, starts_ns=starts), simulation=result))
    for p in paths:
        assert digests[p.relative_to(ROOT).as_posix()] == hashlib.sha256(p.read_bytes()).hexdigest()
    return dict(scope='Production declaration and scheduling passes on physical gadget ASTs, '
                'not full QEC lowering. VM observations are independent of the Lean certificates.',
                artifacts=digests, cases=results)


if __name__ == '__main__':
    output = json.dumps(audit(), indent=2) + '\n'
    if len(sys.argv) == 2:
        Path(sys.argv[1]).write_text(output, encoding='utf-8')
    else:
        print(output, end='')
