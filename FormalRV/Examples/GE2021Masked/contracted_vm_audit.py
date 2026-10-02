"""Independent resource audit of the compiler's proof-aligned preparation calls.

Small controls compare every executed instruction field under two codes and four
machine settings. The paper-component execution remains separate from Lean proof.
"""
from collections import Counter
from dataclasses import fields
from datetime import datetime, timezone
import json
from pathlib import Path
import sys
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT))
from ftq_vm.sysprog import Op, _expand, execute, parse_source
from scripts.system_resource_audit import digest

COMPARED = [field.name for field in fields(Op)
            if field.name not in {'line', 'stack', 'frames', 'uid', 'order'}]


def compact(result):
    keys = ['status', 'source_sha256', 'operations', 'peak_qubits', 'reserved_peak_qubits',
            'final_time_ns', 'reserved_until_ns', 'lower_bound_evidence',
            'missing_public_interfaces']
    return {**{key: result[key] for key in keys},
            'dynamic_calls': dict(Counter(call['name'] for call in result['calls']))}


def main():
    started = time.monotonic()
    controls = ROOT / 'compiler/_scratch/resource-review/preparation-relative-controls'
    sources = [Path(__file__), HERE / 'contracted.sysprog', *(ROOT / 'ftq_vm').glob('*.py'),
               *controls.glob('*.sysprog')]
    before = {str(path.relative_to(ROOT)): digest(path) for path in sources}
    cases = []
    for path in sorted(controls.glob('*.relative.sysprog')):
        original = parse_source(path.with_name(path.name.replace('.relative.', '.outlined.')))
        relative = parse_source(path)
        left, _ = _expand(original, 100000)
        right, _ = _expand(relative, 100000)
        assert len(left) == len(right)
        for index, (a, b) in enumerate(zip(left, right)):
            assert tuple(getattr(a, key) for key in COMPARED) == tuple(
                getattr(b, key) for key in COMPARED), (path.name, index)
        result = execute(relative, max_ops=100000)
        assert result['status'] == 'PASS'
        cases.append(dict(name=path.stem, result=compact(result)))
        print('PASS: identical operations and VM admission: ' + path.stem, flush=True)
    assert len(cases) == 8
    assert before == {str(path.relative_to(ROOT)): digest(path) for path in sources}
    control_report = dict(status='PASS', checked_at=datetime.now(timezone.utc).isoformat(),
        scope='Finite relative-printer execution comparisons and small VM admission',
        cases=cases, compared_fields=COMPARED, inputs_sha256=before,
        full_GE2021_resource_theorem=False)
    (HERE / 'CONTRACTED_CONTROLS.json').write_text(json.dumps(control_report, indent=2)+'\n',
                                               encoding='utf-8')
    print('Executing the complete contracted cPrepMasked witness...', flush=True)
    program = parse_source(HERE / 'contracted.sysprog')
    result = execute(program, max_ops=6000000)
    assert result['status'] == 'PASS'
    assert before == {str(path.relative_to(ROOT)): digest(path) for path in sources}
    assert result['missing_public_interfaces'] == ['cPrepMasked']
    assert Counter(call['name'] for call in result['calls'])['prepareYReturn'] == 3
    report = dict(status='PASS', checked_at=datetime.now(timezone.utc).isoformat(),
        scope='Full one-active-bit cPrepMasked VM execution; not the full GE2021 program',
        vm=compact(result), controls=cases, inputs_sha256=before,
        full_GE2021_resource_theorem=False, complete_cPrepMasked_lean_certificate=False,
        elapsed_seconds=time.monotonic()-started)
    (HERE / 'CONTRACTED_VM_AUDIT.json').write_text(json.dumps(report, indent=2)+'\n',
                                               encoding='utf-8')
    print(json.dumps({key: report[key] for key in ['status', 'vm', 'elapsed_seconds']}))


if __name__ == '__main__':
    main()
