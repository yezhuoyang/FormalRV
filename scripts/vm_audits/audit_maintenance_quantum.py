"""Save reproducible small quantum and VM resource observations, with artifact hashes."""
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from ftq_vm.test_maintenance_quantum import audit, cases


def report():
    before = {}
    for path, *_ in cases():
        for artifact in (path, path.with_suffix('.qec')):
            before[str(artifact.relative_to(ROOT))] = hashlib.sha256(artifact.read_bytes()).hexdigest()
    observations = audit()
    for name, digest in before.items():
        if hashlib.sha256((ROOT / name).read_bytes()).hexdigest() != digest:
            raise RuntimeError(f'concurrent artifact change: {name}')
    return dict(scope='Independent ideal state-vector regression and full ftq_vm resource '
                'admission. Floating-point observations are tests, not Lean proof inputs.',
                sha256=before, cases=observations)


if __name__ == '__main__':
    result = json.dumps(report(), indent=2) + '\n'
    if len(sys.argv) == 2:
        Path(sys.argv[1]).write_text(result, encoding='utf-8')
    else:
        print(result, end='')
