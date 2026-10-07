"""Independent audit of source/target guard predicates after actual R2 text emission."""
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from ftq_vm.sysprog import VMError, execute, parse_source
from ftq_vm.test_selector_transport import audit_selectors, ROOT as EXAMPLES


def audit():
    paths = [EXAMPLES / name for name in ('actual.qec', 'actual.sysprog', 'Source.lean')]
    digests = {str(p.relative_to(ROOT).as_posix()): hashlib.sha256(p.read_bytes()).hexdigest()
               for p in paths}
    result = audit_selectors()
    try:
        execute(parse_source(EXAMPLES / 'actual.sysprog'))
    except VMError as error:
        refusal = error.info['code']
        assert refusal == 'UNSUPPORTED_CONTROL'
    else:
        raise AssertionError('guarded resource admission unexpectedly succeeded')
    for p in paths:
        assert digests[p.relative_to(ROOT).as_posix()] == hashlib.sha256(p.read_bytes()).hexdigest()
    return dict(scope='Actual R2 selector transport, compared to half-open QEC source bands. '
                'This ideal quantum audit is not a Lean premise, resource certificate or '
                'universal compiler-correctness proof.', artifacts=digests, audit=result,
                resource_admitted=False, resource_refusal=refusal)


if __name__ == '__main__':
    output = json.dumps(audit(), indent=2) + '\n'
    if len(sys.argv) == 2:
        Path(sys.argv[1]).write_text(output, encoding='utf-8')
    else:
        print(output, end='')
