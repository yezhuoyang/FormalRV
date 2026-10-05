"""Independent resource and retained-record quantum audit for the small scheduling fixtures."""
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from ftq_vm.sysprog import parse_source
from ftq_vm.test_record_schedule import audit_record_schedule, CASES, ROOT as EXAMPLES


def audit():
    cases = []
    for name, runtime in CASES.items():
        path = EXAMPLES / f'{name}.sysprog'
        digest = hashlib.sha256(path.read_bytes()).hexdigest()
        result = audit_record_schedule(parse_source(path))
        assert result['resources']['final_time_ns'] == runtime
        if digest != hashlib.sha256(path.read_bytes()).hexdigest():
            raise RuntimeError('concurrent artifact change')
        cases.append(dict(path=path.relative_to(ROOT).as_posix(), sha256=digest, audit=result))
    return dict(scope='Independent resource admission and ideal branch-state comparison, '
                'including retained records and conditional frame updates. Decoder services '
                'preserve already observed values in this noiseless model. Not a Lean premise '
                'or a proof of a noisy decoder.', cases=cases)


if __name__ == '__main__':
    output = json.dumps(audit(), indent=2) + '\n'
    if len(sys.argv) == 2:
        Path(sys.argv[1]).write_text(output, encoding='utf-8')
    else:
        print(output, end='')
