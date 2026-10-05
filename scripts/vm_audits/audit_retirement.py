"""Record independent lifetime/SSA retirement evidence for actual admitted SysProg files."""
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from ftq_vm.sysprog import parse_source
from ftq_vm.test_retirement import audit_retirement, SYSTEM_AUDIT, BATCH_CASES, BATCH_ROOT
from ftq_vm.test_split_binding import CASES, EXAMPLES


def audit():
    cases = [(EXAMPLES / f'{name}.sysprog', 5, runtime, 4) for name, runtime in CASES.items()]
    cases += [(SYSTEM_AUDIT / 'reuse.sysprog', 4, 2000, 8),
              (SYSTEM_AUDIT / 'factory.sysprog', 4, 6000, 3)]
    cases += [(BATCH_ROOT / f'quantified_nested_{name}.sysprog', 2, 5 * max(reset, gate), 5)
              for name, reset, gate, _ in BATCH_CASES]
    results = []
    for path, peak, runtime, names in cases:
        digest = hashlib.sha256(path.read_bytes()).hexdigest()
        result = audit_retirement(parse_source(path))
        assert (result['resources']['peak_qubits'], result['resources']['final_time_ns']) == (peak, runtime)
        assert result['retired_names'] == names
        if digest != hashlib.sha256(path.read_bytes()).hexdigest():
            raise RuntimeError('concurrent artifact change')
        results.append(dict(path=path.relative_to(ROOT).as_posix(), sha256=digest, audit=result))
    return dict(scope='Independent runtime audit of complete resource admission and permanent '
                'retirement of private SSA names, including factory workspace. This audit is '
                'not a quantum implementation proof or a Lean premise.', cases=results)


if __name__ == '__main__':
    output = json.dumps(audit(), indent=2) + '\n'
    if len(sys.argv) == 2:
        Path(sys.argv[1]).write_text(output, encoding='utf-8')
    else:
        print(output, end='')
