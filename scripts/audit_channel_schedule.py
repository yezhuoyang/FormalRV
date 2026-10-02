"""Record independent full-machine admission and retained seam-branch comparisons."""
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from ftq_vm.sysprog import parse_source
from ftq_vm.test_channel_schedule import audit_seam
from ftq_vm.test_split_binding import CASES, EXAMPLES


def audit():
    cases = []
    for name, elapsed in CASES.items():
        paths = {ext: EXAMPLES / f'{name}.{ext}'
                 for ext in ('qec', 'machine', 'sysspec', 'sysprog')}
        hashes = {ext: hashlib.sha256(path.read_bytes()).hexdigest() for ext, path in paths.items()}
        result = audit_seam(parse_source(paths['sysprog']))
        resources = result['resources']
        assert (resources['peak_qubits'], resources['final_time_ns']) == (5, elapsed)
        assert result['scheduled_ids'] == [3, 5, 6, 7, 9, 10, 11]
        assert abs(result['total_probability'] - 1) < 1e-12
        assert max(branch['max_density_error'] for branch in result['branches']) < 1e-12
        if hashes != {ext: hashlib.sha256(path.read_bytes()).hexdigest()
                      for ext, path in paths.items()}:
            raise RuntimeError('concurrent artifact change')
        cases.append(dict(case=name, sha256=hashes, audit=result))
    return dict(scope='Independent finite numerical evidence: full VM resource admission and '
                'each retained branch of the actual seven-operation seam slice on a dense '
                'complex entangled input. Not a Lean premise or universal compiler theorem.', cases=cases)


if __name__ == '__main__':
    output = json.dumps(audit(), indent=2) + '\n'
    if len(sys.argv) == 2:
        Path(sys.argv[1]).write_text(output, encoding='utf-8')
    else:
        print(output, end='')
