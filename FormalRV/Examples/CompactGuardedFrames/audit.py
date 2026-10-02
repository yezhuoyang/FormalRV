"""Record independent bounded branch audits of the compact symbolic compiler outputs."""
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT))
from scripts.program_sources import read_program, read_program_bytes
from ftq_vm.guard_paths import audit_guard_paths
from ftq_vm.sysprog import parse_source
from ftq_vm.test_compact_guarded_frames import CASES


def digest(path):
    return hashlib.sha256(read_program_bytes(path)).hexdigest()


def main():
    examples = Path(__file__).resolve().parent
    report = {'checked_at': datetime.now(timezone.utc).isoformat(),
              'scope': 'Independent finite VM audits; not a universal Lean resource proof.',
              'sources': {}, 'instances': {},
              'vm_sources': {name: digest(ROOT / 'ftq_vm' / name)
                             for name in ['sysprog.py', 'guard_paths.py', 'guard_dependencies.py']}}
    with tempfile.TemporaryDirectory() as directory:
        for name, period, peak in CASES:
            source = examples / f'{name}.sysprog'
            report['sources'][name] = digest(source)
            for count in [0, 1, 2, 3]:
                text = read_program(source).replace('\r\n', '\n').replace('witness n=2', f'witness n={count}')
                path = Path(directory) / f'{name}-{count}.sysprog'
                path.write_text(text, encoding='utf-8')
                result = audit_guard_paths(parse_source(path))
                assert result['paths_checked'] == 4 ** count
                assert result['maximum_path_time_ns'] == period * count
                assert result['maximum_reserved_until_ns'] == period * count
                assert result['maximum_path_qubits'] == (peak if count else 2)
                assert result['lower_bound_evidence']['time_ns'] >= 700 * count
                report['instances'][f'{name}-{count}'] = {
                    k: v for k, v in result.items() if k != 'paths'}
            print(f'{name}: n=0,1,2,3; upper {period}*n ns; peak {peak}; 85 paths', flush=True)
    report['paths_checked'] = sum(v['paths_checked'] for v in report['instances'].values())
    (examples / 'VM_AUDIT.json').write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')


if __name__ == '__main__':
    main()
