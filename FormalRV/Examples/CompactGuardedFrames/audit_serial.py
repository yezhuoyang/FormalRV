"""Independent VM evidence for serial reuse of one physical private slot."""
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
from ftq_vm.sysprog import VMError, parse_source
from ftq_vm.test_compact_guarded_frames import CASES


def digest(path):
    return hashlib.sha256(read_program_bytes(path)).hexdigest()


def main():
    examples = Path(__file__).resolve().parent
    report = {
        'checked_at': datetime.now(timezone.utc).isoformat(),
        'scope': 'Finite independent VM evidence; the all-count claim is proved separately in Lean.',
        'sources': {}, 'instances': {}, 'rejection_controls': {},
        'vm_sources': {name: digest(ROOT / 'ftq_vm' / name)
                       for name in ['sysprog.py', 'guard_paths.py', 'guard_dependencies.py']},
    }
    with tempfile.TemporaryDirectory() as directory:
        for name, period, peak in CASES[1:]:
            source = examples / f'{name}.sysprog'
            report['sources'][name] = digest(source)
            original = read_program(source).replace('\r\n', '\n')
            for count in range(6):
                path = Path(directory) / f'{name}-{count}.sysprog'
                path.write_text(original.replace('witness n=2', f'witness n={count}'),
                                encoding='utf-8')
                result = audit_guard_paths(parse_source(path), max_paths=1024)
                assert result['resource_admitted']
                assert result['paths_checked'] == 4 ** count
                assert result['maximum_path_time_ns'] == period * count
                assert result['maximum_reserved_until_ns'] == period * count
                assert result['maximum_path_qubits'] == (peak if count else 2)
                assert result['lower_bound_evidence']['time_ns'] >= 700 * count
                report['instances'][f'{name}-{count}'] = {
                    key: value for key, value in result.items() if key != 'paths'}
            print(f'{name}: all 1365 paths for n=0..5, peak <= 3, time <= 7000*n ns', flush=True)

        original = read_program(examples / 'qubits_three.sysprog').replace('\r\n', '\n')
        for name, mutated in {
            'spectator_counts_toward_capacity': original.replace('qubits: 3 total',
                                                                'qubits: 2 total', 1),
            'private_release_required': '\n'.join(line for line in original.splitlines()
                                                 if 'release_ancilla' not in line),
            'record_identity_cannot_be_reused': original.replace('guardedCell(0, 2*i)',
                                                                 'guardedCell(0, 0)'),
        }.items():
            assert mutated != original
            path = Path(directory) / f'bad-{name}.sysprog'
            path.write_text(mutated, encoding='utf-8')
            try:
                audit_guard_paths(parse_source(path))
            except VMError as error:
                assert error.info['code'] != 'HEADER_MISMATCH'
                report['rejection_controls'][name] = {
                    'rejected': True, 'diagnostic': error.info, 'source_sha256': digest(path)}
                print(f'{name}: rejected ({error.info["code"]})', flush=True)
            else:
                raise AssertionError(f'{name}: invalid resource/identity lifecycle accepted')
    report['paths_checked'] = sum(row['paths_checked'] for row in report['instances'].values())
    assert report['paths_checked'] == 6825
    destination = examples / 'SERIAL_VM_AUDIT.json'
    destination.write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    print(f'{report["paths_checked"]} paths and 3 rejection controls passed', flush=True)


if __name__ == '__main__':
    main()
