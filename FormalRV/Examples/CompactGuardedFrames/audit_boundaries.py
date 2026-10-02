"""Independent checks of full call windows, borrowed ports and guard fences."""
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
        'scope': 'Finite independent VM audit of whole call windows and guard dependencies.',
        'sources': {}, 'instances': {}, 'rejection_controls': {},
        'vm_sources': {name: digest(ROOT / 'ftq_vm' / name)
                       for name in ['sysprog.py', 'guard_paths.py', 'guard_dependencies.py']},
    }
    with tempfile.TemporaryDirectory() as directory:
        for name, period, peak in CASES:
            source = examples / f'{name}.sysprog'
            report['sources'][name] = digest(source)
            original = read_program(source).replace('\r\n', '\n')
            for count in range(5):
                path = Path(directory) / f'{name}-{count}.sysprog'
                path.write_text(original.replace('witness n=2', f'witness n={count}'),
                                encoding='utf-8')
                result = audit_guard_paths(parse_source(path))
                assert result['resource_admitted']
                assert result['paths_checked'] == 4 ** count
                assert result['maximum_path_time_ns'] == period * count
                assert result['maximum_reserved_until_ns'] == period * count
                assert result['maximum_path_qubits'] == (peak if count else 2)
                assert result['lower_bound_evidence']['time_ns'] >= 700 * count
                report['instances'][f'{name}-{count}'] = {
                    key: value for key, value in result.items() if key != 'paths'}
            print(f'{name}: all 341 paths for n=0..4 passed', flush=True)
        fast = read_program(examples / 'fast.sysprog').replace('\r\n', '\n')
        serial = read_program(examples / 'qubits_three.sysprog').replace('\r\n', '\n')
        shared = fast.replace('witness n=2', 'witness n=1')
        shared = shared.replace('runtime: 3500*n ns', 'runtime: 3500*n + 500 ns', 1)
        shared = shared.replace('@0 ns  call guardedCell(1, i*2 + 1)',
                                '@500 ns  call guardedCell(0, i*2 + 1)')
        controls = {
            'opaque_windows_overlap_by_one_ns': (serial, serial.replace(
                '@3500 ns  call guardedCell(1, i*2 + 1)',
                '@3499 ns  call guardedCell(1, i*2 + 1)')),
            'overlapping_calls_borrow_same_data': (fast, shared),
            'guard_body_before_selector_finishes': (serial, serial.replace(
                '@1500 ns  request_ancilla', '@1499 ns  request_ancilla')),
            'selector_reads_wrong_record': (serial, serial.replace(
                '@1000 ns  c[slot] -> pauli_frame_update',
                '@1000 ns  c[slot + 1] -> pauli_frame_update')),
        }
        for name, (original, mutated) in controls.items():
            assert mutated != original, name
            path = Path(directory) / f'bad-{name}.sysprog'
            path.write_text(mutated, encoding='utf-8')
            try:
                audit_guard_paths(parse_source(path))
            except VMError as error:
                assert error.info['code'] != 'HEADER_MISMATCH'
                if name in {'opaque_windows_overlap_by_one_ns',
                            'overlapping_calls_borrow_same_data'}:
                    choices = error.info['guard_choices']
                    assert choices and all(choice is False for _, choice in choices)
                if name == 'overlapping_calls_borrow_same_data':
                    assert error.info['time_ns'] == 500
                    # The actual data measurements occupy [0, 300) and [500, 800).
                    # The full call windows still overlap: [0, 3500), [500, 4000).
                report['rejection_controls'][name] = {
                    'rejected': True, 'diagnostic': error.info, 'source_sha256': digest(path)}
                print(f'{name}: rejected ({error.info["code"]})', flush=True)
            else:
                raise AssertionError(f'{name}: invalid boundary/dependency accepted')
    report['paths_checked'] = sum(row['paths_checked'] for row in report['instances'].values())
    assert report['paths_checked'] == 2046
    destination = examples / 'BOUNDARY_VM_AUDIT.json'
    destination.write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    print(f'{report["paths_checked"]} paths and 4 rejection controls passed', flush=True)


if __name__ == '__main__':
    main()
