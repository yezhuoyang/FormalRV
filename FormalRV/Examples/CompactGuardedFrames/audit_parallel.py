"""Independent audit of simultaneous opaque calls, including skipped private work."""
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


def digest(path):
    return hashlib.sha256(read_program_bytes(path)).hexdigest()


def main():
    examples = Path(__file__).resolve().parent
    source = examples / 'fast.sysprog'
    original = read_program(source).replace('\r\n', '\n')
    report = {
        'checked_at': datetime.now(timezone.utc).isoformat(),
        'scope': 'Finite parallel-call audit; independent VM implementation unchanged.',
        'source_sha256': digest(source), 'instances': {}, 'rejection_controls': {},
        'vm_sources': {name: digest(ROOT / 'ftq_vm' / name)
                      for name in ['sysprog.py', 'guard_paths.py', 'guard_dependencies.py']},
    }
    with tempfile.TemporaryDirectory() as directory:
        def run(text, name):
            path = Path(directory) / f'{name}.sysprog'
            path.write_text(text, encoding='utf-8')
            return audit_guard_paths(parse_source(path), max_paths=1024)

        for count in range(6):
            result = run(original.replace('witness n=2', f'witness n={count}'), f'count-{count}')
            assert result['resource_admitted'] and result['paths_checked'] == 4 ** count
            assert result['maximum_path_time_ns'] == 3500 * count
            assert result['maximum_reserved_until_ns'] == 3500 * count
            assert result['maximum_path_qubits'] == (4 if count else 2)
            assert result['lower_bound_evidence']['time_ns'] >= 700 * count
            for path in result['paths']:
                assert path['reserved_peak_qubits'] == (4 if count else 2)
            if count == 1:
                report['manual_single_row'] = result['paths']
                for path in result['paths']:
                    selected = sum(value for _, value in path['guard_choices'])
                    assert path['peak_qubits'] == 2 + selected
                    assert path['final_time_ns'] == (3500 if selected else 1500)
                    assert path['reserved_until_ns'] == 3500
            report['instances'][str(count)] = {
                key: value for key, value in result.items() if key != 'paths'}
            print(f'n={count}: {4 ** count} paths passed', flush=True)
        controls = {
            'qubits_three': ('qubits: 4 total', 'qubits: 3 total', 'CALL_QUBIT_CAPACITY'),
            'gates_one': ('max_parallel_gates: 2 total', 'max_parallel_gates: 1 total',
                          'CALL_SERVICE_CAPACITY'),
            'decoders_one': ('decoders: 2 total', 'decoders: 1 total', 'SERVICE_CAPACITY'),
            'classical_four': ('classical_data_bandwidth: 8 bits/us',
                              'classical_data_bandwidth: 4 bits/us', 'SERVICE_CAPACITY'),
            'ancilla_one': ('ancilla_bandwidth: 2 qubits/us', 'ancilla_bandwidth: 1 qubits/us',
                            'CALL_SERVICE_CAPACITY'),
            'same_borrowed_data': ('guardedCell(1, i*2 + 1)', 'guardedCell(0, i*2 + 1)',
                                  'CALL_OWNERSHIP'),
        }
        for name, (before, after, code) in controls.items():
            mutated = original.replace(before, after, 1)
            assert mutated != original
            try:
                run(mutated, name)
            except VMError as error:
                assert error.info['code'] == code, error.info
                assert error.info['guard_choices']
                assert all(not value for _, value in error.info['guard_choices'])
                report['rejection_controls'][name] = {
                    'diagnostic': error.info,
                    'source_sha256': hashlib.sha256(mutated.encode()).hexdigest()}
                print(f'{name}: rejected ({code}) even with both guards skipped', flush=True)
            else:
                raise AssertionError(f'{name}: invalid overlap accepted')
    report['paths_checked'] = sum(row['paths_checked'] for row in report['instances'].values())
    assert report['paths_checked'] == 1365
    (examples / 'PARALLEL_VM_AUDIT.json').write_text(
        json.dumps(report, indent=2) + '\n', encoding='utf-8')
    print('1365 paths, four manual single-row cases and six rejection controls passed', flush=True)


if __name__ == '__main__':
    main()
