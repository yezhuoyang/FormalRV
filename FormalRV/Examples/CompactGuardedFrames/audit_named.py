"""Independent VM controls for named gadget contracts and lexical call arguments."""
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
        'scope': 'Finite independent VM audit of named contracts and equivalent call arguments.',
        'sources': {}, 'instances': {}, 'rebinding': {}, 'rejection_controls': {},
        'vm_sources': {name: digest(ROOT / 'ftq_vm' / name)
                      for name in ['sysprog.py', 'guard_paths.py', 'guard_dependencies.py']},
    }
    with tempfile.TemporaryDirectory() as directory:
        def run(text, name):
            path = Path(directory) / f'{name}.sysprog'
            path.write_text(text, encoding='utf-8')
            return audit_guard_paths(parse_source(path))

        for name, period, peak in CASES:
            source = examples / f'{name}.sysprog'
            original = read_program(source).replace('\r\n', '\n')
            report['sources'][name] = digest(source)
            for count in range(5):
                result = run(original.replace('witness n=2', f'witness n={count}'),
                             f'{name}-{count}')
                assert result['resource_admitted']
                assert result['paths_checked'] == 4 ** count
                assert result['maximum_path_time_ns'] == period * count
                assert result['maximum_reserved_until_ns'] == period * count
                assert result['maximum_path_qubits'] == (peak if count else 2)
                assert result['lower_bound_evidence']['time_ns'] >= 700 * count
                report['instances'][f'{name}-{count}'] = {
                    key: value for key, value in result.items() if key != 'paths'}
            rewritten = original.replace('guardedCell(0, 2*i)', 'guardedCell(0+0, i+i)')
            rewritten = rewritten.replace('guardedCell(1, i*2 + 1)',
                                          'guardedCell(1, 1+i+i)')
            assert rewritten != original
            result = run(rewritten, f'{name}-rebound')
            assert result['resource_admitted'] and result['paths_checked'] == 16
            assert result['maximum_reserved_until_ns'] == period * 2
            assert result['maximum_path_qubits'] == peak
            for path in result['paths']:
                assert [item['scope']['slot'] for item in path['guard_occurrences']] == [0, 1, 2, 3]
            report['rebinding'][name] = {
                key: value for key, value in result.items() if key != 'paths'}
            print(f'{name}: 341 original paths and 16 rebound paths passed', flush=True)

        original = read_program(examples / 'qubits_three.sysprog').replace('\r\n', '\n')
        lines = original.splitlines(keepends=True)
        position = next(i for i, line in enumerate(lines) if line == 'spec guardedCell:\n')
        clause = ''.join(lines[position:position + 2])
        controls = {
            'missing_named_contract': original.replace(clause, ''),
            'named_decoder_budget_zero': original.replace(
                clause, clause.replace('decoders: 1 total', 'decoders: 0 total')),
            'unknown_gadget_name': original.replace('call guardedCell(1,', 'call absentCell(1,'),
            'reused_record_argument': original.replace(
                'guardedCell(1, i*2 + 1)', 'guardedCell(1, 2*i)'),
        }
        for name, mutated in controls.items():
            assert mutated != original
            try:
                run(mutated, name)
            except VMError as error:
                assert error.info['code'] != 'HEADER_MISMATCH'
                report['rejection_controls'][name] = {
                    'diagnostic': error.info,
                    'source_sha256': hashlib.sha256(mutated.encode()).hexdigest(),
                }
                print(f'{name}: rejected ({error.info["code"]})', flush=True)
            else:
                raise AssertionError(f'{name}: invalid source accepted')
    report['paths_checked'] = sum(row['paths_checked']
                                 for row in report['instances'].values())
    report['rebinding_paths_checked'] = sum(row['paths_checked']
                                          for row in report['rebinding'].values())
    assert report['paths_checked'] == 2046 and report['rebinding_paths_checked'] == 96
    (examples / 'NAMED_VM_AUDIT.json').write_text(
        json.dumps(report, indent=2) + '\n', encoding='utf-8')
    print('2142 paths and 4 rejection controls passed', flush=True)


if __name__ == '__main__':
    main()
