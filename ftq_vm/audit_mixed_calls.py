"""Audit mixed nested calls, loops, syscalls, and universal resource floors from real text."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys

from ftq_vm.audit import ROOT, audit, digest
from ftq_vm.audit_boundary import local_imports
from ftq_vm.mixed_call_cases import DEST
from ftq_vm.sysprog import VMError, execute, parse_source
from scripts.program_sources import iter_programs

RULES = ('step_occupied', 'run_floor', 'every_schedule_floor')
CHECKS = ('complete_certificate', 'released_workspace_and_outputs',
          'reserved_bandwidth_observation', 'every_service_fits',
          'every_schedule_time_lower', 'every_schedule_qubit_lower')


def run_audit(lean):
    core = ROOT / 'FormalRV/QParamSpecSys/LowerBounds/PersistentFootprint.lean'
    watched = local_imports([core] + list(DEST.glob('*.lean')))
    watched.update(iter_programs(DEST, '*.sysprog'))
    watched.update(DEST.rglob('expected.json'))
    watched.update((ROOT / 'ftq_vm').glob('*.py'))
    watched.update((ROOT / 'scripts').rglob('*.py'))
    watched.update((ROOT / 'lean-toolchain', ROOT / 'lakefile.toml'))
    before = {str(path.relative_to(ROOT)): digest(path) for path in sorted(watched)}
    logs = []

    def run(command):
        print('Checking ' + ' '.join(command), file=sys.stderr, flush=True)
        result = subprocess.run(command, cwd=ROOT, env={**os.environ, 'LEAN_NUM_THREADS': '2'},
                                capture_output=True, encoding='utf-8', errors='replace')
        logs.append(dict(command=command, exit_code=result.returncode,
                         stdout=result.stdout, stderr=result.stderr))
        if result.returncode:
            raise ValueError(f'command failed: {command}\n{result.stdout}\n{result.stderr}')
        return result.stdout + result.stderr

    if lean:
        run(['lake', 'build', 'FormalRV.QParamSpecSys.LowerBounds.PersistentFootprint',
             'FormalRV.QParamSpecSys.SourceAssembly.ComposedSourceResources'])
        output = run(['lake', 'env', 'lean', '-M8000', str(core.relative_to(ROOT))])
        for name in RULES:
            if f'ACCEPTS `FormalRV.QParamSpecSys.PersistentFootprint.{name}`' not in output:
                raise ValueError(f'missing generic storage-floor gate: {name}')
    print('Checking mixed text programs against hand calculations and Lean',
          file=sys.stderr, flush=True)
    result = audit(lean=lean, suite='MixedSystemCalls')
    if result['status'] != 'PASS':
        return result
    rows = json.loads((DEST / 'expected.json').read_text(encoding='utf-8'))
    proof_text = (DEST / 'Proofs.lean').read_text(encoding='utf-8')
    for row, observation in zip(rows, result['observations']):
        if (observation['operations'], len(observation['calls']),
                observation['reserved_peak_qubits'], observation['reserved_until_ns']) != (
                row['operations'], row['calls'], row['peak_qubits'], row['final_time_ns']):
            raise ValueError(f'{row["name"]}: loop occurrence, private memory, or return mismatch')
        if observation['reserved_service_peaks']['classical_data_bandwidth'] != row['bandwidth']:
            raise ValueError(f'{row["name"]}: incorrect opaque bandwidth expectation')
        block = proof_text.split('namespace ' + row['name'], 1)[1].split('end ' + row['name'], 1)[0]
        for name, value in [('time', row['factory_time_floor_ns']), ('qubit', 5)]:
            pattern = rf'theorem every_schedule_{name}_lower.*?:\s*(\d+) ≤'
            found = re.search(pattern, block, re.S)
            if not found or int(found[1]) != value:
                raise ValueError(f'{row["name"]}: missing stated {name} lower bound {value}')
    controls = json.loads((DEST / 'controls/expected.json').read_text(encoding='utf-8'))
    rejected = []
    for row in controls:
        try:
            execute(parse_source(DEST / 'controls' / (row['name'] + '.sysprog')))
        except VMError as error:
            if error.info['code'] != row['code']:
                raise ValueError(f'{row["name"]}: unexpected diagnostic {error.info}') from error
            rejected.append(dict(name=row['name'], **error.info))
        else:
            raise ValueError(f'{row["name"]}: invalid execution accepted')
    if lean:
        output = '\n'.join(log['stdout'] for log in result['lean']['logs'])
        for row in rows:
            for name in CHECKS:
                qualified = f'FormalRV.Examples.MixedSystemCalls.{row["name"]}.{name}'
                if f'ACCEPTS `{qualified}`' not in output:
                    raise ValueError(f'missing mixed-program cleanliness gate: {qualified}')
        output = run(['lake', 'env', 'lean', '-M8000',
                      str((DEST / 'Controls.lean').relative_to(ROOT))])
        for name in ['valid_accepted'] + [row['name'] + '.refused' for row in controls]:
            if f'ACCEPTS `FormalRV.Examples.MixedSystemCalls.Controls.{name}`' not in output:
                raise ValueError(f'missing mixed-program rejection gate: {name}')
        result['lean'].update(clean_declarations=11*len(rows) + len(controls) + 1,
                              persistent_footprint_rules=len(RULES))
    tests = 0
    for directory in ('ftq_vm', 'scripts/tests'):
        output = run([sys.executable, '-m', 'unittest', 'discover', '-s', directory,
                      '-p', 'test_*.py'])
        found = re.search(r'Ran (\d+) tests? in ', output)
        if not found:
            raise ValueError(f'missing regression count: {directory}')
        tests += int(found[1])
    if tests < 130:
        raise ValueError(f'expected at least 130 regression tests, observed {tests}')
    after = {str(path.relative_to(ROOT)): digest(path) for path in sorted(watched)}
    if before != after:
        changed = [name for name in before if before[name] != after[name]]
        raise ValueError(f'audit inputs changed during verification: {changed}')
    result.update(input_sha256=before, supplementary_logs=logs, negative_controls=rejected,
                  python_tests=tests, goal_complete=False,
                  scope='Concrete mixed nested/loop execution with universal work/storage floors; '
                        'not an automatic mixed-plan synthesis or quantum-correctness proof')
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean', action='store_true')
    parser.add_argument('--report', type=Path)
    args = parser.parse_args()
    try:
        result = run_audit(args.lean)
    except (VMError, ValueError, OSError) as error:
        result = dict(status='FAIL', message=str(error))
    if args.report:
        args.report.parent.mkdir(parents=True, exist_ok=True)
        args.report.write_text(json.dumps(result, indent=2) + '\n', encoding='utf-8')
    summary = {key: result[key] for key in ('status', 'python_tests', 'scope', 'message') if key in result}
    if result['status'] == 'PASS':
        summary.update(examples=len(result['observations']),
                       controls=len(result['negative_controls']), lean=result['lean']['status'])
    print(json.dumps(summary, indent=2))
    return int(result['status'] != 'PASS')


if __name__ == '__main__':
    sys.exit(main())
