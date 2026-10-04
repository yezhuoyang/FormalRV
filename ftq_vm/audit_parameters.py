"""Audit all current machine parameters against hand expectations, VM, and fresh Lean proofs.

Run: python -m ftq_vm.audit_parameters --lean --report parameters.json
"""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys

from ftq_vm.audit import ROOT, audit, digest
from ftq_vm.audit_boundary import local_imports
from ftq_vm.sysprog import VMError, UNITS, execute, parse_source
from scripts.program_sources import iter_programs

EXAMPLES = ROOT / 'FormalRV/Examples/MachineParameters'
CORE = ROOT / 'FormalRV/QParamSpecSys/Services/BandwidthVolume.lean'
RULES = ('transfer_rate_le_weight', 'zero_duration_transfer', 'transfer_work_covered',
         'transfer_trace_work_covered', 'transfer_volume_bound', 'transfer_volume_invariant',
         'every_schedule_transfer_floor')


def run_audit(lean):
    rows = json.loads((EXAMPLES / 'expected.json').read_text(encoding='utf-8'))
    watched = local_imports([CORE, EXAMPLES / 'Proofs.lean', EXAMPLES / 'Controls.lean'])
    watched.update(iter_programs(EXAMPLES, '*.sysprog'))
    watched.update((EXAMPLES / 'expected.json', ROOT / 'lean-toolchain', ROOT / 'lakefile.toml'))
    watched.update((ROOT / 'ftq_vm').glob('*.py'))
    watched.update((ROOT / 'scripts').rglob('*.py'))
    before = {str(path.relative_to(ROOT)): digest(path) for path in sorted(watched)}
    if {row['parameter'] for row in rows} != set(UNITS):
        raise ValueError('manifest must isolate every current machine parameter')
    if len(rows) != 25 or {p.stem for p in EXAMPLES.glob('*.sysprog')} != {
            row['name'] for row in rows}:
        raise ValueError('expected exactly 25 distinct hand examples')
    logs = []

    def run(command):
        completed = subprocess.run(command, cwd=ROOT, env={**os.environ, 'LEAN_NUM_THREADS': '2'},
                                   capture_output=True, encoding='utf-8', errors='replace')
        logs.append(dict(command=command, exit_code=completed.returncode,
                         stdout=completed.stdout, stderr=completed.stderr))
        if completed.returncode:
            raise ValueError(f'command failed: {command}\n{completed.stdout}\n{completed.stderr}')
        return completed.stdout + completed.stderr

    if lean:
        run(['lake', 'build', 'FormalRV.QParamSpecSys.Services.BandwidthVolume'])
        output = run(['lake', 'env', 'lean', '-M8000', str(CORE.relative_to(ROOT))])
        for name in RULES:
            if f'ACCEPTS `FormalRV.QParamSpecSys.MachineContract.{name}`' not in output:
                raise ValueError(f'missing clean bandwidth rule: {name}')
    result = audit(lean=lean, suite='MachineParameters')
    if result['status'] != 'PASS':
        return result
    controls = []
    for row in rows:
        positive = parse_source(EXAMPLES / (row['name'] + '.sysprog'))
        negative = parse_source(EXAMPLES / 'controls' / (row['name'] + '.sysprog'))
        changes = {key for key in positive.machine if positive.machine[key] != negative.machine[key]}
        if changes != {row['parameter']} or positive.body != negative.body:
            raise ValueError(f'{row["name"]}: control changed more than its machine parameter')
        if row['unit'] != UNITS[row['parameter']]:
            raise ValueError(f'{row["name"]}: incorrect hand unit')
        try:
            execute(negative)
        except VMError as error:
            if error.info['code'] != row['negative_code']:
                raise ValueError(f'{row["name"]}: unexpected diagnostic {error.info}') from error
            if error.info['code'] == 'SERVICE_CAPACITY' and error.info['resource'] != row['parameter']:
                raise ValueError(f'{row["name"]}: unrelated capacity rejected the control') from error
            controls.append(dict(name=row['name'], parameter=row['parameter'], **error.info))
        else:
            raise ValueError(f'{row["name"]}: invalid control passed')
    if lean:
        output = '\n'.join(log['stdout'] for log in result['lean']['logs'])
        for row in rows:
            names = ['every_interval']
            if row['volume_axis']:
                names += ['hand_volume', 'hand_bandwidth_peak', 'every_schedule_volume_bound']
            for name in names:
                qualified = f'FormalRV.Examples.MachineParameters.{row["name"]}.{name}'
                if f'ACCEPTS `{qualified}`' not in output:
                    raise ValueError(f'missing clean parameter example: {qualified}')
        output = run(['lake', 'env', 'lean', '-M8000',
                      str((EXAMPLES / 'Controls.lean').relative_to(ROOT))])
        for row in rows:
            for name in ('valid_reference_accepted', 'parameter_violation_refused'):
                qualified = ('FormalRV.Examples.MachineParameters.Controls.' + row['name'] +
                             '.' + name)
                if f'ACCEPTS `{qualified}`' not in output:
                    raise ValueError(f'missing clean paired control: {qualified}')
        result['lean'].update(clean_declarations=189, paired_control_declarations=50,
                              bandwidth_rules=len(RULES))
    tests = 0
    for directory in ('ftq_vm', 'scripts/tests'):
        output = run([sys.executable, '-m', 'unittest', 'discover', '-s', directory,
                      '-p', 'test_*.py'])
        match = re.search(r'Ran (\d+) tests? in ', output)
        if not match:
            raise ValueError(f'missing unittest count: {directory}')
        tests += int(match[1])
    if tests < 121:
        raise ValueError(f'expected at least 121 regressions, observed {tests}')
    after = {str(path.relative_to(ROOT)): digest(path) for path in sorted(watched)}
    if before != after:
        raise ValueError('parameter audit sources changed during verification')
    result.update(input_sha256=before, supplementary_logs=logs, python_tests=tests,
                  negative_controls=controls, machine_parameters=len(UNITS), goal_complete=False)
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
    summary = {key: result[key] for key in ('status', 'machine_parameters', 'python_tests', 'message')
               if key in result}
    if result['status'] == 'PASS':
        summary.update(positive_examples=len(result['observations']),
                       negative_controls=len(result['negative_controls']),
                       lean=result['lean']['status'])
    print(json.dumps(summary, indent=2))
    return int(result['status'] != 'PASS')


if __name__ == '__main__':
    sys.exit(main())
