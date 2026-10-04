"""Fresh proof/VM audit of composed nested execution and explicit positive maintenance."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys

from ftq_vm.audit import ROOT, audit, digest
from ftq_vm.audit_boundary import local_imports
from ftq_vm.lean_modules import module_file, module_name
from ftq_vm.sysprog import VMError, execute, parse_source
from scripts.program_sources import iter_programs

EXAMPLES = ROOT / 'FormalRV/Examples/IdleMaintenance'
RULES = {
    'ChronologicalMerge': ('weave', 'ordered'),
    'ProtocolFraming': ('foreign_reads', 'foreign_writes', 'foreign_routes',
                        'valid_framed', 'advance_framed'),
    'ProtocolInterleaving': ('valid_of_partition', 'advance_partition', 'step_in_partition',
                             'advance_within', 'run_weave'),
    'ExecutionComposition': ('sequential', 'parallel', 'verified'),
    'ExecutionIterations': ('iterations',),
    'ComposedSourceResources': ('physical_services_fit', 'reserved_services_fit',
                                'upper_bounds', 'source_events_finish'),
}
COMPOSED = ('left', 'right', 'complete_source', 'source_weave', 'composed_execution',
            'canonical_resource_certificate', 'selected_source', 'composed_text_certificate',
            'source_companions', 'composed_text_certificate_exact', 'complete_source_certificate')


def run_audit(lean):
    cores = [module_file('FormalRV.QParamSpecSys.' + name) for name in RULES]
    watched = local_imports(cores + list(EXAMPLES.glob('*.lean')))
    watched.update(iter_programs(EXAMPLES, '*.sysprog'))
    watched.update(EXAMPLES.rglob('expected.json'))
    watched.update((ROOT / 'ftq_vm').glob('*.py'))
    watched.update((ROOT / 'scripts').rglob('*.py'))
    watched.update((ROOT / 'lean-toolchain', ROOT / 'lakefile.toml'))
    before = {str(path.relative_to(ROOT)): digest(path) for path in sorted(watched)}
    logs = []

    def run(command):
        print('Checking ' + ' '.join(command), file=sys.stderr, flush=True)
        completed = subprocess.run(command, cwd=ROOT, env={**os.environ, 'LEAN_NUM_THREADS': '2'},
                                   capture_output=True, encoding='utf-8', errors='replace')
        logs.append(dict(command=command, exit_code=completed.returncode,
                         stdout=completed.stdout, stderr=completed.stderr))
        if completed.returncode:
            raise ValueError(f'command failed: {command}\n{completed.stdout}\n{completed.stderr}')
        return completed.stdout + completed.stderr

    if lean:
        run(['lake', 'build'] + [module_name('FormalRV.QParamSpecSys', name) for name in RULES])
        for name, path in zip(RULES, cores):
            output = run(['lake', 'env', 'lean', '-M8000', str(path.relative_to(ROOT))])
            for rule in RULES[name]:
                if f'ACCEPTS `FormalRV.QParamSpecSys.{name}.{rule}`' not in output:
                    raise ValueError(f'missing clean composition rule: {name}.{rule}')
    print('Checking IdleMaintenance text certificates and VM observations',
          file=sys.stderr, flush=True)
    result = audit(lean=lean, suite='IdleMaintenance')
    if result['status'] != 'PASS':
        return result
    rows = json.loads((EXAMPLES / 'expected.json').read_text(encoding='utf-8'))
    for row, observation in zip(rows, result['observations']):
        if observation['reserved_peak_qubits'] != row['peak_qubits']:
            raise ValueError(f'{row["name"]}: opaque reservation peak disagrees')
        if observation['operations'] != 19 * row['rounds'] * row['blocks']:
            raise ValueError(f'{row["name"]}: incomplete physical maintenance implementation')
        if len(observation['calls']) != row['blocks'] * (1 + 3 * row['rounds']):
            raise ValueError(f'{row["name"]}: nested call occurrence missing')
    controls = json.loads((EXAMPLES / 'controls/expected.json').read_text(encoding='utf-8'))
    rejected = []
    for row in controls:
        try:
            execute(parse_source(EXAMPLES / 'controls' / (row['name'] + '.sysprog')))
        except VMError as error:
            if error.info['code'] != row['code']:
                raise ValueError(f'{row["name"]}: unexpected diagnostic {error.info}') from error
            rejected.append(dict(name=row['name'], **error.info))
        else:
            raise ValueError(f'{row["name"]}: invalid maintenance admitted')
    if lean:
        output = '\n'.join(log['stdout'] for log in result['lean']['logs'])
        for row in rows:
            for name in ('no_opaque_idle', 'every_check_measured_and_decoded'):
                qualified = f'FormalRV.Examples.IdleMaintenance.{row["name"]}.{name}'
                if f'ACCEPTS `{qualified}`' not in output:
                    raise ValueError(f'missing clean explicit maintenance check: {qualified}')
        output = run(['lake', 'env', 'lean', '-M8000',
                      str((EXAMPLES / 'Composition.lean').relative_to(ROOT))])
        for name in COMPOSED:
            qualified = f'FormalRV.Examples.IdleMaintenance.Composition.{name}'
            if f'ACCEPTS `{qualified}`' not in output:
                raise ValueError(f'missing clean constructed execution: {qualified}')
        output = run(['lake', 'env', 'lean', '-M8000',
                      str((EXAMPLES / 'Controls.lean').relative_to(ROOT))])
        for name in ['valid_accepted'] + [row['name'] + '.refused' for row in controls]:
            if f'ACCEPTS `FormalRV.Examples.IdleMaintenance.Controls.{name}`' not in output:
                raise ValueError(f'missing clean admission control: {name}')
        result['lean'].update(clean_declarations=7*len(rows) + len(COMPOSED) + len(controls) + 1,
                              composition_rules=sum(map(len, RULES.values())))
    tests = 0
    for directory in ('ftq_vm', 'scripts/tests'):
        output = run([sys.executable, '-m', 'unittest', 'discover', '-s', directory,
                      '-p', 'test_*.py'])
        match = re.search(r'Ran (\d+) tests? in ', output)
        if not match:
            raise ValueError(f'missing regression test count: {directory}')
        tests += int(match[1])
    if tests < 126:
        raise ValueError(f'expected at least 126 regression tests, observed {tests}')
    after = {str(path.relative_to(ROOT)): digest(path) for path in sorted(watched)}
    if before != after:
        raise ValueError('composition audit inputs changed during verification')
    result.update(input_sha256=before, supplementary_logs=logs, python_tests=tests,
                  negative_controls=rejected, goal_complete=False,
                  scope='Explicit finite maintenance and sequential/disjoint parallel composition; '
                        'no automatic general CFG composition or quantum-error-rate claim')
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
