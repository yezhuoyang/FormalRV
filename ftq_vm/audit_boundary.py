"""Audit gadget boundaries and caller execution using the existing text auditor and independent VM.

Run: python -m ftq_vm.audit_boundary --lean --report boundary.json
The additional checks supplement, rather than replace, the main resource audit suites.
"""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys

from ftq_vm.audit import ROOT, audit, digest
from ftq_vm.lean_modules import module_file, module_name
from ftq_vm.sysprog import VMError
from scripts.program_sources import iter_programs


EXAMPLES = ROOT / 'FormalRV/Examples/CallBoundary'
CORE = ROOT / 'FormalRV/QParamSpecSys/CallExecution/CallBoundaryCoherence.lean'
RULES = ('enter_coherent', 'enter_preserves', 'returned_filter_empty', 'leave_coherent')
CHECKS = ('hand_observation', 'initialSnapshot', 'constructed_entries', 'left_finished',
          'right_finished', 'actual_source_prefix', 'beforeSnapshot', 'before_coherent',
          'both_separated', 'returned_left', 'coherent_after_left', 'transfer_left_observation',
          'returned_right', 'coherent_after_right', 'transfer_right_observation')


def local_imports(start):
    """Hash the local import closure, including helper modules behind public constructors."""
    found, pending = set(), list(start)
    while pending:
        path = pending.pop()
        if path in found:
            continue
        found.add(path)
        for name in re.findall(r'^import\s+([\w.]+)', path.read_text(encoding='utf-8'), re.M):
            dependency = ROOT / (name.replace('.', '/') + '.lean')
            if dependency.is_file():
                pending.append(dependency)
    return found


def run_audit(lean, suite='CallBoundary'):
    examples = ROOT / 'FormalRV/Examples' / suite
    modules = {'CallBoundaryCoherence': RULES}
    checks = CHECKS
    if suite == 'CallerExecution':
        modules = {
            'CallBorrowedView': ('entry_view_exact',),
            'CallEntryExecution': ('enter_prefixes',),
            'CallCallerSnapshot': ('available_more_ready', 'step_more_ready', 'advance_more_ready',
                                   'untouched_filter', 'private_untouched', 'step_preserves',
                                   'run_preserves'),
        }
        checks = ('hand_observation', 'entry_memory_observation',
                  'before_entry_separated', 'before_entry_locked',
                  'entry_constructs_every_body_prefix', 'snapshot', 'snapshot_coherent',
                  'active_separated', 'active_locked', 'caller_segment_constructed',
                  'source_decomposition', 'composed_physical_execution')
    cores = [module_file('FormalRV.QParamSpecSys.' + name) for name in modules]
    watched = local_imports(cores + [examples / 'Proofs.lean'])
    watched.update(examples.glob('*.sysprog'))
    watched.update((examples / 'expected.json', Path(__file__), ROOT / 'lean-toolchain',
                    ROOT / 'lakefile.toml'))
    watched.update((ROOT / 'ftq_vm').glob('*.py'))
    watched.update((ROOT / 'scripts').rglob('*.py'))
    watched.update(iter_programs(ROOT / 'FormalRV/Examples', '*.sysprog'))
    before = {str(path.relative_to(ROOT)): digest(path) for path in sorted(watched)}
    logs = []

    def run(command):
        completed = subprocess.run(command, cwd=ROOT, env={**os.environ, 'LEAN_NUM_THREADS': '2'},
                                   capture_output=True, encoding='utf-8', errors='replace')
        log = dict(command=command, exit_code=completed.returncode,
                   stdout=completed.stdout, stderr=completed.stderr)
        logs.append(log)
        if completed.returncode:
            raise ValueError(f'command failed: {command}\n{completed.stdout}\n{completed.stderr}')
        return completed.stdout + completed.stderr

    if lean:
        run(['lake', 'build', 'FormalRV.QParamSpecSys.Services.CallServiceContract'] +
            [module_name('FormalRV.QParamSpecSys', name) for name in modules])
        for module, core in zip(modules, cores):
            core_output = run(['lake', 'env', 'lean', '-M8000', str(core.relative_to(ROOT))])
            for name in modules[module]:
                if f'ACCEPTS `FormalRV.QParamSpecSys.{module}.{name}`' not in core_output:
                    raise ValueError(f'missing clean scoped rule: {module}.{name}')

    result = audit(lean=lean, suite=suite)
    if result['status'] != 'PASS':
        return result
    rows = json.loads((examples / 'expected.json').read_text(encoding='utf-8'))
    for row, observed in zip(rows, result['observations']):
        for key in ('reserved_peak_qubits', 'reserved_until_ns'):
            if row[key] != observed[key]:
                raise ValueError(f'{row["name"]}: wrong {key}')
        call_count, output_count = (2, 1) if suite == 'CallBoundary' else (1, 0)
        if len(observed['calls']) != call_count or any(
                call['returned_ancilla_qubits'] != output_count for call in observed['calls']):
            raise ValueError(f'{row["name"]}: expected {call_count} calls, '
                             f'each returning {output_count} outputs')
    if lean:
        output = '\n'.join(log['stdout'] for log in result['lean']['logs'])
        for row in rows:
            for name in checks:
                qualified = f'FormalRV.Examples.{suite}.{row["name"]}.{name}'
                if f'ACCEPTS `{qualified}`' not in output:
                    raise ValueError(f'missing clean boundary example: {qualified}')
        # Four automatic source/physical checks per case plus CHECKS (including hand observation).
        result['lean']['clean_declarations'] = len(rows) * (len(checks) + 4)
        result['lean']['boundary_rules'] = sum(len(names) for names in modules.values())
    count = 0
    for directory in ('ftq_vm', 'scripts/tests'):
        output = run([sys.executable, '-m', 'unittest', 'discover', '-s', directory,
                      '-p', 'test_*.py'])
        match = re.search(r'Ran (\d+) tests? in ', output)
        if not match:
            raise ValueError(f'missing unittest count: {directory}')
        count += int(match[1])
    if count < 114:
        raise ValueError(f'expected at least 114 regression tests, observed {count}')
    after = {str(path.relative_to(ROOT)): digest(path) for path in sorted(watched)}
    if before != after:
        raise ValueError('boundary audit inputs changed during verification')
    result.update(input_sha256=before, supplementary_logs=logs, python_tests=count,
                  goal_complete=False)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean', action='store_true')
    parser.add_argument('--suite', choices=['CallBoundary', 'CallerExecution'], default='CallBoundary')
    parser.add_argument('--report', type=Path, required=True)
    args = parser.parse_args()
    try:
        result = run_audit(args.lean, args.suite)
    except (VMError, ValueError, OSError) as error:
        result = dict(status='FAIL', message=str(error))
    args.report.parent.mkdir(parents=True, exist_ok=True)
    args.report.write_text(json.dumps(result, indent=2) + '\n', encoding='utf-8')
    print(json.dumps({key: result[key] for key in ('status', 'python_tests', 'goal_complete')
                      if key in result}))
    return int(result['status'] != 'PASS')


if __name__ == '__main__':
    raise SystemExit(main())
