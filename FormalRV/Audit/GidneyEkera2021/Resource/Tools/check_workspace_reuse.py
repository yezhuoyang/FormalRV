"""Stage and check the GE2021 sequential-workspace repair without moving proof inputs.

Only authored .prog candidates are transformed. All generated stages must come
from the OCaml tools. Canonical sources stay frozen for the concurrent Lean build.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import subprocess
import sys
import time

ROOT = next(p for p in Path(__file__).resolve().parents if (p / 'lakefile.toml').is_file())
sys.path.insert(0, str(ROOT))
from scripts.program_sources import read_program, read_program_bytes
from ftq_vm.symbolic import file_sha256, run, EXE
from scripts.vm_audits.audit_resource_paper_scale import ge2021_scale
from FormalRV.Audit.GidneyEkera2021.Resource.Tools.check_execution_inputs import derive

CANONICAL = ROOT / 'FormalRV/Audit/GidneyEkera2021'
STAGED = ROOT / 'compiler/_scratch/three_paper_pipeline/workspace_reuse'
REPORT = CANONICAL / 'Resource/Reports/WORKSPACE_REUSE_AUDIT.json'
INPUTS = ROOT / 'FormalRV/Audit/Resource/PaperInputs/GE2021/WorkspaceReuse'
BASELINE = '9fd396af9c5ca85ac97cc3bb017abbfebfeebbe6e664349749c5f5f7ed703577'
MAIN_BASELINE = '7dbc436a4f92bbc7ed02f36da0d3ea078a9cd1309fe52511f4cc8733f06d9a8b'


def repaired_source(source):
    replacements = [
        ('addrZone + k*(2*(wExp + wMul) + 2^((wExp + wMul)//2)'
         ' + 2^((wExp + wMul) - (wExp + wMul)//2))', 'addrZone', 8),
        ('define zoneBase(addrZone, wExp, wMul, k) = addrZone + k*zoneStride(wExp, wMul)',
         'define zoneBase(addrZone, wExp, wMul, k) = addrZone', 1),
        ('numWinMul*zoneStride(wExp, wMul)', 'zoneStride(wExp, wMul)', 24),
    ]
    for before, after, count in replacements:
        if source.count(before) != count:
            raise ValueError('Source geometry changed; review rather than applying a guessed repair')
        source = source.replace(before, after)
    return source


def checked_sources():
    shared = CANONICAL / 'GE2021.shared.prog'
    main = CANONICAL / 'GE2021.prog'
    if file_sha256(shared) != BASELINE or file_sha256(main) != MAIN_BASELINE:
        raise ValueError('Canonical source changed; review the staged repair and proof bindings first')
    return shared, main


def stage():
    shared, main = checked_sources()
    candidate = repaired_source(read_program(shared).replace('\r\n', '\n'))
    STAGED.mkdir(parents=True, exist_ok=True)
    for target, wanted in ((STAGED / shared.name, candidate.encode('utf-8')),
                           (STAGED / main.name, read_program_bytes(main))):
        if target.exists() and target.read_bytes() != wanted:
            raise ValueError('Refusing to overwrite a different staged source: ' + str(target))
    (STAGED / shared.name).write_text(candidate, encoding='utf-8', newline='\n')
    (STAGED / main.name).write_bytes(read_program_bytes(main))
    checked_sources()
    return {'status': 'STAGED', 'source': str((STAGED / main.name).relative_to(ROOT)),
            'shared_sha256': file_sha256(STAGED / shared.name), 'canonical_unchanged': True}


def tests():
    checked_sources()
    binary = ROOT / 'compiler/_build_three_paper_preflight/default'
    watched = [CANONICAL / 'GE2021.shared.prog', CANONICAL / 'GE2021.prog',
               STAGED / 'GE2021.shared.prog', STAGED / 'GE2021.prog',
               ROOT / 'scripts/tests/test_ge2021_workspace.py',
               ROOT / 'compiler/test/test_generation_cli.py',
               binary / 'test/prog_channel_export.exe', binary / 'bin/prepare_qppm.exe',
               binary / 'bin/main.exe']
    before = {str(p.relative_to(ROOT)): file_sha256(p) for p in watched}
    rows = []
    for name, command, extras in [
        ('channel', [sys.executable, '-m', 'unittest', 'scripts.tests.test_ge2021_workspace', '-v'],
         {'GE_WORKSPACE_SOURCE': str(STAGED / 'GE2021.prog')}),
        ('generation_cli', [sys.executable, str(ROOT / 'compiler/test/test_generation_cli.py'), '-v'],
         {'PROGC_BIN': str(binary / 'bin/main.exe')})]:
        start = time.monotonic()
        log = STAGED / (name + '.log')
        with log.open('w', encoding='utf-8') as out:
            run_test = subprocess.run(command, cwd=ROOT, env=os.environ | extras,
                                      stdout=out, stderr=subprocess.STDOUT, timeout=120)
        rows.append({'name': name, 'command': command, 'environment': extras,
                     'exit_code': run_test.returncode, 'wall_seconds': time.monotonic() - start,
                     'log': str(log.relative_to(ROOT)), 'log_sha256': file_sha256(log)})
        if run_test.returncode:
            raise ValueError(f'{name} failed; read {log}')
    after = {str(p.relative_to(ROOT)): file_sha256(p) for p in watched}
    if before != after:
        raise ValueError('Source or test executable changed during regression checks')
    receipt = {'status': 'PASS', 'runs': rows, 'source_hashes': before}
    (STAGED / 'tests.json').write_text(json.dumps(receipt, indent=2) + '\n', encoding='utf-8')
    return receipt


def compile_stages(stage_dir=STAGED, input_dir=INPUTS, qec_bindings=None, stage_timeout=180):
    checked_sources()
    binary = ROOT / 'compiler/_build_three_paper_preflight/default/bin'
    rows = []
    for suffix in ('qppm', 'qec'):
        for repeat in range(2):
            output = stage_dir / ('GE2021' + ('.repeat' if repeat else '') + '.' + suffix)
            command = ([str(binary / 'prepare_qppm.exe'), '--source', str(stage_dir / 'GE2021.prog')]
                       if suffix == 'qppm' else
                       [str(binary / 'prepare_qec.exe'), str(stage_dir / 'GE2021.qppm'),
                        '--code', 'surface', '--distance', '27']) + ['-o', str(output)]
            if suffix == 'qec':
                for name,value in (qec_bindings or {}).items():
                    command += ['--specialize', f'{name}={value}']
            start = time.monotonic()
            with (stage_dir / f'{suffix}_{repeat}.log').open('w', encoding='utf-8') as log:
                completed = subprocess.run(command, cwd=ROOT, stdout=log, stderr=subprocess.STDOUT, timeout=stage_timeout)
            row = {'stage': suffix, 'repeat': repeat, 'command': command,
                   'compiler_sha256': file_sha256(Path(command[0])),
                   'exit_code': completed.returncode, 'wall_seconds': time.monotonic() - start}
            if completed.returncode == 0:
                row.update(bytes=output.stat().st_size, sha256=file_sha256(output))
            rows.append(row)
            (stage_dir / 'generation.json').write_text(json.dumps(rows, indent=2) + '\n', encoding='utf-8')
            if completed.returncode:
                raise ValueError(f'{suffix} compilation failed; see its scratch log')
    output = stage_dir / 'GE2021.sysprog'
    command = [str(binary / 'qec_sys.exe'), str(stage_dir / 'GE2021.qec'),
               '--machine', str(input_dir / 'input.machine'),
               '--system-spec', str(input_dir / 'input.sysspec'), '-o', str(output),
               '--outline-preparations', '--resource-audit', '--compact-expressions']
    watched = [stage_dir / 'GE2021.prog', stage_dir / 'GE2021.shared.prog',
               stage_dir / 'GE2021.qec', binary / 'qec_sys.exe',
               input_dir / 'input.machine', input_dir / 'input.sysspec',
               ROOT / '.lake/build/bin/nexpr_canon.exe']
    hashes = {str(p.relative_to(ROOT)): file_sha256(p) for p in watched}
    row = {'status': 'RUNNING', 'command': command,
           'compiler_sha256': file_sha256(binary / 'qec_sys.exe'),
           'qec_sha256': file_sha256(stage_dir / 'GE2021.qec'), 'input_hashes': hashes}
    receipt = stage_dir / 'system.json'
    receipt.write_text(json.dumps(row, indent=2) + '\n', encoding='utf-8')
    start = time.monotonic()
    try:
        with (stage_dir / 'system.log').open('w', encoding='utf-8') as log:
            completed = subprocess.run(command, cwd=ROOT, stdout=log, stderr=subprocess.STDOUT, timeout=2400)
        row.update(status='PASS' if completed.returncode == 0 else 'REFUSED', exit_code=completed.returncode)
    except subprocess.TimeoutExpired:
        row.update(status='TIMEOUT', timeout_seconds=2400)
    row['wall_seconds'] = time.monotonic() - start
    if hashes != {str(p.relative_to(ROOT)): file_sha256(p) for p in watched}:
        row['status'] = 'STALE_INPUTS'
    if row['status'] == 'PASS':
        row.update(sysprog_bytes=output.stat().st_size, sysprog_sha256=file_sha256(output))
    receipt.write_text(json.dumps(row, indent=2) + '\n', encoding='utf-8')
    checked_sources()
    return row


def check_vm(system, inputs, expected_data):
    sysprog = STAGED / 'GE2021.sysprog'
    if file_sha256(sysprog) != system['sysprog_sha256']:
        raise ValueError('SysProg no longer matches its compilation receipt')
    actual, code = run(sysprog, EXE, inputs=inputs, validate_resources=True, timeout=120)
    if code != 2 or actual.get('code') != 'WITNESS':
        raise ValueError('Expected missing-witness refusal, not a positive paper admission: ' + str(actual))
    # This control exercises the *same complete SysProg* and VM at the first
    # ctrl value that exceeds the fixed 20M machine's initial-data capacity.
    values = dict(line.split('=') for line in inputs.read_text().splitlines())
    values['ctrl'] = str(20_000_000 // 729)
    control = STAGED / 'over_capacity.inputs'
    control.write_text(''.join(f'{k}={v}\n' for k, v in values.items()), encoding='utf-8')
    bad, bad_code = run(sysprog, EXE, inputs=control, validate_resources=True, timeout=120)
    control_qubits = (int(values['ctrl']) + 1) * 729
    if bad_code != 2 or bad.get('code') != 'QUBIT_CAPACITY' or str(control_qubits) not in bad.get('message', ''):
        raise ValueError('Initial-data capacity control failed: ' + str(bad))
    return {'status': 'WITNESS_REFUSED_AFTER_INITIAL_DATA_GATE', 'run': actual,
            'exit_code': code, 'over_capacity_control': bad,
            'over_capacity_exit_code': bad_code, 'source_derived_initial_data': expected_data,
            'body_executed': False, 'resource_admitted': False}


def audit(with_vm):
    shared, main = checked_sources()
    candidate = STAGED / shared.name
    if candidate.read_text(encoding='utf-8') != repaired_source(read_program(shared).replace('\r\n', '\n')):
        raise ValueError('Candidate has changes outside the scoped workspace repair')
    if file_sha256(STAGED / main.name) != MAIN_BASELINE:
        raise ValueError('The staged entry source changed')
    point, entry_checks, old = derive(read_program(shared).replace('\r\n', '\n'), ge2021_scale())
    removed = (point['numWinMul'] - 1) * old['zone_stride']
    layout = dict(old['values'])
    for name in ('accBase', 'addBase', 'expWire', 'recBase', 'ctrl'):
        layout[name] -= removed
    initial = (layout['ctrl'] + 1) * 729
    inputs = STAGED / 'minimum_layout.inputs'
    values = {k: point[k] for k in ('bits', 'cm', 'wExp', 'wMul', 'gSep', 'pieceLen', 'numMults', 'numWinMul')}
    values.update(layout)
    inputs.write_text(''.join(f'{k}={v}\n' for k, v in values.items()), encoding='utf-8')
    generation = json.loads((STAGED / 'generation.json').read_text())
    for suffix in ('qppm', 'qec'):
        rows = [r for r in generation if r['stage'] == suffix]
        if len(rows) != 2 or any(r['exit_code'] != 0 for r in rows) or rows[0]['sha256'] != rows[1]['sha256']:
            raise ValueError('Expected two equal successful generations per stage')
        if file_sha256(STAGED / ('GE2021.' + suffix)) != rows[0]['sha256']:
            raise ValueError('Generated stage no longer matches its receipt')
    system = json.loads((STAGED / 'system.json').read_text())
    if system['qec_sha256'] != file_sha256(STAGED / 'GE2021.qec'):
        raise ValueError('System compilation did not use this repaired QEC')
    if with_vm and system['status'] != 'PASS':
        raise ValueError('System compilation must finish before the VM check')
    command = system['command']
    for option, saved in (('--machine', INPUTS / 'input.machine'),
                          ('--system-spec', INPUTS / 'input.sysspec')):
        if file_sha256(Path(command[command.index(option) + 1])) != file_sha256(saved):
            raise ValueError('Saved reproduction input differs from the actual compiler input')
    result = {
        'generated_at': datetime.now(timezone.utc).isoformat(),
        'status': 'STAGED_EXECUTABLE_WORKSPACE_REPAIR',
        'installed_in_canonical_source': False, 'full_paper_validation': False,
        'formal_proof': False, 'source_contract_admitted': False,
        'canonical_shared_sha256': BASELINE, 'staged_shared_sha256': file_sha256(candidate),
        'reproduction_input_hashes': {str(p.relative_to(ROOT)): file_sha256(p)
                                     for p in (INPUTS / 'input.machine', INPUTS / 'input.sysspec')},
        'audit_tool_sha256': file_sha256(Path(__file__)),
        'staged_source': str((STAGED / main.name).relative_to(ROOT)),
        'scope': 'Share the returned-zero lookup workspace between sequential windows. Keep table addresses, source-window indices, measurement records and all arithmetic/width/exponent clauses unchanged.',
        'source_changes': {'body_addresses': 8, 'zone_definition': 1, 'layout_and_contract_occurrences': 24},
        'paper_basis': {'path': 'Library/1905.09749/source/main.tex',
                        'interpretation': 'Lookup output is uncomputed before the next lookup-addition.'},
        'source_derived_layout': {'old': old['values'], 'staged': layout,
                                 'logical_slots_removed': removed,
                                 'old_initial_physical_data': old['physical_data_qubits'],
                                 'staged_initial_physical_data': initial, 'machine_qubits': 20_000_000},
        'remaining_entry_contract_failures': entry_checks,
        'generation': generation, 'system_compilation': system,
        'vm': check_vm(system, inputs, initial) if with_vm else {'status': 'NOT_RUN'},
        'channel_regression': {'command': 'Set GE_WORKSPACE_SOURCE to the staged .prog; python -m unittest scripts.tests.test_ge2021_workspace -v',
                               'log': str((STAGED / 'channel.log').relative_to(ROOT)),
                               'scope': 'Bounded coherent component execution of the OCaml-parsed authored circuit; every outcome in a two-window 1024-branch case and two nonlinear 1024-branch cell cases; correlated complex spectator amplitudes; reset, phase and record negative controls.'},
        'formal_limitations': 'The existing source-bound Lean statements encode separate zones. They are preserved against the unchanged canonical source. The staged repair requires fresh source bindings and a sequential clean-workspace composition proof before installation.',
        'whole_program_peak_upper_bound': None, 'whole_program_runtime_ns': None,
        'missing': ['source-bound proof update and coordinated installation',
                    'padded coset/runway width and exponent-boundary source repairs',
                    'complete justified table and rotation inputs', 'positive full-body VM resource validation'],
    }
    test_path = STAGED / 'tests.json'
    if test_path.exists():
        test_receipt = json.loads(test_path.read_text())
        for path, digest in test_receipt['source_hashes'].items():
            if file_sha256(ROOT / path) != digest:
                raise ValueError('Regression receipt is stale: ' + path)
        result['regression_tests'] = test_receipt
    checked_sources()
    REPORT.write_text(json.dumps(result, indent=2) + '\n', encoding='utf-8')
    return {'status': result['status'], 'initial_data_qubits': initial,
            'logical_slots_removed': removed, 'vm': result['vm']['status'],
            'report': str(REPORT.relative_to(ROOT))}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--stage', action='store_true')
    parser.add_argument('--vm', action='store_true')
    parser.add_argument('--tests', action='store_true')
    parser.add_argument('--compile', action='store_true')
    args = parser.parse_args()
    if sum((args.stage, args.vm, args.tests, args.compile)) > 1:
        parser.error('--stage, --compile, --tests and --vm are separate steps')
    result = (stage() if args.stage else tests() if args.tests else
              compile_stages() if args.compile else audit(args.vm))
    print(json.dumps({'status': result['status'], 'runs': len(result['runs'])}
                     if args.tests else result))
