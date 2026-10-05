"""Stage the GE exponent repair on the checked workspace candidate.

Canonical sources remain frozen for concurrent source-bound Lean builds. This
changes authored .prog only; downstream stages must be emitted by OCaml.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import difflib
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time

ROOT = next(p for p in Path(__file__).resolve().parents if (p / 'lakefile.toml').is_file())
sys.path.insert(0, str(ROOT))
from scripts.program_sources import read_program
from FormalRV.Audit.GidneyEkera2021.Resource.Tools.check_workspace_reuse import (
    checked_sources, repaired_source, compile_stages)
from FormalRV.Audit.GidneyEkera2021.Resource.Tools.check_execution_inputs import paper_exponent_registers
from scripts.vm_audits.audit_resource_paper_scale import ge2021_scale
from ftq_vm.symbolic import file_sha256, run, EXE

STAGED = ROOT / 'compiler/_scratch/three_paper_pipeline/exponent_boundaries'
REPORTS = ROOT / 'FormalRV/Audit/GidneyEkera2021/Resource/Reports'


def replace_once(text, old, new):
    if text.count(old) != 1:
        raise ValueError('Source changed; expected one occurrence: ' + old[:100])
    return text.replace(old, new)


def exponent_source(shared, main):
    shared = replace_once(shared,
        'define geExpWord(wExp, nA, numMults, m, e) = rev(e, wExp)*2^(if m*wExp < nA then nA - (m + 1)*wExp else numMults*wExp - (m + 1)*wExp)',
        'define geExpWord(wExp, start, width, m, e) = Σ i < wExp . (if m*wExp + i < start then 0 else (if m*wExp + i < start + width then bit(e, i)*2^(start + width - 1 - (m*wExp + i)) else 0))')
    shared = replace_once(shared,
        'define geFactor(N, g, gInv, wExp, nA, numMults, m, e) = if m*wExp < nA then g^geExpWord(wExp, nA, numMults, m, e)%N else gInv^((N + 1)*geExpWord(wExp, nA, numMults, m, e))%N',
        'define geFactor(N, g, gInv, wExp, nA, nE, m, e) = (g^geExpWord(wExp, 0, nA, m, e)*gInv^((N + 1)*geExpWord(wExp, nA, nE - nA, m, e)))%N')
    table_line = next(line for line in shared.splitlines() if line.startswith('define geTableValue('))
    shared = replace_once(shared, table_line, table_line.replace('numMults', 'nE'))

    start = shared.index('program ge2021Ideal[')
    end = shared.index('gadget cosetPrepFromZero[')
    program = shared[start:end]
    for old, new in [
        ('hadamards(expWire, numMults*wExp)', 'hadamards(expWire, nA + ehL)'),
        ('gIdealIQFT(wExp, expWire, numMults, nA)', 'gIdealIQFT(expWire, nA, nA + ehL)'),
        ('gExpAllMeasure(wExp, expWire, recBase, numMults,',
         'gExpAllMeasure(1, expWire, recBase, nA + ehL,'),
        ('          + numMults*wExp) @ id()', '          + nA + ehL) @ id()'),
        ('  ∧  nA%wExp = 0', ''),
        ('nA, numMults, m, pass, k, a))', 'nA, nA + ehL, m, pass, k, a))'),
        ('numMults*wExp - nA = ehL', 'numMults = ceilDiv(nA + ehL, wExp)'),
        ('+ numMults*wExp + regWidth(bits, gSep, pieceLen)',
         '+ nA + ehL + regWidth(bits, gSep, pieceLen)'),
        ('+ numMults*wExp))', '+ nA + ehL))'),
        ('+ numMults*wExp + 1', '+ nA + ehL + 1'),
        ('+ 2*numMults*wExp,', '+ 2*(nA + ehL),'),
    ]:
        # The records expression occurs both in requires and in the meas bound.
        expected = 2 if old == '+ numMults*wExp + regWidth(bits, gSep, pieceLen)' else 1
        if program.count(old) != expected:
            raise ValueError('Unexpected entry-contract replacement count: ' + old)
        program = program.replace(old, new)
    for fn in ('tIdealRead', 'cliffIdealRead', 'rotIdealRead'):
        program = replace_once(program, f'Σ m < numMults . {fn}(wExp, nA, m)',
                               f'Σ m < nA + ehL . {fn}(1, nA, m)')
    shared = shared[:start] + program + shared[end:]

    shared = replace_once(shared,
        'gadget gIdealIQFT[q: expWire + numMults*wExp](wExp, expWire, numMults, nA):\n'
        '  for 0 ≤ m < numMults:\n'
        '    gIdealIQFTRead(wExp, expWire, m, nA) @ id()',
        'gadget gIdealIQFT[q: expWire + nE](expWire, nA, nE):\n'
        '  for 0 ≤ m < nE:\n'
        '    gIdealIQFTRead(1, expWire, m, nA) @ id()')
    start = shared.index('spec gIdealIQFT:\n')
    end = shared.index('gadget gExpAllMeasure[')
    spec = shared[start:end].replace('numMults*wExp', 'nE')
    spec = replace_once(spec, '  ∧  0 < wExp', '')
    spec = replace_once(spec, 'nA%wExp = 0  ∧  ', '')
    for fn in ('tIdealRead', 'cliffIdealRead', 'rotIdealRead'):
        spec = replace_once(spec, f'Σ m < numMults . {fn}(wExp, nA, m)',
                            f'Σ m < nE . {fn}(1, nA, m)')
    shared = shared[:start] + spec + shared[end:]

    # The closed-form read contract describes a window wholly within a register.
    # Whole-program IQFT now calls it one bit at a time, satisfying this guard.
    main = replace_once(main, 'requires  0 < nA  ∧  0 < wExp',
        'requires  0 < nA  ∧  0 < wExp\n'
        '              ∧  m*wExp//nA = ((m + 1)*wExp - 1)//nA')
    return shared, main


def stage():
    shared_path, main_path = checked_sources()
    base_shared = repaired_source(read_program(shared_path).replace('\r\n', '\n'))
    base_main = read_program(main_path).replace('\r\n', '\n')
    shared, main = exponent_source(base_shared, base_main)
    STAGED.mkdir(parents=True, exist_ok=True)
    patch = []
    for name, baseline, content in [('GE2021.shared.prog', base_shared, shared),
                                    ('GE2021.prog', base_main, main)]:
        path = STAGED / name
        wanted = content.encode('utf-8')
        if path.exists() and path.read_bytes() != wanted:
            raise ValueError('Refusing to overwrite a different staged source: ' + str(path))
        path.write_bytes(wanted)
        patch.extend(difflib.unified_diff(baseline.splitlines(keepends=True),
                                         content.splitlines(keepends=True),
                                         fromfile='workspace_reuse/' + name,
                                         tofile='exponent_boundaries/' + name))
    (REPORTS / 'EXPONENT_BOUNDARIES_SOURCE.patch').write_text(''.join(patch), encoding='utf-8')
    checked_sources()
    return {'status': 'STAGED', 'canonical_unchanged': True,
            'sources': {p.name: hashlib.sha256(p.read_bytes()).hexdigest()
                        for p in sorted(STAGED.glob('*.prog'))},
            'new_primitive_syntax': False, 'formal_proof': 'NOT_ESTABLISHED',
            'full_paper_admission': False}


def test_components():
    stage()
    binary = ROOT / 'compiler/_build_three_paper_preflight/default'
    paths = [STAGED / 'GE2021.prog', STAGED / 'GE2021.shared.prog',
        Path(__file__), ROOT / 'scripts/generators/ge2021_tables.py',
        ROOT / 'scripts/tests/test_ge2021_exponent_boundaries.py',
        ROOT / 'scripts/tests/test_ge2021_workspace.py',
        ROOT / 'scripts/tests/qparamspec_component_expr.py',
        ROOT / 'compiler/test/prog_channel_export.ml', binary / 'test/prog_channel_export.exe',
        ROOT / 'compiler/test/test_generation_cli.py', binary / 'bin/prepare_qppm.exe',
        binary / 'bin/main.exe']
    hashes = {str(p.relative_to(ROOT)): file_sha256(p) for p in paths}
    rows = []
    for name, command, extra in [
        ('exponent', [sys.executable, '-m', 'unittest', 'scripts.tests.test_ge2021_exponent_boundaries', '-v'], {}),
        ('workspace', [sys.executable, '-m', 'unittest', 'scripts.tests.test_ge2021_workspace', '-v'],
         {'GE_WORKSPACE_SOURCE': str(STAGED / 'GE2021.prog')}),
        ('generation', [sys.executable, str(ROOT / 'compiler/test/test_generation_cli.py'), '-v'],
         {'PROGC_BIN': str(binary / 'bin/main.exe')})]:
        log = STAGED / (name + '_tests.log')
        start = time.monotonic()
        with log.open('w', encoding='utf-8') as out:
            proc = subprocess.run(command, cwd=ROOT, env=os.environ | extra,
                                  stdout=out, stderr=subprocess.STDOUT, timeout=120)
        rows.append(dict(name=name, command=command, environment=extra,
                         exit_code=proc.returncode, wall_seconds=time.monotonic() - start,
                         log=str(log.relative_to(ROOT)), log_sha256=file_sha256(log)))
        if proc.returncode:
            raise ValueError('Regression failed; inspect ' + str(log))
    if hashes != {str(p.relative_to(ROOT)): file_sha256(p) for p in paths}:
        raise ValueError('Regression inputs changed during execution')
    receipt = dict(status='PASS', generated_at=datetime.now(timezone.utc).isoformat(),
                   runs=rows, source_hashes=hashes)
    (STAGED / 'tests.json').write_text(json.dumps(receipt, indent=2) + '\n', encoding='utf-8')
    return receipt


def audit_vm():
    source = stage()
    generation = json.loads((STAGED / 'generation.json').read_text())
    for suffix in ('qppm', 'qec'):
        rows = [r for r in generation if r['stage'] == suffix]
        if len(rows) != 2 or any(r['exit_code'] != 0 for r in rows) or rows[0]['sha256'] != rows[1]['sha256']:
            raise ValueError('Missing or nonrepeating generation: ' + suffix)
        for row in rows:
            path = STAGED / ('GE2021' + ('.repeat' if row['repeat'] else '') + '.' + suffix)
            if file_sha256(path) != row['sha256']:
                raise ValueError('Generated bytes changed: ' + str(path))
    system = json.loads((STAGED / 'system.json').read_text())
    if system['status'] != 'PASS':
        raise ValueError('Full system compilation has not passed')
    for name, sha in system['input_hashes'].items():
        if file_sha256(ROOT / name) != sha:
            raise ValueError('Compilation input changed: ' + name)
    sysprog = STAGED / 'GE2021.sysprog'
    if file_sha256(sysprog) != system['sysprog_sha256']:
        raise ValueError('Generated system changed')
    tests = json.loads((STAGED / 'tests.json').read_text())
    if tests['status'] != 'PASS':
        raise ValueError('Component regressions have not passed')
    for name, sha in tests['source_hashes'].items():
        if file_sha256(ROOT / name) != sha:
            raise ValueError('Component test input changed: ' + name)

    point = ge2021_scale() | paper_exponent_registers()
    point['nA'] = point['ehM'] + point['ehL']
    if point['exponent_bits'] != point['nA'] + point['ehL']:
        raise ValueError('Paper exponent split changed')
    if point['numMults'] != (point['exponent_bits'] + point['wExp'] - 1) // point['wExp']:
        raise ValueError('Paper exponent allocation changed')
    # Recompute the shared-workspace layout from the hash-pinned authored source
    # and primary paper point. It is unchanged by this exponent-only repair.
    register = point['readout_register_slots']
    address = point['wExp'] + point['wMul']
    stride = 2*address + 2**(address//2) + 2**(address - address//2)
    values = {k: point[k] for k in ('bits', 'cm', 'wExp', 'wMul', 'gSep', 'pieceLen', 'numMults')}
    values.update(numWinMul=(point['logical_register_bits'] + point['wMul'] - 1)//point['wMul'],
                  pBase=0, wBase=register, addrZone=2*register, accBase=2*register + stride)
    values['addBase'] = values['accBase'] + point['bits']
    values['expWire'] = values['addBase'] + point['bits'] + 1
    values['recBase'] = values['expWire'] + point['numMults']*point['wExp']
    values['ctrl'] = values['recBase'] + point['numMults']*point['wExp']
    # Bind additional paper-derived scalars only. The remaining physical inputs
    # and arithmetic preconditions still prevent a complete execution witness.
    values.update({k: point[k] for k in ('nA', 'ehM', 'ehL')})
    values.update(W=point['bits'], tSize=2**(point['wExp'] + point['wMul']))
    source_shared = (STAGED / 'GE2021.shared.prog').read_text(encoding='utf-8')
    for clause in ('gSep = bits', 'pieceLen = bits', 'N*2^cm ≤ 2^bits',
                   'numMults = ceilDiv(nA + ehL, wExp)'):
        if clause not in source_shared:
            raise ValueError('Source constraint changed: ' + clause)
    inputs = STAGED / 'minimum_layout.inputs'
    inputs.write_text(''.join(f'{k}={v}\n' for k, v in values.items()), encoding='utf-8')
    result, code = run(sysprog, EXE, inputs=inputs, validate_resources=True, timeout=120)
    if code != 2 or result.get('code') != 'WITNESS':
        raise ValueError('Expected missing-input preflight: ' + str(result))
    over = STAGED / 'over_capacity.inputs'
    over_values = values | {'ctrl': 20_000_000 // 729}
    over.write_text(''.join(f'{k}={v}\n' for k, v in over_values.items()), encoding='utf-8')
    negative, negative_code = run(sysprog, EXE, inputs=over, validate_resources=True, timeout=120)
    if negative_code != 2 or negative.get('code') != 'QUBIT_CAPACITY':
        raise ValueError('Initial-data negative control failed: ' + str(negative))
    checked_sources()
    report = dict(generated_at=datetime.now(timezone.utc).isoformat(),
        status='STAGED_EXPONENT_COMPONENTS_AND_COMPILATION_PASS_VM_INPUTS_MISSING',
        source=source, paper_point=point, generation=generation, system=system, tests=tests,
        new_primitive_syntax=False, canonical_source_modified=False,
        formal_proof=False, full_paper_validation=False, vm_body_executed=False,
        resolved_candidate_conflicts=['nA need not be divisible by wExp',
                                     'Actual exponent length is 3029; allocation is 3030 with one zero padding bit'],
        remaining_entry_conflicts=['gSep=1024 but bits=2048',
                                  'pieceLen=1062 but bits=2048',
                                  'A 2048-bit modulus with 38 padding bits cannot fit in the current 2048-bit preparation'],
        native_vm=dict(executable=str(EXE.relative_to(ROOT)), executable_sha256=file_sha256(EXE),
            inputs=str(inputs.relative_to(ROOT)), inputs_sha256=file_sha256(inputs),
            result=result, exit_code=code, initial_physical_data_qubits=(values['ctrl'] + 1)*729,
            negative_control=dict(inputs=str(over.relative_to(ROOT)), inputs_sha256=file_sha256(over),
                                  result=negative, exit_code=negative_code)),
        remaining_physical_work=['Padded coset preparation and runway folding',
            'Complete justified table, synthesis and execution inputs',
            'Paper semiclassical Fourier schedule and recycling of exponent-window qubits',
            'Paper-faithful physical schedule and budgets',
            'Source-bound proof rebinding and canonical installation'])
    (REPORTS / 'EXPONENT_BOUNDARIES_AUDIT.json').write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    return report


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--stage', action='store_true')
    parser.add_argument('--compile', action='store_true')
    parser.add_argument('--tests', action='store_true')
    parser.add_argument('--vm', action='store_true')
    args = parser.parse_args()
    if not (args.stage or args.compile or args.tests or args.vm):
        parser.error('choose --stage, --compile, --tests and/or --vm')
    result = stage()
    if args.compile:
        result['compilation'] = compile_stages(STAGED)
    if args.tests:
        result['tests'] = test_components()
    if args.vm:
        report = audit_vm()
        result['audit_status'] = report['status']
        result['native_vm'] = report['native_vm']
    print(json.dumps(result, indent=2))
