"""Check GE2021 paper-point feasibility and the complete SysProg's initial data.

This does not construct a full execution witness, evaluate lookup tables, or
certify quantum semantics. It preserves the authored and generated programs.
"""
from __future__ import annotations

import argparse
import ast
from datetime import datetime, timezone
import json
import math
from pathlib import Path
import re
import io
import sys
import warnings

ROOT = next(p for p in Path(__file__).resolve().parents if (p/'lakefile.toml').is_file())
sys.path.insert(0, str(ROOT))
from scripts.program_sources import is_stage_folder, read_program
from ftq_vm.symbolic import build, file_sha256, run
from scripts.vm_audits.audit_resource_paper_scale import ge2021_scale

SOURCE = ROOT/'FormalRV/Audit/GidneyEkera2021/GE2021.shared.prog'
PAPER = ROOT/'Library/1905.09749/source/anc/estimate_costs.py'
DEST = ROOT/'FormalRV/Audit/Resource/PaperInputs/GE2021/ExecutionReadiness'
REPORT = ROOT/'FormalRV/Audit/GidneyEkera2021/Resource/Reports/EXECUTION_INPUT_AUDIT.json'


def normalized(text):
    return re.sub(r'\s+', '', text)


def anchor(text, clause):
    if normalized(clause) not in normalized(text):
        raise ValueError('Authored clause changed; review the audit: '+clause)
    compact = normalized(clause)
    for i, line in enumerate(text.splitlines(), 1):
        if compact in normalized(line):
            return dict(path=SOURCE.relative_to(ROOT).as_posix(), line=i, clause=clause)
    return dict(path=SOURCE.relative_to(ROOT).as_posix(), clause=clause)


def paper_exponent_registers():
    # Capture the local m/l values of the actual ancillary eh_rsa function.
    # Only that function is compiled; the expensive estimator is replaced by
    # a result constructor. No optimizer or guessed register split is run.
    with warnings.catch_warnings():
        warnings.simplefilter('ignore', SyntaxWarning)
        tree = ast.parse(PAPER.read_text(encoding='utf-8'))
    function = next(n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name=='eh_rsa')
    function.returns = None
    function.body[-1] = ast.Return(value=ast.Call(func=ast.Name(id='dict', ctx=ast.Load()),
        args=[], keywords=[ast.keyword(arg=k, value=ast.Name(id=v, ctx=ast.Load()))
                          for k,v in [('ehM','m'),('ehL','l'),('exponent_bits','n_e')]]))
    module=ast.fix_missing_locations(ast.Module(body=[function], type_ignores=[]))
    context={'math':math}
    exec(compile(module, str(PAPER), 'exec'), context)
    return context['eh_rsa'](2048, 0.001)


def derive(source, scale):
    entry=source.split('spec ge2021Ideal:',1)[1].split('\ngadget ',1)[0]
    anchor(source, 'program ge2021Ideal[q: ctrl + 1, c: recSlots]:')
    paper=paper_exponent_registers()
    assert paper['exponent_bits']==scale['exponent_bits']
    point={k:scale[k] for k in ['bits','cm','wExp','wMul','gSep','pieceLen','numMults']}
    point.update(paper)
    point['nA']=paper['ehM']+paper['ehL']
    point['numWinMul']=(scale['logical_register_bits']+point['wMul']-1)//point['wMul']
    checks=[]
    def equality(clause, left, right):
        anchor(entry, clause)
        checks.append(dict(source=anchor(source, clause), left=left, right=right,
                           satisfied=left==right))
    equality('gSep = bits', point['gSep'], point['bits'])
    equality('pieceLen = bits', point['pieceLen'], point['bits'])
    equality('nA%wExp = 0', point['nA']%point['wExp'], 0)
    equality('numMults*wExp - nA = ehL', point['numMults']*point['wExp']-point['nA'], point['ehL'])
    anchor(entry, 'N*2^cm ≤ 2^bits')
    checks.append(dict(source=anchor(source, 'N*2^cm ≤ 2^bits'), satisfied=False,
        derivation='Every 2048-bit modulus has N >= 2^2047. With cm=38, N*2^cm >= 2^2085 > 2^2048.',
        smallest_modulus_exponent=point['bits']-1,
        minimum_product_exponent=point['bits']-1+point['cm'], allowed_exponent=point['bits']))
    # This is only the minimum placement satisfying the authored layout
    # inequalities. Other source contracts are explicitly NOT admitted.
    anchor(source, 'regWidth(bits, gSep, pieceLen) = pieceCount(bits, gSep)*(2*pieceLen + 1)')
    anchor(source, 'zoneStride(wExp, wMul) = 2*(wExp + wMul) + 2^halfLo(wExp + wMul) + 2^halfHi(wExp + wMul)')
    clauses=['pBase + regWidth(bits, gSep, pieceLen) ≤ wBase',
             'wBase + regWidth(bits, gSep, pieceLen) ≤ addrZone',
             'addrZone + numWinMul*zoneStride(wExp, wMul) ≤ accBase',
             'accBase + bits ≤ addBase', 'addBase + bits + 1 ≤ expWire',
             'expWire + numMults*wExp ≤ recBase', 'recBase + numMults*wExp ≤ ctrl']
    layout_definition=next(line for line in source.splitlines() if line.startswith('define ge2021Layout('))
    for clause in clauses:
        anchor(layout_definition, clause)
    pieces=(point['bits']+point['gSep']-1)//point['gSep']
    register=pieces*(2*point['pieceLen']+1)
    address=point['wExp']+point['wMul']
    stride=2*address+2**(address//2)+2**(address-address//2)
    layout={'pBase':0,'wBase':register,'addrZone':2*register}
    layout['accBase']=layout['addrZone']+point['numWinMul']*stride
    layout['addBase']=layout['accBase']+point['bits']
    layout['expWire']=layout['addBase']+point['bits']+1
    layout['recBase']=layout['expWire']+point['numMults']*point['wExp']
    layout['ctrl']=layout['recBase']+point['numMults']*point['wExp']
    return point, checks, dict(values=layout, register_slots=register, zone_stride=stride,
        source=anchor(source, layout_definition), data_blocks=layout['ctrl']+1,
        physical_data_qubits=(layout['ctrl']+1)*27**2)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--sysprog', type=Path, default=ROOT/'compiler/_scratch/three_paper_pipeline/GE2021.adaptive.sysprog')
    args=parser.parse_args()
    sysprog=args.sysprog.resolve()
    source_before=file_sha256(SOURCE)
    paper_before=file_sha256(PAPER)
    source=read_program(SOURCE).replace('\r\n', '\n')
    scale=ge2021_scale()
    point, checks, layout=derive(source, scale)
    prior_path=ROOT/'FormalRV/Audit/Resource/Reports/THREE_PAPER_PIPELINE_CHECKPOINT.json'
    prior=json.loads(prior_path.read_text(encoding='utf-8'))['ge2021_system_attempt']
    if file_sha256(sysprog)!=prior['sysprog_sha256']:
        raise ValueError('SysProg differs from its compilation receipt; rebind the audit first')
    qec=Path(prior['command'][1])
    if file_sha256(qec)!=prior['qec_sha256']:
        raise ValueError('QEC differs from its compilation receipt')
    header=None
    with (io.StringIO(read_program(sysprog).replace('\r\n', '\n')) if is_stage_folder(sysprog)
          else sysprog.open(encoding='utf-8')) as stream:
        for line in stream:
            if line.startswith('program['):
                header=line.split(',',1)[0]
                break
    if normalized(header or '')!='program[data:(ctrl+1)*729':
        raise ValueError('Review changed SysProg initial-data expression')
    DEST.mkdir(parents=True, exist_ok=True)
    values={k:point[k] for k in ['bits','cm','wExp','wMul','gSep','pieceLen','numMults','numWinMul']}
    values.update(layout['values'])
    inputs=DEST/'minimum_layout.inputs'
    inputs.write_text(''.join(f'{k}={v}\n' for k,v in values.items()), encoding='utf-8')
    native=build()
    result, code=run(sysprog, native, inputs=inputs, validate_resources=True, timeout=120)
    expected=layout['physical_data_qubits']
    if code!=2 or result.get('code')!='QUBIT_CAPACITY' or str(expected) not in result.get('message',''):
        raise ValueError('Expected the independent VM to reject initial data: '+json.dumps(result))
    if file_sha256(SOURCE)!=source_before or file_sha256(PAPER)!=paper_before:
        raise ValueError('Authored or paper source changed during the audit')
    watched=[SOURCE,ROOT/'FormalRV/Audit/GidneyEkera2021/GE2021.prog',PAPER,
             Path(__file__),ROOT/'ftq_vm/ocaml/resource_vm.ml',ROOT/'ftq_vm/symbolic.py',qec]
    report=dict(generated_at=datetime.now(timezone.utc).isoformat(),
        status='INPUT_INCOMPATIBLE_AND_DATA_CAPACITY_REJECTED',
        full_paper_validation=False, full_resource_validation=False, formal_proof=False,
        source_contract_admitted=False, compiler_output_modified=False,
        paper_scale=scale, paper_point=point, entry_contract_checks=checks,
        minimum_authored_layout=layout, execution_inputs=inputs.relative_to(ROOT).as_posix(),
        execution_input_scope='Partial minimum layout for a necessary resource rejection; not a complete witness and not an admitted source-precondition instance.',
        compilation_receipt=dict(path=prior_path.relative_to(ROOT).as_posix(), historical_run=prior,
            current_system_compiler_rerun=False),
        native_vm=dict(exit_code=code, report=result),
        initial_data_excess_qubits=expected-20000000,
        whole_program_peak_upper_bound=None, whole_program_runtime_ns=None,
        interpretation='The complete historical compiled SysProg is rejected before body execution. This diagnoses the current transcription/layout; it does not refute the paper estimate or validate a simplified substitute.',
        missing=['consistent authored paper-point parameter and width contract',
                 'justified workspace reuse and corresponding source/layout update',
                 'complete modular lookup/phase and rotation-synthesis inputs after fixing feasibility'],
        source_hashes={p.relative_to(ROOT).as_posix():file_sha256(p) for p in watched})
    REPORT.parent.mkdir(parents=True, exist_ok=True)
    REPORT.write_text(json.dumps(report, indent=2)+'\n', encoding='utf-8')
    print(json.dumps(dict(status=report['status'], failed_entry_checks=sum(not c['satisfied'] for c in checks),
                         initial_data_qubits=expected, machine_qubits=20000000,
                         vm_code=result['code'], report=REPORT.relative_to(ROOT).as_posix())))


if __name__=='__main__':
    main()
