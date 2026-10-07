"""Real paper code/scale targets, plus a full-width d=27 readout resource probe.

This is not the complete Shor workload. The artifact preserves that distinction
and never substitutes a distance-3 code or claims a paper comparison factor.
"""
import ast
from datetime import datetime, timezone
import hashlib
import json
import math
from pathlib import Path
import re
import sys
import warnings
from types import SimpleNamespace
from typing import Optional

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from ftq_vm.symbolic import build, run
from ftq_vm.paper_inputs import inspect, profiles
from scripts.program_sources import read_program_bytes, write_program

DEST = ROOT / 'FormalRV/Audit/Resource/PaperInputs/GE2021/ResourceScale'
ESTIMATOR = ROOT / 'Library/1905.09749/source/anc/estimate_costs.py'


def stage_text(path):
    """`path.read_text(encoding='utf-8')` of a program stage that may be a folder (program_sources.py)."""
    return read_program_bytes(path).decode('utf-8').replace('\r\n', '\n').replace('\r', '\n')


def ge2021_scale():
    # Execute only the original paper's two pure workload functions. No optimizer,
    # plotting, estimator parameter sweep or side effects are loaded.
    with warnings.catch_warnings():
        warnings.simplefilter('ignore', SyntaxWarning)
        tree = ast.parse(ESTIMATOR.read_text(encoding='utf-8'))
    names = {'eh_rsa', 'compute_deviation_properties'}
    nodes = [n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name in names]
    if {n.name for n in nodes} != names:
        raise ValueError('paper estimator workload functions changed')
    ctx = dict(math=math, Optional=Optional, CostEstimate=SimpleNamespace,
               Parameters=SimpleNamespace, DeviationProperties=SimpleNamespace,
               estimate_best_problem_cost=lambda n, n_e, error: SimpleNamespace(n=n, n_e=n_e))
    exec(compile(ast.Module(body=nodes, type_ignores=[]), str(ESTIMATOR), 'exec'), ctx)
    params = ctx['eh_rsa'](2048, 0.001)
    # Selected RSA-2048 row: deviation offset=4, windows=5, runway separation=1024.
    # (x-1).bit_length() is exact ceil(log2(x)); no floating-rounding assumption.
    params.deviation_padding = (params.n * params.n * params.n_e - 1).bit_length() + 4
    params.runway_sep = 1024
    params.exp_window = params.mul_window = 5
    layout = ctx['compute_deviation_properties'](params)
    return dict(bits=params.n, exponent_bits=params.n_e, cm=params.deviation_padding,
                gSep=params.runway_sep, pieceLen=layout.piece_len,
                piece_count=layout.piece_count, logical_register_bits=layout.reg_len,
                readout_register_slots=layout.piece_count * (2 * layout.piece_len + 1),
                wExp=5, wMul=5, numMults=(params.n_e + 4) // 5,
                source=str(ESTIMATOR.relative_to(ROOT)),
                source_sha256=hashlib.sha256(ESTIMATOR.read_bytes()).hexdigest(),
                function_lines={n.name: n.lineno for n in nodes})


def instantiate_readout(scale):
    original = ROOT / 'FormalRV/Examples/GE2021Readout/readout.sysprog'
    qec = ROOT / 'FormalRV/Examples/GE2021Readout/readout.qec'
    if 'Surface [[729,1,27]]:' not in stage_text(qec):
        raise ValueError('readout input is not the paper distance-27 code')
    witness = dict(bits=scale['bits'], gSep=scale['gSep'], pieceLen=scale['pieceLen'],
                   pBase=0, wBase=0, numMults=scale['numMults'], cb=0,
                   dataBlocks=scale['readout_register_slots'])
    line = 'witness ' + ', '.join(f'{k}={v}' for k, v in witness.items())
    old = stage_text(original)
    new, count = re.subn(r'(?m)^witness .+$', line, old)
    if count != 1:
        raise ValueError('expected exactly one parametric witness')
    # Only witness substitution, not code-distance relabeling or rescheduling.
    assert re.sub(r'(?m)^witness .+$', '', new) == re.sub(r'(?m)^witness .+$', '', old)
    path = DEST / 'readout_rsa2048.sysprog'
    path.parent.mkdir(parents=True, exist_ok=True)
    write_program(path, new)
    return path, dict(scope='Standalone readout of one RSA-2048-size register; not full Shor',
                      code=[729, 1, 27], witness=witness,
                      instructions_changed=False, machine_changed=False,
                      source_sysprog_sha256=hashlib.sha256(read_program_bytes(original)).hexdigest(),
                      source_qec_sha256=hashlib.sha256(read_program_bytes(qec)).hexdigest())


def main():
    scale = ge2021_scale()
    path, binding = instantiate_readout(scale)
    exe = build()
    report, code = run(path, exe, validate_resources=True)
    if code or report.get('status') != 'RESOURCE_VALIDATED':
        raise ValueError(f'RSA-width readout did not pass resource admission: {report}')
    # Actual distance-27, RSA-width resource sensitivity, not tiny d=3 stand-ins.
    from tempfile import TemporaryDirectory
    controls = []
    variants = [('qubits', 20000000, report.get('peak_qubits_upper_bound', 1)-1, 'total'),
                ('max_parallel_gates', 96, 95, 'total'), ('decoders', 12, 11, 'total'),
                ('classical_data_bandwidth', 192, 191, 'bits/us'),
                ('qubit_routing_bandwidth', 12, 11, 'qubits/us'),
                ('ancilla_bandwidth', 20, 19, 'qubits/us')]
    with TemporaryDirectory() as directory:
        temporary = Path(directory) / 'control.sysprog'
        text = stage_text(path)
        for field, old, new, unit in variants:
            needle = f'{field}: {old} {unit}'
            if needle not in text:
                raise ValueError(f'machine mutation did not match {field}')
            temporary.write_text(text.replace(needle, f'{field}: {new} {unit}', 1), encoding='utf-8')
            invalid, exit_code = run(temporary, exe, validate_resources=True)
            if exit_code != 2 or invalid.get('code') != 'CAPACITY_NOT_ADMITTED':
                raise ValueError(f'capacity mutation was not rejected: {field}: {invalid}')
            controls.append(dict(field=field, capacity=new, unit=unit,
                                 code=invalid['code'], message=invalid['message'],
                                 input_sha256=invalid['source_sha256']))
    checks = [inspect(p['id'], ROOT / p['legacy_qec'], ROOT / p['legacy_sysprog'])
              for p in profiles().values()]
    result = dict(status='PARTIAL', generated_at=datetime.now(timezone.utc).isoformat(),
                  full_paper_resource_conclusions=0,
                  paper_input_checks=checks, ge2021_source_workload=scale,
                  scaled_readout_binding=binding, scaled_readout_vm=report,
                  scaled_machine_negative_controls=controls)
    (DEST / 'AUDIT.json').write_text(json.dumps(result, indent=2) + '\n', encoding='utf-8')
    print(json.dumps(dict(status=result['status'], workload=scale,
                         scaled_readout=report,
                         rejected_scaled_capacity_mutations=len(controls),
                         paper_comparisons_allowed=[p['paper_comparison_allowed'] for p in checks]), indent=2))
    return code


if __name__ == '__main__':
    raise SystemExit(main())
