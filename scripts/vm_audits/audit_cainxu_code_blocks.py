"""Compile actual Cain-Xu LP24/BB18 extraction; no full-paper claim.

The check matrices come from the paper's polynomials. Logical bases are reused
from existing repository data, then checked by the native compiler. No distance
lower bound, heterogeneous surgery, or noise threshold is inferred here.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from ftq_vm.symbolic import build, run
from scripts.program_sources import read_program_bytes, write_program

DEST = ROOT / 'FormalRV/Audit/Resource/PaperInputs/components/CainXu2026Codes'
# Library/ is not tracked; a checkout names the paper's folder by its arXiv id or by the paper (the hash is recorded)
PAPER = next((p for p in (ROOT / 'Library/2603.28627/source/main.tex', ROOT / 'Library/CainXu2026/source/main.tex')
              if p.exists()), ROOT / 'Library/2603.28627/source/main.tex')
BASIS = ROOT / 'FormalRV/QEC/Codes/LiftedProduct/LP24BasisImport.lean'
BB_SOURCE = ROOT / 'FormalRV/QEC/Codes/BB18.qec'
MACHINE = ROOT / 'FormalRV/Audit/Resource/PaperInputs/components/CainXu2026Surface7/input.machine'
# FORMALRV_AUDIT_QEC_SYS: an already built qec_sys executable to use instead of building one here
COMPILER = (Path(os.environ['FORMALRV_AUDIT_QEC_SYS']) if os.environ.get('FORMALRV_AUDIT_QEC_SYS')
            else ROOT / 'compiler/_build_resource_audit_fast/default/bin/qec_sys.exe')
SEED = [[57, 75, 42, 80, 7, 67, 27], [57, 73, 34, 12, 27, 50, 87],
        [21, 53, 70, 18, 1, 3, 18]]


def digest(path):
    return hashlib.sha256(read_program_bytes(path)).hexdigest()


def stage_text(path):
    """`path.read_text(encoding='utf-8')` of a program stage that may be a folder (program_sources.py)."""
    return read_program_bytes(path).decode('utf-8').replace('\r\n', '\n').replace('\r', '\n')


def check_paper_parameters():
    text = PAPER.read_text(encoding='utf-8')
    matrix = re.search(r'\\label\{eq:seed_lp24\}.*?\\begin\{pmatrix\}(.*?)\\end\{pmatrix\}', text, re.S)
    if not matrix or list(map(int,re.findall(r'x\^\{(\d+)\}',matrix[1]))) != sum(SEED,[]):
        raise ValueError('LP24 seed no longer matches the primary paper')
    for anchor in [r'a = 1 + x^6y + x^{27}',r'b = y^2 + x^{15}y^3 + x^{24}',
                   r'$l = 31$ and $m = 4$', r'x^{91}+1']:
        if anchor not in text:
            raise ValueError('paper code parameter anchor changed: '+anchor)


def lp_checks(seed, ell):
    """Sparse ring-level HGP(A,A-dagger), matching FrontendAlgebraic.liftedProduct."""
    r, c = len(seed), len(seed[0])
    if ell <= 0 or any(len(row) != c for row in seed):
        raise ValueError('invalid monomial seed')
    hx = [[(a*c+j)*ell+(t+seed[i][a]) % ell for a in range(c)] +
          [c*c*ell+(i*r+b)*ell+(t-seed[b][j]) % ell for b in range(r)]
          for i in range(r) for j in range(c) for t in range(ell)]
    hz = [[(i*c+a)*ell+(t+seed[j][a]) % ell for a in range(c)] +
          [c*c*ell+(b*r+j)*ell+(t-seed[b][i]) % ell for b in range(r)]
          for i in range(c) for j in range(r) for t in range(ell)]
    return hx, hz


def bb_checks(ell, m, a, b):
    n = ell*m
    def row(x, y, terms, sign):
        return [((x+sign*i) % ell)*m+(y+sign*j) % m for i, j in terms]
    hx = [row(x,y,a,1)+[n+q for q in row(x,y,b,1)]
          for x in range(ell) for y in range(m)]
    hz = [row(x,y,b,-1)+[n+q for q in row(x,y,a,-1)]
          for x in range(ell) for y in range(m)]
    return hx, hz


def support(bits):
    result = []
    while bits:
        bit = bits & -bits
        result.append(bit.bit_length()-1)
        bits ^= bit
    return result


def read_lp_basis():
    text = BASIS.read_text(encoding='utf-8')
    result = []
    for kind in ['x', 'z']:
        match = re.search(r'def lp24Imported_l'+kind+r'Bits : List Nat :=\s*\[(.*?)\]', text, re.S)
        if not match:
            raise ValueError('LP24 basis declaration missing')
        numbers = re.findall(r'0x[0-9a-fA-F]+', match[1])
        if len(numbers) != 1480:
            raise ValueError('LP24 basis has wrong dimension')
        result.append([support(int(x,16)) for x in numbers])
    return result


def read_bb_basis_and_check(hx, hz):
    text = stage_text(BB_SOURCE)
    declaration = re.search(r'^  BB18 \[\[248,10,18\]\]:(.*)', text, re.S|re.M)
    if not declaration:
        raise ValueError('BB18 concrete declaration missing')
    parsed = dict(X=[], Z=[], logX=[], logZ=[])
    for raw in declaration[1].splitlines():
        raw = raw.split('#')[0].strip()
        if not raw:
            continue
        match = re.fullmatch(r'(stab|log[ZX]\[\d+\])\s+([XZ]\[\d+\](?:[XZ]\[\d+\])*)', raw)
        if not match:
            raise ValueError('unrecognized BB18 row: '+raw)
        key = match[2][0] if match[1]=='stab' else match[1].split('[')[0]
        expected = key[-1]
        factors = re.findall(r'([XZ])\[(\d+)\]',match[2])
        if any(letter != expected for letter, _ in factors):
            raise ValueError('non-CSS BB18 row')
        parsed[key].append([int(q) for _,q in factors])
    if [sorted(r) for r in hx] != [sorted(r) for r in parsed['X']] or \
       [sorted(r) for r in hz] != [sorted(r) for r in parsed['Z']]:
        raise ValueError('paper BB18 polynomial construction differs from existing code data')
    if len(parsed['logX']) != 10 or len(parsed['logZ']) != 10:
        raise ValueError('BB18 logical basis is incomplete')
    return parsed['logX'], parsed['logZ']


def declaration(name, n, k, d, hx, hz, lx, lz, symmetry=None):
    lines = ['codes:', f'  {name} [[{n},{k},{d}]]:']
    for axis, rows in [('X',hx),('Z',hz)]:
        for row in rows:
            if len(set(row)) != len(row) or any(q<0 or q>=n for q in row):
                raise ValueError('invalid sparse check')
            lines.append('    stab    '+''.join(f'{axis}[{q}]' for q in row))
    for axis, rows in [('X',lx),('Z',lz)]:
        for i, row in enumerate(rows):
            lines.append(f'    log{axis}[{i}] '+''.join(f'{axis}[{q}]' for q in row))
    if symmetry:
        # `symmetry NAME of CODE shift=m labels=c`: the lift shift and the orbit labels of the basis
        # (scripts/generators/gen_lp24_orbit_basis.py); the surgery certificate checks it exactly (A-Y1)
        sym, shift, labels = symmetry
        lines.append(f'  symmetry {sym} of {name} shift={shift} labels={labels}')
    return '\n'.join(lines)+'\n'


def build_compiler():
    env = os.environ.copy()
    if os.name=='nt':
        env['PATH'] = str(Path(env['LOCALAPPDATA'])/'opam/4.14.1/bin')+os.pathsep+env['PATH']
    subprocess.run(['dune','build','--root',str(ROOT/'compiler'),
                    '--build-dir','_build_resource_audit_fast','bin/qec_sys.exe'],
                   env=env,check=True,capture_output=True,timeout=120)


def negative_controls(text, peak, exe):
    cases = [('qubit_capacity', text.replace('qubits: 11033 total',f'qubits: {peak-1} total',1)),
             ('decoder_capacity',text.replace('decoders: 4 total','decoders: 0 total',1)),
             ('classical_bandwidth',text.replace('classical_data_bandwidth: 1 bits/us',
                                               'classical_data_bandwidth: 0 bits/us',1)),
             ('routing_bandwidth',text.replace('qubit_routing_bandwidth: 1 qubits/us',
                                             'qubit_routing_bandwidth: 0 qubits/us',1)),
             ('ancilla_bandwidth',text.replace('ancilla_bandwidth: 1 qubits/us',
                                             'ancilla_bandwidth: 0 qubits/us',1)),
             ('gate_duration',text.replace('gate2q_ns: 50000 ns','gate2q_ns: 50001 ns',1)),
             ('missing_release',re.sub(r'(?m)^  @[^\n]*release_ancilla[^\n]*\n','',text,count=1))]
    results=[]
    with TemporaryDirectory() as directory:
        path=Path(directory)/'control.sysprog'
        for label,changed in cases:
            if changed==text:
                raise ValueError('mutation did not alter input: '+label)
            path.write_text(changed,encoding='utf-8')
            result,status=run(path,exe,validate_resources=True)
            if status!=2 or result.get('status')!='ERROR':
                raise ValueError(f'broken physical extraction was not rejected: {label}: {result}')
            results.append(dict(mutation=label,code=result['code'],message=result['message'],
                                input_sha256=result['source_sha256']))
    return results


def audit(name, exe):
    check_paper_parameters()
    if name=='LP24':
        n,k,d = 5278,1480,24
        hx,hz = lp_checks(SEED,91)
        lx,lz = read_lp_basis()
        basis_source = BASIS
    else:
        n,k,d = 248,10,18
        hx,hz = bb_checks(31,4,[(0,0),(6,1),(27,0)],[(0,2),(15,3),(24,0)])
        lx,lz = read_bb_basis_and_check(hx,hz)
        basis_source = BB_SOURCE
    folder = DEST/name
    folder.mkdir(parents=True,exist_ok=True)
    checks = len(hx)+len(hz)
    # LP24's basis is in orbit form (owner decision A1, 2026-10-07): the lift shift of order 91 over 16 free orbits
    symmetry = ('sigma', 91, 16) if name=='LP24' else None
    text = 'params rounds\nwitness rounds=1\n'+declaration(name,n,k,d,hx,hz,lx,lz,symmetry)
    text += (f'\nprogram[LogicData: 1, c: 0, ancilla: {checks}*rounds] ({name}[1] LogicData):\n'
             f'  extract LogicData[0][0] rounds=rounds using ancilla[0,{checks}*rounds) -> syndrome[0,{checks}*rounds)\n'
             f'  decode rounds=rounds syndrome[0,{checks}*rounds)\n')
    source = folder/'extraction.qec'
    write_program(source,text)
    machine = folder/'input.machine'
    machine.write_text('# Same fixed engineering machine as the existing Cain-Xu d=7 component.\n'+
                       '\n'.join(line for line in MACHINE.read_text().splitlines() if line.startswith('machine '))+'\n')
    spec = folder/'input.sysspec'
    caps = ('qubits: 11033 total, runtime: 1000000000000 ns, gates: 16 total, '
            'factories: 0 total, decoders: 4 total, classical_data_bandwidth: 1 bits/us, '
            'qubit_routing_bandwidth: 1 qubits/us, ancilla_bandwidth: 1 qubits/us')
    # Authored admission budgets, not claimed tight measurements. The VM computes
    # an independent bound and checks every body against these public budgets.
    spec.write_text(''.join(f'spec {g}:\n  resource {{ {caps} }}\n' for g in
                           ['surfaceRound','surfaceRoundLogicalAncilla'])+
                    'spec program:\n  resource { qubits: 11033 total, runtime: 1000000000000*rounds ns, '
                    'qubits_min: 0 total, runtime_min: 0 ns }\n')
    target = folder/'extraction.sysprog'
    start = time.perf_counter()
    log_path = ROOT/'compiler/_scratch'/f'{name}_extraction_compile.log'
    log_path.parent.mkdir(parents=True, exist_ok=True)
    with log_path.open('w',encoding='utf-8') as log:
        compiled = subprocess.run([str(COMPILER),str(source),'--machine',str(machine),
                                   '--system-spec',str(spec),'-o',str(target)],
                                  stdout=log,stderr=subprocess.STDOUT,text=True,timeout=180)
    if compiled.returncode:
        raise RuntimeError(log_path.read_text(encoding='utf-8')[-2000:])
    compile_seconds = time.perf_counter()-start
    reports = []
    original = stage_text(target)
    for rounds in [1,d]:
        path = target if rounds==1 else folder/'repeated.sysprog'
        if rounds!=1:
            changed,count = re.subn(r'(?m)^witness rounds=1$',f'witness rounds={rounds}',original)
            if count!=1:
                raise ValueError('round witness substitution failed')
            write_program(path,changed)
        result,status = run(path,exe,validate_resources=True)
        if status or result.get('status')!='RESOURCE_VALIDATED':
            raise RuntimeError(f'{name} rounds={rounds} failed native resource validation: {result}')
        expected_ops = rounds*(sum(map(len,hx+hz))+4*checks+len(hx))+1
        if result['dynamic_instruction_count']!=expected_ops:
            raise ValueError('dynamic operations differ from the complete declared check rows')
        reports.append(dict(rounds=rounds,vm=result,exit_code=status))
    controls=negative_controls(original,reports[0]['vm']['peak_qubits_upper_bound'],exe)
    oracle=None
    if name=='BB18':
        from ftq_vm.sysprog import execute,parse_source
        literal=execute(parse_source(target))
        bound=reports[0]['vm']
        if (literal['operations'],literal['peak_qubits'],literal['reserved_until_ns']) != \
           (bound['dynamic_instruction_count'],bound['peak_qubits_upper_bound'],bound['runtime_upper_bound_ns']):
            raise ValueError('independent literal VM disagrees with the BB18 symbolic bound')
        oracle={k:literal[k] for k in ['operations','peak_qubits','final_time_ns','reserved_until_ns']}
    receipt = dict(scope='code_extraction_component',code=[n,k,d],distance_status='paper_upper_bound',
                   check_rows=checks,check_weight=sorted({len(r) for r in hx+hz}),
                   paper_sha256=digest(PAPER),basis_source=str(basis_source.relative_to(ROOT)),
                   basis_sha256=digest(basis_source),qec_sha256=digest(source),
                   machine_sha256=digest(machine),spec_sha256=digest(spec),
                   compiler_sha256=digest(COMPILER),sysprog_sha256=digest(target),
                   compile_seconds=round(compile_seconds,6),results=reports,
                   rejected_mutations=controls,independent_literal_vm=oracle,
                   full_paper_comparison_allowed=False,
                   assumptions=['Fixed engineering machine values; no measured bandwidth claim.',
                                'Selected repetition count is not a proof of protection distance.',
                                'Memory/processor transfer and heterogeneous surgery are outside this component.'])
    (folder/'AUDIT.json').write_text(json.dumps(receipt,indent=2)+'\n')
    return receipt


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--code',choices=['LP24','BB18','all'],default='all')
    args=parser.parse_args()
    if not os.environ.get('FORMALRV_AUDIT_QEC_SYS'):
        build_compiler()
    exe=build()
    for name in (['BB18','LP24'] if args.code=='all' else [args.code]):
        result=audit(name,exe)
        print(json.dumps(dict(code=name,compile_seconds=result['compile_seconds'],
                             results=result['results']),indent=2),flush=True)
    return 0


if __name__=='__main__':
    raise SystemExit(main())
