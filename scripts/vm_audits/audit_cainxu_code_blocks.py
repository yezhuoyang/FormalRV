"""The Cain-Xu codes LP24 and BB18, and a `.qec` program that extracts one block of either.

The check matrices come from the paper's polynomials. Logical bases are reused
from existing repository data, then checked by the native compiler. No distance
lower bound, heterogeneous surgery, or noise threshold is inferred here.
"""
import argparse
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from scripts.program_sources import read_program_bytes, write_program

# Library/ is not tracked; a checkout names the paper's folder by its arXiv id or by the paper
PAPER = next((p for p in (ROOT / 'Library/2603.28627/source/main.tex', ROOT / 'Library/CainXu2026/source/main.tex')
              if p.exists()), ROOT / 'Library/2603.28627/source/main.tex')
BASIS = ROOT / 'FormalRV/QEC/Codes/LiftedProduct/LP24BasisImport.lean'
BB_SOURCE = ROOT / 'FormalRV/QEC/Codes/BB18.qec'
SEED = [[57, 75, 42, 80, 7, 67, 27], [57, 73, 34, 12, 27, 50, 87],
        [21, 53, 70, 18, 1, 3, 18]]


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


def extraction(name):
    """One block of the code `name`, its checks extracted `rounds` times and decoded, as `.qec` text."""
    check_paper_parameters()
    if name=='LP24':
        n,k,d = 5278,1480,24
        hx,hz = lp_checks(SEED,91)
        lx,lz = read_lp_basis()
        # LP24's basis is in orbit form: the lift shift of order 91 acts on 16 free orbits
        symmetry = ('sigma', 91, 16)
    else:
        n,k,d = 248,10,18
        hx,hz = bb_checks(31,4,[(0,0),(6,1),(27,0)],[(0,2),(15,3),(24,0)])
        lx,lz = read_bb_basis_and_check(hx,hz)
        symmetry = None
    checks = len(hx)+len(hz)
    return ('params rounds\nwitness rounds=1\n'+declaration(name,n,k,d,hx,hz,lx,lz,symmetry)+
            f'\nprogram[LogicData: 1, c: 0, ancilla: {checks}*rounds] ({name}[1] LogicData):\n'
            f'  extract LogicData[0][0] rounds=rounds using ancilla[0,{checks}*rounds) -> syndrome[0,{checks}*rounds)\n'
            f'  decode rounds=rounds syndrome[0,{checks}*rounds)\n')


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('code',choices=['LP24','BB18'])
    parser.add_argument('output',type=Path,help='the .qec program to write')
    args=parser.parse_args()
    write_program(args.output,extraction(args.code))
    return 0


if __name__=='__main__':
    raise SystemExit(main())
