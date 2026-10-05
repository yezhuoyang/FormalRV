"""Check every code block of a `codes:` catalog (.qec) over GF(2).

usage: python scripts/artifact_checks/check_code_catalog.py CATALOG.qec [CATALOG.qec ...]

For each declared code `<Name> [[n,k,d]]:` it checks, exactly (no sampling):
  1. every row names data qubits in [0, n), none twice;
  2. every pair of stabilizers commutes (symplectic product over the shared support);
  3. every logical commutes with every stabilizer;
  4. k logicals of each kind, paired: X-bar_i anticommutes with Z-bar_j iff i = j;
  5. the GF(2) rank of the symplectic check matrix is n - k (bitset rows, pivot on the
     highest bit, so dependent checks are allowed but counted once);
  6. declared check phases tile [0, |stabs|) in order, with unique names and literal periods >= 1.
It does not check the distance or the signs' consistency (Code.check_wf checks the signs).
The catalog is read through scripts/program_sources.py, so a stage folder works too.
Exit status 1 when any check fails.
"""
import re
import sys
import time
from pathlib import Path


def repo_root():
    for p in Path(__file__).resolve().parents:
        if (p / 'scripts' / 'program_sources.py').is_file():
            return p
    raise RuntimeError('scripts/program_sources.py not found above ' + __file__)


sys.path.insert(0, str(repo_root()))
from scripts.program_sources import read_program  # noqa: E402

ROW = re.compile(r'([XYZ])\[(\d+)\]')
HEAD = re.compile(r'^  (\S+) \[\[(\d+),(\d+),(\d+)\]\]:$')
PHASE = re.compile(r'^phase (\S+) every (.+) checks \[(\d+),(\d+)\)$')


def parse_row(text):
    text = text.strip()
    negative = text.startswith('-')
    body = text[1:] if negative else text
    sites = [(int(q), letter) for letter, q in ROW.findall(body)]
    if ''.join(f'{l}[{q}]' for q, l in sites) != body:
        raise ValueError(f'malformed Pauli row `{text[:80]}`')
    return negative, sites


def parse_codes(text):
    codes, cur, inside = [], None, False
    for raw in text.replace('\r\n', '\n').split('\n'):
        if raw.strip() == 'codes:' and not raw.startswith(' '):
            inside = True
            continue
        if not inside:
            continue
        if raw and not raw.startswith(' '):
            break
        if not raw.strip():
            continue
        m = HEAD.match(raw)
        if m:
            cur = {'name': m.group(1), 'n': int(m.group(2)), 'k': int(m.group(3)), 'd': int(m.group(4)),
                   'stabs': [], 'logX': [], 'logZ': [], 'phases': []}
            codes.append(cur)
            continue
        t = raw.strip()
        if ' = canonical_' in t:
            continue
        if cur is None:
            raise ValueError('a code row before any header')
        if t.startswith('stab '):
            cur['stabs'].append(parse_row(t[5:]))
        elif t.startswith('logX[') or t.startswith('logZ['):
            j = t.index(']')
            key = t[:4]
            if int(t[5:j]) != len(cur[key]):
                raise ValueError(f'{cur["name"]}: {key} representatives are not numbered consecutively')
            cur[key].append(parse_row(t[j + 1:]))
        elif t.startswith('phase '):
            p = PHASE.match(t)
            if not p:
                raise ValueError(f'malformed phase row `{t}`')
            cur['phases'].append((p.group(1), p.group(2).strip(), int(p.group(3)), int(p.group(4))))
        else:
            raise ValueError(f'unknown code row `{t[:60]}`')
    return codes


def anticommute(a, b):
    return a != b


def pair_parities(rows_a, rows_b, same):
    """Map (i, j) -> 1 for each pair (row i of rows_a, row j of rows_b) whose symplectic product
    is odd, through a qubit index (the rows are sparse).  `same`: rows_a is rows_b, i < j."""
    index = {}
    for j, (_, sites) in enumerate(rows_b):
        for q, letter in sites:
            index.setdefault(q, []).append((j, letter))
    odd = {}
    for i, (_, sites) in enumerate(rows_a):
        for q, letter in sites:
            for j, other in index.get(q, ()):
                if (same and j <= i) or other == letter:
                    continue
                odd[(i, j)] = odd.get((i, j), 0) ^ 1
    return {p for p, v in odd.items() if v}


def symplectic_rank(n, rows):
    pivots = {}
    rank = 0
    for _, sites in rows:
        v = 0
        for q, letter in sites:
            if letter in 'XY':
                v ^= 1 << q
            if letter in 'ZY':
                v ^= 1 << (n + q)
        while v:
            top = v.bit_length() - 1
            p = pivots.get(top)
            if p is None:
                pivots[top] = v
                rank += 1
                break
            v ^= p
    return rank


def bits(n, sites):
    x = z = 0
    for q, letter in sites:
        if letter in 'XY':
            x |= 1 << q
        if letter in 'ZY':
            z |= 1 << q
    return x, z


def check(code):
    name, n, k = code['name'], code['n'], code['k']
    stabs, lx, lz = code['stabs'], code['logX'], code['logZ']
    problems = []
    for label, rows in (('check', stabs), ('logX', lx), ('logZ', lz)):
        for i, (_, sites) in enumerate(rows):
            qs = [q for q, _ in sites]
            if not qs:
                problems.append(f'{label} {i} is empty')
            if len(set(qs)) != len(qs):
                problems.append(f'{label} {i} repeats a qubit')
            if any(q < 0 or q >= n for q in qs):
                problems.append(f'{label} {i} leaves [0,{n})')
    bad = pair_parities(stabs, stabs, True)
    if bad:
        problems.append(f'{len(bad)} stabilizer pairs anticommute, e.g. {sorted(bad)[:3]}')
    logicals = lx + lz
    bad = pair_parities(logicals, stabs, False)
    if bad:
        problems.append(f'{len(bad)} logical/stabilizer pairs anticommute, e.g. {sorted(bad)[:3]}')
    if len(lx) != k or len(lz) != k:
        problems.append(f'k={k} but {len(lx)} logX and {len(lz)} logZ')
    else:
        xb = [bits(n, s) for _, s in lx]
        zb = [bits(n, s) for _, s in lz]
        wrong = 0
        for i, (ax, az) in enumerate(xb):
            for j, (bx, bz) in enumerate(zb):
                odd = bin((ax & bz) ^ (az & bx)).count('1') & 1
                if odd != (i == j):
                    wrong += 1
        if wrong:
            problems.append(f'{wrong} logical pairs break X-bar_i Z-bar_j anticommuting iff i = j')
        for label, group in (('X', xb), ('Z', zb)):
            clash = sum(1 for i in range(len(group)) for j in range(i + 1, len(group))
                        if bin((group[i][0] & group[j][1]) ^ (group[i][1] & group[j][0])).count('1') & 1)
            if clash:
                problems.append(f'{clash} pairs of logical {label} representatives anticommute')
    t = time.time()
    r = symplectic_rank(n, stabs)
    rank_s = time.time() - t
    if r != n - k:
        problems.append(f'check rank {r} != n - k = {n - k}')
    phases = code['phases']
    if phases:
        at, names = 0, set()
        for pname, period, lo, hi in phases:
            if not re.fullmatch(r'[A-Za-z_][A-Za-z0-9_]*', pname) or pname in names:
                problems.append(f'phase name `{pname}` is not a fresh identifier')
            names.add(pname)
            if lo != at or hi <= lo:
                problems.append(f'phase `{pname}` [{lo},{hi}) does not continue the tiling at {at}')
            if period.isdigit() and int(period) < 1:
                problems.append(f'phase `{pname}` has period {period} < 1')
            at = hi
        if at != len(stabs):
            problems.append(f'phases cover [0,{at}) of {len(stabs)} checks')
    return problems, r, rank_s


def main():
    if len(sys.argv) < 2:
        print(__doc__)
        return 2
    failed = False
    for path in sys.argv[1:]:
        t0 = time.time()
        codes = parse_codes(read_program(path))
        if not codes:
            print(f'{path}: no codes: section')
            failed = True
        for code in codes:
            problems, rank, rank_s = check(code)
            phases = ', '.join(f'{p}[{lo},{hi}) every {per}' for p, per, lo, hi in code['phases']) or 'none'
            status = 'OK' if not problems else 'FAILED'
            print(f'{path}: {code["name"]} [[{code["n"]},{code["k"]},{code["d"]}]] {status}: '
                  f'{len(code["stabs"])} checks of rank {rank}, {len(code["logX"])}+{len(code["logZ"])} logicals, '
                  f'phases {phases}; {time.time() - t0:.1f} s (rank {rank_s:.1f} s)')
            for p in problems:
                print('    ' + p)
            failed |= bool(problems)
    return 1 if failed else 0


if __name__ == '__main__':
    sys.exit(main())
