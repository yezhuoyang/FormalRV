"""Write a `codes:` catalog (.qec) for a 2D yoked surface code.

usage: python scripts/generators/make_yoked_code.py D_IN W OUT.qec [--outer-period EXPR] [--check-table TEX]
                                                    [--workspace]

The code (docs/design/YOKED_COLD_STORAGE_PROPOSAL.md, P1):

* Inner code: W*W rotated surface patches of odd distance D_IN.  Patch p (row-major,
  p = r*W + c) holds data qubits [p*D_IN^2, (p+1)*D_IN^2).  Its checks and logicals are
  those of the compiler's `Code.rotated_surface` (compiler/lib/syntax/code/code.ml, a port of
  FormalRV/QEC/Codes/Surface/RotatedSurface.lean), shifted by p*D_IN^2: patch 0 prints
  byte for byte as `Surface [[D_IN^2,1,D_IN]]`.
* Outer code: the [[W^2, W^2-4W+2, 4]] 2D quantum parity check code of Gidney et al.,
  "Yoked surface codes", arXiv 2312.04522 (Library/2312.04522/source/main.tex l.215-251 and
  squareberg-table.tex), on the patches' logical qubits.  Outer qubit (r, c) is patch r*W+c.
    X col j    : X on column j                                   (W checks)
    X row j    : X on row j                                      (W checks)
    Z bi-col j : rows of parity j div (W/2), columns 2(j mod (W/2)), 2(j mod (W/2))+1
    Z bi-row j : rows 2(j div 2), 2(j div 2)+1, columns of parity j mod 2
  The Z supports are the paper's permuted ones (e_i (x) f_j -> e_i (x) f_j^T), so they commute
  with the X checks when 4 | W; the check order within each family is the table's.  The
  table caption names two redundancies (the product of the X col checks is the product of the
  X row checks; likewise Z bi-col and Z bi-row); this catalog drops the LAST X row check and
  the LAST Z bi-row check, leaving 4W-2 independent checks.
  An outer X (Z) check acts on the patches in its support by their logical X (Z) operators.
* Logicals: outer logical i is the pair at grid position q_i = (r, c), r, c >= 1:
    Z part: the rectangle with corners (0,0), (0,c), (r,0), (r,c) in row/column coordinates;
    X part: the rectangle with corners q_i and (W-1, W-1) in the permuted coordinates
            (a, b) = ((r mod 2)(W/2) + c div 2, 2(r div 2) + c mod 2), in which the Z bi-col
            checks are the rows a and the Z bi-row checks the columns b.
  The positions are chosen greedily in row-major order, accepting q when both rectangles have
  four corners, X(q) and Z(q) anticommute, and the pair commutes with every accepted pair.  At
  W = 8 this reproduces the paper's table exactly (all 34 Y observables, `--check-table`).
  Each outer logical acts on its patches by the inner logicals, so logical i of the
  concatenated code is the composition of the outer and inner logicals.
* Phases: `inner` (every check of every patch, every round) and `outer` (the outer checks,
  every R rounds; R = 25*D_IN*W + 4*D_IN, the outer cycle of 2312.04522 l.369, unless
  `--outer-period` gives an expression).
* Header: [[W^2*D_IN^2, W^2-4W+2, 4*D_IN]], the distance being the product of the inner and
  outer distances.
* `--workspace`: the outer checks are measured by lattice surgery through "an extra row and column
  of workspace surface code patches" (2312.04522 l.355-371), which the paper's 430 qubits per
  logical includes.  The catalog then declares those 2W+1 patches after the W^2 code patches
  (patch W^2 + i holds data qubits [(W^2+i)*D_IN^2, (W^2+i+1)*D_IN^2)): their surface checks join
  the `inner` phase, and each one's logical Z joins the `outer` phase, fixing the patch so that k
  and the distance are unchanged.  The code is named `..._ws` and its header is
  [[(W^2+2W+1)*D_IN^2, W^2-4W+2, 4*D_IN]].  The outer checks keep their one-ancilla extraction; the
  workspace charges the qubits and the per-round maintenance of the patches that measure them.

The catalog carries a program that extracts one round of each phase, so it is also a fixture
for the `phase=` extraction syntax.  The compiler refuses a code that is not valid (`Code.check_wf`).
"""
import argparse
import re
import sys
from pathlib import Path


def rotated_surface(d):
    """`Code.rotated_surface d` (compiler/lib/syntax/code/code.ml): (x_checks, z_checks, log_x, log_z) as
    lists of data-qubit supports, in the compiler's order."""
    ridx = lambda r, c: r * d + c

    def face_supp(a, b):
        s = []
        if a >= 1 and b >= 1:
            s.append(ridx(a - 1, b - 1))
        if a >= 1 and b < d:
            s.append(ridx(a - 1, b))
        if a < d and b >= 1:
            s.append(ridx(a, b - 1))
        if a < d and b < d:
            s.append(ridx(a, b))
        return s

    def face_active(a, b):
        on_tb = a == 0 or a == d
        on_lr = b == 0 or b == d
        return (face_supp(a, b) != [] and not (on_tb and on_lr)
                and ((not on_tb) or (a + b) % 2 == 0)
                and ((not on_lr) or (a + b) % 2 == 1))

    def colour(x_colour):
        return [face_supp(a, b) for a in range(d + 1) for b in range(d + 1)
                if face_active(a, b) and (((a + b) % 2 == 0) == x_colour)]

    return (colour(True), colour(False), [ridx(r, 0) for r in range(d)], [ridx(0, c) for c in range(d)])


def outer_code(w):
    """The 2D parity check code: (x_checks, z_checks, x_logicals, z_logicals, positions) as
    lists of outer-qubit (patch) supports, redundant checks included (dropped by the caller)."""
    if w % 4 != 0 or w < 4:
        raise ValueError('the 2D parity check code needs a side W divisible by 4 (2312.04522 l.220)')
    q = lambda r, c: r * w + c
    h = w // 2
    x_col = [[q(r, j) for r in range(w)] for j in range(w)]
    x_row = [[q(j, c) for c in range(w)] for j in range(w)]
    z_bicol = [sorted(q(r, c) for r in range(w) if r % 2 == j // h for c in (2 * (j % h), 2 * (j % h) + 1))
               for j in range(w)]
    z_birow = [sorted(q(r, c) for r in (2 * (j // 2), 2 * (j // 2) + 1) for c in range(w) if c % 2 == j % 2)
               for j in range(w)]

    def ab(r, c):
        return ((r % 2) * h + c // 2, 2 * (r // 2) + c % 2)

    inv = {ab(r, c): (r, c) for r in range(w) for c in range(w)}

    def zrect(r, c):
        return {(0, 0), (0, c), (r, 0), (r, c)}

    def xrect(r, c):
        a, b = ab(r, c)
        A, B = ab(w - 1, w - 1)
        return {inv[(a, b)], inv[(a, B)], inv[(A, b)], inv[(A, B)]}

    chosen = []
    for r in range(1, w):
        for c in range(1, w):
            X, Z = xrect(r, c), zrect(r, c)
            if len(X) != 4 or len(Z) != 4 or len(X & Z) % 2 != 1:
                continue
            if any(len(X & Zt) % 2 or len(Xt & Z) % 2 for _, Xt, Zt in chosen):
                continue
            chosen.append(((r, c), X, Z))
    k = w * w - 4 * w + 2
    if len(chosen) != k:
        raise ValueError(f'the greedy logical choice found {len(chosen)} pairs, not k={k}')
    xl = [sorted(q(*p) for p in X) for _, X, _ in chosen]
    zl = [sorted(q(*p) for p in Z) for _, _, Z in chosen]
    return x_col, x_row, z_bicol, z_birow, xl, zl, [p for p, _, _ in chosen]


def check_table(tex_path):
    """Compare the W = 8 construction with the paper's [[64,34,4]] table, cell by cell."""
    text = Path(tex_path).read_text(encoding='utf-8')
    rows = text.split('\\\\\\hline')
    grid_rows = []
    for row in rows:
        cells = row.split('&')
        if len(cells) != 12:
            continue
        parsed = []
        for cell in cells:
            lines = re.findall(r'\\texttt\{([^{}]*)\}', cell)
            parsed.append([ln.replace('\\_', '_') for ln in lines] if len(lines) == 8 else None)
        grid_rows.append(parsed)
    if len(grid_rows) != 8:
        raise ValueError(f'expected 8 table rows, found {len(grid_rows)}')
    w = 8
    x_col, x_row, z_bicol, z_birow, xl, zl, pos = outer_code(w)

    def letters(support, letter):
        g = [['_'] * w for _ in range(w)]
        for s in support:
            g[s // w][s % w] = letter
        return [''.join(r) for r in g]

    for i in range(8):
        for col, (family, letter) in enumerate([(x_col, 'X'), (x_row, 'X'), (z_bicol, 'Z'), (z_birow, 'Z')]):
            if grid_rows[i][col] != letters(family[i], letter):
                raise ValueError(f'table check family {col} row {i} differs from the construction')
    table_obs = {}
    for i in range(8):
        for j in range(8):
            cell = grid_rows[i][4 + j]
            if cell is None:
                continue
            ys = [(r, c) for r in range(w) for c in range(w) if cell[r][c] == 'Y']
            if len(ys) != 1:
                raise ValueError('a Y observable cell must hold exactly one Y')
            table_obs[ys[0]] = cell
    ours = {}
    for p, X, Z in zip(pos, xl, zl):
        g = [['_'] * w for _ in range(w)]
        for s in X:
            g[s // w][s % w] = 'X'
        for s in Z:
            g[s // w][s % w] = 'Y' if g[s // w][s % w] == 'X' else 'Z'
        ours[p] = [''.join(r) for r in g]
    if table_obs != ours:
        missing = sorted(set(table_obs) ^ set(ours))
        bad = sorted(p for p in set(table_obs) & set(ours) if table_obs[p] != ours[p])
        raise ValueError(f'Y observables differ from the table: positions {missing}, contents {bad}')
    return len(table_obs)


def row(letter, support):
    return ''.join(f'{letter}[{s}]' for s in support)


def catalog(d, w, period, workspace=False):
    if d < 1 or d % 2 == 0:
        raise ValueError('the inner distance must be odd and positive')
    sx, sz, lx, lz = rotated_surface(d)
    x_col, x_row, z_bicol, z_birow, oxl, ozl, _ = outer_code(w)
    nn = d * d
    patches = w * w
    spare = 2 * w + 1 if workspace else 0
    n, k, dist = (patches + spare) * nn, w * w - 4 * w + 2, 4 * d
    name = f'YokedSurface2D_d{d}_w{w}' + ('_ws' if workspace else '')
    lines = ['params rounds', 'witness rounds=1', '', 'codes:', f'  {name} [[{n},{k},{dist}]]:']
    shift = lambda supp, p: [p * nn + s for s in supp]
    for p in range(patches + spare):
        lines += ['    stab    ' + row('X', shift(s, p)) for s in sx]
        lines += ['    stab    ' + row('Z', shift(s, p)) for s in sz]
    inner = (patches + spare) * len(sx + sz)
    lift = lambda outer, logical: [s for p in outer for s in shift(logical, p)]
    outer = ([row('X', lift(c, lx)) for c in x_col] + [row('X', lift(c, lx)) for c in x_row[:-1]]
             + [row('Z', lift(c, lz)) for c in z_bicol] + [row('Z', lift(c, lz)) for c in z_birow[:-1]]
             + [row('Z', shift(lz, patches + i)) for i in range(spare)])
    lines += ['    stab    ' + o for o in outer]
    lines += [f'    logX[{i}] ' + row('X', lift(o, lx)) for i, o in enumerate(oxl)]
    lines += [f'    logZ[{i}] ' + row('Z', lift(o, lz)) for i, o in enumerate(ozl)]
    total = inner + len(outer)
    lines += [f'    phase inner every 1 checks [0,{inner})',
              f'    phase outer every {period} checks [{inner},{total})']
    outer_n = len(outer)
    lines += ['',
              f'program[LogicData: 1, c: 0, ancilla: {inner + outer_n}*rounds] ({name}[1] LogicData):',
              f'  extract LogicData[0][0] phase=inner rounds=rounds using ancilla[0,{inner}*rounds)'
              f' -> syndrome[0,{inner}*rounds)',
              f'  decode rounds=rounds syndrome[0,{inner}*rounds)',
              f'  extract LogicData[0][0] phase=outer rounds=rounds using ancilla[{inner}*rounds,{inner + outer_n}*rounds)'
              f' -> syndrome[{inner}*rounds,{inner + outer_n}*rounds)',
              f'  decode rounds=rounds syndrome[{inner}*rounds,{inner + outer_n}*rounds)']
    return '\n'.join(lines) + '\n', (n, k, dist, inner, total)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('d_in', type=int)
    ap.add_argument('w', type=int)
    ap.add_argument('out', type=Path)
    ap.add_argument('--outer-period', help='the outer phase period (an expression); default 25*D_IN*W + 4*D_IN')
    ap.add_argument('--check-table', type=Path, help='also compare the W=8 outer code with this squareberg-table.tex')
    ap.add_argument('--workspace', action='store_true',
                    help='declare the extra row and column of workspace patches that measure the outer checks')
    a = ap.parse_args()
    if a.check_table:
        print(f'table: the W=8 construction matches all 4x8 checks and {check_table(a.check_table)} Y observables')
    period = a.outer_period.strip() if a.outer_period else str(25 * a.d_in * a.w + 4 * a.d_in)
    text, (n, k, dist, inner, total) = catalog(a.d_in, a.w, period, a.workspace)
    a.out.write_bytes(text.encode('utf-8'))
    print(f'{a.out}: [[{n},{k},{dist}]], {inner} inner + {total - inner} outer checks, outer period {period}')


if __name__ == '__main__':
    main()
