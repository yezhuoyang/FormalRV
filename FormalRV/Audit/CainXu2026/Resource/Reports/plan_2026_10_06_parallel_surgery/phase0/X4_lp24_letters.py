"""Phase 0, item X4: letter-consistency of mixed X/Z sets on one LP24 block (MODEL input, small GF(2) work).

Three experiments on the LP24 rows of the extraction stage (read through scripts/program_sources.py by the
loader of notes/R3_lp24_stats.py):

  A  header basis as declared: how often an X row and a Z row of different logical qubits share a qubit.
  B  same logical classes, other representatives: for a set of tZ Z rows and tX X rows on different logical
     qubits, multiply the rows of one type by base checks until they avoid the union of the other type
     (the cleaning lemma; one linear solve per set, no search).  Prints feasibility, weights, |Q| and |E|.
  D  the declared classes written in the basis of C: how far the declared basis is from that form.
  C  another logical basis: the standard form of arXiv 2503.05003 (Lemma `rep_basis`, main text l. 712-715,
     proof appendix.tex l. 238-290) with |x_i meet z_j| = delta_ij, for several column orders.  Prints the
     row weights and the |Q|, |E| of the same set shapes.

Every vector is a Python integer used as a bit mask over the 5,278 qubits; a tag integer over at most 1,911
check indices rides along in the eliminations.  The largest live object is a few thousand such integers
(under 10 MB); the process stays far below 1 GB.  Run time is a few minutes.  Nothing is written to disk.
Weights printed for B are those of the representative found, not minima.

Run from the repository root:  python <this file> [--quick]
"""
import random
import statistics as st
import sys
import time

sys.path.insert(0, '.')
sys.dont_write_bytecode = True
sys.path.insert(0, 'FormalRV/Audit/CainXu2026/Resource/Reports/plan_2026_10_06_parallel_surgery/notes')
from R3_lp24_stats import load, pc, N, K  # noqa: E402

QUICK = '--quick' in sys.argv
SEED = 20261006


def summary(v):
    v = sorted(v)
    return 'min %d / median %d / mean %.0f / max %d' % (v[0], v[len(v) // 2], st.mean(v), v[-1])


class Span:
    """Row space of a list of masks, with the combination of input rows that gives each reduced row."""

    def __init__(self, rows):
        self.piv = {}
        self.null = []
        for i, v in enumerate(rows):
            t = 1 << i
            while v:
                h = v.bit_length() - 1
                p = self.piv.get(h)
                if p is None:
                    self.piv[h] = (v, t)
                    break
                v ^= p[0]
                t ^= p[1]
            if not v:
                self.null.append(t)

    def solve(self, v):
        t = 0
        while v:
            p = self.piv.get(v.bit_length() - 1)
            if p is None:
                return None
            v ^= p[0]
            t ^= p[1]
        return t


def combine(rows, tag):
    out = 0
    while tag:
        b = tag & -tag
        out ^= rows[b.bit_length() - 1]
        tag ^= b
    return out


def union(rows):
    u = 0
    for r in rows:
        u |= r
    return u


def clean(stab_same, moved, avoid):
    """Multiply each row of `moved` by checks of its own type so that it has no support on `avoid`.

    Returns (list of new rows or None when impossible, number of independent checks' products that live
    off `avoid`).  After the solve, the row is lightened greedily with the stabilizers supported off `avoid`
    (single checks first, then the products the elimination found)."""
    sp = Span([s & avoid for s in stab_same])
    off = [s for s in stab_same if not s & avoid]
    off += [combine(stab_same, t) for t in sp.null if pc(t) > 1]
    out = []
    for x in moved:
        t = sp.solve(x & avoid)
        if t is None:
            out.append(None)
            continue
        y = x ^ combine(stab_same, t)
        assert not y & avoid
        improved = True
        while improved:
            improved = False
            for g in off:
                if g and pc(y ^ g) < pc(y):
                    y ^= g
                    improved = True
        out.append(y)
    return out, len(sp.null)


def sizes(stab, xrows, zrows):
    """|Q| and |E| of the normal form of the design, section 2.2, for letter-consistent representatives."""
    qx, qz = union(xrows), union(zrows)
    e = sum(1 for s in stab['Z'] if s & qx) + sum(1 for s in stab['X'] if s & qz)
    return pc(qx | qz), e


def most_rows_on_a_qubit(rows):
    cnt = {}
    for m in rows:
        while m:
            b = m & -m
            cnt[b] = cnt.get(b, 0) + 1
            m ^= b
    return max(cnt.values())


def conflicts(xrows, zrows):
    both = union(xrows) & union(zrows)
    pairs = sum(1 for x in xrows for z in zrows if x & z)
    return pc(both), pairs


def pick(shape, tz, tx, rng):
    """Index sets (Z indices, X indices), disjoint as logical qubits."""
    if shape == 'prefix':
        return list(range(tz)), list(range(tz, tz + tx))
    if shape == 'interleaved':
        # the adder's pattern inside one register: controls and targets alternate (G s=1: qz[2r+1] -> qz[2r+2])
        idx = list(range(tz + tx))
        xs = {(2 * j + 1) * (tz + tx) // (2 * tx) for j in range(tx)}
        assert len(xs) == tx
        return [i for i in idx if i not in xs], sorted(xs)
    idx = rng.sample(range(K), tz + tx)
    return idx[:tz], idx[tz:]


def experiment_a(stab, log, rng):
    print('== A. Header basis as declared (rows logX[i], logZ[j] of the LP24 extraction stage)')
    pairs = [(rng.randrange(K), rng.randrange(K)) for _ in range(20000)]
    ov = [pc(log['X'][a] & log['Z'][b]) for a, b in pairs if a != b]
    print('   X row i against Z row j, i != j, %d random pairs: disjoint %d (%.4f); overlap %s'
          % (len(ov), sum(o == 0 for o in ov), sum(o == 0 for o in ov) / len(ov), summary(ov)))
    diag = [pc(log['X'][i] & log['Z'][i]) for i in range(K)]
    print('   X row i against Z row i, all %d: overlap %s; overlap 1 in %d rows'
          % (K, summary(diag), sum(d == 1 for d in diag)))
    ux, uz = union(log['X']), union(log['Z'])
    print('   union of all X rows %d qubits, of all Z rows %d, in both %d (a delta_ij basis has exactly %d in both)'
          % (pc(ux), pc(uz), pc(ux & uz), K))


def experiment_b(stab, log, rng):
    print('\n== B. Same logical classes, other representatives (rows multiplied by base checks)')
    print('   set = tZ Z rows and tX X rows on different logical qubits of one block; "clean X" moves the X rows')
    print('   off the union of the Z rows, "clean Z" the reverse.  Weights are of the rows found, not minima.')
    configs = [(5, 3), (4, 4), (43, 21), (32, 32)]
    reps = {'prefix': 1, 'interleaved': 1, 'random': 6 if QUICK else 20}
    big = [] if QUICK else [(171, 85), (387, 193), (773, 387), (987, 493), (740, 740)]
    for tz, tx in configs + big:
        for shape in ('prefix', 'interleaved', 'random'):
            n = reps[shape]
            if tz + tx > 64:
                n = 1 if shape != 'random' else 2
            acc = {k: [] for k in ('mult', 'conf', 'pairs', 'q0', 'e0', 'fx', 'fz', 'wx0', 'wx1', 'wz0', 'wz1',
                                   'qx', 'ex', 'qz', 'ez', 'offx', 'offz')}
            for _ in range(n):
                zi, xi = pick(shape, tz, tx, rng)
                zr = [log['Z'][i] for i in zi]
                xr = [log['X'][i] for i in xi]
                c, p = conflicts(xr, zr)
                acc['conf'].append(c)
                acc['mult'].append(max(most_rows_on_a_qubit(xr), most_rows_on_a_qubit(zr)))
                acc['pairs'].append(p)
                q0, e0 = sizes(stab, xr, zr)
                acc['q0'].append(q0)
                acc['e0'].append(e0)
                newx, offx = clean(stab['X'], xr, union(zr))
                newz, offz = clean(stab['Z'], zr, union(xr))
                acc['offx'].append(offx)
                acc['offz'].append(offz)
                acc['fx'].append(sum(y is not None for y in newx))
                acc['fz'].append(sum(y is not None for y in newz))
                acc['wx0'] += [pc(x) for x in xr]
                acc['wz0'] += [pc(z) for z in zr]
                if all(y is not None for y in newx):
                    assert conflicts(newx, zr) == (0, 0)
                    for a, y in zip(xi, newx):
                        assert all(pc(y & s) % 2 == 0 for s in stab['Z'])
                        assert all((pc(y & log['Z'][b]) & 1) == (a == b) for b in range(0, K, 53))
                    acc['wx1'] += [pc(y) for y in newx]
                    q, e = sizes(stab, newx, zr)
                    acc['qx'].append(q)
                    acc['ex'].append(e)
                if all(y is not None for y in newz):
                    assert conflicts(xr, newz) == (0, 0)
                    for y in newz:
                        assert all(pc(y & s) % 2 == 0 for s in stab['X'])
                    acc['wz1'] += [pc(y) for y in newz]
                    q, e = sizes(stab, xr, newz)
                    acc['qz'].append(q)
                    acc['ez'].append(e)
            m = st.mean
            print('   tZ=%4d tX=%4d %-11s sets=%2d | declared rows: qubits with both letters %.0f, conflicting '
                  '(X,Z) pairs %.0f of %d, union %.0f, checks touched %.0f, most same-letter rows on one qubit %d'
                  % (tz, tx, shape, n, m(acc['conf']), m(acc['pairs']), tz * tx, m(acc['q0']), m(acc['e0']),
                     max(acc['mult'])))
            for name, f, t, w0, w1, q, e in (('clean X', 'fx', tx, 'wx0', 'wx1', 'qx', 'ex'),
                                             ('clean Z', 'fz', tz, 'wz0', 'wz1', 'qz', 'ez')):
                line = '      %s: rows cleanable %d of %d; sets fully cleanable %d of %d' % (
                    name, sum(acc[f]), t * n, len(acc[q]), n)
                if acc[w1]:
                    line += '; row weight before %s; after %s; |Q| %.0f; |E| %.0f (%.2f n)' % (
                        summary(acc[w0]), summary(acc[w1]), m(acc[q]), m(acc[e]), m(acc[e]) / N)
                print(line)


def rref_in_order(rows, order, forbidden=0):
    """Gauss-Jordan with pivots taken in the given column order, skipping `forbidden` columns.

    Returns (pivot columns, reduced rows aligned with them)."""
    rows = [r for r in rows if r]
    free = list(range(len(rows)))
    piv_cols, piv_rows = [], []
    for c in order:
        bit = 1 << c
        if bit & forbidden or not free:
            continue
        hit = None
        for k, i in enumerate(free):
            if rows[i] & bit:
                hit = k
                break
        if hit is None:
            continue
        i = free.pop(hit)
        r = rows[i]
        for j in range(len(rows)):
            if j != i and rows[j] & bit:
                rows[j] ^= r
        piv_cols.append(c)
        piv_rows.append(i)
        free = [j for j in free if rows[j]]
    return piv_cols, [rows[i] for i in piv_rows]


def standard_form(stab_first, log_first, order):
    """The basis of arXiv 2503.05003 Lemma rep_basis with `first` playing the role of Z.

    A = pivot columns of the first-type checks, B = pivot columns of the first-type logicals reduced modulo
    the checks, C = the rest.  Returns (first-type rows on B and C, other-type rows on A and B, A, B)."""
    a_cols, h = rref_in_order(stab_first, order)
    a_mask = sum(1 << c for c in a_cols)
    by_col = dict(zip(a_cols, h))
    reduced = []
    for v in log_first:
        m = v & a_mask
        while m:
            b = m & -m
            v ^= by_col[b.bit_length() - 1]
            m = v & a_mask
        reduced.append(v)
    b_cols, zf = rref_in_order(reduced, order, forbidden=a_mask)
    assert len(b_cols) == K
    other = []
    for c in b_cols:
        bit = 1 << c
        x = bit
        for a, row in zip(a_cols, h):
            if row & bit:
                x |= 1 << a
        other.append(x)
    return zf, other, a_mask, sum(1 << c for c in b_cols)


def experiment_c(stab, log, rng):
    print('\n== C. Another basis: standard form with |x_i meet z_j| = delta_ij (arXiv 2503.05003, Lemma rep_basis)')
    print('   This changes the logical classes (z\'_i is a product of declared Z rows), not only the representatives.')
    orders = [('natural', list(range(N))), ('reversed', list(range(N - 1, -1, -1)))]
    for s in range(1 if QUICK else 3):
        o = list(range(N))
        random.Random(SEED + s).shuffle(o)
        orders.append(('random %d' % s, o))
    best = None
    for first, second in (('Z', 'X'), ('X', 'Z')):
        for name, order in orders:
            t0 = time.time()
            f_rows, s_rows, a_mask, b_mask = standard_form(stab[first], [log[first][i] for i in range(K)], order)
            for r in f_rows[::97]:
                assert all(pc(r & s) % 2 == 0 for s in stab[second])
            for r in s_rows[::97]:
                assert all(pc(r & s) % 2 == 0 for s in stab[first])
            for i in range(K):
                si = s_rows[i]
                for j in range(K):
                    assert pc(si & f_rows[j]) == (1 if i == j else 0)
            wf = [pc(r) for r in f_rows]
            ws = [pc(r) for r in s_rows]
            uf, us = union(f_rows), union(s_rows)
            both = wf + ws
            print('   checks reduced first: %s, column order %-9s | %s rows weight %s | %s rows weight %s | '
                  'rows of weight <= 200: %d of %d, > 500: %d | unions %d and %d, common %d | %.0f s'
                  % (first, name, first, summary(wf), second, summary(ws), sum(w <= 200 for w in both),
                     2 * K, sum(w > 500 for w in both), pc(uf), pc(us), pc(uf & us), time.time() - t0))
            score = st.mean(wf) + st.mean(ws)
            if best is None or score < best[0]:
                best = (score, first, name, f_rows, s_rows)
    _, first, name, f_rows, s_rows = best
    rows = {first: f_rows, 'X' if first == 'Z' else 'Z': s_rows}
    for t in 'ZX':
        heavy = [i for i in range(K) if pc(rows[t][i]) > 200]
        print('   lightest basis found: %s rows of weight > 200 are at indices %s' % (t, heavy))
    print('   set sizes in the lightest basis found (%s first, %s); no qubit carries two letters by construction:'
          % (first, name))
    for tz, tx in ((5, 3), (4, 4), (43, 21), (32, 32), (171, 85), (987, 493), (740, 740)):
        for shape, n in (('prefix', 1), ('interleaved', 1), ('random', 5)):
            qs, es, ws, mult = [], [], [], []
            for _ in range(n):
                zi, xi = pick(shape, tz, tx, rng)
                zr = [rows['Z'][i] for i in zi]
                xr = [rows['X'][i] for i in xi]
                assert conflicts(xr, zr) == (0, 0)
                q, e = sizes(stab, xr, zr)
                qs.append(q)
                es.append(e)
                ws += [pc(r) for r in zr + xr]
                mult.append(max(most_rows_on_a_qubit(xr), most_rows_on_a_qubit(zr)))
            print('      tZ=%4d tX=%4d %-11s sets=%d: row weight %s; |Q| %.0f; |E| %.0f (%.2f n); '
                  'most same-letter rows on one qubit %d'
                  % (tz, tx, shape, n, summary(ws), st.mean(qs), st.mean(es), st.mean(es) / N, max(mult)))
    return rows


def experiment_d(log, rows, rng):
    print()
    print('== D. The declared classes written in the delta_ij basis of C')
    print("   declared logZ[j] = product of z'_l over l in G_j (times checks), G_jl = |logZ[j] meet x'_l| mod 2;")
    print("   declared logX[i] = product of x'_l over l in F_i, F_il = |logX[i] meet z'_l| mod 2.")
    g = [sum(1 << l for l in range(K) if pc(log['Z'][j] & rows['X'][l]) & 1) for j in range(K)]
    f = [sum(1 << l for l in range(K) if pc(log['X'][i] & rows['Z'][l]) & 1) for i in range(K)]
    for i in range(0, K, 29):
        for j in range(K):
            assert (pc(f[i] & g[j]) & 1) == (i == j)
    print('   number of delta-basis factors of a declared Z row: %s; of a declared X row: %s'
          % (summary([pc(v) for v in g]), summary([pc(v) for v in f])))
    print('   declared rows that are a single delta-basis row: Z %d, X %d of %d'
          % (sum(pc(v) == 1 for v in g), sum(pc(v) == 1 for v in f), K))
    for tz, tx in ((5, 3), (4, 4), (43, 21), (32, 32)):
        for shape, n in (('prefix', 1), ('interleaved', 1), ('random', 20)):
            ok = 0
            common = []
            for _ in range(n):
                zi, xi = pick(shape, tz, tx, rng)
                c = pc(union([g[j] for j in zi]) & union([f[i] for i in xi]))
                common.append(c)
                ok += c == 0
            print('      tZ=%4d tX=%4d %-11s sets=%2d: sets whose Z factors and X factors use different '
                  'delta-basis qubits %d; shared delta-basis qubits mean %.0f'
                  % (tz, tx, shape, n, ok, st.mean(common)))


def main():
    t0 = time.time()
    rng = random.Random(SEED)
    stab, log = load()
    print('LP24: n = %d, k = %d, X checks %d, Z checks %d; seed %d%s'
          % (N, K, len(stab['X']), len(stab['Z']), SEED, '; --quick' if QUICK else ''))
    experiment_a(stab, log, rng)
    experiment_b(stab, log, rng)
    rows = experiment_c(stab, log, rng)
    experiment_d(log, rows, rng)
    try:
        import psutil
        print('\npeak working set %.0f MB' % (psutil.Process().memory_info().peak_wset / 2 ** 20))
    except Exception:
        print('\npeak working set not measured (psutil missing or not Windows)')
    print('total %.0f s' % (time.time() - t0))


if __name__ == '__main__':
    main()
