"""Phase 0, item X4, verification pass: checks the X4 scripts did not make, on the same inputs.

  V-A  adder: letter split of the fix-up layers and of the CX layers (X4 counted the teleport only), and the
       whole-adder window ratio.
  V-B  delta_ij basis of X4 experiment C (natural order, Z checks first): every row against every opposite
       check (X4 sampled every 97th row), every (i, j) intersection again, and the pairing of the new rows with
       the declared rows (full rank over GF(2) means the new rows span all logical classes).
  V-C  consecutive sets of 43 Z + 21 X that do not start at logical index 0 (X4 used index 0 only, where the
       heavy rows 0 and 1 of the delta_ij basis sit), in both bases.

Python integers as bit masks; the largest live object is a few thousand 5,278-bit integers (under 10 MB).
About one minute.  Writes nothing.  Run from the repository root:  python <this file>
"""
import contextlib
import io
import sys
import time
from math import ceil

sys.dont_write_bytecode = True
HERE = 'FormalRV/Audit/CainXu2026/Resource/Reports/plan_2026_10_06_parallel_surgery'
sys.path.insert(0, '.')
sys.path.insert(0, HERE + '/notes')
sys.path.insert(0, HERE + '/phase0')
with contextlib.redirect_stdout(io.StringIO()):
    import R4_program_demand_model as R4  # noqa: E402
import X4_adder_letters as XA  # noqa: E402
import X4_lp24_letters as XL  # noqa: E402
from R3_lp24_stats import load, pc, N, K  # noqa: E402


def fix_factors(layer, which):
    """Data factors of the fix-up merges of a Toffoli layer, one entry per PPM (a logical may repeat)."""
    out = []
    for a, b, t in layer[2]:
        if which == 1:
            out += [(b, 'Z'), (a, 'Z'), (a, 'Z')]
        else:
            out += [(t, 'X'), (t, 'X'), (b, 'Z')]
    return out


def count_windows(factor_lists, t, split):
    tot = 0
    for fs in factor_lists:
        z, x = XA.per_block(fs)
        blocks = set(z) | set(x)
        if split:
            tot += max(ceil(z[b] / t) + ceil(x[b] / t) for b in blocks)
        else:
            tot += max(ceil((z[b] + x[b]) / t) for b in blocks)
    return tot


def part_a():
    print('== V-A. Adder, register w: windows with at most t factors of one block, mixed allowed / split by letter')
    layers = R4.qcla_layers(R4.wBase, R4.ancZone)
    tof = [l for l in layers if l[1] == 'T']
    cx = [l for l in layers if l[1] == 'C']
    groups = (('teleport Z Z X', [XA.factors(l, 'ours') for l in tof]),
              ('fix-ups, first merges (every arm taken)', [fix_factors(l, 1) for l in tof]),
              ('fix-ups, second merges (every arm taken)', [fix_factors(l, 2) for l in tof]),
              ('CX layers (control Z, target X)', [XA.factors(l, 'ours') for l in cx]))
    for t in (8, 64, 256, 1480):
        tm = ts = 0
        for name, fl in groups:
            m, s = count_windows(fl, t, False), count_windows(fl, t, True)
            tm += m
            ts += s
            print('   t = %4d %-42s %6d / %6d  (x%.3f)' % (t, name, m, s, s / m))
        print('   t = %4d %-42s %6d / %6d  (x%.3f)' % (t, 'all four groups', tm, ts, ts / tm))


def part_b(stab, log):
    print('\n== V-B. delta_ij basis, natural order, Z checks first: full checks')
    t0 = time.time()
    zf, xf, _, _ = XL.standard_form(stab['Z'], [log['Z'][i] for i in range(K)], list(range(N)))
    bad = sum(1 for r in zf for s in stab['X'] if pc(r & s) & 1)
    bad += sum(1 for r in xf for s in stab['Z'] if pc(r & s) & 1)
    print('   rows that anticommute with an opposite check, all %d rows x %d checks: %d' % (2 * K, len(stab['X']), bad))
    off = diag = 0
    for i in range(K):
        for j in range(K):
            c = pc(xf[i] & zf[j])
            if i == j:
                diag += c == 1
            else:
                off += c != 0
    print('   |x_i meet z_j|: diagonal entries equal to 1: %d of %d; off-diagonal entries not 0: %d' % (diag, K, off))
    for name, new, old in (("z' against declared logX", zf, log['X']), ("x' against declared logZ", xf, log['Z'])):
        rows = [sum(1 << j for j in range(K) if pc(new[i] & old[j]) & 1) for i in range(K)]
        piv = {}
        rank = 0
        for v in rows:
            while v:
                h = v.bit_length() - 1
                if h not in piv:
                    piv[h] = v
                    rank += 1
                    break
                v ^= piv[h]
        print('   pairing matrix %s: rank %d of %d' % (name, rank, K))
    w = sorted(pc(r) for r in zf + xf)
    print('   weights of the %d rows: min %d, median %d, max %d; rows above 200: %d  (%.0f s)'
          % (len(w), w[0], w[len(w) // 2], w[-1], sum(x > 200 for x in w), time.time() - t0))
    return {'Z': zf, 'X': xf}


def part_c(stab, log, new):
    print('\n== V-C. Consecutive sets of 43 Z + 21 X starting at logical index o (indices o .. o+63)')
    print('   columns: |Q|, |E|, most same-letter rows on one qubit, heaviest row; declared rows also: qubits with '
          'both letters')
    for shape in ('prefix', 'interleaved'):
        for o in (0, 2, 100, 370, 740, 1000, 1100, 1416):
            zi, xi = XL.pick(shape, 43, 21, None)
            zi = [o + i for i in zi]
            xi = [o + i for i in xi]
            out = []
            for basis in (new, log):
                zr = [basis['Z'][i] for i in zi]
                xr = [basis['X'][i] for i in xi]
                q, e = XL.sizes(stab, xr, zr)
                mult = max(XL.most_rows_on_a_qubit(xr), XL.most_rows_on_a_qubit(zr))
                out.append((q, e, mult, max(pc(r) for r in zr + xr), XL.conflicts(xr, zr)[0]))
            d, c = out
            assert d[4] == 0
            print('   %-11s o = %4d | delta_ij: %4d %4d %3d %4d | declared: %4d %4d %3d %4d, both letters %4d | '
                  'ratio |Q| x%.2f, |E| x%.2f'
                  % (shape, o, d[0], d[1], d[2], d[3], c[0], c[1], c[2], c[3], c[4], d[0] / c[0], d[1] / c[1]))


def main():
    t0 = time.time()
    part_a()
    stab, log = load()
    new = part_b(stab, log)
    part_c(stab, log, new)
    try:
        import psutil
        print('\npeak working set %.0f MB' % (psutil.Process().memory_info().peak_wset / 2 ** 20))
    except Exception:
        print('\npeak working set not measured')
    print('total %.0f s' % (time.time() - t0))


if __name__ == '__main__':
    main()
