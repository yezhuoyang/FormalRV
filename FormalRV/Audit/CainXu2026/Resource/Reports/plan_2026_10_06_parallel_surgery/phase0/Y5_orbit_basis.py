"""Phase 0b, item Y5 (part 1): a shift-covariant symplectic logical basis for LP24 (the orbit basis of X7 3.3).

X7 found that the lift shift sigma: q -> 91 (q // 91) + (q % 91 + 1) % 91 maps the LP24 checks to checks, that the
Z logical classes hold a free module of rank 16 over GF(2)[Z_91] plus 24 classes fixed by sigma, and 16 Z seed
rows among the header rows. This script builds the whole basis and checks it on operators:

  logZ[16 s + o] = sigma^s(zseed_o), logX[16 s + o] = sigma^s(xseed_o)   (o < 16, s < 91)
  logZ[1456 + f], logX[1456 + f]                                          (f < 24, classes fixed by sigma)

  1. the header basis is symplectic (logX[i] . logZ[j] = delta_ij), so header coordinates are pairings;
  2. the 24 fixed classes: the kernel of sigma + 1 on Z classes, reduced modulo the 16 free orbits;
  3. the X duals: rows of (B^T)^-1 for the Z basis matrix B in header coordinates; the X seed of orbit o is the
     dual of (o, 0), and sigma^s of it is the dual of (o, s) because the pairing is shift-invariant;
  4. representatives: each X seed, fixed X and fixed Z row is reduced in weight by multiplying checks of its own
     type (greedy, a class never changes);
  5. verification on operators: every row commutes with every check of the other type, every X row pairs with
     every Z row as delta (1480 x 1480 pairings), the 1480 Z rows are independent classes.

Outputs: the weights (stdout, saved as Y5_orbit_basis.out.txt), the seeds and fixed rows as supports in
Y5_orbit_basis.json (small), and, with --codes PATH, the full LP24 code declaration in this basis (11 MB, the
header checks unchanged) for the window generator; that file is derived data and is not kept in the repository.

Usage: python Y5_orbit_basis.py [--codes PATH]
"""
import json
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import X1_lib as L  # noqa: E402

ELL, NORB = 91, 58
M91 = (1 << ELL) - 1
SEEDS = [377, 28, 752, 1101, 460, 1201, 856, 116, 581, 1291, 189, 920, 1379, 1035, 678, 321]  # X7 3.3
NFREE = len(SEEDS)
NFIX = L.K - NFREE * ELL


def rot(m, c):
    out = 0
    for o in range(NORB):
        f = (m >> (ELL * o)) & M91
        if f:
            f = ((f << c) | (f >> (ELL - c))) & M91
            out |= f << (ELL * o)
    return out


def par(a, b):
    return (a & b).bit_count() & 1


def reduce_weight(v, checks):
    """Greedy: multiply by a check of the same type while the weight drops."""
    better = True
    while better:
        better = False
        for s in checks:
            w = v ^ s
            if w.bit_count() < v.bit_count():
                v, better = w, True
    return v


def main():
    t0 = time.time()
    out_codes = sys.argv[sys.argv.index('--codes') + 1] if '--codes' in sys.argv else None
    text = L.read_program(L.REPO / L.QEC)
    code = L.Code(text)
    Z, X = code.log['Z'], code.log['X']
    K = L.K
    print('== Y5 part 1: a shift-covariant symplectic basis for LP24 (COMPUTED)')

    # 1. the header basis is symplectic
    bad = sum(1 for i in range(K) for j in range(K) if par(X[i], Z[j]) != (i == j))
    print('   header basis: %d pairings logX[i] . logZ[j] differ from delta_ij (of %d)' % (bad, K * K))
    assert bad == 0
    zcoord = lambda op: sum(1 << j for j in range(K) if par(op, X[j]))  # noqa: E731
    xcoord = lambda op: sum(1 << j for j in range(K) if par(op, Z[j]))  # noqa: E731

    # 2. orbit classes and the fixed classes
    orbit = [[zcoord(rot(Z[SEEDS[o]], s)) for o in range(NFREE)] for s in range(ELL)]  # orbit[s][o]
    piv, null = L.eliminate([(orbit[s][o], 0) for s in range(ELL) for o in range(NFREE)])
    assert not null and len(piv) == NFREE * ELL, 'the 16 seeds do not give 1,456 independent classes'
    images = [zcoord(rot(Z[i], 1)) ^ (1 << i) for i in range(K)]       # (sigma + 1) e_i
    _, kernel = L.eliminate([(images[i], 1 << i) for i in range(K)])
    print('   kernel of sigma + 1 on Z classes: dimension %d (16 from the free orbits + the fixed part)' % len(kernel))
    fixed = []
    for c in kernel:
        r, _ = L.reduce(c, piv)
        if r:
            piv[r.bit_length() - 1] = (r, 0)
            fixed.append(c)
    assert len(fixed) == NFIX, (len(fixed), NFIX)
    print('   fixed classes independent of the free orbits: %d; total %d' % (len(fixed), len(piv)))

    # 3. the Z basis matrix B (rows in header coordinates, label 16 s + o then 1456 + f) and its X duals
    B = [orbit[s][o] for s in range(ELL) for o in range(NFREE)] + fixed
    BT = [sum(1 << i for i in range(K) if (B[i] >> j) & 1) for j in range(K)]   # rows = columns of B
    pT, nT = L.eliminate([(BT[j], 1 << j) for j in range(K)])
    assert not nT
    duals = []
    for k in range(K):
        r, tr = L.reduce(1 << k, pT)
        assert r == 0
        duals.append(tr)                                           # row k of (B^T)^-1 in header X coordinates
    hx = lambda c: _xor(X[j] for j in L.bits(c))  # noqa: E731
    hz = lambda c: _xor(Z[j] for j in L.bits(c))  # noqa: E731

    # 4. representatives
    xstab, zstab = code.stab['X'], code.stab['Z']
    zseed = [Z[SEEDS[o]] for o in range(NFREE)]
    xseed = [reduce_weight(hx(duals[o]), xstab) for o in range(NFREE)]          # label 16*0 + o
    zfix = [reduce_weight(hz(fixed[f]), zstab) for f in range(NFIX)]
    xfix = [reduce_weight(hx(duals[NFREE * ELL + f]), xstab) for f in range(NFIX)]
    logZ = [rot(zseed[o], s) for s in range(ELL) for o in range(NFREE)] + zfix
    logX = [rot(xseed[o], s) for s in range(ELL) for o in range(NFREE)] + xfix

    # 5. verification on operators
    for r in logX:
        assert all(not par(r, s) for s in zstab), 'an X row anticommutes with a Z check'
    for r in logZ:
        assert all(not par(r, s) for s in xstab), 'a Z row anticommutes with an X check'
    badp = sum(1 for i in range(K) for j in range(K) if par(logX[i], logZ[j]) != (i == j))
    assert badp == 0, '%d pairings are not delta' % badp
    assert L.rank([zcoord(r) for r in logZ]) == K and L.rank([xcoord(r) for r in logX]) == K
    print('   verified on operators: %d X rows and %d Z rows commute with every check of the other type; all %d '
          'pairings are delta_ij; both sets are %d independent classes' % (K, K, K * K, K))

    def stats(ws):
        ws = sorted(ws)
        return '%d / %d / %d (sum %d)' % (ws[0], ws[len(ws) // 2], ws[-1], sum(ws))
    print('   weights min / median / max (sum):')
    print('     Z seeds (header rows, X7)          %s' % stats([r.bit_count() for r in zseed]))
    print('     X seeds (duals, reduced)           %s' % stats([r.bit_count() for r in xseed]))
    print('     X seeds before the reduction       %s' % stats([hx(duals[o]).bit_count() for o in range(NFREE)]))
    print('     fixed Z rows (reduced)             %s' % stats([r.bit_count() for r in zfix]))
    print('     fixed X rows (reduced)             %s' % stats([r.bit_count() for r in xfix]))
    print('     all 1,480 Z rows / X rows          %s  /  %s' % (stats([r.bit_count() for r in logZ]), stats([r.bit_count() for r in logX])))
    print('     header rows Z / X, for comparison  %s  /  %s' % (stats([r.bit_count() for r in Z]), stats([r.bit_count() for r in X])))

    sup = lambda m: list(L.bits(m))  # noqa: E731
    here = Path(__file__).resolve().parent
    (here / 'Y5_orbit_basis.json').write_text(json.dumps({
        'sigma': 'q -> 91 * (q // 91) + (q % 91 + 1) % 91',
        'labels': 'logZ[16 s + o] = sigma^s(zseed[o]), logX[16 s + o] = sigma^s(xseed[o]); logZ/X[1456 + f] = fixed',
        'zseed_header_rows': SEEDS,
        'zseed': [sup(r) for r in zseed], 'xseed': [sup(r) for r in xseed],
        'zfix': [sup(r) for r in zfix], 'xfix': [sup(r) for r in xfix]}) + '\n')
    print('   seeds and fixed rows written to Y5_orbit_basis.json')
    if out_codes:
        lines = ['codes:', '  LP24 [[5278,1480,24]]:']
        for t in 'XZ':
            lines += ['    stab    ' + ''.join('%s[%d]' % (t, q) for q in sup(s)) for s in code.stab[t]]
        lines += ['    logX[%d] ' % i + ''.join('X[%d]' % q for q in sup(r)) for i, r in enumerate(logX)]
        lines += ['    logZ[%d] ' % i + ''.join('Z[%d]' % q for q in sup(r)) for i, r in enumerate(logZ)]
        Path(out_codes).write_text('\n'.join(lines) + '\n')
        print('   code declaration in the orbit basis written to %s (derived data, not kept)' % out_codes)
    print('   %.0f s, peak %d MB' % (time.time() - t0, L.peak_mb()))


def _xor(it):
    v = 0
    for r in it:
        v ^= r
    return v


if __name__ == '__main__':
    main()
