"""Phase 0b, item Y5 (part 2): can other seeds make the X side of the LP24 orbit basis lighter?

Part 1 (Y5_orbit_basis.py) took 16 Z seeds greedily by weight among the header Z rows and derived the X seeds as
the duals: Z seeds 128-682 (sum 6,338), X seeds 634-1,680 (sum 18,922). Given the Z basis the X classes are fixed,
so a lighter X side needs other seeds. Three strategies, each a covariant symplectic basis checked on operators:

  A. Z first, greedy by weight (part 1, recomputed);
  B. X first, greedy by weight among the header X rows; the Z seeds are the duals;
  C. Z first from random orders of all header Z rows (the first 16 with independent orbits), --trials of them;
     the best by the larger of the two seed sums is reported. (Among the 400 lightest rows alone the greedy
     pass finds no 16 independent orbits.)

Reported per strategy: seed weights of both sides (after a greedy reduction by checks of the same type) and
the sums. Usage: python Y5b_seed_search.py [--trials N]
"""
import random
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import X1_lib as L  # noqa: E402
from Y5_orbit_basis import ELL, rot, par, reduce_weight, _xor  # noqa: E402

NFREE = 16


def basis(code, first, seeds):
    """Covariant symplectic basis with the given seeds on side `first` ('Z' or 'X'); returns the reduced seed
    weights of both sides, or None if the seeds' orbits are not 1,456 independent classes."""
    K = L.K
    other = 'X' if first == 'Z' else 'Z'
    A, Bh = code.log[first], code.log[other]          # header rows of the two sides
    coord = lambda op: sum(1 << j for j in range(K) if par(op, Bh[j]))  # noqa: E731  (A-side coordinates)
    orbit = [[coord(rot(A[s0], s)) for s0 in seeds] for s in range(ELL)]
    piv, null = L.eliminate([(orbit[s][o], 0) for s in range(ELL) for o in range(NFREE)])
    if null or len(piv) != NFREE * ELL:
        return None
    images = [coord(rot(A[i], 1)) ^ (1 << i) for i in range(K)]
    _, kernel = L.eliminate([(images[i], 1 << i) for i in range(K)])
    fixed = []
    for c in kernel:
        r, _ = L.reduce(c, piv)
        if r:
            piv[r.bit_length() - 1] = (r, 0)
            fixed.append(c)
    Bm = [orbit[s][o] for s in range(ELL) for o in range(NFREE)] + fixed
    BT = [sum(1 << i for i in range(K) if (Bm[i] >> j) & 1) for j in range(K)]
    pT, nT = L.eliminate([(BT[j], 1 << j) for j in range(K)])
    assert not nT
    duals = [L.reduce(1 << k, pT)[1] for k in range(NFREE)]
    own = [reduce_weight(A[s0], code.stab[first]) for s0 in seeds]
    dual = [reduce_weight(_xor(Bh[j] for j in L.bits(d)), code.stab[other]) for d in duals]
    # check on operators: the dual seeds pair as delta with every shift of every seed
    for o, d in enumerate(dual):
        for s in range(ELL):
            for o2, a in enumerate(own):
                assert par(d, rot(a, s)) == (s == 0 and o == o2)
    return own, dual


def greedy(code, side, order):
    """16 rows whose 91 shifts are independent classes, taken in the given order."""
    K = L.K
    other = 'X' if side == 'Z' else 'Z'
    coord = lambda op: sum(1 << j for j in range(K) if par(op, code.log[other][j]))  # noqa: E731
    piv, seeds = {}, []
    for i in order:
        added, ok = [], True
        for s in range(ELL):
            v = coord(rot(code.log[side][i], s))
            while v:
                p = piv.get(v.bit_length() - 1)
                if p is None:
                    piv[v.bit_length() - 1] = v
                    added.append(v.bit_length() - 1)
                    break
                v ^= p
            else:
                ok = False
                break
        if ok:
            seeds.append(i)
            if len(seeds) == NFREE:
                return seeds
        else:
            for h in added:
                del piv[h]
    return None


def show(name, own_side, own, dual):
    other = 'X' if own_side == 'Z' else 'Z'
    w = lambda rs: sorted(r.bit_count() for r in rs)  # noqa: E731
    z, x = (own, dual) if own_side == 'Z' else (dual, own)
    print('   %-34s Z seeds %s (sum %d); X seeds %s (sum %d)'
          % (name, '%d / %d / %d' % (w(z)[0], w(z)[8], w(z)[-1]), sum(w(z)),
             '%d / %d / %d' % (w(x)[0], w(x)[8], w(x)[-1]), sum(w(x))))
    return sum(w(z)), sum(w(x))


def main():
    t0 = time.time()
    trials = int(sys.argv[sys.argv.index('--trials') + 1]) if '--trials' in sys.argv else 8
    code = L.Code(L.read_program(L.REPO / L.QEC))
    print('== Y5 part 2: seed choices for the LP24 orbit basis (COMPUTED; seed weights min / median / max)')
    for side in 'ZX':
        order = sorted(range(L.K), key=lambda i: (code.log[side][i].bit_count(), i))
        seeds = greedy(code, side, order)
        own, dual = basis(code, side, seeds)
        show('%s. %s first, greedy by weight' % ('A' if side == 'Z' else 'B', side), side, own, dual)
    rng = random.Random(20261007)
    light = list(range(L.K))
    best = None
    for t in range(trials):
        order = light[:]
        rng.shuffle(order)
        seeds = greedy(code, 'Z', order)
        if seeds is None:
            continue
        own, dual = basis(code, 'Z', seeds)
        zs, xs = show('C. Z first, random trial %d' % t, 'Z', own, dual)
        if best is None or max(zs, xs) < best[0]:
            best = (max(zs, xs), t, seeds)
    if best:
        print('   best random trial: %d (larger seed sum %d); seeds %s' % (best[1], best[0], best[2]))
    print('   %.0f s, peak %d MB' % (time.time() - t0, L.peak_mb()))


if __name__ == '__main__':
    main()
