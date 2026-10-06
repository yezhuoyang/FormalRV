"""Phase 0, item X2: cokernel, type-2 count, cycle-check weights and lambda of skeleton systems on LP24.

Sets: prefixes of the header basis (rows 0..t-1), as in tables A and B of DESIGN_parallel_surgery.md, or the
rows given with --rows.  Bit masks only; peak memory is well under 1 GB (largest object: about 18,000 integers
of about 30,000 bits, 70 MB); run time is a few minutes.

usage: python x2_lp24.py                 the default study (parts, then the table-B window)
       python x2_lp24.py --rows Z 5 9 77  one part on the given declared rows

Definitions printed:
  g         cokernel = hyperedges - rank d
  p         dimension of the cokernel vectors that are products of merged checks (dependencies among the base
            checks of the opposite type, projected on the hyperedges)
  g2        type-2 count = g - p ; checked against the merged code:  k_merged = k - classes + g2
  lambda    min over u outside ker d of |d u|   (L:1498)
  cycle     a basis of g2 cokernel vectors outside the stabilizer part, chosen light; the weights are upper
            bounds on the best basis, exact for the classes of weight 2, 3 (and 4 when enumerated)
"""
import sys
sys.dont_write_bytecode = True
import collections
import random
import time

from x2_lib import (load, N, K, OPP, pc, bits, rank, dependencies, Part, lam_from_cokernel,
                    check_relations, project)

random.seed(20261006)


def low_weight_words(cols, do4):
    """All cokernel words of weight 2 and 3 (and 4 when do4), as index masks.  Exact enumeration."""
    where = collections.defaultdict(list)
    for i, c in enumerate(cols):
        where[c].append(i)
    w2, w3, w4 = [], [], []
    for c, lst in where.items():
        for a in range(len(lst)):
            for b in range(a + 1, len(lst)):
                w2.append((1 << lst[a]) | (1 << lst[b]))
    n = len(cols)
    pairsum = collections.defaultdict(list) if do4 else None
    for i in range(n):
        ci = cols[i]
        for j in range(i + 1, n):
            x = ci ^ cols[j]
            for k in where.get(x, ()):
                if k > j:
                    w3.append((1 << i) | (1 << j) | (1 << k))
            if do4 and x:
                pairsum[x].append((i, j))
    if do4:
        for x, lst in pairsum.items():
            if len(lst) > 1:
                for a in range(len(lst)):
                    for b in range(a + 1, len(lst)):
                        m = (1 << lst[a][0]) | (1 << lst[a][1]) | (1 << lst[b][0]) | (1 << lst[b][1])
                        if pc(m) == 4 and lst[a][0] < lst[b][0]:
                            w4.append(m)
    return w2, w3, w4


def random_reduced(coker, n_edges, seconds):
    """Rows of reduced bases of the cokernel under random pivot orders: a cheap source of light words."""
    out = set()
    t0 = time.time()
    order = list(range(n_edges))
    while time.time() - t0 < seconds:
        random.shuffle(order)
        rows = list(coker)
        used = [False] * len(rows)
        for c in order:
            bit = 1 << c
            p = next((i for i, r in enumerate(rows) if not used[i] and r & bit), None)
            if p is None:
                continue
            used[p] = True
            rp = rows[p]
            for i in range(len(rows)):
                if i != p and rows[i] & bit:
                    rows[i] ^= rp
            if all(used):
                break
        out.update(rows)
    return out


class Span:
    def __init__(self):
        self.piv = {}

    def add(self, v):
        while v:
            h = v.bit_length() - 1
            p = self.piv.get(h)
            if p is None:
                self.piv[h] = v
                return True
            v ^= p
        return False


def study_part(stab, log, rel, typ, idx, name, merged_check=False, seconds=15):
    part = Part(stab, log, typ, idx)
    cols = part.columns()
    drows = part.boundary()
    ne, nq = len(cols), len(part.qlist)
    rk, coker = dependencies(cols)
    g = ne - rk
    relp = [project(r, part.epos) for r in rel[OPP[typ]]]
    for r in relp:
        assert all(pc(r & c) % 2 == 0 for c in drows), 'a projected relation is not in the cokernel'
    p = rank(relp)
    g2 = g - p
    lam, ones, pairs = lam_from_cokernel(ne, coker, drows)
    colw = collections.Counter(pc(r) for r in drows)
    edgew = collections.Counter(pc(c) for c in cols)
    print(f'[{name}] |Q|={nq} |E|={ne} rank d={rk} dim ker d={nq - rk} cokernel g={g} '
          f'stabilizer part p={p} type-2 g2={g2}')
    print(f'    lambda={lam}  (hyperedges alone in the image: {len(ones)}; hyperedge pairs in the image: {pairs}) '
          f'vertex degree {dict(sorted(colw.items()))}')
    print(f'    hyperedge size |s meet Q| {dict(sorted(edgew.items()))}; thickened cycle check E x [m-1] '
          f'weight = 2 + size: max {2 + max(edgew)}')
    if merged_check:
        full = (1 << N) - 1
        rkt = rank(stab[typ])
        stab_in_q = rkt - rank([s & (full ^ part.qmask) for s in stab[typ]])
        classes = (nq - rk) - stab_in_q
        same = list(stab[typ]) + [(1 << q) | (drows[i] << N) for i, q in enumerate(part.qlist)]
        opp = [c | ((1 << (N + part.epos[s])) if s in part.epos else 0) for s, c in enumerate(part.checks)]
        km = N + ne - rank(same) - rank(opp)
        print(f'    merged code: n={N + ne} k_merged={km}; k - classes + g2 = {K} - {classes} + {g2} = '
              f'{K - classes + g2}  {"OK" if km == K - classes + g2 else "MISMATCH"}')
    if g2 == 0:
        print('    no cycle check needed')
        return dict(g=g, g2=g2, lam=lam, ne=ne, nq=nq, wmax=0)
    do4 = ne <= 900
    w2, w3, w4 = low_weight_words(cols, do4)
    for z in w2[:50] + w3[:50] + w4[:50]:
        assert all(pc(z & c) % 2 == 0 for c in drows)
    print(f'    cokernel words by exact enumeration: weight 2: {len(w2)}, weight 3: {len(w3)}, weight 4: '
          f'{len(w4) if do4 else "not enumerated"}')
    span = Span()
    for r in relp:
        span.add(r)
    chosen = []
    for words in (w2, w3, w4):
        for z in words:
            if len(chosen) < g2 and span.add(z):
                chosen.append(pc(z))
    exact_upto = 4 if do4 else 3
    n_exact = len(chosen)
    if len(chosen) < g2:
        pool = sorted(random_reduced(coker, ne, seconds), key=pc)
        for z in pool:
            if len(chosen) == g2:
                break
            if pc(z) > exact_upto and span.add(z):
                chosen.append(pc(z))
    for z in sorted(coker, key=pc):
        if len(chosen) == g2:
            break
        if span.add(z):
            chosen.append(pc(z))
    assert len(chosen) == g2
    hist = collections.Counter(chosen)
    print(f'    cycle checks chosen ({g2}): weight histogram {dict(sorted(hist.items()))}; '
          f'{n_exact} of them have weight <= {exact_upto} and that number cannot be raised; '
          f'the heavier weights are upper bounds from {seconds} s of random reductions')
    print(f'    max cycle-check weight found {max(chosen)}; sum of weights {sum(chosen)}')
    return dict(g=g, g2=g2, lam=lam, ne=ne, nq=nq, wmax=max(chosen), hist=hist)


def dual_sets(rows):
    """D_j with |D_j meet rows[i]| = delta_ij (mod 2), from one elimination order; not minimal."""
    t = len(rows)
    red = []
    for i, r in enumerate(rows):
        x, tag = r, 1 << i
        for (h, y, ytag) in red:
            if (x >> h) & 1:
                x ^= y
                tag ^= ytag
        assert x, 'the rows are dependent'
        h = x.bit_length() - 1
        for k, (h2, y, ytag) in enumerate(red):
            if (y >> h) & 1:
                red[k] = (h2, y ^ x, ytag ^ tag)
        red.append((h, x, tag))
    out = [0] * t
    for (h, y, tag) in red:
        for j in bits(tag):
            out[j] |= 1 << h
    for j in range(t):
        for i in range(t):
            assert pc(out[j] & rows[i]) % 2 == (i == j)
    return out


def study_window(stab, log, rel, t):
    """Table B: data rows logZ[0..t-1] of one block, t port blocks at logZ[0], one bridge per product."""
    data = Part(stab, log, 'Z', range(t))
    port = Part(stab, log, 'Z', [0])
    dsets = dual_sets(data.rows)
    pq = port.qlist[0]
    off_v = [0]
    off_e = [0]
    parts = [data] + [port] * t
    for pt in parts:
        off_v.append(off_v[-1] + len(pt.qlist))
        off_e.append(off_e[-1] + len(pt.elist))
    nv, ne_e = off_v[-1], off_e[-1]
    port_cols = port.columns()
    cols = [c << off_v[0] for c in data.columns()]
    for j in range(t):
        cols += [c << off_v[1 + j] for c in port_cols]
    bridge_w = []
    for j in range(t):
        b = data.compress(dsets[j]) | (1 << (off_v[1 + j] + port.qpos[pq]))
        bridge_w.append(pc(b))
        cols.append(b)
    ne = len(cols)
    t0 = time.time()
    rk, coker = dependencies(cols)
    g = ne - rk
    drows = [0] * nv
    for j, c in enumerate(cols):
        for v in bits(c):
            drows[v] |= 1 << j
    relp_d = rank([project(r, data.epos) for r in rel['X']])
    relp_p = rank([project(r, port.epos) for r in rel['X']])
    p = relp_d + t * relp_p
    lam, ones, pairs = lam_from_cokernel(ne, coker, drows)
    print(f'[window ZZ t={t}] bound blocks {t + 1}; |Q|={nv} |E|={ne_e} |B|={t} ancilla (m=1)={ne} '
          f'({ne / N:.2f} n); rank d={rk}; cokernel g={g}; stabilizer part p={p}; type-2 g2={g - p} '
          f'({time.time() - t0:.0f} s)')
    print(f'    bridge sizes (data side + 1 port qubit; one elimination order, not minimal): '
          f'min {min(bridge_w)} max {max(bridge_w)}; thickened cycle check on a bridge: weight up to '
          f'{2 + max(bridge_w)}')
    nb = [c for c in ones if c >= ne_e]
    print(f'    lambda={lam}: hyperedges that are alone in the image of d: {len(ones)}, of which bridges: {len(nb)}')
    for j in range(min(t, 3)):
        u = data.compress(data.rows[j])
        img = 0
        for v in bits(u):
            img ^= drows[v]
        print(f'    d(data row {j}) = {[c - ne_e for c in bits(img)]} as bridge indices (weight {pc(img)})')
    newc = collections.Counter(1 + pc(r) for r in drows)
    print(f'    new-check weight 1 + |d(q)| with these bridges: max {max(newc)}; histogram head '
          f'{dict(sorted(newc.items())[:6])} tail {dict(sorted(newc.items())[-3:])}')
    return g, g - p, lam


def main():
    stab, log = load()
    rel = {t: check_relations(stab[t]) for t in 'XZ'}
    print('dependencies among base checks: X', len(rel['X']), 'Z', len(rel['Z']),
          '; weights X', sorted(pc(r) for r in rel['X']))
    if len(sys.argv) > 1 and sys.argv[1] == '--rows':
        typ = sys.argv[2]
        idx = [int(a) for a in sys.argv[3:]]
        study_part(stab, log, rel, typ, idx, f'{typ} rows {idx}', merged_check=True)
        return
    res = {}
    for typ in 'ZX':
        for t in (1, 8, 64, 256):
            res[typ, t] = study_part(stab, log, rel, typ, range(t), f'{typ} t={t}',
                                     merged_check=(t in (1, 64)))
    for t in (2, 8, 64):
        study_window(stab, log, rel, t)
    print('summary: thickening needed by L rule (iii), m*lambda + 1 >= 24, if its premises held:')
    for (typ, t), r in sorted(res.items()):
        lam = r['lam']
        m = None if lam is None else -(-23 // lam)
        print(f'  {typ} t={t}: lambda={lam} -> m >= {m}; cycle checks to add first: {r["g2"]}, heaviest found '
              f'{r["wmax"]}')


if __name__ == '__main__':
    main()
