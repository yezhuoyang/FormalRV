"""Phase 0, verification of X2/X5: independent checks of the claims of X2.md.

Bit masks on Python integers only; the largest system is the t = 2 window thickened to m = 3 (about 12,000 rows
of about 21,000 bits, under 100 MB).  Run time about two to three minutes.
usage: python x2_verify.py

V1  the header basis is a symplectic basis: logX[i] against logZ[j] anticommute exactly when i = j; every header
    row commutes with the base checks of the other type.  (The partner tests of x5_distance.py rely on this.)
V2  kernel classes of the Z prefix sets t = 8 and t = 64: dim ker d - stabilizers in Q.
V3  the weight-4 operators of x5_distance.py part C, by a test that uses no partner: membership in the span of
    the merged rows of the same type (rank test), commutation with the other type and with the cokernel.
V5  bare LP24: exact search for operators of weight <= 4 that commute with every check of the other type
    (so that "weight 4" is below the distance of LP24 by computation, not by the paper's figure).
V4  the bridged t = 2 window thickened to m = 1, 2, 3 (design section 2.3 step 6): Z on the m copies of bridge 0
    commutes with every row of the other type (deformed checks and E x [m-1] cycle checks) and is not in the span
    of the rows of its own type.
"""
import sys
sys.dont_write_bytecode = True

from x2_lib import load, N, K, OPP, pc, bits, rank, dependencies, Part
from x2_lp24 import dual_sets


def par(a, b):
    return pc(a & b) & 1


class Echelon:
    def __init__(self, rows=()):
        self.piv = {}
        for r in rows:
            self.add(r)

    def reduce(self, v):
        while v:
            h = v.bit_length() - 1
            p = self.piv.get(h)
            if p is None:
                return v
            v ^= p
        return 0

    def add(self, v):
        v = self.reduce(v)
        if v:
            self.piv[v.bit_length() - 1] = v
            return True
        return False

    def contains(self, v):
        return self.reduce(v) == 0


def v1(stab, log):
    bad = 0
    for i in range(K):
        x = log['X'][i]
        for j in range(K):
            if par(x, log['Z'][j]) != (i == j):
                bad += 1
    c = sum(par(log['Z'][i], s) for i in range(K) for s in stab['X'])
    c += sum(par(log['X'][i], s) for i in range(K) for s in stab['Z'])
    print(f'V1. header basis: pairs (i, j) where logX[i], logZ[j] differ from delta_ij: {bad}; header rows '
          f'anticommuting with a base check of the other type: {c}')
    return bad == 0 and c == 0


def v2(stab, log, typ, t):
    part = Part(stab, log, typ, range(t))
    rk = rank(part.columns())
    full = (1 << N) - 1
    sq = rank(stab[typ]) - rank([s & (full ^ part.qmask) for s in stab[typ]])
    cl = len(part.qlist) - rk - sq
    print(f'V2. {typ} rows 0..{t - 1}: dim ker d = {len(part.qlist) - rk}, stabilizers in Q = {sq}, classes = {cl} '
          f'(measured rows {t})')
    return cl == t


def v3(stab, log, typ, t):
    part = Part(stab, log, typ, range(t))
    drows = part.boundary()
    _, coker = dependencies(part.columns())
    same = Echelon(list(stab[typ]) + [(1 << q) | (drows[i] << N) for i, q in enumerate(part.qlist)])
    opp_rows = [c | ((1 << (N + part.epos[s])) if s in part.epos else 0) for s, c in enumerate(part.checks)]
    qc = [[] for _ in range(N)]
    for s, c in enumerate(part.checks):
        for b in bits(c):
            qc[b].append(s)
    n_all = n_log = n_gauge = n_triv = 0
    wts = set()
    for p in range(N):
        if (part.qmask >> p) & 1 or not qc[p] or not all(s in part.epos for s in qc[p]):
            continue
        n_all += 1
        sig = 0
        for s in qc[p]:
            sig |= 1 << part.epos[s]
        op = (1 << p) | (sig << N)
        assert all(par(op, r) == 0 for r in opp_rows)
        if any(par(sig, z) for z in coker):
            n_gauge += 1
        elif same.contains(op):
            n_triv += 1
        else:
            n_log += 1
            wts.add(pc(op))
    print(f'V3. {typ} rows 0..{t - 1}: candidates {n_all}; flip a cokernel parity {n_gauge}; in the span of the '
          f'merged {typ} rows {n_triv}; commute with everything and outside the span {n_log}, weights {sorted(wts)}')
    return n_all, n_gauge, n_triv, n_log


def v4(stab, log, m):
    t = 2
    data = Part(stab, log, 'Z', range(t))
    port = Part(stab, log, 'Z', [0])
    parts = [data, port, port]
    dsets = dual_sets(data.rows)
    off_v, off_e = [0], [0]
    for pt in parts:
        off_v.append(off_v[-1] + len(pt.qlist))
        off_e.append(off_e[-1] + len(pt.elist))
    ne_e, nv = off_e[-1], off_v[-1]
    cols = []
    for b, pt in enumerate(parts):
        cols += [c << off_v[b] for c in pt.columns()]
    pq = port.qlist[0]
    for j in range(t):
        cols.append(data.compress(dsets[j]) | (1 << (off_v[1 + j] + port.qpos[pq])))
    ne = len(cols)
    drows = [0] * nv
    for j, c in enumerate(cols):
        for v in bits(c):
            drows[v] |= 1 << j
    vert_qubit = []
    for b, pt in enumerate(parts):
        vert_qubit += [b * N + q for q in pt.qlist]
    nd = 3 * N

    def edge(e, i):
        return nd + i * ne + e

    def vert(v, i):
        return nd + m * ne + i * nv + v

    zrows = [s << (b * N) for b in range(3) for s in stab['Z']]
    for i in range(m):
        for v in range(nv):
            r = 0
            if i == 0:
                r |= 1 << vert_qubit[v]
            for e in bits(drows[v]):
                r |= 1 << edge(e, i)
            if i > 0:
                r |= 1 << vert(v, i - 1)
            if i < m - 1:
                r |= 1 << vert(v, i)
            zrows.append(r)
    xrows = []
    for b, pt in enumerate(parts):
        for s, c in enumerate(stab['X']):
            a = (1 << edge(off_e[b] + pt.epos[s], 0)) if s in pt.epos else 0
            xrows.append((c << (b * N)) | a)
    n_cyc = 0
    for i in range(m - 1):
        for e in range(ne):
            r = (1 << edge(e, i)) | (1 << edge(e, i + 1))
            for v in bits(cols[e]):
                r |= 1 << vert(v, i)
            xrows.append(r)
            n_cyc += 1
    nz_first = 3 * len(stab['Z'])
    bad = sum(par(zr, xr) for zr in zrows[nz_first:nz_first + 200] for xr in xrows)
    bad += sum(par(zr, xr) for zr in zrows[-200:] for xr in xrows)
    zeta = 0
    for i in range(m):
        zeta |= 1 << edge(ne_e, i)
    c1 = sum(par(zeta, xr) for xr in xrows)
    ech = Echelon(zrows)
    inside = ech.contains(zeta)
    row0 = 0
    for q in bits(data.rows[0]):
        row0 |= 1 << q
    same_class = ech.contains(zeta ^ row0)
    print(f'V4. window ZZ t=2 thickened m={m}: ancilla qubits {m * ne + (m - 1) * nv}, Z rows {len(zrows)}, X rows '
          f'{len(xrows)} (of which E x [m-1] cycle checks {n_cyc}); sampled new checks against all X rows: '
          f'anticommuting pairs {bad}')
    print(f'    Z on the {m} copies of bridge 0: weight {pc(zeta)}; anticommutes with {c1} X rows; in the span of '
          f'the Z rows: {inside}; equal to logZ[0] of the data block times Z rows: {same_class}')
    return bad == 0 and c1 == 0 and not inside and same_class


def v5(stab, typ, wmax=4):
    """Exact: every operator of type typ and weight <= wmax that commutes with all base checks of the other type.

    Complete search: a check with odd overlap must contain one more qubit of the support, so branch on the lowest
    such check.  At most 5,278 x 9^(wmax-1) nodes.
    """
    checks = stab[OPP[typ]]
    syn = [0] * N
    members = []
    for s, c in enumerate(checks):
        members.append(list(bits(c)))
        for b in members[-1]:
            syn[b] |= 1 << s
    found = set()

    def go(sup, mask, sy, depth):
        if sy == 0:
            found.add(mask)
            return
        if depth == wmax:
            return
        c = (sy & -sy).bit_length() - 1
        for q in members[c]:
            if not (mask >> q) & 1:
                go(sup + [q], mask | (1 << q), sy ^ syn[q], depth + 1)

    for q in range(N):
        go([q], 1 << q, syn[q], 1)
    ech = Echelon(stab[typ])
    nontrivial = [m for m in found if not ech.contains(m)]
    print(f'V5. bare LP24, {typ}-type operators of weight <= {wmax} commuting with every {OPP[typ]} check: '
          f'{len(found)}; of these not products of {typ} checks (logical operators): {len(nontrivial)}'
          + ('' if nontrivial else f'  -> no {typ} logical operator of weight <= {wmax}'))
    return not nontrivial


def main():
    stab, log = load()
    ok = v1(stab, log)
    ok &= v5(stab, 'Z')
    ok &= v5(stab, 'X')
    ok &= v2(stab, log, 'Z', 8)
    ok &= v2(stab, log, 'Z', 64)
    ok &= v2(stab, log, 'X', 64)
    for typ, t in (('Z', 1), ('Z', 8), ('Z', 64), ('Z', 256), ('X', 8), ('X', 64), ('X', 256)):
        v3(stab, log, typ, t)
    for m in (1, 2, 3):
        ok &= v4(stab, log, m)
    print('all yes/no checks passed' if ok else 'A CHECK FAILED')


if __name__ == '__main__':
    main()
