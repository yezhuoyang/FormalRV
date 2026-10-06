"""Phase 0, item X5: upper bounds on the distance of skeleton merged codes on LP24 at thickening m = 1.

An upper bound can refute m = 1.  It certifies nothing.

Frame used here: Z-type measured rows; a Hadamard on every ancilla qubit makes the merged code CSS:
  Z rows   base Z checks; new checks N_q = Z[q] Z[ancilla d(q)]
  X rows   base X checks, with X[a_s] added when the check s meets Q
  the ancilla operators X[z], z in the cokernel, are +1 at preparation and commute with every row
A Z-type operator that commutes with the X rows and with every X[z] and is not a product of Z rows is a
logical operator of the merged code under every reading of the gauge (design 2.7; L:3510; H:414).

Part A  one ZZ window of 2 two-body products (3 blocks, 2 bridges), built in full: the operator Z on one bridge
        qubit, weight 1, with an explicit anticommuting partner that commutes with every merged row.
Part B  one block, no bridge (Z t = 1, 8, 64 and X t = 64): representatives of unmeasured logicals after a greedy
        descent with base checks and new checks; the lightest one is certified by an explicit partner.
        Control: the same descent on the bare LP24 code.
Part C  one block: data qubits outside Q whose opposite-type checks all meet Q, classified.

Bit masks only.  Peak memory about 60 MB (12,000 integers of 17,000 bits); run time about 4 minutes.
usage: python x5_distance.py
"""
import sys
sys.dont_write_bytecode = True
import random
import time

from x2_lib import load, N, K, OPP, pc, bits, rank, dependencies, solve, Part, check_relations, project
from x2_lp24 import dual_sets

random.seed(20261006)


def par(a, b):
    return pc(a & b) & 1


def part_a(stab, log, rel):
    t = 2
    data = Part(stab, log, 'Z', range(t))
    port = Part(stab, log, 'Z', [0])
    parts = [data, port, port]
    dsets = dual_sets(data.rows)
    off_v, off_e = [0], [0]
    for pt in parts:
        off_v.append(off_v[-1] + len(pt.qlist))
        off_e.append(off_e[-1] + len(pt.elist))
    ne_e = off_e[-1]
    nd = 3 * N
    cols = []
    for b, pt in enumerate(parts):
        cols += [c << off_v[b] for c in pt.columns()]
    pq = port.qlist[0]
    for j in range(t):
        cols.append(data.compress(dsets[j]) | (1 << (off_v[1 + j] + port.qpos[pq])))
    ne = len(cols)
    nv = off_v[-1]
    drows = [0] * nv
    for j, c in enumerate(cols):
        for v in bits(c):
            drows[v] |= 1 << j
    vert_qubit = []
    for b, pt in enumerate(parts):
        vert_qubit += [b * N + q for q in pt.qlist]
    zrows = [s << (b * N) for b in range(3) for s in stab['Z']]
    zrows += [(1 << vert_qubit[v]) | (drows[v] << nd) for v in range(nv)]
    xrows = []
    for b, pt in enumerate(parts):
        for s, c in enumerate(stab['X']):
            a = (1 << (nd + off_e[b] + pt.epos[s])) if s in pt.epos else 0
            xrows.append((c << (b * N)) | a)
    rk, coker = dependencies(cols)
    gauge = [z << nd for z in coker]
    print(f'A. window ZZ t=2: data qubits {nd}, ancilla {ne} ({ne_e} check qubits + {t} bridges), '
          f'Z rows {len(zrows)}, X rows {len(xrows)}, cokernel {len(coker)}')
    bad = sum(par(zr, xr) for zr in zrows[3 * len(stab['Z']):] for xr in xrows)
    print(f'   new checks against all X rows: anticommuting pairs {bad}')
    assert bad == 0
    zeta = 1 << (nd + ne_e)
    c1 = sum(par(zeta, xr) for xr in xrows)
    c2 = sum(par(zeta, g) for g in gauge)
    rvec = log['X'][0] | (log['X'][0] << N)
    f = [(rvec >> vert_qubit[v]) & 1 for v in range(nv)]
    z = solve(drows, f)
    assert z is not None
    x = rvec | (z << nd)
    c3 = sum(par(x, zr) for zr in zrows)
    c4 = par(x, zeta)
    img = 0
    for v in bits(data.compress(data.rows[0])):
        img ^= drows[v]
    forced = img == 1 << ne_e
    print(f'   zeta = Z on bridge qubit 0, weight {pc(zeta)}: anticommutes with {c1} X rows and {c2} cokernel '
          f'operators')
    print(f'   partner x = logX[0](data) logX[0](port 1) X[frame]: weight {pc(x)}, anticommutes with {c3} Z rows; '
          f'x against zeta: {"anticommute" if c4 else "commute"}')
    print(f'   d(data row 0) = the bridge qubit alone: {forced}  (so every frame solution contains the bridge)')
    assert c1 == 0 and c2 == 0 and c3 == 0 and c4 == 1 and forced
    t0 = time.time()
    rz, rx = rank(zrows), rank(xrows)
    relp = rank([project(r, data.epos) for r in rel['X']]) + 2 * rank([project(r, port.epos) for r in rel['X']])
    g2 = len(coker) - relp
    km = nd + ne - rz - rx
    print(f'   ranks: Z {rz}, X {rx}; k_merged = {km}; 3k - 2 + g2 = {3 * K} - 2 + {g2} = {3 * K - 2 + g2} '
          f'{"OK" if km == 3 * K - 2 + g2 else "MISMATCH"} ({time.time() - t0:.0f} s)')
    print('   RESULT A: distance of the skeleton merged code with a bridge = 1 (COMPUTED, exact)')


def descend(v, sig, moves, budget):
    """Greedy descent of |v| + |sig| under the moves (dv, dsig)."""
    cost = pc(v) + pc(sig)
    improved = True
    while improved and budget > 0:
        improved = False
        for dv, ds in moves:
            c = pc(v ^ dv) + pc(sig ^ ds)
            if c < cost:
                v, sig, cost = v ^ dv, sig ^ ds, c
                improved = True
        budget -= 1
    return v, sig, cost


def part_b(stab, log, typ, t, seconds):
    """Greedy search for light representatives of unmeasured logicals of one block; no bridge."""
    opp = OPP[typ]
    part = Part(stab, log, typ, range(t))
    q = part.qmask
    out = ((1 << N) - 1) ^ q
    echecks = [part.checks[s] for s in part.elist]
    drows = part.boundary()
    _, coker = dependencies(part.columns())

    def synd(v):
        m = 0
        for j, c in enumerate(echecks):
            if pc(c & v) & 1:
                m |= 1 << j
        return m

    moves_merged = [(c & out, synd(c & out)) for c in stab[typ]]
    moves_base = [(c, 0) for c in stab[typ]]
    best, best_b, hist = None, None, []
    order = list(range(t, K))
    random.shuffle(order)
    t0 = time.time()
    for i in order:
        if time.time() - t0 > seconds:
            break
        r = log[typ][i]
        v0 = r & out
        v, sig, cm = descend(v0, synd(v0), moves_merged, 50)
        _, _, cb = descend(r, 0, moves_base, 50)
        hist.append((cm, cb))
        if best is None or cm < best[0]:
            best = (cm, i, v, sig)
        best_b = cb if best_b is None else min(best_b, cb)
    cm, i, v, sig = best
    name = f'{typ} rows 0..{t - 1}'
    print(f'B. one block, {name}, no bridge: {len(hist)} unmeasured rows tried in {seconds} s')
    print(f'   control, bare LP24 (base checks only): lightest representative found {best_b}')
    print(f'   merged code (base checks and new checks): lightest found {cm} = {pc(v)} data + {pc(sig)} ancilla '
          f'qubits, in the class of log{typ}[{i}]; merged lighter than bare for '
          f'{sum(1 for a, b in hist if a < b)} of {len(hist)} rows; lighter than 24 for '
          f'{sum(1 for a, b in hist if a < 24)}')
    zeta = v | (sig << N)
    opp_rows = [c | ((1 << (N + part.epos[s])) if s in part.epos else 0) for s, c in enumerate(part.checks)]
    same_rows = list(stab[typ]) + [(1 << qq) | (drows[k] << N) for k, qq in enumerate(part.qlist)]
    c1 = sum(par(zeta, r) for r in opp_rows)
    c2 = sum(par(sig, z) for z in coker)
    partner = log[opp][i]
    f = [(partner >> qq) & 1 for qq in part.qlist]
    z = solve(drows, f)
    assert z is not None
    x = partner | (z << N)
    c3 = sum(par(x, r) for r in same_rows)
    c4 = par(x, zeta)
    print(f'   certificate: the operator anticommutes with {c1} merged rows of the other type and {c2} cokernel '
          f'operators; partner log{opp}[{i}] with its frame anticommutes with {c3} merged rows of this type; '
          f'operator against partner: {"anticommute" if c4 else "commute"}')
    assert c1 == 0 and c2 == 0 and c3 == 0 and c4 == 1
    print(f'   RESULT B ({name}): distance of the skeleton merged code <= {cm} (COMPUTED upper bound, certified '
          f'operator)')
    return cm


def part_c(stab, log, typ, t):
    """Data qubits outside Q whose opposite-type checks all meet Q: weight-4 operators of the merged code."""
    opp = OPP[typ]
    part = Part(stab, log, typ, range(t))
    qubit_checks = [[] for _ in range(N)]
    for s, c in enumerate(part.checks):
        for b in bits(c):
            qubit_checks[b].append(s)
    cols = part.columns()
    _, coker = dependencies(cols)
    unmeasured = [log[opp][j] for j in range(t, K)]
    n_all = n_caught = n_log = n_triv = 0
    example = None
    for p in range(N):
        if (part.qmask >> p) & 1:
            continue
        cs = qubit_checks[p]
        if not cs or not all(s in part.epos for s in cs):
            continue
        n_all += 1
        sig = 0
        for s in cs:
            sig |= 1 << part.epos[s]
        if any(pc(sig & z) & 1 for z in coker):
            n_caught += 1
            continue
        u = solve(cols, [(sig >> j) & 1 for j in range(len(cols))])
        assert u is not None
        w = 1 << p
        for k in bits(u):
            w |= 1 << part.qlist[k]
        assert all(par(w, c) == 0 for c in part.checks)
        if any(par(w, r) for r in unmeasured):
            n_log += 1
            example = example or (p, pc(w))
        else:
            n_triv += 1
    print(f'C. one block, {typ} rows 0..{t - 1}: data qubits outside Q with all {opp} checks meeting Q: {n_all}. '
          f'Each gives an operator on 1 data + {len(qubit_checks[0])} ancilla qubits that commutes with every '
          f'merged row.')
    print(f'   {n_caught} flip a cokernel parity (seen only at the final readout); {n_triv} are products of merged '
          f'rows; {n_log} act as an unmeasured logical: weight-4 logical operators'
          + (f' (example: data qubit {example[0]}, equal to a base logical of weight {example[1]} times new checks)'
             if example else ''))
    return n_log


def main():
    stab, log = load()
    rel = {t: check_relations(stab[t]) for t in 'XZ'}
    part_a(stab, log, rel)
    for typ, t, sec in (('Z', 1, 25), ('Z', 8, 25), ('Z', 64, 40), ('X', 64, 40)):
        part_b(stab, log, typ, t, sec)
        part_c(stab, log, typ, t)


if __name__ == '__main__':
    main()
