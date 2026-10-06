"""Phase 0 item V1, verification pass: checks that do not go through the stabilizer tableau, and three probes.

  A  Algebra only (GF(2) commutation, no simulation): for every toy instance and every preserved operator G,
     G x Z(z_G) commutes with every merged row; the frame predicted by the design's rows (solved selectors, and
     bridge bit alone) is compared with z_G modulo the ancilla Z operators that commute with every new check.
  B  Is defect E3 avoidable by the choice of bridge rows?  Every valid choice of bridge rows of weight <= 3 on
     T3a and T3d: how many make "bridge bit alone" a correct selector.
  C  Mutant 20: in the failing branches, is the product indefinite after the window, or definite and unequal?
  D  "Any fixed rank order": random rank orders, the L1 relation on toy T3a and BB18 I2, and a gate-level
     simulation of every branch on toy T3a.

Run: python v1_verify.py     (about 1 minute, under 200 MB)
"""
from __future__ import annotations

import itertools
import random
import sys
import time

import v1_lib as L
from v1_lib import pc, pmul, panti, Window
import v1_frame_tests as FT

T = FT.TOY
Z0, Z1, X0, X1 = (0, 'Z', 0), (0, 'Z', 1), (0, 'X', 0), (0, 'X', 1)


def instances():
    return [
        ('T1', [T], Window([T], [[Z0], [Z1]])),
        ('T2a', [T], Window([T], [[Z0]])),
        ('T2b', [T], Window([T], [[X0]])),
        ('T2b2', [T], Window([T], [[X0], [X1]])),
        ('T2c', [T], Window([T], [[Z0, Z1]])),
        ('T2c2', [T], Window([T], [[Z0, Z1]], q_mode='union')),
        ('T2d', [T], Window([T], [[X0, X1]])),
        ('T3a', [T, T], Window([T, T], [[(0, 'Z', 0), (1, 'Z', 0)]])),
        ('T3a2', [T, T], Window([T, T], [[(0, 'Z', 0), (1, 'Z', 0)]], rho=[{2, 4}])),
        ('T3b', [T, T], Window([T, T], [[(0, 'X', 0), (1, 'Z', 0)]])),
        ('T3c', [T, T, T], Window([T, T, T], [[(0, 'Z', 0), (1, 'Z', 0)], [(0, 'Z', 0), (2, 'Z', 0)]])),
        ('T3d', [T, T, T], Window([T, T, T], [[(0, 'Z', 0), (1, 'Z', 0)], [(0, 'Z', 1), (2, 'Z', 0)]])),
    ]


def in_cokernel(w: Window, z: int) -> bool:
    """Z(z) on the ancilla commutes with every new check (so it is +1 from preparation to readout)."""
    return all(pc(z & w.d[q]) % 2 == 0 for q in w.Q)


def form(w: Window, by, fix, G) -> int:
    """The readout bits whose parity the rows (by, fix) predict as the sign of G."""
    z = 0
    for s, l, i, zz in by:
        if panti(FT.conj_row(w, s, l, i), G):
            z ^= zz
    for b, Fb, sel in fix:
        if panti(Fb, G):
            z ^= sel
    return z


def algebra(blocks, w: Window):
    setup = FT.Setup(blocks, [w])
    rows = [L.to_tableau_pauli(r[2], lambda q: q, lambda k: w.nd + k) for r in w.rows()]
    by, fix, _ = FT.written_rows(setup, w)
    by2, fix2, _ = FT.written_rows(setup, w, bridge_only=True)
    n = lem = wr = bo = 0
    for lab, gd, _ in setup.pres_all:
        n += 1
        z = w.zsolve(gd)
        dressed = pmul(gd, L.pauli({w.nd + k: 'Z' for k in range(w.na) if (z >> k) & 1}))
        lem += (not any(panti(gd, pj) for pj in w.P)) and all(not panti(dressed, r) for r in rows)
        wr += in_cokernel(w, form(w, by, fix, gd) ^ z)
        bo += in_cokernel(w, form(w, by2, fix2, gd) ^ z)
    return n, lem, wr, bo


def part_a():
    print('== A. algebra only: preserved operators with a correct row / preserved operators ==')
    print('   %-5s %9s %9s %9s %12s' % ('', 'operators', 'lemma', 'written', 'bridge-only'))
    for name, blocks, w in instances():
        n, lem, wr, bo = algebra(blocks, w)
        print('   %-5s %9d %9d %9d %12d' % (name, n, lem, wr, bo))


def part_b():
    print('== B. E3 against the choice of bridge rows (weight <= 3), algebra only ==')
    cases = [('T3a', [T, T], [[(0, 'Z', 0), (1, 'Z', 0)]]),
             ('T3d', [T, T, T], [[(0, 'Z', 0), (1, 'Z', 0)], [(0, 'Z', 1), (2, 'Z', 0)]])]
    for name, blocks, prods in cases:
        w0 = Window(blocks, prods)
        cands = [set(c) for k in (1, 2, 3) for c in itertools.combinations(w0.Q, k)]
        valid = good = 0
        best = None
        for rho in itertools.product(cands, repeat=w0.nB):
            try:
                w = Window(blocks, prods, rho=list(rho))
            except AssertionError:
                continue
            valid += 1
            n, lem, wr, bo = algebra(blocks, w)
            assert lem == n and wr == n
            if bo == n:
                good += 1
                wt = sum(len(r) for r in rho)
                if best is None or wt < best[0]:
                    best = (wt, [sorted(r) for r in rho])
        print('   %s: bridges=%d | valid choices of bridge rows %d | "bridge bit alone" correct for %d | lightest such: %s' % (
            name, w0.nB, valid, good, best))


def part_c():
    print('== C. mutant 20, gate level, 2 rounds, every branch ==')
    for name, blocks, w in (instances()[1], instances()[7]):
        setup = FT.Setup(blocks, [w])
        k, results = L.all_branches(
            lambda ch: FT.run(setup, 2, ch, 'gates', FT.rank_base_then_new, False, FT.crossed))
        indef = sum(1 for r in results if any(v is None for v in r['P_after'][0]))
        eq = sum(1 for r in results if r['P_after'][0] == r['record'][0])
        ne = len(results) - indef - eq
        print('   %s: branches %d | product indefinite after the window %d | definite and equal to the record %d | definite and unequal %d' % (
            name, len(results), indef, eq, ne))


def part_d(trials=20):
    print('== D. random rank orders ==')
    rng = random.Random(20261006)
    B = L.load_code(L.BB18_QEC, 'BB18')
    wt = instances()[7][2]
    wb = Window([B, B], [[(0, 'Z', 0), (1, 'Z', 0)]])
    for name, w in (('toy T3a', wt), ('BB18 I2', wb)):
        rows = w.rows()
        ok = 0
        depth = []
        for _ in range(trials):
            rank = list(range(len(rows)))
            rng.shuffle(rank)
            gates = L.schedule(rows, rank)[0]
            edges, acyc = L.l1_relation(gates)
            pos = {ci: i for i, ci in enumerate(rank)}
            ok += acyc and all(pos[a] < pos[b] for a, b in edges)
            depth.append(max(g[0] for g in gates))
        print('   %s: %d random rank orders | L1 acyclic with every edge from lower to higher rank: %d | layers min/max %d/%d (MODEL)' % (
            name, trials, ok, min(depth), max(depth)))
    blocks = [T, T]
    setup = FT.Setup(blocks, [wt])
    good = 0
    for _ in range(5):
        perm = list(range(len(wt.rows())))
        rng.shuffle(perm)
        k, results = L.all_branches(lambda ch: FT.run(setup, 2, ch, 'gates', lambda w, rows: perm))
        allok = True
        for res in results:
            lem = [pc(wt.zsolve(gd) & res['readout'][0]) & 1 for _, gd, _ in setup.pres_all]
            allok &= (res['P_after'][0] == res['record'][0] and all(v is not None for v in res['stab'])
                      and res['pres'] == lem and res['stable'])
        good += allok
    print('   toy T3a gate level, 5 random rank orders, every branch (128): records, checks, lemma signs, round 2 = round 1 all correct in %d of 5 orders' % good)


def part_e():
    print('== E. a frame bit of one window corrects a record of the next (row level, every branch) ==')
    cases = [('S4 Z[0] only, then X[1] only', [T], [Window([T], [[Z0]]), Window([T], [[X1]])]),
             ('S5 Z[0]Z[1] (Q = product row), then X[0]X[1] (Q = product row)', [T],
              [Window([T], [[Z0, Z1]]), Window([T], [[X0, X1]])])]
    for name, blocks, wins in cases:
        setup = FT.Setup(blocks, wins)
        k, results = L.all_branches(lambda ch: FT.run(setup, 1, ch))
        w1, w2 = wins
        tgt = [(i, w1.zsolve(g[1])) for i, g in enumerate(setup.pres_all)
               if g[1][0] == w2.P[0][0] and g[1][1] == w2.P[0][1]]
        assert len(tgt) == 1, 'the second product is not a basis element of the preserved operators'
        idx, z1 = tgt[0]
        n = raw = corr = 0
        for res in results:
            n += 1
            rec = res['record'][1][0]
            inp = res['pres'][idx] ^ rec
            raw += rec == inp
            corr += (rec ^ (pc(z1 & res['readout'][0]) & 1)) == inp
        print('   %s: branches %d | window-1 frame row of the second product: bits %s | record 2 = input value %d | record 2 xor frame bit = input value %d' % (
            name, n, bin(z1), raw, corr))


def main():
    t0 = time.time()
    part_a()
    part_b()
    part_c()
    part_d()
    part_e()
    print('elapsed %.1f s' % (time.time() - t0))


if __name__ == '__main__':
    sys.exit(main())
