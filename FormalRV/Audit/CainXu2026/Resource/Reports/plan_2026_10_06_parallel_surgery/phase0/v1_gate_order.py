"""Phase 0 item V1 (a): a gate order for the merged round and its L1 acyclicity, on the toy code and on BB18 rows.

The L1 relation is the one of compiler/lib/qec_to_sys/sysc_listing.ml:262-296: check A precedes check B when an
operation of A comes before an operation of B with another Pauli class on a shared input qubit; the round is
accepted when the relation has no cycle.

Forms compared (two-qubit gate layers, ASAP, one gate per qubit per layer, no limit on parallel gates: MODEL):
  base      the base round of the bound blocks alone, checks in declared order
  B'        slot helpers (base rows in declared order, then the new checks without a bridge site), then one
            bridge helper holding the new checks that have a bridge site, as whole checks.  Printed twice: as one
            schedule (the layers a helper with a bridge formal would reach), and as separate calls
  O/B/C     open, bridge, close: every new check opened in its slot, all bridge-site gates after every other gate
  A         new checks first, then the base rows

Run: python v1_gate_order.py [--sim]     (about 5 s without --sim; --sim adds a gate-level stabilizer
simulation of one BB18 two-block window on two seeded branches, about 1.5 minutes in all, under 200 MB)
"""
from __future__ import annotations

import random
import sys
import time

import v1_lib as L
from v1_lib import Window, pauli, panti
import v1_frame_tests as FT


def site_name(w: Window, site):
    if site[0] == 'd':
        s = w.slot_of_q(site[1])
        return 'data[%d.%d]' % (s, site[1] - w.off[s])
    k = site[1]
    return 'sys[%d]' % k if k < w.nE else 'bridge[%d]' % (k - w.nE)


def row_name(w: Window, rows, ci):
    kind, i, _ = rows[ci]
    if kind == 'new':
        s = w.slot_of_q(i)
        return 'new(%s[%d.%d])' % (w.L[i], s, i - w.off[s])
    s, j, _ = w.base[i]
    return '%s(%d.%d)' % (kind, s, j)


def slot_of_row(w: Window, rows, ci):
    kind, i, _ = rows[ci]
    return w.slot_of_q(i) if kind == 'new' else w.base[i][0]


def bridged(w, r):
    return r[0] == 'new' and any(s[0] == 'a' and s[1] >= w.nE for s in r[2])


def commute_check(w: Window, rows):
    """A-S2 with a per-qubit incidence index (design 3.4): pairs are tested only where they share a qubit."""
    P = [L.to_tableau_pauli(r[2], lambda q: q, lambda k: w.nd + k) for r in rows]
    inc = {}
    for ci, r in enumerate(rows):
        for s in r[2]:
            inc.setdefault(s, []).append(ci)
    pairs = set()
    for lst in inc.values():
        for i in range(len(lst)):
            for j in range(i + 1, len(lst)):
                pairs.add((lst[i], lst[j]))
    bad = sum(1 for a, b in pairs if panti(P[a], P[b]))
    return len(pairs), bad


def forms(w: Window, rows):
    bs = frozenset(('a', w.nE + b) for b in range(w.nB))
    base = [i for i, r in enumerate(rows) if r[0] != 'new']
    new = [i for i, r in enumerate(rows) if r[0] == 'new']
    nb = [i for i in new if not bridged(w, rows[i])]
    br = [i for i in new if bridged(w, rows[i])]
    out = {}
    out['base'] = L.schedule([(k, i, {s: l for s, l in sites.items() if s[0] == 'd'}) for k, i, sites in rows],
                             base, bs, False)
    g1 = L.schedule(rows, base + nb, bs, False)
    out['slots'] = g1
    out["B'"] = L.schedule(rows, base + nb + br, bs, False)
    out['O/B/C'] = L.schedule(rows, base + new, bs, True)
    out['A'] = L.schedule(rows, new + base, bs, False)
    return out, br


def report(name, w: Window, show_listing=False, show_edges=False):
    rows = w.rows()
    print(name)
    nq = len(w.Q)
    wnew = [len(r[2]) for r in rows if r[0] == 'new']
    deg = {}
    for r in rows:
        if r[0] == 'new':
            for s in r[2]:
                if s[0] == 'a':
                    deg[s] = deg.get(s, 0) + 1
    bw = [L.pc(r) for r in w.rho]
    print('  blocks=%d data qubits=%d base rows=%d | Q=%d E=%d bridges=%d (weights %s) | dim K=%d W=%d U=%d' % (
        len(w.blocks), w.nd, len(w.base), nq, w.nE, w.nB, bw, len(w.K), len(w.W), len(w.U)))
    print('  merged rows=%d (kept %d, deformed %d, new %d) | new-check weight min/max %d/%d | X sites per system ancilla qubit max %d, per bridge qubit max %d' % (
        len(rows), sum(r[0] == 'kept' for r in rows), sum(r[0] == 'deform' for r in rows), nq, min(wnew), max(wnew),
        max([v for s, v in deg.items() if s[1] < w.nE], default=0), max([v for s, v in deg.items() if s[1] >= w.nE], default=0)))
    pairs, bad = commute_check(w, rows)
    print('  A-S2: %d row pairs share a qubit, %d anticommute' % (pairs, bad))
    fs, br = forms(w, rows)
    for key in ('base', "B'", 'O/B/C', 'A'):
        gates, first, last, floor = fs[key]
        edges, ok = L.l1_relation(gates)
        depth = max(g[0] for g in gates)
        cross = sum(1 for a, b in edges if slot_of_row(w, rows, a) != slot_of_row(w, rows, b))
        extra = ''
        if key == "B'":
            sl = max(g[0] for g in fs['slots'][0])
            alone = max(g[0] for g in L.schedule(rows, br, frozenset(), False)[0]) if br else 0
            extra = ' (one schedule) | as separate calls: slot helpers %d layers + bridge helper %d layers = %d; %d checks, %d gates in the bridge helper' % (
                sl, alone, sl + alone, len(br), sum(len(rows[i][2]) for i in br))
        if key == 'O/B/C':
            extra = ' | open %d layers, bridge gates %d layers; check qubits held across the three parts: %d' % (
                floor, depth - floor, len(br))
        print('  %-6s gates=%d layers=%d | L1 edges=%d between slots=%d acyclic=%s%s' % (
            key, len(gates), depth, len(edges), cross, ok, extra))
    # the mutant
    mg = FT.crossed(w, rows, None)
    edges, ok = L.l1_relation(mg)
    two = sum(1 for a, b in edges if (b, a) in edges) // 2
    print('  mutant 20 (one new check and one deformed check crossed): L1 acyclic=%s, 2-cycles=%d' % (ok, two))
    if show_listing:
        gates = fs["B'"][0]
        print("  gate list of form B' (layer, check, gate):")
        for t, ci, site, letter in gates:
            allz = all(l == 'Z' for l in rows[ci][2].values())
            g = ('CNOT %s, cq' % site_name(w, site)) if allz else (
                '%s cq, %s' % ({'X': 'CNOT', 'Z': 'CZ', 'Y': 'CY'}[letter], site_name(w, site)))
            print('    layer %2d  %-16s %-26s readout %s' % (t, row_name(w, rows, ci), g, 'Z' if allz else 'X'))
    if show_edges:
        edges, _ = L.l1_relation(fs["B'"][0])
        print("  L1 edges of form B':", ', '.join('%s -> %s' % (row_name(w, rows, a), row_name(w, rows, b))
                                                 for a, b in sorted(edges)))
    return rows, fs


def bb18_sim(w: Window, blocks, seeds=(1, 2)):
    """Gate-level simulation of form B' and of O/B/C on seeded random branches, 2 rounds."""
    for form, rank, split in (("B'", FT.rank_base_then_new, False), ('O/B/C', FT.rank_base_then_new, True)):
        for seed in seeds:
            t0 = time.time()
            rng = random.Random(seed)
            setup = FT.Setup(blocks, [w])
            res = FT.run(setup, 2, lambda: rng.getrandbits(1), 'gates', rank, split)
            ok_o = res['P_after'][0] == res['record'][0]
            ok_c = all(v is not None for v in res['stab'])
            ref = [(res['readout'][0] >> w.ei[bi]) & 1 if bi in w.ei else 0 for bi in range(len(w.base))]
            lem = []
            for lab, gd, _ in setup.pres_all:
                z = w.zsolve(gd)
                lem.append(L.pc(z & res['readout'][0]) & 1)
            print('  sim %s seed %d: tableau qubits=%d | record = product value %s | checks definite %s | reference bits %s | frame (lemma rows) on %d preserved operators %s | rounds agree %s | %.0f s' % (
                form, seed, setup.n, ok_o, ok_c, res['stab'] == ref, len(lem), res['pres'] == lem, res['stable'],
                time.time() - t0))


def main():
    t0 = time.time()
    T = FT.TOY
    print('== toy code (FormalRV/Examples/CompiledMaintenance/rounds_0.qec, code FourTwoTwo) ==')
    report('example 1: Z[0] and Z[1] in one window', Window([T], [[(0, 'Z', 0)], [(0, 'Z', 1)]]), True, True)
    report('T3a: Z[d.0] Z[p.0], two blocks, one bridge', Window([T, T], [[(0, 'Z', 0), (1, 'Z', 0)]]), True, True)
    print()
    print('== BB18 (FormalRV/Audit/Resource/PaperInputs/components/CainXu2026Codes/BB18/extraction.qec) ==')
    B = L.load_code(L.BB18_QEC, 'BB18')
    L.check_code(B)
    print('  n=%d k=%d checks=%d check weight %s' % (B.n, B.k, len(B.stabs), sorted(set(len(s) for s in B.stabs))))
    w2 = None
    inst = [
        ('I1 same-type set with overlap: Z[0], Z[1], Z[2] on one block', [B], [[(0, 'Z', 0)], [(0, 'Z', 1)], [(0, 'Z', 2)]], 'product'),
        ('I2 two-body window: Z[d.0] Z[p.0], two blocks', [B, B], [[(0, 'Z', 0), (1, 'Z', 0)]], 'product'),
        ('I3 two products with overlapping data rows: Z[d.0]Z[p1.0], Z[d.1]Z[p2.0], three blocks', [B, B, B],
         [[(0, 'Z', 0), (1, 'Z', 0)], [(0, 'Z', 1), (2, 'Z', 0)]], 'product'),
        ('I4 mixed letters across blocks: X[d.0] Z[p.0], two blocks', [B, B], [[(0, 'X', 0), (1, 'Z', 0)]], 'product'),
        ('I5 logical check inside one block: Z[0]Z[1] with Q = union of the factor rows', [B], [[(0, 'Z', 0), (0, 'Z', 1)]], 'union'),
        ('I6 four ports: Z[d.v] Z[p_v.0], v = 0..3, five blocks', [B] * 5, [[(0, 'Z', v), (v + 1, 'Z', 0)] for v in range(4)], 'product'),
    ]
    for name, blocks, prods, mode in inst:
        w = Window(blocks, prods, q_mode=mode)
        report(name, w)
        if name.startswith('I2'):
            w2 = (w, blocks)
    if '--sim' in sys.argv:
        print()
        print('== BB18 I2, gate-level stabilizer simulation ==')
        bb18_sim(*w2)
    print('elapsed %.1f s' % (time.time() - t0))


if __name__ == '__main__':
    sys.exit(main())
