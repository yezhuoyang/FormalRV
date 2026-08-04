"""validate_lpproc_ppm_surgery — NUMERICAL reconnaissance for a parallel-PPM surgery gadget on the
REAL Cain-Xu processor code lp^{3,5}_20 = [[1122, 148, <=20]].

Everything the Lean layer will later assert is measured here FIRST.  This script proves nothing; it
finds the numbers and the defects.  Run it before writing a line of Lean.

WHAT IS MEASURED
  (1) The code itself: Hx, Hz shapes, ranks, k, CSS condition, stabilizer weight.
  (2) A logical basis at scale, via the PAIRING CERTIFICATE (never elimination-to-canonical-form on
      148 logicals): v is not a stabilizer product iff there is w with Hx.w = 0 and <v,w> = 1.
  (3) The PHYSICAL WEIGHT of logical operators -- the quantity the paper says surgery ancilla cost
      scales with (main.tex:450), NOT the block size.
  (4) PPM statements built from real logical operators, and the SITE-DISJOINTNESS relation on them.
  (5) The greedy width-2 schedule over those statements, and the achieved parallel factor.

The point of (3)-(5) is that patch contention -- not Pauli anticommutation -- is what binds.
"""

from __future__ import annotations

import random
import sys
import time

# ── the lpproc seed, transcribed from arXiv:2603.28627 App. A (3x5 over l = 33) ────────────────
# Duplicated on purpose from FormalRV/QEC/Instances.lean AND from validate_cainxu_lp_codes.py; a
# disagreement between the three is itself the finding.
A_LPPROC = [[0, 0, 0, 0, 0],
            [0, 14, 19, 11, 26],
            [0, 13, 2, 15, 21]]
L_LPPROC, RA, NA = 33, 3, 5

PAPER_N, PAPER_K, PAPER_D, PAPER_W = 1122, 148, 20, 8


# ── ring and lift (identical to validate_cainxu_lp_codes.py / FrontendAlgebraic.lean) ──────────

def dagger(l, p):
    return frozenset((l - e % l) % l for e in p)


def ring_mul(l, p, q):
    acc = {}
    for i in p:
        for j in q:
            e = (i + j) % l
            acc[e] = acc.get(e, 0) + 1
    return frozenset(e for e, c in acc.items() if c % 2)


ONE, ZERO = frozenset({0}), frozenset()


def p_ident(n):
    return [[ONE if i == j else ZERO for j in range(n)] for i in range(n)]


def p_dagger(l, A):
    r, c = len(A), len(A[0])
    return [[dagger(l, A[i][j]) for i in range(r)] for j in range(c)]


def p_kron(l, A, B):
    return [[ring_mul(l, a, b) for a in arow for b in brow] for arow in A for brow in B]


def p_hcat(L, R):
    return [lr + rr for lr, rr in zip(L, R)]


def lift(l, P):
    rows = []
    for prow in P:
        for r in range(l):
            bits = 0
            for c, entry in enumerate(prow):
                base = c * l
                for e in entry:
                    bits |= 1 << (base + (r + e) % l)
            rows.append(bits)
    return rows


def build(seed, l, rA, nA):
    A = [[frozenset({e % l}) for e in row] for row in seed]
    Ad = p_dagger(l, A)
    pHx = p_hcat(p_kron(l, A, p_ident(nA)), p_kron(l, p_ident(rA), Ad))
    pHz = p_hcat(p_kron(l, p_ident(nA), A), p_kron(l, Ad, p_ident(rA)))
    return lift(l, pHx), lift(l, pHz), (rA * rA + nA * nA) * l, len(pHx), len(pHx[0])


# ── GF(2) bitset linear algebra ────────────────────────────────────────────────────────────────

def echelon(rows):
    """REDUCED pivot table: pivot bit -> row, with each pivot column cleared from every other row.
    Full reduction is required, not optional: `nullspace` back-substitutes in descending pivot
    order, which is only valid when no row above a pivot still carries that pivot's column."""
    piv = {}
    for row in rows:
        cur = row
        # reduce against EVERY pivot, not just the leading one: a row can carry a lower pivot's
        # column, and leaving it there silently breaks reduced form (and hence `nullspace`).
        for q in sorted(piv, reverse=True):
            if (cur >> q) & 1:
                cur ^= piv[q]
        if not cur:
            continue
        top = cur.bit_length() - 1
        for q in list(piv):                              # clear the new pivot out of the old rows
            if (piv[q] >> top) & 1:
                piv[q] ^= cur
        piv[top] = cur
    return piv


def reduce_by(piv, v):
    cur = v
    while cur:
        top = cur.bit_length() - 1
        if top in piv:
            cur ^= piv[top]
        else:
            break
    # keep reducing lower bits too
    out, work = 0, cur
    while work:
        top = work.bit_length() - 1
        if top in piv:
            work ^= piv[top]
        else:
            out |= 1 << top
            work &= ~(1 << top)
    return out


def in_span(piv, v):
    cur = v
    while cur:
        top = cur.bit_length() - 1
        if top in piv:
            cur ^= piv[top]
        else:
            return False
    return True


def rank_gf2(rows):
    return len(echelon(rows))


def nullspace(rows, ncols):
    """Basis of {v : rows . v = 0 (mod 2)}, each v packed as an int over `ncols` columns."""
    piv = echelon(rows)                                   # REDUCED -- see the note there
    pivcols = set(piv)
    basis = []
    for f in (c for c in range(ncols) if c not in pivcols):
        v = 1 << f
        for p in pivcols:                                 # reduced form => order is irrelevant
            if (piv[p] >> f) & 1:
                v ^= 1 << p
        basis.append(v)
    return basis


def dot(a, b):
    return (a & b).bit_count() & 1


# ── (1) the code ───────────────────────────────────────────────────────────────────────────────

def section_code():
    print("(1) the lp^{3,5}_20 processor code, built from the paper seed")
    t0 = time.time()
    hx, hz, n, ring_rows, ring_cols = build(A_LPPROC, L_LPPROC, RA, NA)
    print(f"    ring matrix        {ring_rows} x {ring_cols}   (independent of l = {L_LPPROC})")
    print(f"    GF(2) Hx           {len(hx)} x {n}")
    print(f"    GF(2) Hz           {len(hz)} x {n}")

    bad = sum(1 for a in hx for b in hz if dot(a, b))
    rx, rz = rank_gf2(hx), rank_gf2(hz)
    k = n - rx - rz
    wx = sorted({r.bit_count() for r in hx})
    wz = sorted({r.bit_count() for r in hz})
    fails = 0
    for label, got, want in (("n", n, PAPER_N), ("k", k, PAPER_K),
                             ("CSS violations", bad, 0),
                             ("Hx row weights", wx, [PAPER_W]),
                             ("Hz row weights", wz, [PAPER_W])):
        ok = got == want
        fails += not ok
        print(f"    {'ok  ' if ok else 'FAIL'}  {label:<18} {got}" + ("" if ok else f"   want {want}"))
    print(f"    rank Hx = {rx}, rank Hz = {rz}; {len(hx) - rx} dependent rows each")
    print(f"    [{time.time() - t0:.1f}s]\n")
    return hx, hz, n, fails


# ── (2) a logical basis at scale, by pairing certificate ───────────────────────────────────────

def paired_basis(hx, hz, n, kz=None, kx=None, report=False):
    """A symplectically paired logical basis: `k` pairs (X-bar_i, Z-bar_i) with Hz.v = 0, Hx.w = 0
    and <v_i, w_j> = delta_ij.

    Built by symplectic Gram-Schmidt: pick v in ker Hz outside rowspace Hx, find w in ker Hx with
    <v,w> = 1, then clear that pair out of every remaining candidate.  `spanx`/`spanz` grow to hold
    the stabilizers AND the logicals already chosen, so "still a new logical" stays a single span
    test.  Exposed at module level because the ring-certificate validator reuses it."""
    if kz is None:
        kz = nullspace(hz, n)
    if kx is None:
        kx = nullspace(hx, n)
    pivx, pivz = echelon(hx), echelon(hz)
    xs, zs = [], []
    vs = [v for v in kz if not in_span(pivx, v)]
    ws = [w for w in kx if not in_span(pivz, w)]
    if report:
        print(f"    candidates outside the stabilizer group: {len(vs)} X-type, {len(ws)} Z-type")
    spanx, spanz = list(hx), list(hz)
    while vs and ws and len(xs) < PAPER_K:
        v = vs.pop()
        if in_span(pivx, v):
            continue
        w = next((x for x in ws if dot(v, x) == 1), None)
        if w is None:
            continue
        ws.remove(w)
        vs = [u ^ v if dot(u, w) else u for u in vs]
        ws = [u ^ w if dot(u, v) else u for u in ws]
        xs.append(v)
        zs.append(w)
        spanx.append(v)
        spanz.append(w)
        pivx, pivz = echelon(spanx), echelon(spanz)
        vs = [u for u in vs if u and not in_span(pivx, u)]
        ws = [u for u in ws if u and not in_span(pivz, u)]
    return xs, zs


def minimize(v, rows, rounds=60):
    """Greedy stabilizer reduction with a PLATEAU walk.  `rows` must be the ORIGINAL weight-8
    generators -- subtracting reduced-echelon rows is useless because they are dense.  Strict
    descent alone stalls well above the true minimum, so equal-weight moves are accepted to escape
    plateaus.  Adding an Hx row to an X-logical is pairing-safe: it preserves Hz.v = 0 (CSS) and
    every <v, w> with w in ker Hx.

    !! This returns an UPPER BOUND on the coset's minimum weight, never the minimum."""
    best = cur = v
    for _ in range(rounds):
        improved = False
        for r in rows:
            cand = cur ^ r
            if cand and cand.bit_count() <= cur.bit_count():
                if cand.bit_count() < cur.bit_count():
                    improved = True
                cur = cand
                if cur.bit_count() < best.bit_count():
                    best = cur
        if not improved:
            break
    return best


def section_basis(hx, hz, n):
    """X-logicals live in ker(Hz) \\ rowspace(Hx).  The certificate for `v is not a stabilizer
    product` is a w with Hx.w = 0 and <v,w> = 1:  if v = Hx^T u then <v,w> = <u, Hx w> = 0."""
    print("(2) logical basis by PAIRING CERTIFICATE (no canonical-form elimination)")
    t0 = time.time()
    kz = nullspace(hz, n)          # X-type operators that commute with every Z stabilizer
    kx = nullspace(hx, n)          # Z-type operators that commute with every X stabilizer
    print(f"    dim ker Hz = {len(kz)}   dim ker Hx = {len(kx)}")

    pivx = echelon(hx)             # rowspace(Hx) = X stabilizer group
    pivz = echelon(hz)

    xs, zs = paired_basis(hx, hz, n, kz=kz, kx=kx, report=True)

    fails = 0
    ok = len(xs) == PAPER_K
    fails += not ok
    print(f"    {'ok  ' if ok else 'FAIL'}  symplectic pairs found   {len(xs)}   want {PAPER_K}")

    # verify every pair: Hz.v = 0, Hx.w = 0, <v,w> = 1, and <v_i, w_j> = 0 for i != j
    bad_commute = sum(1 for v in xs for r in hz if dot(v, r)) + sum(1 for w in zs for r in hx if dot(w, r))
    bad_pair = sum(1 for i, v in enumerate(xs) for j, w in enumerate(zs) if dot(v, w) != (i == j))
    for label, got in (("stabilizer-commutation violations", bad_commute),
                       ("symplectic-form violations", bad_pair)):
        okk = got == 0
        fails += not okk
        print(f"    {'ok  ' if okk else 'FAIL'}  {label:<34} {got}")
    print(f"    [{time.time() - t0:.1f}s]\n")
    return xs, zs, fails


# ── (3) physical weight -- what surgery ancilla cost actually scales with ──────────────────────

def section_weights(xs, zs, hx, hz, n):
    print("(3) PHYSICAL WEIGHT of the logical operators  (paper main.tex:450 -- ancilla cost")
    print("    scales with max physical weight of the TARGET operators, not with block size)")
    print("    !! These are UPPER BOUNDS, not minimum weights.  Greedy stabilizer reduction is a")
    print("       local search; minimum-weight logicals are what BP-OSD searches for, and the")
    print("       paper's own d <= 20 says operators ~10x lighter than these exist.  Never quote")
    print("       a number from this section as a distance.")
    t0 = time.time()
    rawx = [v.bit_count() for v in xs]
    minx = [minimize(v, hx) for v in xs]
    redx = [v.bit_count() for v in minx]
    rawz = [w.bit_count() for w in zs]
    minz = [minimize(w, hz) for w in zs]
    redz = [w.bit_count() for w in minz]
    for label, raw, red in (("X-bar", rawx, redx), ("Z-bar", rawz, redz)):
        print(f"    {label}  raw weight  min {min(raw):4d}  med {sorted(raw)[len(raw)//2]:4d}  max {max(raw):4d}")
        print(f"           reduced     min {min(red):4d}  med {sorted(red)[len(red)//2]:4d}  max {max(red):4d}")
    print(f"    [{time.time() - t0:.1f}s]\n")
    return redx, redz, minx, minz


# ── (4)+(5) PPM statements, site disjointness, and the greedy width-2 schedule ─────────────────

def greedy_layers(compat, prog):
    """The EXACT algorithm of FormalRV/QEC/Semantics/LayerSchedule.lean greedyLayers, width 2:
    walk the program in order; a statement joins the open layer iff that layer has < 2 members and
    the statement is compatible with every member; otherwise start a new layer."""
    layers = []
    cur = []
    for s in prog:
        if len(cur) < 2 and all(compat(s, t) for t in cur):
            cur.append(s)
        else:
            layers.append(cur)
            cur = [s]
    if cur:
        layers.append(cur)
    return layers


def max_matching_layers(disjoint, prog):
    """The BEST width-2 layering achievable if statements could be freely reordered: a maximum
    matching in the disjointness graph.  Each matched pair saves one layer, so
    layers = |p| - |matching|.  This is the ceiling `greedy_layers` is measured against; without it
    a low greedy factor cannot be attributed to the scheduler rather than to the graph."""
    import networkx as nx
    g = nx.Graph()
    g.add_nodes_from(range(len(prog)))
    for i in range(len(prog)):
        for j in range(i + 1, len(prog)):
            if disjoint(prog[i], prog[j]):
                g.add_edge(i, j)
    return len(prog) - len(nx.max_weight_matching(g, maxcardinality=True))


def section_schedule(xsupp, zsupp, n):
    print("(4) PPM statements from REAL logical operators, and the site relation")
    t0 = time.time()
    rng = random.Random(20260803)
    k = len(xsupp)

    # MODEL, stated exactly.  A PPM statement measures a logical Pauli; we take its footprint to be
    # the union of the DATA supports of the logical operators it names.  The real surgery gadget is
    # strictly larger -- Ext. Data Table 3 prices A_proc on lpproc at 813 ancilla qubits + 460
    # X-checks for a weight-460 target -- and that ancilla must also be allocated disjointly.  So
    # every disjointness density and every parallel factor below is an UPPER BOUND on what the
    # paper's architecture could actually run concurrently, not an estimate of it.
    #
    # Site-disjointness (not anticommutation) is the relation the verified scheduler uses:
    # `PPMBridge.ppmCompat_of_sitesDisjoint` proves disjointness SUBSUMES Pauli commutation.
    # Both are measured below, because the gap between them IS the finding.

    def stmt(idxs, kind):
        supp = 0
        for i in idxs:
            supp |= (xsupp if kind == "X" else zsupp)[i]
        return (frozenset(idxs), kind, supp)

    def disjoint(a, b):
        return (a[2] & b[2]) == 0

    def commutes(a, b):
        # CSS-typed: X-vs-X and Z-vs-Z always commute; X-vs-Z by shared-support parity.
        if a[1] == b[1]:
            return True
        return (a[2] & b[2]).bit_count() % 2 == 0

    # The three workloads correspond to the paper's own instruction classes (main.tex:445):
    # PPMs are `Zbar_i Pbar`, `Pbar`, or `Xbar_j`, with `Pbar` an ARBITRARY k_proc-qubit logical.
    single = [stmt([rng.randrange(k)], "X" if i % 2 == 0 else "Z") for i in range(300)]
    mixed = [stmt(rng.sample(range(k), rng.choice([1, 2])), rng.choice("XZ")) for _ in range(300)]
    faithful = [stmt(rng.sample(range(k), rng.randrange(1, k + 1)), rng.choice("XZ"))
                for _ in range(300)]
    workloads = {
        "single-qubit logicals (Xbar_j)": single,
        "1-and-2-body, random operands": mixed,
        "paper-faithful: arbitrary Pbar": faithful,
    }

    print(f"    {'workload':<34} {'med supp':>9} {'commute':>9} {'disjoint':>9}")
    for name, prog in workloads.items():
        sample = prog[:120]
        pairs = [(sample[i], sample[j])
                 for i in range(len(sample)) for j in range(i + 1, len(sample))]
        dis = sum(disjoint(a, b) for a, b in pairs) / len(pairs)
        com = sum(commutes(a, b) for a, b in pairs) / len(pairs)
        med = sorted(s[2].bit_count() for s in prog)[len(prog) // 2]
        print(f"    {name:<34} {med:>9} {com:>8.1%} {dis:>8.1%}")
    print("    !! Commutation is NOT the binding constraint: it permits an order of magnitude more")
    print("       pairs than site-disjointness does.  Patch contention binds.\n")

    print("(5) greedy width-2 layering (the LayerSchedule.lean algorithm) vs the OPTIMAL ceiling")
    fails = 0
    print(f"    {'workload':<34} {'stmts':>6} {'layers':>7} {'greedy':>7} {'optimal':>8} {'<=2x':>6}")
    for name, prog in workloads.items():
        layers = greedy_layers(disjoint, prog)
        factor = len(prog) / len(layers)
        best = len(prog) / max_matching_layers(disjoint, prog)
        anticheat = len(prog) <= 2 * len(layers)
        fails += not anticheat
        # every layer must be pairwise site-disjoint, nonempty, and within width
        wf = sum(1 for L in layers if not L or len(L) > 2
                 or any(not disjoint(a, b) for i, a in enumerate(L) for b in L[i + 1:]))
        fails += wf > 0
        # the optimal ceiling must actually dominate greedy, else one of the two is wrong
        okc = best >= factor - 1e-9
        fails += not okc
        print(f"    {name:<34} {len(prog):>6} {len(layers):>7} {factor:>6.2f}x {best:>7.2f}x "
              f"{'ok' if anticheat and okc else 'FAIL':>6}"
              + (f"   {wf} malformed layers" if wf else ""))

    # attribution control: under a relation permitting nothing, greedy must degenerate to serial
    never = greedy_layers(lambda a, b: False, mixed)
    ok = len(never) == len(mixed)
    fails += not ok
    print(f"    {'ok  ' if ok else 'FAIL'}  attribution control: never-compatible -> {len(never)} layers "
          f"for {len(mixed)} stmts (must be equal)")
    # discriminating control: scheduling on COMMUTATION instead must do materially better, else
    # the workload -- not the relation -- would be what produces the low factor
    comm_layers = greedy_layers(commutes, mixed)
    comm_factor = len(mixed) / len(comm_layers)
    okd = comm_factor > 1.5
    fails += not okd
    print(f"    {'ok  ' if okd else 'FAIL'}  discriminating control: same workload on COMMUTATION "
          f"gives {comm_factor:.2f}x (must exceed 1.5x)")
    print()
    print("    !! THE PAPER ITSELF SERIALISES.  main.tex:446: low-rate surgery measures \"one")
    print("       logical operator ... at a time using a single surgery gadget\", and the operation")
    print("       zone (main.tex:455) is sized for ONE ancilla system per zone.  So the honest")
    print("       reading of the numbers above is not \"the scheduler underperforms\" but \"at real")
    print("       code scale there is almost nothing for it to schedule\".")
    print(f"    [{time.time() - t0:.1f}s]\n")
    return fails


def main():
    print("=" * 94)
    print("validate_lpproc_ppm_surgery -- parallel PPM surgery on lp^{3,5}_20 = [[1122,148,<=20]]")
    print("=" * 94 + "\n")
    hx, hz, n, f1 = section_code()
    xs, zs, f2 = section_basis(hx, hz, n)
    _, _, xsupp, zsupp = section_weights(xs, zs, hx, hz, n)
    f3 = section_schedule(xsupp, zsupp, n)
    fails = f1 + f2 + f3
    print("=" * 94)
    print("validate_lpproc_ppm_surgery " + ("OK" if fails == 0 else f"FAILED ({fails} checks)"))
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main())
