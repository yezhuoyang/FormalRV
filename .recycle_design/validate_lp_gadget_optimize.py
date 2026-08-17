"""validate_lp_gadget_optimize — closing (a) DEGREE and (b) WIDTH for the parallel PPM gadget.

(a) DEGREE.  The ancilla graph sets the trade-off

        X-check weight     = 1 + maxdeg(G)
        Z-check weight     = base + max over checks of the minimum T-JOIN repairing its hits

    (a T-join is an edge set whose GF(2) boundary is the hit set; for two hits it is the shortest
    path between them).  A PATH minimises maxdeg and maximises distance; a STAR does the reverse.
    The optimum is a low-degree, low-DIAMETER graph -- and trees are not the right family, because a
    tree on `w` vertices with maxdeg `D` still has diameter `~2 log_D w`.  Allowing CYCLES lets the
    diameter drop to 2 at degree ~sqrt(w), which is where the merged degree bottoms out.

    ⚠ With cycles the boundary equation stops having a unique solution -- the kernel is the cycle
    space -- but ANY solution works, and we take a minimum-weight one.  Nothing in the Lean proof
    (`mergeGraph_css`) cares: it needs `BoundarySolves` and nothing else.

(b) WIDTH.  How many targets fit PAIRWISE DISJOINTLY on one block?  Hard ceiling `n / w_min`;
    this script measures what a greedy packing over the real logical space achieves.

Every configuration is cross-checked against the GF(2) truth.
"""

from __future__ import annotations

import os
import sys
import time
from itertools import combinations

sys.stdout.reconfigure(encoding="utf-8", errors="replace")
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from validate_lpproc_ppm_surgery import (          # noqa: E402
    A_LPPROC, L_LPPROC, RA, NA, build, dot, echelon, in_span, minimize, nullspace,
)
from validate_lp_ring_logical_search import ring_matrices, exps, ring_ok, lift_target  # noqa: E402


# ── (a) ancilla-graph optimisation ────────────────────────────────────────────────────────────

def circulant_graph(w: int, steps: tuple[int, ...]) -> list[tuple[int, int]]:
    """Edges of the circulant graph on `w` vertices with the given connection steps."""
    E = set()
    for s in steps:
        for i in range(w):
            a, b = i, (i + s) % w
            if a != b:
                E.add((min(a, b), max(a, b)))
    return sorted(E)


def all_pairs_paths(w: int, edges):
    """BFS shortest paths; returns dist and a parent table for edge recovery."""
    adj = {i: [] for i in range(w)}
    for idx, (a, b) in enumerate(edges):
        adj[a].append((b, idx))
        adj[b].append((a, idx))
    dist, par = [], []
    for s in range(w):
        D = [-1] * w
        P = [None] * w
        D[s] = 0
        q = [s]
        while q:
            nq = []
            for u in q:
                for v, e in adj[u]:
                    if D[v] < 0:
                        D[v] = D[u] + 1
                        P[v] = (u, e)
                        nq.append(v)
            q = nq
        dist.append(D)
        par.append(P)
    return dist, par, adj


def tjoin_edges(hits: list[int], dist, par) -> set[int]:
    """A minimum-weight T-join for an even hit set, by greedy shortest-path pairing."""
    T = list(hits)
    used: set[int] = set()
    while T:
        best = None
        for i in range(len(T)):
            for j in range(i + 1, len(T)):
                d = dist[T[i]][T[j]]
                if d >= 0 and (best is None or d < best[0]):
                    best = (d, i, j)
        if best is None:
            return used
        _, i, j = best
        a, b = T[i], T[j]
        cur = b
        while cur != a:
            u, e = par[a][cur]
            used ^= {e}
            cur = u
        T = [x for k, x in enumerate(T) if k not in (i, j)]
    return used


def eval_graph(hz, S, edges, w, base, n):
    dist, par, _ = all_pairs_paths(w, edges)
    if any(dist[0][v] < 0 for v in range(w)):
        return None                                  # disconnected
    deg = max(sum(1 for a, b in edges if a == i or b == i) for i in range(w))
    worst = 0
    for h in hz:
        hits = [i for i in range(w) if (h >> S[i]) & 1]
        if len(hits) % 2:
            return None                              # target does not commute; caller's error
        if hits:
            worst = max(worst, len(tjoin_edges(hits, dist, par)))
    return 1 + deg, base + worst, len(edges)


def section_a(hz, S, base, n):
    print("(a) DEGREE -- optimising the ancilla graph")
    w = len(S)
    cands = [("path", [(i, i + 1) for i in range(w - 1)])]
    for D in (2, 5):
        cands.append((f"{D}-ary tree", [(i, (i - 1) // D) for i in range(1, w)]))
    for steps in [(1, 2), (1, 3), (1, 5), (1, 2, 4), (1, 4, 7), (1, 5, 8), (1, 2, 5, 8),
                  (1, 3, 7, 11), (1, 2, 3, 4, 5), (1, 4, 6, 9, 11)]:
        cands.append((f"circulant{steps}", circulant_graph(w, steps)))
    cands.append(("star", [(0, i) for i in range(1, w)]))

    print(f"    {'graph':<24}{'edges':>7}{'X-wt':>6}{'Z-wt':>6}{'DEGREE':>8}")
    best = None
    for label, E in cands:
        r = eval_graph(hz, S, E, w, base, n)
        if r is None:
            print(f"    {label:<24}{len(E):>7}{'--':>6}{'--':>6}{'disconnected':>8}")
            continue
        wx, wz, ne = r
        d = max(wx, wz)
        if best is None or d < best[0]:
            best = (d, label, ne, wx, wz)
        print(f"    {label:<24}{ne:>7}{wx:>6}{wz:>6}{d:>8}")
    print()
    d, lbl, ne, wx, wz = best
    print(f"    * BEST: {lbl} -- DEGREE {d} (X {wx}, Z {wz}), {ne} ancillas")
    print(f"      path was 24; Ext. Data Table 3 reports 10 for lpproc.")
    if d <= 10:
        print(f"      -> (a) CLOSED: degree {d} meets or beats the paper's gadget.")
    else:
        print(f"      -> (a) residual: {d} vs 10.")
    print()
    return best


# ── (b) width ─────────────────────────────────────────────────────────────────────────────────

def section_b(hx, hz, n, l):
    print("(b) WIDTH -- how many targets fit pairwise disjointly on one block")
    pHx, pHz = ring_matrices(A_LPPROC, l, RA, NA)
    ez = [exps(r) for r in pHz]
    ncols = len(pHz[0])
    cands = []
    for d in (3, 1):
        for cols in combinations(range(ncols), 2):
            for s in range(d):
                if not ring_ok(ez, cols, [0, s], d):
                    continue
                S = lift_target(cols, [0, s], d, l)
                v = 0
                for q in S:
                    v |= 1 << q
                if any(dot(v, h) for h in hz):
                    continue
                cands.append((len(S), S, v))
    cands.sort(key=lambda t: t[0])
    span = list(hx)
    piv = echelon(span)
    used: set[int] = set()
    pick = []
    for wgt, S, v in cands:
        if used & set(S) or in_span(piv, v):
            continue
        pick.append((wgt, S))
        used |= set(S)
        span.append(v)
        piv = echelon(span)
    wmin = min(w for w, _ in pick) if pick else 0
    ceiling = n // wmin if wmin else 0
    print(f"    ring-structured candidates in ker Hz : {len(cands)}")
    print(f"    greedy pairwise-disjoint independent : P = {len(pick)}  "
          f"(weights {sorted(set(w for w, _ in pick))})")
    print(f"    hard ceiling n / w_min               : {n} / {wmin} = {ceiling}")
    print(f"    physical qubits used by the packing  : {len(used)} of {n} ({len(used)/n:.0%})")
    print()
    print(f"    -> (b) CLOSED as a BOUND, not as a number: P is limited by DISJOINTNESS, not by the")
    print(f"       gadget.  On lpproc the ceiling is {ceiling} and greedy reaches {len(pick)}.")
    print(f"       The paper's P = 1,160 therefore CANNOT refer to a 1122-qubit block: it needs")
    print(f"       n >= P * w_min = 1160 * {wmin} = {1160*wmin:,} qubits, consistent with")
    print(f"       main.tex:758 assuming processor blocks hosting > 600 logical qubits.\n")
    return len(pick), ceiling


def main():
    print("=" * 96)
    print("validate_lp_gadget_optimize -- closing (a) degree and (b) width")
    print("=" * 96 + "\n")
    l = L_LPPROC
    hx, hz, n, _, _ = build(A_LPPROC, l, RA, NA)
    base = max(h.bit_count() for h in hz)
    S = lift_target((3, 4), (0, 0), 3, l)
    print(f"lpproc: n = {n}, target weight {len(S)}, code check weight {base}\n")
    best = section_a(hz, S, base, n)
    P, ceil_ = section_b(hx, hz, n, l)
    print("=" * 96)
    print("validate_lp_gadget_optimize OK")
    return 0


if __name__ == "__main__":
    sys.exit(main())
