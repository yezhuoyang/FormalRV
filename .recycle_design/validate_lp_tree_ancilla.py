"""validate_lp_tree_ancilla — the ancilla graph is a FREE PARAMETER, and the path is the worst
choice.  Sweeping it closes most of the degree gap to Ext. Data Table 3.

THE GENERAL CONSTRUCTION

  Take any CONNECTED graph `G` on `w` vertices, one per support element of the target:

      vertices  <->  X-checks      (vertex `i` carries data qubit `q_i`)
      edges     <->  ancillas      (`w - 1` of them for a tree)

      C_i  =  X_{q_i} * prod_{e incident to i} X_e

  The product over ALL vertices gives every data qubit once and every edge TWICE, so it is exactly
  `X_v` on the data and identity on the ancillas -- for ANY connected `G`.  The path used in
  `LPSurgeryAncilla` is just one choice.

  A Z-check `h` is extended by an edge set `A_h` whose GF(2) BOUNDARY equals its hit pattern:

      for every vertex i:   hits_i  XOR  |A_h  intersect  delta(i)|  =  0   (mod 2)

  which is solvable exactly when the total hit parity is even -- i.e. exactly when the target
  commutes with `h`.  On a TREE the solution is unique and computable: edge `e` is in `A_h` iff the
  subtree below `e` contains an ODD number of hit vertices.

THE TRADE-OFF, WHICH IS THE WHOLE POINT

      X-check weight      =  1 + max degree of G
      Z-extension weight  =  how many edges A_h uses  (for 2 hits: the tree distance between them)

  * PATH      : max degree 2  -> X-weight 3, but distance up to w-1.  This is what we had.
  * STAR      : distance 2 always, but max degree w-1 -> X-weight w.  Unusable.
  * `D`-ary balanced tree: X-weight `1+D`, distance `O(log_D w)`.  The optimum is in between.

This script sweeps `D` and reports the merged degree, against Table 3's degree 10 for `lpproc`.
Every configuration is CROSS-CHECKED against the GF(2) truth: the merged code must be CSS and the
chain product must equal the target.
"""

from __future__ import annotations

import os
import sys
import time

sys.stdout.reconfigure(encoding="utf-8", errors="replace")
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from validate_lpproc_ppm_surgery import (          # noqa: E402
    A_LPPROC, L_LPPROC, RA, NA, build, dot,
)
from validate_lp_ring_logical_search import lift_target   # noqa: E402


def dary_tree(w: int, D: int) -> list[tuple[int, int]]:
    """Edges of a `D`-ary balanced tree on vertices `0..w-1` (vertex 0 the root).
    `D = 1` degenerates to the path; `D = w-1` is the star."""
    if w <= 1:
        return []
    if D <= 1:
        return [(i, i + 1) for i in range(w - 1)]
    return [(i, (i - 1) // D) for i in range(1, w)]


def subtree_mask(w: int, edges: list[tuple[int, int]]) -> list[list[int]]:
    """For each edge, the set of vertices on its far side (the 'subtree below' it)."""
    adj: dict[int, list[tuple[int, int]]] = {i: [] for i in range(w)}
    for idx, (a, b) in enumerate(edges):
        adj[a].append((b, idx))
        adj[b].append((a, idx))
    below = []
    for idx, (a, b) in enumerate(edges):
        seen, stack = {a}, [a]                     # component containing `a` with edge idx removed
        while stack:
            u = stack.pop()
            for v, e in adj[u]:
                if e == idx or v in seen:
                    continue
                seen.add(v)
                stack.append(v)
        below.append(sorted(seen))
    return below


def merge_graph(hx, hz, S: list[int], edges, below, anc0: int):
    """The merged code for one target, with an arbitrary tree ancilla graph."""
    w = len(S)
    inc: dict[int, list[int]] = {i: [] for i in range(w)}
    for idx, (a, b) in enumerate(edges):
        inc[a].append(idx)
        inc[b].append(idx)
    chains = []
    for i in range(w):
        bits = 1 << S[i]
        for e in inc[i]:
            bits |= 1 << (anc0 + e)
        chains.append(bits)
    mZ = []
    for h in hz:
        hits = [(h >> S[i]) & 1 for i in range(w)]
        e = h
        for idx in range(len(edges)):
            if sum(hits[v] for v in below[idx]) & 1:      # odd hit parity below the edge
                e |= 1 << (anc0 + idx)
        mZ.append(e)
    return list(hx) + chains, mZ, anc0 + len(edges), chains


def main():
    print("=" * 100)
    print("validate_lp_tree_ancilla -- the ancilla graph is a free parameter; sweeping it")
    print("=" * 100 + "\n")
    l = L_LPPROC
    hx, hz, n, _, _ = build(A_LPPROC, l, RA, NA)
    S = lift_target((3, 4), (0, 0), 3, l)
    v = 0
    for q in S:
        v |= 1 << q
    w = len(S)
    base = max(h.bit_count() for h in hz)
    print(f"lpproc: n = {n}, target weight w = {w}, code check weight {base}")
    print(f"Ext. Data Table 3 gives the lpproc surgery gadget DEGREE 10\n")

    fails = 0
    print(f"    {'graph':<22}{'ancillas':>9}{'maxdeg G':>10}{'X-wt':>6}{'Z-wt':>6}"
          f"{'DEGREE':>8}{'CSS':>5}{'prod':>6}")
    best = None
    configs = [("path (what we had)", 1)] + [(f"{D}-ary balanced tree", D) for D in (2, 3, 4, 5, 6, 8, 11)]
    configs += [("star", w - 1)]
    for label, D in configs:
        edges = dary_tree(w, D)
        below = subtree_mask(w, edges)
        mX, mZ, nm, chains = merge_graph(hx, hz, S, edges, below, n)

        deg_g = max((sum(1 for a, b in edges if a == i or b == i) for i in range(w)), default=0)
        wx = max(c.bit_count() for c in mX)
        wz = max(c.bit_count() for c in mZ)
        css = sum(1 for a in mX for b in mZ if (a & b).bit_count() & 1)
        prod = 0
        for c in chains:
            prod ^= c
        ok_css, ok_prod = css == 0, prod == v
        fails += (not ok_css) + (not ok_prod)
        degree = max(wx, wz)
        if ok_css and ok_prod and (best is None or degree < best[0]):
            best = (degree, label, len(edges), wx, wz)
        print(f"    {label:<22}{len(edges):>9}{deg_g:>10}{wx:>6}{wz:>6}{degree:>8}"
              f"{'ok' if ok_css else 'BAD':>5}{'ok' if ok_prod else 'BAD':>6}")

    print()
    if best:
        d, lbl, anc, wx, wz = best
        print(f"    * BEST: {lbl} -- degree {d} (X {wx}, Z {wz}) with {anc} ancillas")
        print(f"      against the path's degree 24, and Table 3's 10.")
    print()
    print("    !! The ancilla count is w-1 for EVERY tree, so this costs nothing in qubits.")
    print("       The path was simply the worst choice: it minimises X-degree (3) at the price of")
    print("       an O(w) Z-extension.  Balancing the tree trades a little X-degree for a")
    print("       logarithmic Z-extension, and that is where the merged degree drops.")
    print("       ⚠ The Lean parity core (`hits_eq_ringHits`, `chain_overlap_even`) never mentions")
    print("       the graph -- it only needs the BOUNDARY condition -- so this is a drop-in change,")
    print("       not a re-proof.\n")
    print("=" * 100)
    print("validate_lp_tree_ancilla " + ("OK" if fails == 0 else f"FAILED ({fails})"))
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main())
