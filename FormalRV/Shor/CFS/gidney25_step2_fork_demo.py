#!/usr/bin/env python3
"""
Gidney 2025 (arXiv:2505.15917) EH period-finding — Step-2 masked-window FORK demonstration.

Reviewer gate (cont. 72): to feed `ehWeldedDirectPlusSemanticSuccess_additive_of_overlap`, one needs
a pre-IQFT ideal `phi` and actual `psi` on a common Hilbert space with
  (Leg A)  1 - Re<phi|psi>  <=  delta      (masked-window overlap)
  (Leg B)  eventProb(phi)   >=  1/8        (exact-fibre good-pair floor)

There are exactly two ways to place the ideal target; this script shows BOTH break for the
dense-window regime that Gidney's truncation actually targets (which is *why* masking is used).

  SUB-OPTION 1 (Q-space): ideal target = exact-truncation (g^e mod N) >> t, same Q-register as the
      actual.  Leg A overlap is clean (both Q-scale, small deviation), BUT Leg B needs
      e |-> (g^e mod N)>>t injective on the window e<r.  Truncation MERGES targets -> not injective
      -> the `Finset.sum_image` injectivity in `groupFibreSumPlus_eq_...` has no analogue -> floor
      proof path destroyed.  (This is the "blocked by non-injectivity" analysis verdict, made
      concrete: it is NOT a proved Lean counterexample, but a demonstrated collapse for real params.)

  SUB-OPTION 2 (full width): ideal target = exact g^e mod N, contiguous window [exact, exact+W)
      (injective -> Leg B fine).  BUT the actual circuit masks at the *truncated* scale
      (readout = s + truncCleanReadout, s at Q-LSB), so lifted to full width the actual window is
      STRIDED {trunc*2^t + s*2^t : s<W}.  Its overlap with the contiguous exact window is ~1/2^t
      (only aligned strided points fall inside) -> the overlap route is dead.

Conclusion: the genuine overlap <exact-ideal | truncated-actual> is NOT a clean masked-window object.
It is Gidney's analytical Assumption 2 (the truncated-modexp state is close to the exact in the
good-event statistics), which does not reduce to `masked_amplitude_identity_dist`.  Honest options:
carry it as a clearly-scoped named assumption (paper-faithful), or do the full truncated-modexp state
analysis.  Do NOT fabricate a window construction that silently picks one horn of the fork.
"""
import statistics


def order(g, N):
    x, r = g % N, 1
    while x != 1:
        x, r = (x * g) % N, r + 1
        if r > N:
            return None
    return r


def demo(N=101, g=2, t=3, W=16):
    r = order(g, N)
    two_t = 2 ** t
    print(f"N={N} g={g} order r={r}  truncation >>{t} (2^t={two_t})  mask width W={W}")

    # SUB-OPTION 1: injectivity of the quotient target on the window
    seen = {}
    merges = sum(1 for e in range(r)
                 if (pow(g, e, N) >> t) in seen or seen.setdefault(pow(g, e, N) >> t, e))
    seen = {}
    for e in range(r):
        seen.setdefault(pow(g, e, N) >> t, []).append(e)
    print("SUB-OPTION 1 (Q-space quotient ideal):")
    print(f"  distinct quotient values = {len(seen)} of r={r}  ->  merges = {r - len(seen)}")
    print(f"  quotient target injective? {'YES' if len(seen) == r else 'NO — Leg B floor path destroyed'}")

    # SUB-OPTION 2: full-width strided overlap
    ov = []
    for e in range(r):
        exact = pow(g, e, N)
        trunc = exact >> t
        ov.append(sum(1 for s in range(W)
                      if exact <= trunc * two_t + s * two_t < exact + W) / W)
    print("SUB-OPTION 2 (full-width exact ideal, strided actual):")
    print(f"  mean overlap = {statistics.mean(ov):.4f}   clean (W-2^t)/W ~ {(W - two_t) / W:.2f}")
    print(f"  max  overlap = {max(ov):.4f}   1/2^t = {1 / two_t:.4f}  -> "
          f"{'TINY, overlap route dead' if max(ov) < 0.5 else 'ok'}")


if __name__ == "__main__":
    demo()
