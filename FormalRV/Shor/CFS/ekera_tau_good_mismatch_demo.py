#!/usr/bin/env python3
"""
cont-79 finding: EHGoodPairPlus is NOT the Ekerå-2023 (2309.01754) τ-good event.

The CFS ideal decomposition (EHIdealEkeraDecomposition.lean) builds `idealGoodMassPlus` over the predicate
`EHGoodPairPlus ℓ m d j k := |bmod(2^m·k − d·j, 2^(ℓ+m))| ≤ 2^(m-2)` (the Ekerå–Håstad 1702.00249 good pair,
τ-INDEPENDENT, giving the ≥1/8 AGGREGATE floor), and feeds its conditional `idealCondGoodPlus` into
`EkeraDLPSuccess.condGood`, which EkeraSuccess.lean documents as the 2309.01754 "τ-good" conditional with
`ekeraGoodFactor τ ≤ condGood` and `ekeraGoodFactor τ → 1` as τ grows.

But the EH-good conditional is FIXED (≈ the QPE peak, ≤ ~0.5) and does NOT grow with τ, whereas `ekeraGoodFactor τ`
→ 1.  So `IdealLemma1Plus.good_ratio : ekeraGoodFactor τ ≤ idealGoodMass/idealMarginal` is UNSATISFIABLE for large
τ — the τ-amplification (the whole point of 2309.01754) is not achievable with the τ-independent EHGoodPairPlus.

The cont-78 "τ-good needs no refactor" audit verdict was WRONG.  The faithful τ-good event (a τ-dependent widening
region so the conditional → 1) is defined in Ekerå 2023 arXiv:2309.01754, which is NOT present in Library/ (only
1702.00249 and 2505.15917 are).  So it cannot be defined faithfully here without that source.

Honest options: (a) parametrise the good predicate (abstract τ-good, defer the concrete def); (b) obtain
2309.01754 and define τ-good + L^τ(j) faithfully; (c) scope the ideal model to the 1702.00249 ≥1/8 aggregate
(no τ-amplification, fixed 1/8 factor — already proved by ehGroupPlusGoodPairProbBornAll_ge_eighth).
"""
import math


def bmod(x, N):
    r = x % N
    return r - N if r > N // 2 else r


def ekera_good_factor(tau):
    return max(0.0, 1 - 1 / 2 ** tau - 1 / (2 * 2 ** (2 * tau)) - 1 / (6 * 2 ** (3 * tau)))


def demo(l=3, m=4, d=5):
    Nfull, thr = 2 ** (l + m), 2 ** (m - 2)
    # good-k count per j (window 2*thr < 2^m  =>  <=1 good k per j)
    max_goodk = max(sum(1 for k in range(2 ** l)
                        if abs(bmod(2 ** m * k - d * j, Nfull)) <= thr)
                    for j in range(2 ** (l + m)))
    print(f"EHGoodPairPlus l={l} m={m} d={d}: <=1 good k per j (window {2*thr} < 2^m={2**m}); max_goodk={max_goodk}")
    print(f"  EH-good conditional ~ QPE peak ~ 4/pi^2 = {4/math.pi**2:.3f}  (FIXED, does not grow with tau)")
    for tau in (1, 2, 4, 8, 16):
        print(f"  ekeraGoodFactor({tau:2d}) = {ekera_good_factor(tau):.5f}"
              + ("   <-- exceeds EH-good conditional => good_ratio UNSATISFIABLE"
                 if ekera_good_factor(tau) > 0.5 else ""))
    print("  => EHGoodPairPlus is NOT the 2309.01754 tau-good event; the amplification is unreachable with it.")


if __name__ == "__main__":
    demo()
