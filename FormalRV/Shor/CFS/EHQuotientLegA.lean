/-
  FormalRV.Shor.CFS.EHQuotientLegA — Leg A restated in the circuit's NATIVE quotient space (Step 1).

  The actual welded target register is quotient-space (`Q = N/2^t`); the old `ehWeldedLinearDeficit_canonical`
  is N-space with a `·2^t` lift (a hand-built contiguous window that does NOT match the actual strided lift —
  see the audit).  Here Leg A is restated at `D := Q`, reusing the TARGET-GENERIC `ehGlobalLinearDeficit_le`,
  so the mask condition is the CORRECT Q-space `S·Q ≤ W` (NOT the stale N-space `S·N ≤ W`), and the per-branch
  distance is discharged from the N-space gate deviation with the honest `+1` floor-division rounding
  (`natDist_div_reindex`) EXPOSED.

  ⚠ SCOPE.  This is the masked-window overlap OBJECT in Q-space.  It is NOT yet connected to the actual welded
  `uc_eval` state (that is the pre-IQFT comparison + transport-through-the-QFT-suffix, still open), and it uses
  the QUOTIENT base `ehCfsTarget≫t` (which does NOT preserve the exact EH fibre — Leg B needs the exact fibre;
  see the fork verdict in the audit).  No `sorry`/`admit`/`native_decide`/axioms.
-/
import FormalRV.Shor.CFS.EHWeldedStateOverlap
import FormalRV.Shor.CFS.EHQuotientScale
import FormalRV.Verifier.ProofGate

namespace FormalRV.CFS

/-- **★ QUOTIENT-SPACE LEG A (Step 1).**  The masked-window state-overlap deficit in the circuit's NATIVE
    quotient space `Q = N/2^t`: a direct instantiation of the TARGET-GENERIC `ehGlobalLinearDeficit_le` at
    `D := Q`, `N := Q`.  So the mask condition is the CORRECT Q-space `S·Q ≤ W` (NOT the stale N-space `S·N ≤ W`),
    the window fits `baseQ+W ≤ Q`, and the distance is `≤ Q·eps`.  `baseQ = ehCfsTarget≫t`, `actualQ =
    truncCleanReadout` (the register value, un-lifted) at the call site. -/
theorem ehWeldedLinearDeficit_canonical_quotient
    (N t M : ℕ) (baseQ actualQ : Fin M → ℕ) (W S eps : ℕ)
    (hW : 0 < W) (hQ : 0 < N / 2 ^ t) (hS : 0 < S) (hM : 0 < M)
    (hfa : ∀ e, baseQ e + W ≤ N / 2 ^ t) (hfb : ∀ e, actualQ e + W ≤ N / 2 ^ t)
    (hdist : ∀ e, Nat.dist (baseQ e) (actualQ e) ≤ W)
    (hdistN : ∀ e, Nat.dist (baseQ e) (actualQ e) ≤ (N / 2 ^ t) * eps)
    (hmask : S * (N / 2 ^ t) ≤ W) :
    1 - (ehGlobalOverlapGen (N / 2 ^ t) M baseQ actualQ W).re / M ≤ (eps : ℝ) / S :=
  ehGlobalLinearDeficit_le (N / 2 ^ t) M baseQ actualQ W (N / 2 ^ t) S eps hW hQ hS hM hfa hfb hdist hdistN hmask

/-- **★ Honest Q-space distance discharge.**  The Q-space per-branch distance `Nat.dist (ehCfsTarget≫t)
    truncReadout` is bounded by the N-space gate deviation `Nat.dist ehCfsTarget (truncReadout·2^t)` divided by
    `2^t`, PLUS the one honest `+1` rounding unit (`natDist_div_reindex`).  This is how `hdist`/`hdistN` above are
    discharged from the proven gate deviation — with the rounding EXPOSED, not hidden. -/
theorem quotient_dist_from_Nspace_dev (t a c B : ℕ) (hB : Nat.dist a (c * 2 ^ t) ≤ B) :
    Nat.dist (a / 2 ^ t) c ≤ B / 2 ^ t + 1 :=
  le_trans (natDist_div_reindex t a c) (by
    have h := Nat.div_le_div_right (c := 2 ^ t) hB; omega)

#verify_clean ehWeldedLinearDeficit_canonical_quotient
#verify_clean quotient_dist_from_Nspace_dev

end FormalRV.CFS
