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

/-! ## ★ THE REPAIR (2026-07-26) — Leg A at the AMBIENT dimension

`ehWeldedLinearDeficit_canonical_quotient` above is sound *as stated* — it is satisfiable with
`baseQ = actualQ = 0`, `W = Q`, `S = 1`.  But it instantiates the generic engine at **`D := Q`,
`N := Q`** (its own docstring says so), i.e. it asks a masked window of width `W ≥ S·Q` to fit
inside a state space of dimension `Q`.  `ehGlobalOverlapGen (D M) …` sums over `Fin M × Fin D`, so
`D` really is the dimension, and `hfa` really is load-bearing (it computes the window-intersection
cardinality).  The moment `baseQ` is a NONZERO base — and `ehBIdeal … 0 0 = 1` — the two
hypotheses contradict, which is what made seven downstream capstones vacuous
(`MaskVacuityCertificates.lean`).

The fix is to stop conflating the two roles.  The mask SCALE BASE stays `Q = N/2^t`; the AMBIENT
DIMENSION becomes a parameter, to be instantiated at the accumulator register the surrounding
files already bound `W` against (`hW : W ≤ 2^(accBits+1)`).

Nothing about the conclusion changes: `ehWeldedTauSuccessMass` does not mention
`ehGlobalOverlapGen` at all, so `D` never entered the success-mass OBJECT — only the deficit bound
used to prove things about it. -/

/-- **★ LEG A, REPAIRED.**  Identical to `ehWeldedLinearDeficit_canonical_quotient` except that the
window fits the AMBIENT dimension `D` rather than the quotient `Q`.  Same one-line instantiation of
the target-generic engine; the only change is that `D` and the scale base are no longer forced to
be the same number. -/
theorem ehWeldedLinearDeficit_canonical_ambient
    (D N t M : ℕ) (baseQ actualQ : Fin M → ℕ) (W S eps : ℕ)
    (hW : 0 < W) (hQ : 0 < N / 2 ^ t) (hS : 0 < S) (hM : 0 < M)
    (hfa : ∀ e, baseQ e + W ≤ D) (hfb : ∀ e, actualQ e + W ≤ D)
    (hdist : ∀ e, Nat.dist (baseQ e) (actualQ e) ≤ W)
    (hdistN : ∀ e, Nat.dist (baseQ e) (actualQ e) ≤ (N / 2 ^ t) * eps)
    (hmask : S * (N / 2 ^ t) ≤ W) :
    1 - (ehGlobalOverlapGen D M baseQ actualQ W).re / M ≤ (eps : ℝ) / S :=
  ehGlobalLinearDeficit_le D M baseQ actualQ W (N / 2 ^ t) S eps hW hQ hS hM hfa hfb hdist hdistN
    hmask

/-- **★ THE REPAIR IS NON-VACUOUS AT A NONZERO BASE.**  This is exactly what the broken
instantiation could not do: every hypothesis discharged with a base that is genuinely nonzero
(`baseQ = actualQ = fun _ => 1`, the value `ehBIdeal g h N 0 0` actually takes), at an ambient
dimension wide enough to hold the window.

Parameters: `N = 4`, `t = 1` (so `Q = 2`), `S = 1`, `W = 2 = S·Q`, `D = 8`, `M = 1`, `eps = 1`.
Under the old `D := Q = 2` this is impossible — `1 + 2 ≤ 2` is false — which is the whole defect. -/
theorem ehWeldedLinearDeficit_ambient_nonvacuous :
    1 - (ehGlobalOverlapGen 8 1 (fun _ => 1) (fun _ => 1) 2).re / ((1 : ℕ) : ℝ)
      ≤ ((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) :=
  ehWeldedLinearDeficit_canonical_ambient 8 4 1 1 (fun _ => 1) (fun _ => 1) 2 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ => by norm_num) (fun _ => by norm_num)
    (fun _ => by simp [Nat.dist]) (fun _ => by simp [Nat.dist]) (by norm_num)

/-- The old and new Leg A agree wherever the OLD one is usable — so the repair is a strict
extension, not a different theorem.  (At `D := Q` the repaired form is the original.) -/
theorem ehWeldedLinearDeficit_ambient_extends_quotient
    (N t M : ℕ) (baseQ actualQ : Fin M → ℕ) (W S eps : ℕ)
    (hW : 0 < W) (hQ : 0 < N / 2 ^ t) (hS : 0 < S) (hM : 0 < M)
    (hfa : ∀ e, baseQ e + W ≤ N / 2 ^ t) (hfb : ∀ e, actualQ e + W ≤ N / 2 ^ t)
    (hdist : ∀ e, Nat.dist (baseQ e) (actualQ e) ≤ W)
    (hdistN : ∀ e, Nat.dist (baseQ e) (actualQ e) ≤ (N / 2 ^ t) * eps)
    (hmask : S * (N / 2 ^ t) ≤ W) :
    1 - (ehGlobalOverlapGen (N / 2 ^ t) M baseQ actualQ W).re / M ≤ (eps : ℝ) / S :=
  ehWeldedLinearDeficit_canonical_ambient (N / 2 ^ t) N t M baseQ actualQ W S eps
    hW hQ hS hM hfa hfb hdist hdistN hmask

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
#verify_clean ehWeldedLinearDeficit_canonical_ambient
#verify_clean ehWeldedLinearDeficit_ambient_nonvacuous
#verify_clean ehWeldedLinearDeficit_ambient_extends_quotient

end FormalRV.CFS
