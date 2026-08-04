/-
  FormalRV.Shor.CFS.EHWeldedEndToEndUncond -- WITHDRAWN 2026-07-25.

  ## What used to be here, and why it is gone

  This file carried two theorems:

    * `ehTau_A2_transfer_unconditional`         (the A2 additive -> multiplicative transfer)
    * `gidney25_welded_EH_end_to_end_unconditional`
        `(1 - pDeviant) * (ekeraGoodFactor tau * ekeraBalancedFactor Delta tE tau)
           <= ehWeldedTauSuccessMass  AND  factoring`

  The second was the repo's Gidney-2025 headline: it was named as `correctness_theorem` in
  `claims.yaml`, advertised in `README.md`, and gated by `#verify_clean` in
  `FormalRV/Audit/HEADLINES.lean`.  Both were axiom-clean.  **Both were also VACUOUS: their
  hypothesis sets are jointly unsatisfiable, so they were true of nothing.**

  The contradiction needs only four of the carried hypotheses, and it is now PROVED below as
  `ehWelded_hypotheses_are_inconsistent` rather than asserted in a comment:

      hS   : 0 < S
      hN   : 2 <= N
      hfa  : forall x y, x < 2^(ell+m) -> y < 2^ell -> ehBIdeal g h N x y + W <= N / 2^t
      hmask: S * (N / 2^t) <= W

  `ehBIdeal g h N = fun x y => ehCfsTarget g h N x y` (EHPhysIdealTauState.lean) and
  `ehCfsTarget g h N x y = (g^x * h^y) % N` (EHCfsTarget.lean), so at `x = y = 0` -- always in
  range, since `2^k > 0` -- `ehBIdeal g h N 0 0 = 1 % N = 1` because `2 <= N`.  Then `hfa` gives
  `1 + W <= N / 2^t`, while `hmask` with `S >= 1` gives `N / 2^t <= S * (N / 2^t) <= W`.  Hence
  `1 + W <= W`.

  ## Root cause -- a units error, not a proof error

  The paper's mask PROPORTION `S` and deviation `eps` are reals in `(0,1)`; here they were typed
  `S eps : Nat` with `0 < S`, which forces `S >= 1`, i.e. a mask covering at least 100% of the
  output window -- directly contradicting the no-wrap hypothesis `hfa`.  Repairing the result
  means retyping `S` and `eps` as `Real` across the mask/deviation spine (the same
  `S * (N / 2^t) <= W` pattern appears in roughly a dozen files) and re-deriving the endpoint.
  That is real work, and it is NOT done; nothing in this file should be read as claiming a
  Gidney-2025 end-to-end success bound.

  ## Why the theorems were deleted rather than left with a caveat

  `#verify_clean` inspects a declaration's AXIOMS only -- it is blind to hypotheses and therefore
  blind to vacuity.  A vacuous theorem sitting under a green gate, named in `claims.yaml`, is
  exactly the kind of artifact that a future reader (human or agent) will take at face value.
  The honest residue of the work is the demonstrated inconsistency, which is what this file now
  states and gates.

  What SURVIVES this withdrawal, and is unaffected: the char-sum machinery in
  `EHWiringPhiCharSumClose.lean` (`ehWiringPhiCharSum_holds`, the CRT-converse fibre bijection),
  and the floor-bundle satisfiability witness kept at the bottom of this file.

  Pure ASCII.  No `sorry`/`admit`/`axiom`/`native_decide`.
-/
import FormalRV.Shor.CFS.EHWiringPhiCharSumClose
import FormalRV.Shor.CFS.EHWeldedEndToEndTau
import FormalRV.Shor.CFS.EHWeldedA2Transfer

namespace FormalRV.CFS

open scoped BigOperators
open FormalRV.CFS.EHCfsTarget (ehCfsTarget)

/-! ## The withdrawal, as a THEOREM.

    Rather than delete the record silently, we state and prove the defect.  Any future attempt to
    re-establish a Gidney-2025 end-to-end bound must avoid this hypothesis combination; this
    theorem is the build-enforced reminder of why. -/

/-- **The withdrawn capstone's hypotheses are jointly contradictory.**  Four of the hypotheses
    carried verbatim by the former `gidney25_welded_EH_end_to_end_unconditional` (and by
    `ehTau_A2_transfer_unconditional`) prove `False`, so both statements were vacuous.

    Note the hypotheses are reproduced here EXACTLY as they were carried: `hfa` quantifies over
    `x < 2^(ell+m)` and `y < 2^ell`, and the proof instantiates it at the always-admissible
    `x = y = 0`. -/
theorem ehWelded_hypotheses_are_inconsistent
    (g h N ell m t W S : Nat)
    (hS : 0 < S)
    (hN : 2 <= N)
    (hfa : forall x y, x < 2 ^ (ell + m) -> y < 2 ^ ell ->
      ehBIdeal g h N x y + W <= N / 2 ^ t)
    (hmask : S * (N / 2 ^ t) <= W) :
    False := by
  have h00 := hfa 0 0 (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  have hval : ehBIdeal g h N 0 0 = 1 := by
    simp [ehBIdeal]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hval] at h00
  have hge : N / 2 ^ t <= S * (N / 2 ^ t) := Nat.le_mul_of_pos_left _ hS
  omega

/-! ## NON-VACUITY of the carried FLOOR bundle.

    RETAINED.  This lemma was always sound and is independent of the withdrawn theorems: the three
    floor hypotheses (`0 < idealFloor`, `idealFloor <= idealTauPlusSuccessMass`,
    `2*sqrt(2*(eps/S)) <= idealFloor`) are satisfiable whenever the ideal success mass is positive.

    It is worth noting WHY this witness did not catch the defect above: it discharges the FLOOR
    bundle alone, and the contradiction lives in `hfa` together with `hmask`, neither of which it
    mentions.  A non-vacuity witness only certifies the hypotheses it actually instantiates --
    which is the argument for JOINT witnesses over all carried hypotheses. -/

/-- Non-vacuity of the floor bundle: given ANY positive ideal mass `M` (`0 < M`), there is a floor and a smallness
    regime (`eps = 0`, `idealFloor = M`) satisfying all three floor conditions.  Genuine `0 < idealFloor`,
    `idealFloor <= M`, `2*sqrt(2*(eps/S)) <= idealFloor`. -/
theorem ehTau_floor_bundle_nonvacuous (M : Real) (S : Nat) (hM : 0 < M) :
    Exists (fun (idealFloor : Real) => Exists (fun (eps : Nat) =>
      0 < idealFloor /\ idealFloor <= M /\ 2 * Real.sqrt (2 * ((eps : Real) / S)) <= idealFloor)) := by
  refine Exists.intro M (Exists.intro 0 (And.intro hM (And.intro (le_refl M) ?_)))
  have h0 : (2 : Real) * (((0 : Nat) : Real) / (S : Real)) = 0 := by
    simp
  rw [h0, Real.sqrt_zero, mul_zero]
  exact le_of_lt hM

#verify_clean ehWelded_hypotheses_are_inconsistent
#verify_clean ehTau_floor_bundle_nonvacuous

end FormalRV.CFS
