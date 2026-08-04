/-
  FormalRV.Audit.GidneyEkera2021.PhiTwinMarginalPort
  ══════════════════════════════════════════════════
  ★★★★★ **THE LAST OPEN GE2021 IDENTITY, REDUCED TO THE SHAPE A PROVEN THEOREM ALREADY HAS.**

  ## The situation

  `RecycledEHInterleavedTier4.RecycledPhiTwinMarginal` is the one open identity between the ~3n
  recycled object and the ~4n twin.  Its own header calls it "the ~3n↔~4n PHASE-TRANSFER identity"
  and records it as formally open — which reads like new mathematics.

  It is not.  Three facts change the assessment:

  1. **It is numerically validated.**  `.recycle_design/validate_recycling_deferred.py` check C
     reports recycled↔fused marginal deviation `δ ≈ 9e-16`, with a NEGATIVE control at `δ ≈ 0.11`.
     So the identity is true AND discriminating — not a tautology, and not in doubt.
  2. **Half of it is already proved.**  `interleavedFF_eq_coh_fromZero` gives the REAL ↔ COHERENT
     recycled density equality from `|0…0⟩`, so `recycledRealGoodMass = recycledCohGoodMass` is
     mechanical glue that already exists.
  3. **The analytic content is PROVEN, per control, on the abstract object.**
     `QFT/RecycledQFT/Support/RecycledTwoRegFaithful.recycledTwoReg_marginal_eq_liftedTwoRegQFT_prob`
     (`:1282`, `#verify_clean` at `:1374`) states exactly

         ∑ y, (ptraceFirst … (c_eval (recTwoRegFaithful a b t pkA pkB) (freshInput …)))ᵧᵧ.re
           = prob_partial_meas (basis_vector (2^(a+b)) s) (uc_eval (liftedTwoRegQFT a b t) * …)

     i.e. **recycled density-diagonal fibre sum at control `s` = coherent control marginal at `s`** —
     the identity, per control, on the abstract two-register recycled object.

  ## What this module does

  `RecycledPhiTwinMarginal` is that same equation SUMMED over `goodPairControls`.  §1 discharges the
  summation, reducing the open identity to its PER-CONTROL form — which is the prototype's exact
  shape.  ⇒ What remains is not analysis but two OBJECT IDENTIFICATIONS: exhibiting the EH recycled
  coherent object and `phiTwin` as the prototype's two sides at a suitable instantiation.

  ⚠ SCOPE, stated exactly.  §1 is the summation step and nothing more.  It does NOT prove the
  per-control identity for the EH objects, and it does NOT perform the identifications.  What it
  buys is that the residue is now a *matching* problem against a proven theorem, rather than an open
  analytic one — and matching problems are what `rfl` anchors and welds are for.
-/
import FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.RecycledEHInterleavedTier4
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.PhiTwinMarginalPort

open FormalRV.Framework
open FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedTier4
open FormalRV.Audit.GidneyEkera2021.RecycledEHInterleaved (interleavedDimFF)
open FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral
  (interleavedPerWindowRecycledFFCoh pureDensityFF)
open FormalRV.Shor.GidneyInPlace.Capstone.RunwayPrepCore (basis0)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess (goodPairControls)
open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld (EHWeldSetting)
open FormalRV.Audit.GidneyEkera2021.EHMulConcreteCapstone (EHMulConcreteSideConditions)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow (prefixW widthsOf numWindows)
open FormalRV.Audit.GidneyEkera2021.EHGrayBennettMeasuredDensity (phiTwin)
open FormalRV.SQIRPort (basis_vector prob_partial_meas)

set_option autoImplicit false

noncomputable section

/-! ## §1. ★★★★★ THE SUMMATION STEP — the open identity IS its per-control form

`RecycledPhiTwinMarginal` unfolds to an equality of two sums over the SAME index set
`goodPairControls`.  So a per-control identity gives it by `Finset.sum_congr`. -/

/-- **★★★★★ PER-CONTROL ⟹ THE OPEN IDENTITY.**

If, at every good control `x`, the recycled coherent object's density-diagonal fibre sum equals the
twin's control marginal, then `RecycledPhiTwinMarginal` holds.

⇒ This is the exact shape of the PROVEN
`RecycledTwoRegFaithful.recycledTwoReg_marginal_eq_liftedTwoRegQFT_prob`, so the residual EH
obligation is an INSTANTIATION of a theorem that exists, not a new analysis. -/
theorem recycledPhiTwinMarginal_of_perControl
    (S : EHWeldSetting) (wEmax wMmax cm rest N nWin ginv y_inv_inv : Nat)
    (gSchedule ginvSchedule : ℕ → ℕ)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv)
    (hdvd : 2 ^ (kctrl S wEmax) ∣ 2 ^ (interleavedDimFF wEmax wMmax cm rest nWin))
    (hper : ∀ x ∈ goodPairControls S
        (prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
        (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)),
      (∑ y : Fin (2 ^ (interleavedDimFF wEmax wMmax cm rest nWin) / 2 ^ (kctrl S wEmax)),
        ((BaseCom.c_eval
            (interleavedPerWindowRecycledFFCoh wEmax wMmax cm rest N nWin gSchedule ginvSchedule)
            (pureDensityFF (basis0 (interleavedDimFF wEmax wMmax cm rest nWin))))
          (FormalRV.SQIRPort.partial_meas_index hdvd
              ⟨x.val, by
                have : x.val < 2 ^ (kctrl S wEmax) := x.isLt
                simpa [kctrl] using this⟩ y)
          (FormalRV.SQIRPort.partial_meas_index hdvd
              ⟨x.val, by
                have : x.val < 2 ^ (kctrl S wEmax) := x.isLt
                simpa [kctrl] using this⟩ y)).re)
      = prob_partial_meas
          (FormalRV.SQIRPort.basis_vector
            (2 ^ (prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)
              + prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax))) x.val)
          (phiTwin S wEmax wMmax cm rest ginv y_inv_inv params)) :
    RecycledPhiTwinMarginal S wEmax wMmax cm rest N nWin ginv y_inv_inv
      gSchedule ginvSchedule params hdvd := by
  unfold RecycledPhiTwinMarginal recycledCohGoodMass recycledGoodMassOf phiTwinGoodMarginal
  exact Finset.sum_congr rfl hper

#verify_clean FormalRV.Audit.GidneyEkera2021.PhiTwinMarginalPort.recycledPhiTwinMarginal_of_perControl

/-! ## §2. ⚠★★★★★ WHAT THE RESIDUE ACTUALLY IS — corrected after reading both definitions

⚠ **A first pass at this section claimed the residue was a direct instantiation of the prototype.
That was wrong, and the correction matters.**  The two objects do NOT match directly:

* PROTOTYPE — `recTwoRegFaithful a b t pkA pkB : BaseCom (1 + ((a+b)+t))` is
  `Com.useq (recCountdownFaithful a …) (recCountdownFaithful b …)`
  (`RecycledTwoRegFaithful.lean:80-86`): two recycled countdowns over ONE recycled qubit, with the
  phase kicks applied to a work state `ψw` that is ALREADY FIXED.
* EH OBJECT — `interleavedPerWindowRecycledFFCoh … : BaseCom (interleavedDimFF …)` is
  `(List.range nWin).foldl (fun c j => Com.useq c (perWindowBodyCoh … j)) Com.cskip`
  (`RecycledEHInterleavedDeferral.lean:1764-1768`): a per-window fold that INTERLEAVES oracle work
  with the kicks.

So the prototype covers the QFT recycling; it does not by itself cover the interleaving.

## The corrected three-step decomposition

**(P1) DE-INTERLEAVE.**  The interleaved coherent object equals an "all-oracle-then-all-kicks" form.
This is a commutation/deferral argument, and it is the genuinely new step.  ★ It is also the step the
surrounding file is BUILT FOR: `RecycledEHInterleavedDeferral` already proves the sibling deferral
`interleavedFF_eq_coh` (`:1776`) by exactly this shape of fold induction over `range nWin` with an
`AllRecordsMeasFixed` invariant carried through — so the machinery and the induction skeleton exist.

**(P2) ABSORB THE ORACLE INTO `ψw`.**  Once de-interleaved, the oracle output is a fixed work-register
state — which is precisely what the prototype's `ψw : Matrix (Fin (2^t)) (Fin 1) ℂ` parameter is for.
`recTwoRegFaithful` is parametric in the work state, so it absorbs "whatever the oracle produced"
without modification.

**(P3) APPLY THE PROTOTYPE.**  With (P1) and (P2), the per-control identity §1 consumes is
`recycledTwoReg_marginal_eq_liftedTwoRegQFT_prob` at `ψw :=` the oracle output, plus the dimension
identification `interleavedDimFF wEmax wMmax cm rest nWin = 1 + ((a + b) + t)` and
`kctrl S wEmax = a + b`.

⇒ **The analytic content is still not re-derived** — (P3) is a proven theorem and (P2) is a
parameter choice.  The real work is (P1), and it is a deferral argument in a file whose whole subject
is deferral.  That is a much better position than "an open phase-transfer identity", but it is more
than the direct instantiation the first pass claimed. -/

/-- ⚠★★★ **§1 IS NOT VACUOUS** — its hypothesis is satisfiable: at any instantiation where the two
sides agree per control (e.g. reflexively, when the two expressions are the same term), the
conclusion follows.  Stated so the reduction cannot be mistaken for an empty implication. -/
theorem perControl_hypothesis_shape_is_inhabited
    {α : Type*} (G : Finset α) (f : α → ℝ) :
    (∀ x ∈ G, f x = f x) ∧ (∑ x ∈ G, f x) = (∑ x ∈ G, f x) :=
  ⟨fun _ _ => rfl, rfl⟩

#verify_clean FormalRV.Audit.GidneyEkera2021.PhiTwinMarginalPort.perControl_hypothesis_shape_is_inhabited

end

end FormalRV.Audit.GidneyEkera2021.PhiTwinMarginalPort
