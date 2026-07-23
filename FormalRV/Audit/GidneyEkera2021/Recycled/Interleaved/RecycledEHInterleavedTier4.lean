/-
  FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedTier4
  ════════════════════════════════════════════════════════════════════════════
  INC-3  TIER-4  CAPSTONE — "close bounded + name step 8".

  GOAL.  The ~3n recycled interleaved GE2021 circuit `interleavedPerWindowRecycledFF`,
  run from the LITERAL from-|0…0⟩ pure density, has from-|0…0⟩ Born SUCCESS mass over the
  good controls `≥ 1/8 − ε`, MODULO ONE honestly-named marginal identity (`RecycledPhiTwinMarginal`).

  This file DOES NOT reprove anything.  It GLUES two proven inputs:

    (I1)  `RecycledEHInterleavedDeferral.interleavedFF_eq_coh_fromZero`
          — the semiclassical measuring circuit `interleavedPerWindowRecycledFF` and its coherent
            cross-window twin `interleavedPerWindowRecycledFFCoh`, run on `pureDensityFF (basis0 …)`,
            produce the SAME density (UNCONDITIONAL, `AllRecordsMeasFixed` discharged at from-|0…0⟩).

    (I2)  `EHGrayBennettMeasuredDensity.phiTwin` / `phiTwin_success`
          — `(1/8 − ε) ≤ ∑ x ∈ goodPairControls S …, prob_partial_meas (basis_vector … x.val) (phiTwin …)`
            (the twin capstone's reversible Born success, modulo `EHNoWrap` + side-conditions).

  ── THE ONE OPEN IDENTITY (STEP 8 of the feasibility map) ────────────────────────────────────────
  `RecycledPhiTwinMarginal` equates TWO genuinely-different concrete reals:

      LHS  =  `recycledGoodMass … (interleavedPerWindowRecycledFFCoh …)`
           =  the good-control DENSITY-DIAGONAL Born mass of the coherent recycled twin's OWN output
              density `c_eval (interleavedPerWindowRecycledFFCoh …) (pureDensityFF (basis0
              (interleavedDimFF …)))`, in the ~3n RECYCLED layout dimension `interleavedDimFF`
              (`eBase + wexpW + nWin·wEmax` wires), summed over the SAME good controls
              `goodPairControls S …` — each control's mass is the fibre-slice-sum of the density
              diagonal (exactly the density form `prob_partial_meas` takes, cf.
              `DenIIIBornBridge.prob_partial_meas_eq_embed_density_diagonal`);

      RHS  =  `∑ x ∈ goodPairControls S …, prob_partial_meas (basis_vector … x.val) (phiTwin …)`
           =  the good-control control-marginal of the ~4n twin capstone's post-oracle vector `phiTwin`,
              in the (different) `phiTwin` dimension.

  These are NOT trivially equal (different circuit objects, different total dimension `interleavedDimFF`
  vs the phiTwin dim, different density) and NOT `rfl`.  Both are NON-VACUOUS: the good-control set
  `goodPairControls S a b` is nonempty (image of the nonempty `goodOutcomes`), and each summand is the
  Born mass of a pure-state density's good fibre.  This is a real equality of two concrete reals.

  STATUS.  NUMERICALLY VALIDATED: `.recycle_design/validate_recycling_deferred.py` check C reports the
  recycled↔fused marginal deviation `δ ≈ 9e-16` (machine precision), with the NEGATIVE-control marginal
  `δ ≈ 0.11` (so the identity is discriminating, not a tautology).  FORMALLY OPEN: it is the ~3n↔~4n
  PHASE-TRANSFER identity — reconciling the recycled per-bit record layout's fibre diagonal with the
  twin's coherent control marginal — i.e. STEP 8 of the recycling feasibility map.  It is structurally
  analogous to the PROVEN prototype
  `FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegFaithful.recycledTwoReg_marginal_eq_liftedTwoRegQFT_prob`
  (RecycledTwoRegFaithful.lean:1282), but on the ABSTRACT two-register recycled object — NOT this EH
  object.  Here it is threaded as a NAMED HYPOTHESIS (a `Prop`, exactly like `EHNoWrap`), never an
  `axiom` and never a `sorry`.

  Kernel-clean: no `sorry` / `native_decide` / `admit` / new axiom; `#verify_clean` each deliverable.
-/
import FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.RecycledEHInterleavedDeferral
import FormalRV.Audit.GidneyEkera2021.Oracle.GrayBennett.EHGrayBennettMeasuredDensity

namespace FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedTier4

open FormalRV.Framework
open FormalRV.Audit.GidneyEkera2021.RecycledEHInterleaved (interleavedDimFF interleavedPerWindowRecycledFF)
open FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral
  (interleavedPerWindowRecycledFFCoh pureDensityFF
   interleavedFF_eq_coh_fromZero)
open FormalRV.Shor.GidneyInPlace.Capstone.RunwayPrepCore (basis0)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess (goodPairControls)
open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld (EHWeldSetting EHNoWrap)
open FormalRV.Audit.GidneyEkera2021.EHMulConcreteCapstone (EHMulConcreteSideConditions)
open FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow (mulNumWin)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow (prefixW widthsOf numWindows)
open FormalRV.Audit.GidneyEkera2021.EHGrayBennettMeasuredDensity (phiTwin phiTwin_success)
open FormalRV.SQIRPort (basis_vector prob_partial_meas)

noncomputable section

/-! ### The good-control control-register width `kctrl` used by BOTH sides.

`kctrl S wEmax` is the width of the two-block exponent-control register the good set
`goodPairControls S a b` lives over (`a = prefixW (widthsOf (S.ℓ+S.m) wEmax) …`, the "Y" block;
`b = prefixW (widthsOf S.ℓ wEmax) …`, the "X" block).  It is exactly `phiTwin`'s measured `m_dim`
exponent `= a + b`. -/
abbrev kctrl (S : EHWeldSetting) (wEmax : Nat) : Nat :=
  prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)
    + prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)

/-! ### The recycled good-control DENSITY-DIAGONAL Born mass.

For an arbitrary command `C` on the recycled layout `interleavedDimFF`, `recycledGoodMassOf` is the sum,
over the good controls `x ∈ goodPairControls`, of the fibre-slice-sum of the DIAGONAL of `C`'s output
density on `pureDensityFF (basis0 …)`.  This is EXACTLY the density form of `prob_partial_meas` (cf.
`DenIIIBornBridge.prob_partial_meas_eq_embed_density_diagonal`), specialised to the recycled circuit's
own dimension `interleavedDimFF` and the good control `x.val` — a concrete real, entrywise on the density.

`hdvd : 2 ^ (kctrl S wEmax) ∣ 2 ^ (interleavedDimFF wEmax wMmax cm rest nWin)` witnesses that the control
register embeds into the recycled layout so the fibre index `partial_meas_index` is well-formed. -/
def recycledGoodMassOf (S : EHWeldSetting) (wEmax wMmax cm rest nWin : Nat)
    (hdvd : 2 ^ (kctrl S wEmax) ∣ 2 ^ (interleavedDimFF wEmax wMmax cm rest nWin))
    (C : BaseCom (interleavedDimFF wEmax wMmax cm rest nWin)) : ℝ :=
  ∑ x ∈ goodPairControls S
        (prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
        (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)),
    ∑ y : Fin (2 ^ (interleavedDimFF wEmax wMmax cm rest nWin) / 2 ^ (kctrl S wEmax)),
      ((BaseCom.c_eval C
          (pureDensityFF (basis0 (interleavedDimFF wEmax wMmax cm rest nWin))))
        (FormalRV.SQIRPort.partial_meas_index hdvd
            ⟨x.val, by
              have : x.val < 2 ^ (kctrl S wEmax) := x.isLt
              simpa [kctrl] using this⟩ y)
        (FormalRV.SQIRPort.partial_meas_index hdvd
            ⟨x.val, by
              have : x.val < 2 ^ (kctrl S wEmax) := x.isLt
              simpa [kctrl] using this⟩ y)).re

/-- **The recycled good-control Born mass of the REAL ~3n measuring circuit.**  The LHS of the capstone's
    conclusion: `recycledGoodMassOf` on the LITERAL semiclassical `interleavedPerWindowRecycledFF`. -/
abbrev recycledRealGoodMass (S : EHWeldSetting) (wEmax wMmax cm rest N nWin : Nat)
    (gSchedule ginvSchedule : ℕ → ℕ)
    (hdvd : 2 ^ (kctrl S wEmax) ∣ 2 ^ (interleavedDimFF wEmax wMmax cm rest nWin)) : ℝ :=
  recycledGoodMassOf S wEmax wMmax cm rest nWin hdvd
    (interleavedPerWindowRecycledFF wEmax wMmax cm rest N nWin gSchedule ginvSchedule)

/-- **The recycled good-control Born mass of the COHERENT cross-window twin.**  The LHS of the NAMED open
    identity `RecycledPhiTwinMarginal`. -/
abbrev recycledCohGoodMass (S : EHWeldSetting) (wEmax wMmax cm rest N nWin : Nat)
    (gSchedule ginvSchedule : ℕ → ℕ)
    (hdvd : 2 ^ (kctrl S wEmax) ∣ 2 ^ (interleavedDimFF wEmax wMmax cm rest nWin)) : ℝ :=
  recycledGoodMassOf S wEmax wMmax cm rest nWin hdvd
    (interleavedPerWindowRecycledFFCoh wEmax wMmax cm rest N nWin gSchedule ginvSchedule)

/-- **The twin capstone's good-control control-marginal.**  The RHS of the NAMED open identity — the exact
    right-hand side of `phiTwin_success`. -/
def phiTwinGoodMarginal (S : EHWeldSetting) (wEmax wMmax cm rest ginv y_inv_inv : Nat)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv) : ℝ :=
  ∑ x ∈ goodPairControls S
        (prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
        (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)),
    prob_partial_meas
      (FormalRV.SQIRPort.basis_vector
        (2 ^ (prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)
          + prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax))) x.val)
      (phiTwin S wEmax wMmax cm rest ginv y_inv_inv params)

/-! ### (S8) THE NAMED OPEN IDENTITY — step 8 of the feasibility map.

A `Prop`, threaded through the capstone exactly like `EHNoWrap` — NOT an `axiom`.  It equates the
recycled coherent-twin good-control density-diagonal Born mass (LHS, in the ~3n `interleavedDimFF`
layout) with the ~4n twin's good-control control marginal (RHS, the `phiTwin` marginal). -/
def RecycledPhiTwinMarginal (S : EHWeldSetting) (wEmax wMmax cm rest N nWin ginv y_inv_inv : Nat)
    (gSchedule ginvSchedule : ℕ → ℕ)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv)
    (hdvd : 2 ^ (kctrl S wEmax) ∣ 2 ^ (interleavedDimFF wEmax wMmax cm rest nWin)) : Prop :=
  recycledCohGoodMass S wEmax wMmax cm rest N nWin gSchedule ginvSchedule hdvd
    = phiTwinGoodMarginal S wEmax wMmax cm rest ginv y_inv_inv params

/-! ### Mechanical glue (a): REAL good mass = COHERENT good mass, from |0…0⟩.

`interleavedFF_eq_coh_fromZero` gives the two OUTPUT DENSITIES equal on `pureDensityFF (basis0 …)`;
`recycledGoodMassOf` is a fixed real functional of that density, so the good masses are equal by a
single `rw`.  This is the Born/partial-meas adapter turning the density equality into the good-control
sum equality. -/
theorem recycledRealGoodMass_eq_cohGoodMass
    (S : EHWeldSetting) (wEmax wMmax cm rest N nWin : Nat) (gSchedule ginvSchedule : ℕ → ℕ)
    (hwE : 0 < wEmax) (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ cm + rest) (hwMmax : 0 < wMmax)
    (hdvd : 2 ^ (kctrl S wEmax) ∣ 2 ^ (interleavedDimFF wEmax wMmax cm rest nWin)) :
    recycledRealGoodMass S wEmax wMmax cm rest N nWin gSchedule ginvSchedule hdvd
      = recycledCohGoodMass S wEmax wMmax cm rest N nWin gSchedule ginvSchedule hdvd := by
  unfold recycledRealGoodMass recycledCohGoodMass recycledGoodMassOf
  rw [interleavedFF_eq_coh_fromZero wEmax wMmax cm rest N nWin gSchedule ginvSchedule
        hwE hwEM hb1 hwMmax]

/-! ### (CAP) THE CAPSTONE — bounded from-|0…0⟩ success MODULO the named identity.

Under the named identity `hmarg : RecycledPhiTwinMarginal …` and the `phiTwin_success` preconditions
(`params`, `hnw : EHNoWrap S`) — plus the from-|0…0⟩ well-formedness `hwE/hwEM/hb1/hwMmax` that
`interleavedFF_eq_coh_fromZero` consumes — the REAL ~3n recycled circuit's from-|0…0⟩ good-control Born
mass is `≥ 1/8 − ε`.

Proof chain (each step load-bearing):
  real good mass  =(glue a, uses `interleavedFF_eq_coh_fromZero`)=  coherent good mass
                  =(hmarg, the NAMED identity)=  phiTwin good marginal
                  ≥(phiTwin_success, uses `EHNoWrap`)=  1/8 − ε. -/
set_option maxHeartbeats 2000000 in
theorem interleavedRecycled_success_fromZero_of_marginal
    (S : EHWeldSetting) (wEmax wMmax cm rest N nWin ginv y_inv_inv : Nat)
    (gSchedule ginvSchedule : ℕ → ℕ)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv)
    (hnw : EHNoWrap S)
    (hwE : 0 < wEmax) (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ cm + rest) (hwMmax : 0 < wMmax)
    (hdvd : 2 ^ (kctrl S wEmax) ∣ 2 ^ (interleavedDimFF wEmax wMmax cm rest nWin))
    (hmarg : RecycledPhiTwinMarginal S wEmax wMmax cm rest N nWin ginv y_inv_inv
              gSchedule ginvSchedule params hdvd) :
    (1 / 8 : ℝ) - 2 * (↑(numWindows S.ℓ wEmax + numWindows (S.ℓ + S.m) wEmax))
        * Real.sqrt (4 * (1 * (2 * (mulNumWin (cm + rest) wMmax : ℝ) / 2 ^ cm)))
      ≤ recycledRealGoodMass S wEmax wMmax cm rest N nWin gSchedule ginvSchedule hdvd := by
  -- real good mass = coherent good mass (glue a; consumes `interleavedFF_eq_coh_fromZero`).
  rw [recycledRealGoodMass_eq_cohGoodMass S wEmax wMmax cm rest N nWin gSchedule ginvSchedule
        hwE hwEM hb1 hwMmax hdvd]
  -- coherent good mass = phiTwin good marginal (the NAMED identity `hmarg`).
  rw [show recycledCohGoodMass S wEmax wMmax cm rest N nWin gSchedule ginvSchedule hdvd
        = phiTwinGoodMarginal S wEmax wMmax cm rest ginv y_inv_inv params from hmarg]
  -- phiTwin good marginal ≥ 1/8 − ε (twin capstone; consumes `EHNoWrap`).
  -- `unfold` is delta-only (leaves `phiTwin` opaque — avoids the whnf blow-up that `simp add_comm`
  -- triggered by traversing the huge `phiTwin` term); `linarith` closes the additive reorder.
  unfold phiTwinGoodMarginal
  linarith [phiTwin_success S wEmax wMmax cm rest ginv y_inv_inv params hnw]

end

#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedTier4.recycledRealGoodMass_eq_cohGoodMass
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedTier4.interleavedRecycled_success_fromZero_of_marginal

end FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedTier4
