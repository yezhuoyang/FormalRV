import FormalRV.Audit.AliceBob.Semantic.Success.AccumulatorDeviation
import FormalRV.Audit.Gidney2025.Semantic.Composition.Success.TopWordMass

/-!
# Masked state against the ideal masked state, from the `requires` of `alicebob`

This module proves theorems T5 and T6 of Gidney2025's success bound
(`Composition/Success/MaskedStateDistance`, `Composition/Success/TopWordMass`) from the `requires`
of `alicebob` (`abtrow.requires`).

* T5, `ab_wordDist_eA_eI_le`: the masked state the program holds after the approximate modexp (word
  `eA`) and the ideal masked state (word `eI`) are at squared distance at most `2δ/W`, with
  `δ = accDelta u` the deviation budget of T4 and `W = 2^maskBits`. The bound on words is
  Gidney2025's `wordDist_le_of_offsets`; the `requires` gives the layout `TopNum u`, the mask
  clauses 11, 12, 59, 60 (`ab_mask_fits`) and T4 (`ab_eA_near_eI_of_crtUnits`).
* T5 and T6 together, `ab_sqrt_progMassOn_ge`: for every event `good` on the two readout words,
  `√(program's mass) ≥ √(ideal word's mass) − √(2δ/W)`. T6 on words is Gidney2025's
  `sqrt_wordMassOn_sub_le`, which needs the layout alone.

The forms `_of_crtUnits` carry the reconstruction law as a hypothesis on the tables; the others read
it off clause 64 (`ab_crtUnits`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000

namespace FormalRV.Audit.AliceBob.Semantic.Success

open scoped BigOperators
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.TopFramed
open FormalRV.Audit.AliceBob.Semantic.Top
open ResourceProof (gDefs)
open PrimesFramed (pre)
open HoareDlogTables (Tables)
open HoareResidueReconstruction (CrtUnits)
open FormalRV.Shor.Program.Gidney2025Residue (devNum devNum_mod_left devNum_mod_right
  devNum_add_left)

/-- **T5 with the reconstruction law as a hypothesis.** Under the `requires` of `alicebob` and
the reconstruction law `CrtUnits`, the masked state the program holds after the approximate modexp
(word `eA`) and the ideal masked state (word `eI`) are at squared distance at most `2δ/W`:
`δ = accDelta u`, `W = 2^maskBits`. -/
theorem ab_wordDist_eA_eI_le_of_crtUnits (FL : Nat) (c : Ctx) (T : Tables) (u : String → Nat)
    (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hTab : T.At c)
    (hr : SProp'.holds gDefs FL c abtrow.requires)
    (hFL : 2 * u "P" + u "W1" + u "w1" + 14 ≤ FL) (hcrt : CrtUnits T (u "P")) :
    wordDist u (eA T u) (eI u) ≤ 2 * (accDelta u : ℝ) / (2 : ℝ) ^ u "maskBits" := by
  have N := ab_top_num FL c u hu hr
  obtain ⟨hT, hWT, hTf⟩ := ab_mask_fits FL c u hu hr (by omega)
  obtain ⟨F, hF⟩ : ∃ F, FL = F + 1 := ⟨FL - 1, by omega⟩
  have htr : u "trunc" = u "modN" / 2 ^ u "shT" := ab_trunc_eq F c u hu (hF ▸ hr)
  have hab : ∀ y < 2 ^ u "m", devNum (u "trunc") (pre T (uA u) (u "P") y)
      (fExact u y / 2 ^ u "shT") ≤ accDelta u := by
    intro y hy
    have h := ab_eA_near_eI_of_crtUnits FL c T u hu hTab hr hFL hcrt y hy 0
    unfold eA eI tModN at h
    rw [← htr, devNum_mod_left, devNum_mod_right, devNum_add_left] at h
    exact h
  have key := wordDist_le_of_offsets u N (u "trunc") (accDelta u) (pre T (uA u) (u "P"))
    (fun y => fExact u y / 2 ^ u "shT") hT hWT
    (hTf.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _))) hab
  have hI : eI u = fun x => (x.2 + fExact u x.1 / 2 ^ u "shT") % u "trunc" := by
    funext x; rw [eI, tModN, htr]
  rw [hI]
  exact key

/-- **T5, from the `requires` of `alicebob` alone.** The masked state the program holds after
the approximate modexp (word `eA`) and the ideal masked state (word `eI`) are at squared distance at
most `2δ/W`, `δ = accDelta u`, `W = 2^maskBits`. -/
theorem ab_wordDist_eA_eI_le (FL : Nat) (c : Ctx) (T : Tables) (u : String → Nat)
    (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hTab : T.At c)
    (hr : SProp'.holds gDefs FL c abtrow.requires)
    (hFL : 2 * u "P" + u "W1" + u "w1" + 14 ≤ FL) :
    wordDist u (eA T u) (eI u) ≤ 2 * (accDelta u : ℝ) / (2 : ℝ) ^ u "maskBits" :=
  ab_wordDist_eA_eI_le_of_crtUnits FL c T u hu hTab hr hFL
    (ab_crtUnits FL c T u hu hTab hr (by omega))

/-- **T5 and T6 together, for any event, with the reconstruction law as a hypothesis.** Under
the `requires` of `alicebob` and `CrtUnits`, for every event `good` on the two readout words:
`√(program's mass) ≥ √(ideal word's mass) − √(2δ/W)`. -/
theorem ab_sqrt_progMassOn_ge_of_crtUnits (FL : Nat) (c : Ctx) (T : Tables) (u : String → Nat)
    (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hrb : c.recBase = u "top") (hTab : T.At c)
    (hr : SProp'.holds gDefs FL c abtrow.requires) (good : Nat → Prop)
    (hFL : 2 * u "P" + u "W1" + u "w1" + 14 ≤ FL) (hcrt : CrtUnits T (u "P")) :
    Real.sqrt (wordMassOn good u (eI u)) -
        Real.sqrt (2 * (accDelta u : ℝ) / (2 : ℝ) ^ u "maskBits") ≤
      Real.sqrt (progMassOn good T u) := by
  have h6 := sqrt_wordMassOn_sub_le c u hu hrb (ab_top_num FL c u hu hr) good (eA T u) (eI u)
  have h5 := Real.sqrt_le_sqrt (ab_wordDist_eA_eI_le_of_crtUnits FL c T u hu hTab hr hFL hcrt)
  unfold progMassOn
  linarith

/-- **T5 and T6 together, for any event, from the `requires` of `alicebob` alone**:
`√(program's mass) ≥ √(ideal word's mass) − √(2δ/W)` for every event on the readout words. -/
theorem ab_sqrt_progMassOn_ge (FL : Nat) (c : Ctx) (T : Tables) (u : String → Nat)
    (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hrb : c.recBase = u "top") (hTab : T.At c)
    (hr : SProp'.holds gDefs FL c abtrow.requires) (good : Nat → Prop)
    (hFL : 2 * u "P" + u "W1" + u "w1" + 14 ≤ FL) :
    Real.sqrt (wordMassOn good u (eI u)) -
        Real.sqrt (2 * (accDelta u : ℝ) / (2 : ℝ) ^ u "maskBits") ≤
      Real.sqrt (progMassOn good T u) :=
  ab_sqrt_progMassOn_ge_of_crtUnits FL c T u hu hrb hTab hr good hFL
    (ab_crtUnits FL c T u hu hTab hr (by omega))

/-- **T5 and T6 together, at the parsed `outcomes` event**:
`√progMass ≥ √(mass of the ideal word) − √(2δ/W)`, with `δ = accDelta u` and `W = 2^maskBits`. -/
theorem ab_sqrt_progMass_ge (FL : Nat) (c : Ctx) (T : Tables) (u : String → Nat)
    (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hrb : c.recBase = u "top") (hTab : T.At c)
    (hr : SProp'.holds gDefs FL c abtrow.requires)
    (hFL : 2 * u "P" + u "W1" + u "w1" + 14 ≤ FL) :
    Real.sqrt (wordMass u (eI u)) -
        Real.sqrt (2 * (accDelta u : ℝ) / (2 : ℝ) ^ u "maskBits") ≤
      Real.sqrt (progMass T u) :=
  ab_sqrt_progMassOn_ge FL c T u hu hrb hTab hr (goodM u) hFL

/-- The same as a bound on the mass itself, once the ideal word's root exceeds the loss. -/
theorem ab_progMass_ge_sq (FL : Nat) (c : Ctx) (T : Tables) (u : String → Nat)
    (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hrb : c.recBase = u "top") (hTab : T.At c)
    (hr : SProp'.holds gDefs FL c abtrow.requires)
    (hFL : 2 * u "P" + u "W1" + u "w1" + 14 ≤ FL)
    (hle : Real.sqrt (2 * (accDelta u : ℝ) / (2 : ℝ) ^ u "maskBits") ≤
      Real.sqrt (wordMass u (eI u))) :
    (Real.sqrt (wordMass u (eI u)) -
        Real.sqrt (2 * (accDelta u : ℝ) / (2 : ℝ) ^ u "maskBits")) ^ 2 ≤ progMass T u := by
  have h := ab_sqrt_progMass_ge FL c T u hu hrb hTab hr hFL
  have h0 : 0 ≤ progMass T u := wordMassOn_nonneg (goodM u) u (eA T u)
  calc _ ≤ Real.sqrt (progMass T u) ^ 2 := pow_le_pow_left₀ (sub_nonneg.mpr hle) h 2
    _ = progMass T u := Real.sq_sqrt h0

#verify_clean ab_wordDist_eA_eI_le_of_crtUnits
#verify_clean ab_wordDist_eA_eI_le
#verify_clean ab_sqrt_progMassOn_ge_of_crtUnits
#verify_clean ab_sqrt_progMassOn_ge
#verify_clean ab_sqrt_progMass_ge
#verify_clean ab_progMass_ge_sq

end FormalRV.Audit.AliceBob.Semantic.Success
