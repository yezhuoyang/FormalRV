import FormalRV.Audit.Gidney2025.Semantic.Composition.Top.TopRow3
import FormalRV.Audit.Gidney2025.Semantic.Composition.Success.TopReadoutGap

/-!
# Top row of `gidney2025`: lowering, framed row and outcomes

This module proves the top row `gidney2025` at its lowered program: the lowering (`top_lowering`), the
framed row whose `ensures` has both rails zero (`top_row`), the `outcomes` column as a bound on the
explicit record distribution (`top_outcomes_iff`), and that column under the paper's Assumption 2
(`top_outcomes_of_assumption2`). The `_of` forms (`top_state_of`, `top_ensures_of`) state the same for
any approximate modexp with the start invariant.

## Hypotheses

The hypotheses of `top_outcomes_of_assumption2` besides the parsed `requires`, each by name:

* `Assumption2 u`: the paper's Assumption 2 (main.tex l.785-792) on the instance's ideal masked state
  read by the exact Fourier transform; the paper does not prove it, and neither does this audit;
* `SuccessMargin u`: a numeric inequality on the instance's parameters (the three losses fit under
  `√((1 − S)/6) − √(1/8)`), proved at the RSA-2048 point (`PaperPointEndToEnd`).

The readout gap of theorem T7 of finding S2 (`ReadoutGap u`, the program's banded readout against the
exact transform) is no hypothesis: `TopReadoutGap.readoutGap_of_top` proves it from the parsed
`requires`.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000

namespace FormalRV.Audit.Gidney2025.TopFramed

open HoareDlogTables (Tables)
open scoped BigOperators ComplexOrder Classical
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (c_eval_psd_preserving)
open FormalRV.QParam (elabAt)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open ResourceProof (gDefs gGadgets)
open ApproxFramed (arow aFuel aCmd)

section topOf
variable (F : Nat) (c : Ctx) (T : Tables) (u : String → Nat) (hu : ∀ s, c.lookupVar s = (u s : ℂ))
  (hrb : c.recBase = u "top") (N : TopNum u) (CA : BaseCom (u "dim")) (I2 : StartInv T u CA)
include hu hrb N I2

/-- the output from the clean register, as the composed invariant's state, for any approximate
modexp with the start invariant -/
theorem top_state_of :
    Pe u * c_eval (topCmd u CA) (outerOf (u "dim") (fun _ ↦ false) (fun _ ↦ false)) =
      c_eval (topCmd u CA) (outerOf (u "dim") (fun _ ↦ false) (fun _ ↦ false)) := by
  rw [top_output u N]
  exact top_rails_of T u N _ _ _ _ _ 0 (cM c u) (cM_values c u hu)
    (mz_block 0 c u hu) 0 (cP c u) (cP_vals c u hu)
    (GradientPrepFramed.block 0 (u "dim") (u "gradBase") (u "gradBits") (cP c u) (cP_vals c u hu))
    0 (cQ1 c u) (cQ1_row c u hu hrb) (q1_row 0 c u hu hrb)
    0 (cQ2 c u) (cQ2_row c u hu hrb) (q2_row 0 c u hu hrb) I2

/-- the framed `gidney2025` row's `ensures` at `topCmd` of any approximate modexp with the
start invariant: from `|0⟩` on every wire, the discrete-log rail and the accumulator rail read
zero -/
theorem top_ensures_of (ρ : DensityMat (u "dim"))
    (hρ : AssertionHolds gDefs (topFuel F u) c (u "dim") trow.assumes ρ) :
    AssertionHolds gDefs (topFuel F u) c (u "dim") trow.ensures (c_eval (topCmd u CA) ρ) := by
  set C := topCmd u CA with hC
  -- the clean input
  have hrange : Band.wires gDefs (topFuel F u) c (.range .q (.lit 0) (.var "dim")) =
      List.range (u "dim") := by
    rw [wires_range_q _ _ _ _ _ 0 (u "dim") (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (hu "dim")),
      Nat.sub_zero, strideWires_zero_one]
  have hρ' : bandProj (u "dim") (List.range (u "dim")) (fun _ ↦ false) * ρ *
      (bandProj (u "dim") (List.range (u "dim")) (fun _ ↦ false))ᴴ = ρ := by
    unfold AssertionHolds at hρ
    rw [trow_assumes] at hρ
    change satisfiesWriter gDefs (topFuel F u) c (u "dim")
      (.ketConst false (.range .q (.lit 0) (.var "dim"))) ρ at hρ
    unfold satisfiesWriter at hρ
    simp only [Writer.proj, hrange] at hρ
    exact hρ
  have hin := clean_input (u "dim") ρ hρ'
  -- the output
  have hstate := top_state_of c T u hu hrb N CA I2
  set σ := c_eval C (outerOf (u "dim") (fun _ ↦ false) (fun _ ↦ false)) with hσ
  have hpsd : σ.PosSemidef := c_eval_psd_preserving C _
    (by unfold outerOf; exact Matrix.posSemidef_self_mul_conjTranspose _)
  have hherm : σᴴ = σ := hpsd.1
  have hright : σ * (Pe u)ᴴ = σ := by
    have := congrArg Matrix.conjTranspose hstate
    rwa [conjTranspose_mul, hherm] at this
  unfold AssertionHolds
  rw [trow_ensures]
  change satisfiesWriter gDefs (topFuel F u) c (u "dim")
    ((Writer.ketConst false eb1).tensor (.ketConst false eb2)) (c_eval C ρ)
  unfold satisfiesWriter
  obtain ⟨h1, h2⟩ := eb_wires (topFuel F u) c u hu
  simp only [Writer.proj, h1, h2]
  change Pe u * c_eval C ρ * (Pe u)ᴴ = c_eval C ρ
  rw [hin, c_eval_smul, Matrix.mul_smul, Matrix.smul_mul, ← hσ, Matrix.mul_assoc, hright,
    hstate]

end topOf

section top
variable (F : Nat) (c : Ctx) (T : Tables) (u : String → Nat) (aenv : ArrEnv) (env : VarEnv)
  (tb : Nat → Nat)
  (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hrb : c.recBase = u "top")
  (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
  (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (hTab : T.At c)
  (hPmA : ∀ n, c.lookupArr "Pmod" n = (arrAt aenv "Pmod" n : ℂ))
  (hPm1A : ∀ n, c.lookupArr "Pm1" n = (arrAt aenv "Pm1" n : ℂ))
  (hT : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
  (hv : ∀ s, (GExpr.var s).eval env aenv = u s)
include hu hrb ht hb hTab hPmA hPm1A hT hv

/-- the parsed program lowers to `topCmd` -/
theorem top_lowering (hr : SProp'.holds gDefs (topFuel F u) c trow.requires) (G : Nat) :
    (elabAt gGadgets aenv (G + 72) env ResourceProof.gProgC).toBaseCom aenv (u "dim") env 0 =
      some (topCmd u (aCmd T (uA u) aenv tb)) :=
  top_lower G u aenv env hv (top_num _ c u hu hr) _
    (approx_at F c T u aenv env tb hu hrb ht hb hTab hPmA hPm1A hT hv hr G).2.1

/-- the output from the clean register, as the composed invariant's state -/
theorem top_state (hr : SProp'.holds gDefs (topFuel F u) c trow.requires) :
    Pe u * c_eval (topCmd u (aCmd T (uA u) aenv tb))
        (outerOf (u "dim") (fun _ ↦ false) (fun _ ↦ false)) =
      c_eval (topCmd u (aCmd T (uA u) aenv tb))
        (outerOf (u "dim") (fun _ ↦ false) (fun _ ↦ false)) := by
  have N := top_num _ c u hu hr
  obtain ⟨hra, -, hrowA⟩ := approx_at F c T u aenv env tb hu hrb ht hb hTab hPmA hPm1A hT hv hr 0
  exact top_state_of c T u hu hrb N _ (start_inv (F + 1) c T u hu hTab N _ hra hrowA)

/-- the framed `gidney2025` row at the lowered program: from `|0⟩` on every wire, the
discrete-log rail and the accumulator rail read zero -/
theorem top_row : SourceRow trow gDefs (topFuel F u) c (u "dim")
    (topCmd u (aCmd T (uA u) aenv tb)) := by
  rw [sourceRow_none _ _ _ _ _ _ trow_given]
  unfold Block
  rw [trow_binders]
  intro hr ρ hρ
  have N := top_num _ c u hu hr
  obtain ⟨hra, -, hrowA⟩ := approx_at F c T u aenv env tb hu hrb ht hb hTab hPmA hPm1A hT hv hr 0
  exact top_ensures_of F c T u hu hrb N _ (start_inv (F + 1) c T u hu hTab N _ hra hrowA) ρ hρ

/-- the parsed `outcomes` column at the program's output from `|0⟩` is the bound
`1/8 ≤ Σ_M [goodM M] · topDist M` on the explicit record distribution -/
theorem top_outcomes_iff (hr : SProp'.holds gDefs (topFuel F u) c trow.requires) :
    specOutcomes trow gDefs (topFuel F u) c (u "dim")
        (c_eval (topCmd u (aCmd T (uA u) aenv tb))
          (outerOf (u "dim") (fun _ ↦ false) (fun _ ↦ false))) ↔
      (1 / 8 : ℝ) ≤ progMass T u := by
  have N := top_num _ c u hu hr
  obtain ⟨hra, -, hrowA⟩ := approx_at F c T u aenv env tb hu hrb ht hb hTab hPmA hPm1A hT hv hr 0
  obtain ⟨F3, hF3⟩ : ∃ F3, topFuel F u = F3 + 3 :=
    ⟨topFuel F u - 3, by have := topFuel_three F u; omega⟩
  rw [top_output u N (aCmd T (uA u) aenv tb), hF3]
  exact top_outcome_iff (F + 1) c T u hu hTab N _ _ _ _ _ hra hrowA 0 (cM c u) (cM_values c u hu)
    (mz_block 0 c u hu) 0 (cP c u) (cP_vals c u hu)
    (GradientPrepFramed.block 0 (u "dim") (u "gradBase") (u "gradBits") (cP c u) (cP_vals c u hu))
    0 (cQ1 c u) (cQ1_row c u hu hrb) (q1_row 0 c u hu hrb)
    0 (cQ2 c u) (cQ2_row c u hu hrb) (q2_row 0 c u hu hrb) F3 hrb
    (analytic_top _ c u hu hr).1

/-- **T9.** Under the paper's Assumption 2 on the instance's ideal masked state
(`Assumption2 u`) and the instance's margin (`SuccessMargin u`), the parsed `outcomes` column of `gidney2025` holds at the
lowered program: the program's good-pair mass is at least `1/8`
(`TopAssumption2.progMass_ge_eighth_of_assumption2`, with T1-T6 of the S2 repair and the readout
gap of T7, `TopReadoutGap.readoutGap_of_top`). -/
theorem top_outcomes_of_assumption2 (hr : SProp'.holds gDefs (topFuel F u) c trow.requires)
    (hA2 : Assumption2 u) (hmargin : SuccessMargin u) :
    specOutcomesOf trow gDefs (topFuel F u) c (u "dim") (topCmd u (aCmd T (uA u) aenv tb)) := by
  have hmass : (1 / 8 : ℝ) ≤ progMass T u :=
    progMass_ge_eighth_of_assumption2 (topFuel F u) c T u hu hrb hTab hr
      (residue_fuel_le (F + 1) u) hA2
      (readoutGap_of_top (topFuel F u) c u hu hr
        (le_trans (show 1 ≤ 2 * u "P" + u "W1" + u "w1" + 14 by omega)
          (residue_fuel_le (F + 1) u))) hmargin
  unfold specOutcomesOf
  rw [trow_binders]
  intro _
  rw [trow_assumes]
  show specOutcomes trow gDefs (topFuel F u) c (u "dim") (c_eval _
    (Ket.toVec gDefs (topFuel F u) c (u "dim") (.w (.ketConst false (.range .q (.lit 0)
      (.var "dim")))) * (Ket.toVec gDefs (topFuel F u) c (u "dim") (.w (.ketConst false
        (.range .q (.lit 0) (.var "dim")))))ᴴ))
  rw [toVec_ketConst_false]
  exact (top_outcomes_iff F c T u aenv env tb hu hrb ht hb hTab hPmA hPm1A hT hv hr).mpr hmass

end top

#verify_clean top_lowering
#verify_clean top_state_of
#verify_clean top_ensures_of
#verify_clean top_row
#verify_clean top_outcomes_iff
#verify_clean top_outcomes_of_assumption2

end FormalRV.Audit.Gidney2025.TopFramed
