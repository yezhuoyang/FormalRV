import FormalRV.Audit.Gidney2025.Semantic.Composition.TopRow4
import FormalRV.Descent.Passes.Ground.GroundChannel

/-!
# The `gidney2025` row as a semantic contract

`TopRow4` proves the framed top row (`top_row`: both rails read zero) and its `outcomes` column
under the paper's Assumption 2 (`top_outcomes_of_assumption2`), at the lowered program `topCmd`.  The
pass chain's specification transport reads a source row as `SemanticAt`: every valid input meeting
`assumes` runs to a valid state meeting `ensures` and `outcomes`.  This module states the row that
way.

* The top `assumes` is `|0⟩` on every wire, so a valid input is the all-zero state
  (`TopRow2.clean_input`, trace `1`).
* Validity of the output needs the source channel to preserve trace.  That is a hypothesis here;
  at a point where the source is admitted it is `GroundChannel.source_tracePres`.
* The paper's Assumption 2 stays an explicit hypothesis (owner decision, 2026-09-30), stated on
  the instance's ideal masked state: `Assumption2 u` (`Composition/TopAssumption2`). With it comes
  `SuccessMargin u` (a numeric inequality on the instance). The readout gap of theorem T7 of the S2
  repair is proved from the `requires` (`Composition/TopReadoutGap.readoutGap_of_top`) and is no
  hypothesis.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.Compilation

open HoareDlogTables (Tables)
open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (c_eval_psd_preserving)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Descent.Passes (TracePres)
open ResourceProof (gDefs)
open ApproxFramed (aCmd)
open FormalRV.Audit.Gidney2025.TopFramed

section topAt
variable (F : Nat) (c : Ctx) (T : Tables) (u : String → Nat) (hu : ∀ s, c.lookupVar s = (u s : ℂ))
  (hrb : c.recBase = u "top")
include hu hrb

/-- ★★★ **The `gidney2025` row with any `outcomes` column as a semantic contract** at `topCmd` of
any approximate modexp with the start invariant: its `requires`, `assumes` and `ensures` are the parsed row's, and the column holds at the
program's output from `|0⟩` (`hO`), under trace preservation of the lowered program. -/
theorem top_semantic_of_outcomes_at (CA : BaseCom (u "dim")) (I2 : StartInv T u CA)
    (hr : SProp'.holds gDefs (topFuel F u) c trow.requires)
    (O : Outcomes)
    (hO : specOutcomes { trow with outcomes := O } gDefs (topFuel F u) c (u "dim")
      (c_eval (topCmd u CA)
        (outerOf (u "dim") (fun _ ↦ false) (fun _ ↦ false))))
    (htp : TracePres (topCmd u CA)) :
    SemanticAt { trow with outcomes := O } gDefs (topFuel F u) c (u "dim")
      (topCmd u CA) := by
  refine ⟨⟨_, trow_assumes, rfl⟩, ⟨_, TopFramed.trow_ensures, rfl⟩, fun ρ hp ↦ ?_⟩
  obtain ⟨hvalid, hpre⟩ := hp
  set C := topCmd u CA with hC
  -- the input is the all-zero state
  have hrange : Band.wires gDefs (topFuel F u) c (.range .q (.lit 0) (.var "dim")) =
      List.range (u "dim") := by
    rw [wires_range_q _ _ _ _ _ 0 (u "dim") (valN_lit _ _ _ _) (valN_var _ _ _ _ _ (hu "dim")),
      Nat.sub_zero, strideWires_zero_one]
  have hAs : AssertionHolds gDefs (topFuel F u) c (u "dim") trow.assumes ρ := hpre.1
  have hρ' : bandProj (u "dim") (List.range (u "dim")) (fun _ ↦ false) * ρ *
      (bandProj (u "dim") (List.range (u "dim")) (fun _ ↦ false))ᴴ = ρ := by
    have h := hAs
    unfold AssertionHolds at h
    rw [trow_assumes] at h
    change satisfiesWriter gDefs (topFuel F u) c (u "dim")
      (.ketConst false (.range .q (.lit 0) (.var "dim"))) ρ at h
    unfold satisfiesWriter at h
    simp only [Writer.proj, hrange] at h
    exact h
  have hin := clean_input (u "dim") ρ hρ'
  set a := ρ ⟨0, Nat.two_pow_pos _⟩ ⟨0, Nat.two_pow_pos _⟩ with ha
  have hout1 : Matrix.trace (outerOf (u "dim") (fun _ ↦ false) (fun _ ↦ false)) = 1 :=
    FormalRV.Shor.ProgramAdapters.CircBornRail.trace_pureOf _ _
  have ha1 : a = 1 := by
    have h1 := hvalid.2
    rw [hin, Matrix.trace_smul, hout1, smul_eq_mul, mul_one] at h1
    exact h1
  have hρ0 : ρ = outerOf (u "dim") (fun _ ↦ false) (fun _ ↦ false) := by
    rw [hin, ha1, one_smul]
  subst hρ0
  -- the output
  refine ⟨⟨c_eval_psd_preserving C _ hvalid.1, (htp _).trans hvalid.2⟩, ⟨?_, ?_⟩, ?_⟩
  · -- the quantum `ensures`: both rails read zero
    exact top_ensures_of F c T u hu hrb (top_num _ c u hu hr) CA I2 _ hAs
  · -- the classical `ensures` names no record
    rw [TopFramed.trow_ensures]
    intro p hp
    simp at hp
  · -- the `outcomes` column
    exact hO

end topAt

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

/-- ★★★ **The `gidney2025` row with any `outcomes` column as a semantic contract** at the lowered
program: its `requires`, `assumes` and `ensures` are the parsed row's, and the column holds at the
program's output from `|0⟩` (`hO`), under trace preservation of the lowered program. -/
theorem top_semantic_of_outcomes (hr : SProp'.holds gDefs (topFuel F u) c trow.requires)
    (O : Outcomes)
    (hO : specOutcomes { trow with outcomes := O } gDefs (topFuel F u) c (u "dim")
      (c_eval (topCmd u (aCmd T (uA u) aenv tb))
        (outerOf (u "dim") (fun _ ↦ false) (fun _ ↦ false))))
    (htp : TracePres (topCmd u (aCmd T (uA u) aenv tb))) :
    SemanticAt { trow with outcomes := O } gDefs (topFuel F u) c (u "dim")
      (topCmd u (aCmd T (uA u) aenv tb)) := by
  obtain ⟨hra, -, hrowA⟩ := approx_at F c T u aenv env tb hu hrb ht hb hTab hPmA hPm1A hT hv hr 0
  exact top_semantic_of_outcomes_at F c T u hu hrb _
    (start_inv (F + 1) c T u hu hTab (top_num _ c u hu hr) _ hra hrowA) hr O hO htp

/-- ★★★ **The `gidney2025` row as a semantic contract** at the lowered program, under the paper's
Assumption 2 (`Assumption2 u`), the instance's margin (`SuccessMargin u`) and trace preservation
of the lowered program. -/
theorem top_semantic (hr : SProp'.holds gDefs (topFuel F u) c trow.requires)
    (hA2 : Assumption2 u) (hmargin : SuccessMargin u)
    (htp : TracePres (topCmd u (aCmd T (uA u) aenv tb))) :
    SemanticAt trow gDefs (topFuel F u) c (u "dim") (topCmd u (aCmd T (uA u) aenv tb)) := by
  have hmass : (1 / 8 : ℝ) ≤ progMass T u :=
    progMass_ge_eighth_of_assumption2 (topFuel F u) c T u hu hrb hTab hr
      (residue_fuel_le (F + 1) u) hA2
      (readoutGap_of_top (topFuel F u) c u hu hr
      (le_trans (show 1 ≤ 2 * u "P" + u "W1" + u "w1" + 14 by omega)
        (residue_fuel_le (F + 1) u))) hmargin
  exact top_semantic_of_outcomes F c T u aenv env tb hu hrb ht hb hTab hPmA hPm1A hT hv hr
    trow.outcomes
    ((top_outcomes_iff F c T u aenv env tb hu hrb ht hb hTab hPmA hPm1A hT hv hr).mpr hmass) htp

end top

#verify_clean top_semantic_of_outcomes_at
#verify_clean top_semantic_of_outcomes
#verify_clean top_semantic

end FormalRV.Audit.Gidney2025.Compilation
