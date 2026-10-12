import FormalRV.Audit.Gidney2025.Semantic.Composition.TopRow2

/-!
★★★ The top row `gidney2025` at its lowered program (see `TopRow`).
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
open HoareMzFramedRow (mzRow)
open QftMeasureFramed (mrow)
open ApproxFramed (arow aFuel aCmd)
open OnePrimeFramed (conj holds_conj)
open FormalRV.Shor.EkeraHastad.EkeraHastad (EHGoodPair)
open FormalRV.Shor.EkeraHastad.EkeraEndToEnd (ehProb)

/-- the top's fuel -/
def topFuel (F : Nat) (u : String → Nat) : Nat := aFuel (F + 1) (uA u)

theorem topFuel_three (F : Nat) (u : String → Nat) : 3 ≤ topFuel F u := by
  have := ApproxFramed.aFuel_two F (uA u)
  unfold topFuel aFuel at *
  omega

/-- the program's good-pair mass under its record distribution: the weight of the readout words
`M` that pass the parsed event `goodM`, the good-pair test at the two record words as recorded
(the measured frequencies; finding S14) -/
noncomputable def progMass (T : Tables) (u : String → Nat) : ℝ :=
  ∑ M ∈ Finset.range (2 ^ (u "mx" + u "my")), if goodM u M then topDist T u M else 0

/-- the ideal Ekerå–Håstad good-pair mass -/
noncomputable def idealMass (u : String → Nat) : ℝ :=
  ∑ j ∈ Finset.range (2 ^ u "mx"), ∑ k ∈ Finset.range (2 ^ u "my"),
    if EHGoodPair (u "mx" - u "my") (u "my") (u "ehLogD") j k ∧ j ≠ 0
    then ehProb (u "my") (u "mx" - u "my") (u "ehLogD") j k else 0

/-- ★ **Assumption 2 of the paper (masked period finding), carried as an explicit gap.**
main.tex l.788: a superposition mask covering a proportion `S` of the output space behaves as an
`S` chance of the shot failing, and otherwise as if no masking were present; with the
approximation infidelity `ε/S` this bounds the deviant-shot probability by `δ = S + ε/S`. Stated
here on the program's own explicit record distribution: its good-pair mass is at least `1 - δ`
times the ideal Ekerå–Håstad good-pair mass. The paper validates this numerically; it does not
prove it. -/
def Assumption2Gap (T : Tables) (u : String → Nat) (δ : ℝ) : Prop := (1 - δ) * idealMass u ≤ progMass T u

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

/-- the approximate modexp at the top's call, under the top requirement -/
theorem approx_at (hr : SProp'.holds gDefs (topFuel F u) c trow.requires) (G : Nat) :
    SProp'.holds gDefs (aFuel (F + 1) (uA u)) (cA c u) arow.requires ∧
    (elabAt gGadgets aenv (G + 70) env (.call "gApproxModexp" [.var "top"] .idM)).toBaseCom
      aenv (u "dim") env 0 = some (aCmd T (uA u) aenv tb) ∧
    SourceRow arow gDefs (aFuel (F + 1) (uA u)) (cA c u) (u "dim") (aCmd T (uA u) aenv tb) := by
  have hra := top_req_approx (topFuel F u) (by have := topFuel_three F u; omega) c u hu hr
  have h := ApproxFramed.approx_call_row (F + 1) (cA c u) T (uA u) aenv env tb (cA_values c u hu)
    hTab ht hb hPmA hPm1A hra hT (fun s hs ↦ by rw [hv, uA_ne u s hs]) (G + 3) (.var "top")
    (by rw [hv, uA_cb])
  exact ⟨hra, h.1, h.2⟩

end top

/-- the analytic parameter facts of the top requirement -/
theorem analytic_top (FL : Nat) (c : Ctx) (u : String → Nat)
    (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hr : SProp'.holds gDefs FL c trow.requires) :
    2 ≤ u "mx" - u "my" ∧ 0 < u "ehLogD" ∧ u "ehLogD" < 2 ^ (u "mx" - u "my") := by
  have h32 := holds_conj _ _ _ 32 _ hr
  change SProp'.holds gDefs FL c (.cmp .le (.lit 2) (.sub (.var "mx") (.var "my"))) at h32
  simp only [SProp'.holds, CmpOp.rel, evalF_sub_any, evalF_var_any, evalF_lit_any, hu, toI,
    Complex.sub_re, Complex.natCast_re, Int.floor_natCast] at h32
  norm_num at h32
  have hm : 2 ≤ u "mx" - u "my" := by omega
  have hmxy : u "my" ≤ u "mx" := by omega
  have V (s : String) := valN_var gDefs FL c s (u s) (hu s)
  refine ⟨hm, lt_of_holds _ _ _ _ _ _ _ (valN_lit _ _ _ _) (V "ehLogD") (holds_conj _ _ _ 33 _ hr),
    lt_of_holds _ _ _ _ _ _ _ (V "ehLogD") (valN_pow _ _ _ _ _ _ _ (valN_lit _ _ _ _)
      (valN_sub _ _ _ _ _ _ _ (V "mx") (V "my") hmxy)) (holds_conj _ _ _ 34 _ hr)⟩

/-- the measured accumulator's row at its context -/
theorem mz_block (FM : Nat) (c : Ctx) (u : String → Nat) (hu : ∀ s, c.lookupVar s = (u s : ℂ)) :
    Block mzRow gDefs FM (cM c u) (u "dim")
      (MzOutcomes.mzChain (u "dim") (u "accBase" + 1) 3 (mzB u) (u "f" + 1)) :=
  HoareMzFramedRow.block gDefs FM (cM c u) (vM u) (cM_values c u hu)

/-- the readouts' rows at their contexts -/
theorem q1_row (F1 : Nat) (c : Ctx) (u : String → Nat) (hu : ∀ s, c.lookupVar s = (u s : ℂ))
    (hrb : c.recBase = u "top") :
    SourceRow mrow gDefs (F1 + 2) (cQ1 c u) (u "dim")
      (HoareQftMeasureLowering.command (u "dim") (u "expBase") (u "mx") (u "gradBase")
        (u "gradBits") (q1B u)) := by
  have h := QftMeasureFramed.gqft_source_row F1 (v1 u) (cQ1 c u) (cQ1_row c u hu hrb)
  have hg : v1 u "gradBase" = u "gradBase" := by simp [v1]
  rw [hg] at h
  exact h

theorem q2_row (F2 : Nat) (c : Ctx) (u : String → Nat) (hu : ∀ s, c.lookupVar s = (u s : ℂ))
    (hrb : c.recBase = u "top") :
    SourceRow mrow gDefs (F2 + 2) (cQ2 c u) (u "dim")
      (HoareQftMeasureLowering.command (u "dim") (u "expBase" + u "mx") (u "my") (u "gradBase")
        (u "gradBits") (q2B u)) := by
  have h := QftMeasureFramed.gqft_source_row F2 (v2 u) (cQ2 c u) (cQ2_row c u hu hrb)
  have hg : v2 u "gradBase" = u "gradBase" := by simp [v2]
  rw [hg] at h
  exact h

/-- the top's output state from the clean register -/
theorem top_output (u : String → Nat) (N : TopNum u) (CA : BaseCom (u "dim")) :
    c_eval (topCmd u CA) (outerOf (u "dim") (fun _ ↦ false) (fun _ ↦ false)) =
      ρ6 u CA (MzOutcomes.mzChain (u "dim") (u "accBase" + 1) 3 (mzB u) (u "f" + 1))
        (SemanticProof.gpCom (u "dim") (u "gradBase") (u "gradBits"))
        (HoareQftMeasureLowering.command (u "dim") (u "expBase") (u "mx") (u "gradBase")
          (u "gradBits") (q1B u))
        (HoareQftMeasureLowering.command (u "dim") (u "expBase" + u "mx") (u "my") (u "gradBase")
          (u "gradBits") (q2B u)) := by
  have hE : u "expBase" + u "m" ≤ u "dim" := by
    have := N.expDlog; have := N.dlogAcc; have := N.accRes; have := res_top u N
    have := N.topDim; omega
  unfold topCmd ρ6
  simp only [c_eval_useq]
  rw [hloop u hE]

end FormalRV.Audit.Gidney2025.TopFramed
