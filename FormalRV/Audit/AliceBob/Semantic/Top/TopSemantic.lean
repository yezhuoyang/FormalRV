import FormalRV.Audit.AliceBob.Semantic.Top.TopStart
import FormalRV.Audit.AliceBob.Semantic.Top.TopContract
import FormalRV.Audit.AliceBob.Semantic.Top.TopProgram
import FormalRV.Audit.AliceBob.Semantic.Bindings.Source
import FormalRV.Audit.AliceBob.Semantic.Approx.Lower
import FormalRV.Audit.AliceBob.Semantic.Success.SuccessMass

/-!
# The row `alicebob` at its lowered program

This module proves the top row of `AliceBob.prog` (`abtrow`) at the program's lowering. It follows
Gidney2025's `Composition/Top/TopRow3`, `TopRow4` and `Compilation/TopSemantic`, with the call
`abApproxModexp(top)` and its lowered body `abACmd` in place of `gApproxModexp(top)` and `aCmd`. The
approximate modexp enters through the row of its call (`Approx.ab_approx_call_row`): in this
program's gadget table the call `abApproxModexp(cb)` lowers to `abACmd`, at which the parsed row
`Approx.abarow` holds.

Under the top `requires`:

* `ab_approx_at`: the approximate modexp's `requires`, lowering and row at the top's call.
* `ab_start_at`: Gidney2025's start invariant after the Hadamards and `abACmd`.
* `ab_top_lower`: the parsed program `abProgC` lowers, in `abGadgets`, to Gidney2025's top command
  around `abACmd`.
* `ab_top_semantic_of_outcomes`: the row with any `outcomes` column as a semantic contract, where
  the column holds at the output from `|0⟩`, under trace preservation of the lowered program.
* `ab_top_outcomes_iff`: the row's own `outcomes` column at that output is the bound
  `1/8 ≤ progMass T u` on the program's good-pair mass.
* `ab_top_semantic`: the row as a semantic contract, under that bound and trace preservation.
* `ab_top_semantic_of_assumption2`: the row as a semantic contract, under the paper's Assumption 2
  (`Assumption2 u`), the instance's margin (`SuccessMargin u`) and trace preservation; the bound
  `1/8 ≤ progMass T u` is `Success.ab_progMass_ge_eighth`.

`ab_top_lower` and `ab_top_semantic_of_assumption2` together are the audit's top semantic statement:
the parsed program lowers to a command at which its row holds. The top `requires`, Assumption 2, the
margin and trace preservation of the lowered program are hypotheses.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000

namespace FormalRV.Audit.AliceBob.Semantic.Top

open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.TopFramed
open HoareDlogTables (Tables)
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Descent.Passes (TracePres)
open CxGenvCongr (callNames)
open ResourceProof (gDefs)
open ApproxFramed (aFuel)
open FormalRV.Audit.AliceBob.Semantic (abGadgets g25Names ab_g25_elab)
open FormalRV.Audit.AliceBob.Semantic.Approx (abACmd abarow ab_approx_call_row)
open FormalRV.Audit.AliceBob.Semantic.Success (ab_top_num ab_analytic_top ab_progMass_ge_eighth)

/-! ### The approximate modexp at the top's call -/

section call
variable (F : Nat) (c : Ctx) (T : Tables) (u : String → Nat) (aenv : ArrEnv) (env : VarEnv)
  (tb : Nat → Nat)
  (hu : ∀ s, c.lookupVar s = (u s : ℂ))
  (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
  (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (hTab : T.At c)
  (hPmA : ∀ n, c.lookupArr "Pmod" n = (arrAt aenv "Pmod" n : ℂ))
  (hPm1A : ∀ n, c.lookupArr "Pm1" n = (arrAt aenv "Pm1" n : ℂ))
  (hT : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
  (hv : ∀ s, (GExpr.var s).eval env aenv = u s)
  (hr : SProp'.holds gDefs (topFuel F u) c abtrow.requires)
include hu ht hb hTab hPmA hPm1A hT hv hr

/-- the approximate modexp at the top's call, under the top requirement -/
theorem ab_approx_at (G : Nat) :
    SProp'.holds gDefs (aFuel (F + 1) (uA u)) (cA c u) abarow.requires ∧
    (elabAt abGadgets aenv (G + 70) env (.call "abApproxModexp" [.var "top"] .idM)).toBaseCom
      aenv (u "dim") env 0 = some (abACmd T (uA u) aenv tb) ∧
    SourceRow abarow gDefs (aFuel (F + 1) (uA u)) (cA c u) (u "dim")
      (abACmd T (uA u) aenv tb) := by
  have hra := ab_top_req_approx (topFuel F u) (by have := topFuel_three F u; omega) c u hu hr
  have h := ab_approx_call_row (F + 1) (cA c u) T (uA u) aenv env tb (cA_values c u hu) hTab ht hb
    hPmA hPm1A hra hT (fun s hs ↦ by rw [hv, uA_ne u s hs]) (G + 3) (.var "top")
    (by rw [hv, uA_cb])
  exact ⟨hra, h.1, h.2⟩

/-- the start invariant after the Hadamards and the approximate modexp -/
theorem ab_start_at : StartInv T u (abACmd T (uA u) aenv tb) := by
  have N := ab_top_num _ c u hu hr
  have X := ab_top_trunc _ c u hu hr (by have := topFuel_three F u; omega)
  obtain ⟨hra, -, hrowA⟩ := ab_approx_at F c T u aenv env tb hu ht hb hTab hPmA hPm1A hT hv hr 0
  exact ab_start_inv (F + 1) c T u hu hTab N X _ hra hrowA

/-- the parsed program lowers to Gidney2025's top command around the approximate modexp -/
theorem ab_top_lower (G : Nat) :
    (elabAt abGadgets aenv (G + 72) env abProgC).toBaseCom aenv (u "dim") env 0 =
      some (topCmd u (abACmd T (uA u) aenv tb)) := by
  have N := ab_top_num _ c u hu hr
  rw [abProgC_eq]
  exact top_lower_in abGadgets "abApproxModexp" G u aenv env hv N _
    (fun fuel env' b hb' ↦ ab_g25_elab aenv fuel env' b (fun n hn ↦ by
      have h := hb' n hn
      simp only [topCallees, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl <;> decide))
    (ab_approx_at F c T u aenv env tb hu ht hb hTab hPmA hPm1A hT hv hr G).2.1

end call

/-! ### The row -/

section row
variable (F : Nat) (c : Ctx) (T : Tables) (u : String → Nat) (aenv : ArrEnv) (env : VarEnv)
  (tb : Nat → Nat)
  (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hrb : c.recBase = u "top")
  (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
  (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (hTab : T.At c)
  (hPmA : ∀ n, c.lookupArr "Pmod" n = (arrAt aenv "Pmod" n : ℂ))
  (hPm1A : ∀ n, c.lookupArr "Pm1" n = (arrAt aenv "Pm1" n : ℂ))
  (hT : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
  (hv : ∀ s, (GExpr.var s).eval env aenv = u s)
  (hr : SProp'.holds gDefs (topFuel F u) c abtrow.requires)
include hu hrb ht hb hTab hPmA hPm1A hT hv hr

/-- **The `alicebob` row with any `outcomes` column as a semantic contract** at the lowered
program: its `assumes` and `ensures` are the parsed row's, and the column holds at the program's
output from `|0⟩` (`hO`), under trace preservation of the lowered program. -/
theorem ab_top_semantic_of_outcomes (O : Outcomes)
    (hO : specOutcomes { abtrow with outcomes := O } gDefs (topFuel F u) c (u "dim")
      (c_eval (topCmd u (abACmd T (uA u) aenv tb))
        (outerOf (u "dim") (fun _ ↦ false) (fun _ ↦ false))))
    (htp : TracePres (topCmd u (abACmd T (uA u) aenv tb))) :
    SemanticAt { abtrow with outcomes := O } gDefs (topFuel F u) c (u "dim")
      (topCmd u (abACmd T (uA u) aenv tb)) :=
  ab_top_semantic_of_outcomes_at F c T u hu hrb _
    (ab_start_at F c T u aenv env tb hu ht hb hTab hPmA hPm1A hT hv hr) hr O hO htp

/-- the parsed `outcomes` column at the program's output from `|0⟩` is the bound
`1/8 ≤ Σ_M [goodM M] · topDist M` on the explicit record distribution -/
theorem ab_top_outcomes_iff :
    specOutcomes abtrow gDefs (topFuel F u) c (u "dim")
        (c_eval (topCmd u (abACmd T (uA u) aenv tb))
          (outerOf (u "dim") (fun _ ↦ false) (fun _ ↦ false))) ↔
      (1 / 8 : ℝ) ≤ progMass T u := by
  have N := ab_top_num _ c u hu hr
  have I2 := ab_start_at F c T u aenv env tb hu ht hb hTab hPmA hPm1A hT hv hr
  obtain ⟨F3, hF3⟩ : ∃ F3, topFuel F u = F3 + 3 :=
    ⟨topFuel F u - 3, by have := topFuel_three F u; omega⟩
  have hm := (ab_analytic_top _ c u hu hr).1
  rw [top_output u N (abACmd T (uA u) aenv tb), hF3]
  exact ab_outcome_iff_of c T u hu N _ _ _ _ _ 0 (cM c u) (cM_values c u hu)
    (mz_block 0 c u hu) 0 (cP c u) (cP_vals c u hu)
    (GradientPrepFramed.block 0 (u "dim") (u "gradBase") (u "gradBits") (cP c u) (cP_vals c u hu))
    0 (cQ1 c u) (cQ1_row c u hu hrb) (q1_row 0 c u hu hrb)
    0 (cQ2 c u) (cQ2_row c u hu hrb) (q2_row 0 c u hu hrb) I2 F3 hrb hm

/-- **The `alicebob` row as a semantic contract** at the lowered program, under the bound
`1/8 ≤ progMass T u` on the program's good-pair mass and trace preservation of the lowered
program. -/
theorem ab_top_semantic (hmass : (1 / 8 : ℝ) ≤ progMass T u)
    (htp : TracePres (topCmd u (abACmd T (uA u) aenv tb))) :
    SemanticAt abtrow gDefs (topFuel F u) c (u "dim") (topCmd u (abACmd T (uA u) aenv tb)) :=
  ab_top_semantic_of_outcomes F c T u aenv env tb hu hrb ht hb hTab hPmA hPm1A hT hv hr
    abtrow.outcomes
    ((ab_top_outcomes_iff F c T u aenv env tb hu hrb ht hb hTab hPmA hPm1A hT hv hr).mpr hmass) htp

/-- **The `alicebob` row as a semantic contract** at the lowered program, under the paper's
Assumption 2 (`Assumption2 u`), the instance's margin (`SuccessMargin u`) and trace preservation
of the lowered program. -/
theorem ab_top_semantic_of_assumption2 (hA2 : Assumption2 u) (hmargin : SuccessMargin u)
    (htp : TracePres (topCmd u (abACmd T (uA u) aenv tb))) :
    SemanticAt abtrow gDefs (topFuel F u) c (u "dim") (topCmd u (abACmd T (uA u) aenv tb)) :=
  ab_top_semantic F c T u aenv env tb hu hrb ht hb hTab hPmA hPm1A hT hv hr
    (ab_progMass_ge_eighth F c T u hu hrb hTab hr hA2 hmargin) htp

end row

#verify_clean ab_approx_at
#verify_clean ab_start_at
#verify_clean ab_top_lower
#verify_clean ab_top_semantic_of_outcomes
#verify_clean ab_top_outcomes_iff
#verify_clean ab_top_semantic
#verify_clean ab_top_semantic_of_assumption2

end FormalRV.Audit.AliceBob.Semantic.Top
