import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LaneTopReq
import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LaneTopStart
import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LaneApproxLower
import FormalRV.Audit.Gidney2025.Semantic.Compilation.TopSemantic
import FormalRV.Audit.Gidney2025.Semantic.Composition.TopRecoverRow

/-!
# The lane program's top

The parsed lane program `gidney2025lanes` is Gidney2025's top program with the call
`gApproxModexpL(top)` (`lProgC_eq`). It lowers to Gidney2025's top command around the lane
approximate modexp's lowering (`top_lowerL`), whose state after the Hadamards is Gidney2025's
start invariant (`start_atL`). So Gidney2025's top theorems, stated at any approximate modexp with
that invariant, hold for the lane program: the row as a semantic contract with any `outcomes`
column (`top_semanticL`), and the recoverable outcome column as the bound on the record
distribution (`rec_top_outcomes_iffL`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000

namespace FormalRV.Audit.Gidney2025Fixed.Lanes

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

prog_def lProgC from "FormalRV/Audit/Gidney2025Fixed/Gidney2025FixedLanes.prog"

/-- the parsed lane program is Gidney2025's top program with the lane approximate modexp -/
theorem lProgC_eq : lProgC = progWith "gApproxModexpL" := rfl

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
  (hr : SProp'.holds gDefs (topFuel F u) c trowL.requires)
include hu hrb ht hb hTab hPmA hPm1A hT hv hr

/-- the lane approximate modexp at the top's call, under the lane top requirement -/
theorem approx_atL (G : Nat) :
    SProp'.holds gDefs (aFuel (F + 1) (uA u)) (cA c u) arowL.requires ∧
    (elabAt lGadgets aenv (G + 71) env (.call "gApproxModexpL" [.var "top"] .idM)).toBaseCom
      aenv (u "dim") env 0 = some (aCmdL T (uA u) aenv tb) ∧
    SourceRow arowL gDefs (aFuel (F + 1) (uA u)) (cA c u) (u "dim") (aCmdL T (uA u) aenv tb) := by
  have hra := top_req_approxL (topFuel F u) (by have := topFuel_three F u; omega) c u hu hr
  have h := approx_call_rowL (F + 1) (cA c u) T (uA u) aenv env tb (cA_values c u hu) hTab ht hb
    hPmA hPm1A hra hT (fun s hs ↦ by rw [hv, uA_ne u s hs]) G (.var "top") (by rw [hv, uA_cb])
  exact ⟨hra, h.1, h.2⟩

/-- the start invariant after the Hadamards and the lane approximate modexp -/
theorem start_atL : StartInv T u (aCmdL T (uA u) aenv tb) := by
  have N := top_num _ c u hu (top_req_ofL _ (by have := topFuel_three F u; omega) c u hu hr)
  obtain ⟨hra, -, hrowA⟩ := approx_atL F c T u aenv env tb hu hrb ht hb hTab hPmA hPm1A hT hv hr 0
  exact start_invL (F + 1) c T u hu hTab N _ hra hrowA

/-- ★★ the parsed lane program lowers to Gidney2025's top command around the lane approximate
modexp -/
theorem top_lowerL (G : Nat) :
    (elabAt lGadgets aenv (G + 73) env lProgC).toBaseCom aenv (u "dim") env 0 =
      some (topCmd u (aCmdL T (uA u) aenv tb)) := by
  have N := top_num _ c u hu (top_req_ofL _ (by have := topFuel_three F u; omega) c u hu hr)
  rw [lProgC_eq]
  exact top_lower_in lGadgets "gApproxModexpL" (G + 1) u aenv env hv N _
    (fun fuel env' b hb ↦ lane_g25_elab aenv fuel env' b (fun n hn ↦ by
      have h := hb n hn
      simp only [topCallees, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl <;> decide))
    (approx_atL F c T u aenv env tb hu hrb ht hb hTab hPmA hPm1A hT hv hr G).2.1

/-- ★★★ **the lane program's top row, with any `outcomes` column, as a semantic contract** at its
lowered program: Gidney2025's top row's `assumes` and `ensures`, and the column where it holds
at the output from `|0⟩`, under trace preservation of the lowered program -/
theorem top_semanticL (O : Outcomes)
    (hO : specOutcomes { trow with outcomes := O } gDefs (topFuel F u) c (u "dim")
      (c_eval (topCmd u (aCmdL T (uA u) aenv tb))
        (outerOf (u "dim") (fun _ ↦ false) (fun _ ↦ false))))
    (htp : TracePres (topCmd u (aCmdL T (uA u) aenv tb))) :
    SemanticAt { trow with outcomes := O } gDefs (topFuel F u) c (u "dim")
      (topCmd u (aCmdL T (uA u) aenv tb)) :=
  Compilation.top_semantic_of_outcomes_at F c T u hu hrb _
    (start_atL F c T u aenv env tb hu hrb ht hb hTab hPmA hPm1A hT hv hr)
    (top_req_ofL _ (by have := topFuel_three F u; omega) c u hu hr) O hO htp

/-- ★★★ the recoverable outcome column at the lane program's output from `|0⟩` is the bound
`b ≤ progMassOn (recoverable)` on the record distribution -/
theorem rec_top_outcomes_iffL (A r₀ : Nat) (b : SExpr) (bv : ℝ)
    (hbv : (SExpr.evalF gDefs (topFuel F u) c b).re = bv) :
    specOutcomes (trowRec A r₀ b) gDefs (topFuel F u) c (u "dim")
        (c_eval (topCmd u (aCmdL T (uA u) aenv tb))
          (outerOf (u "dim") (fun _ ↦ false) (fun _ ↦ false))) ↔
      bv ≤ progMassOn (wordEv (recEv A r₀ u) u) T u :=
  rec_top_outcomes_iff_of F c T u hu hrb _
    (start_atL F c T u aenv env tb hu hrb ht hb hTab hPmA hPm1A hT hv hr)
    (top_req_ofL _ (by have := topFuel_three F u; omega) c u hu hr) A r₀ b bv hbv

end top

#verify_clean approx_atL
#verify_clean start_atL
#verify_clean top_lowerL
#verify_clean top_semanticL
#verify_clean rec_top_outcomes_iffL

end FormalRV.Audit.Gidney2025Fixed.Lanes
