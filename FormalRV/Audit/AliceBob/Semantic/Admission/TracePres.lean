import FormalRV.Audit.AliceBob.Semantic.Admission.Top
import FormalRV.Audit.AliceBob.Semantic.Admission.Executes
import FormalRV.Audit.AliceBob.Semantic.Top.TopSemantic

/-!
# The lowered program `alicebob` preserves trace, and the row without that hypothesis

`Top/TopSemantic.ab_top_semantic_of_assumption2` states the row `abtrow` at the lowered program
`topCmd u (abACmd T (uA u) aenv tb)` under trace preservation of that command. This module proves
the trace preservation from the row's `requires`, the way Gidney2025's
`Compilation/ArtifactMeetsSpec.source_semantic_in` and `Compilation/EndToEnd` do for its program:
from the admission of the source.

* `ab_source_executes`: at every parameter point meeting the `requires`, the parsed program
  `abProgC` executes in the gadget table `abGadgets` to a trace-preserving command. The program
  body is admitted (`Top.ab_main_admitCall_of_requires`, with the data width `recTop`), so it
  executes (`Executes.source_executes`) and the command preserves trace
  (`GroundChannel.source_tracePres`).
* `ab_tracePres`: that command is the lowered program (`TopSemantic.ab_top_lower`), which therefore
  preserves trace.
* `ab_top_semantic_e2e`: the row `abtrow` as a semantic contract at the lowered program, under the
  row's `requires`, the paper's Assumption 2 and the instance's margin.

The admission concerns the source and its lowering only; nothing here reads a compiled artifact.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000

namespace FormalRV.Audit.AliceBob.Semantic.Admission

open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.TopFramed
open HoareDlogTables (Tables)
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Descent.Passes (TracePres GAt gadgetsOK_of_b)
open ResourceProof (gDefs)
open FormalRV.Audit.AliceBob.Semantic (abGadgets)
open FormalRV.Audit.AliceBob.Semantic.Approx (abACmd)
open FormalRV.Audit.AliceBob.Semantic.Success (ab_top_num)
open FormalRV.Audit.AliceBob.Semantic.Top

/-- **The source program executes to a trace-preserving command**, at every parameter point
meeting the row's `requires`: its body is admitted with the data width `recTop ≤ dim`. -/
theorem ab_source_executes (FL : Nat) (c : Ctx) (u : String → Nat) (aenv : ArrEnv) (env : VarEnv)
    (hu : ∀ s, c.lookupVar s = (u s : ℂ))
    (hv : ∀ s, (GExpr.var s).eval env aenv = u s)
    (hr : SProp'.holds gDefs FL c abtrow.requires) :
    ∃ C : BaseCom (u "dim"), GAt abGadgets aenv (u "dim") env 0 abProgC C ∧ TracePres C :=
  source_executes (u "recTop") (ab_top_num FL c u hu hr).recDim (gadgetsOK_of_b ab_gadgets_ok)
    ab_lib_dicts 12 env abProgC ab_shift_free.1
    (ab_main_admitCall_of_requires (u "recTop") aenv FL c u hu hr env hv le_rfl) ab_program_dict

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

include hu ht hb hTab hPmA hPm1A hT hv hr in
/-- **The lowered program preserves trace**, at every parameter point meeting the row's
`requires`: the source executes to a trace-preserving command (`ab_source_executes`), and that
command is the lowered program (`ab_top_lower`). -/
theorem ab_tracePres : TracePres (topCmd u (abACmd T (uA u) aenv tb)) := by
  obtain ⟨Cs, ⟨f, hf⟩, htp⟩ := ab_source_executes (topFuel F u) c u aenv env hu hv hr
  have e : Cs = topCmd u (abACmd T (uA u) aenv tb) :=
    Option.some.inj ((hf (f + 72) (by omega) env).symm.trans
      (ab_top_lower F c T u aenv env tb hu ht hb hTab hPmA hPm1A hT hv hr f))
  exact e ▸ htp

include hu hrb ht hb hTab hPmA hPm1A hT hv hr in
/-- **The `alicebob` row as a semantic contract** at the lowered program, under the row's
`requires`, the paper's Assumption 2 (`Assumption2 u`) and the instance's margin
(`SuccessMargin u`). Trace preservation of the lowered program is `ab_tracePres`. -/
theorem ab_top_semantic_e2e (hA2 : Assumption2 u) (hmargin : SuccessMargin u) :
    SemanticAt abtrow gDefs (topFuel F u) c (u "dim") (topCmd u (abACmd T (uA u) aenv tb)) :=
  ab_top_semantic_of_assumption2 F c T u aenv env tb hu hrb ht hb hTab hPmA hPm1A hT hv hr hA2
    hmargin (ab_tracePres F c T u aenv env tb hu ht hb hTab hPmA hPm1A hT hv hr)

end row

#verify_clean ab_source_executes
#verify_clean ab_tracePres
#verify_clean ab_top_semantic_e2e

end FormalRV.Audit.AliceBob.Semantic.Admission
