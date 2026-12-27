import FormalRV.Audit.SharedGadgets.Semantic.Readout.Outcomes.HoareRecoverEvent
import FormalRV.Descent.Passes.Budget.BitReadoutBudget
import FormalRV.Descent.Passes.Noise.LocatedAdmit
import FormalRV.Examples.Lookup.SegCohLowering
import FormalRV.QParamSpecPPM.Surface.NoiseSurface
import FormalRV.Shor.EkeraHastad.SourceEvent

/-!
# `GE2021.qppm` meets its own printed specification, on a machine with located logical errors: the part that reads no program

The declarations of `FormalRV.Audit.GidneyEkera2021.Semantic.Compilation.PrintedSpec` that read no program:
`countS`, `countA`, `count_agree`. Zhou2025 use them.
`FormalRV.Audit.GidneyEkera2021.Semantic.Compilation.PrintedSpec` keeps the rows that read `GE2021.prog`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.GidneyEkera2021.Compilation

open FormalRV.Shor.Program.GateLang FormalRV.QParam FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Descent.Passes.CliffordT (ctPolicy ctEps ctDepthEps ctEps_le_depth ctDepthL ctDepthT)
open FormalRV.Shor.EkeraHastad.SourceEvent (nonzeroGoodPairTest)

/-! ## The printed specification -/

/-- The context names the program's count expressions agree on: every name but `dim`. -/
def countS : List String := ["dim"]

/-- The tables the count expressions read. -/
def countA : List String := ["T", "Tbar"]

/-- The context the program's counts are read in agrees with the program's environment. -/
theorem count_agree (env : VarEnv) (aenv : ArrEnv) (c : Ctx) (v : String → Nat) (T tb : Nat → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env aenv = v name)
    (hTT : ∀ row, arrAt aenv "T" row = T row)
    (hTB : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
    (hT : ∀ row, c.lookupArr "T" row = (T row : ℂ))
    (hB : ∀ row, c.lookupArr "Tbar" row = (tb row : ℂ)) :
    AgreeOff countS countA env aenv c := by
  refine ⟨fun s hs ↦ ?_, fun nm hn j ↦ ?_⟩
  · have : s ≠ "dim" := by simpa [countS] using! hs
    rw [hv s, hargs s this]
  · simp only [countA, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
      beq_iff_eq] at hn
    rcases hn with rfl | rfl
    · rw [hT, ← hTT]; rfl
    · rw [hB]; simp [nexpr_eval, hTB]

end FormalRV.Audit.GidneyEkera2021.Compilation
