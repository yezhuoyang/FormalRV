import FormalRV.Audit.Gidney2025.Semantic.Composition.Top.TopLower2

/-!
# Top row of `gidney2025`: the callees' contexts

This module starts the top row `gidney2025` from its callees' parsed rows. It defines the callees'
contexts `cM` (the measured accumulator), `cP` (the gradient preparation) and `cQ1`, `cQ2` (the two
readouts) and checks their values (`cM_values`, `cP_vals`, `cQ1_row`, `cQ2_row`).

## Results of the top row

* `top_lowering`: the parsed program lowers to `topCmd`.
* `top_row`: the framed `gidney2025` row (`assumes |0⟩`, `ensures` both rails zero) holds at it.
* `top_outcomes_iff`: its parsed `outcomes` event, on the actual output, is the bound
  `1/8 ≤ Σ_M [goodM M] · topDist M` on the explicit record distribution `topDist`.
* `top_outcomes_of_assumption2` (`TopRow4`): that bound, hence the `outcomes` column, under the paper's
  Assumption 2 on the instance's ideal masked state (`TopAssumption2.Assumption2`; the paper does not
  prove it, and this audit carries it as an explicit hypothesis: it is not a clause of the program) and
  the instance's numeric margin `SuccessMargin`. The readout gap of theorem T7 of finding S2 is no
  hypothesis: `TopReadoutGap.readoutGap_of_top` proves it from the parsed `requires`.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000

namespace FormalRV.Audit.Gidney2025.TopFramed

open scoped BigOperators ComplexOrder Classical
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf)
open FormalRV.QParam (elabAt)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open ResourceProof (gDefs gGadgets)
open HoareMzFramedRow (mzRow)
open QftMeasureFramed (mrow)
open ApproxFramed (arow aFuel aCmd)
open FormalRV.Shor.EkeraHastad.EkeraHastad (EHGoodPair)
open FormalRV.Shor.EkeraHastad.EkeraEndToEnd (ehProb)

/-! ### The callees' contexts -/

/-- the measured accumulator's context -/
def cM (c : Ctx) (u : String → Nat) : Ctx :=
  (((c.withVar "W" ((u "f" + 1 : Nat) : ℂ)).withVar "base" ((u "accBase" + 1 : Nat) : ℂ)).withVar
    "stride" ((3 : Nat) : ℂ)).withVar "cb" ((mzB u : Nat) : ℂ)

/-- the gradient preparation's context -/
def cP (c : Ctx) (u : String → Nat) : Ctx := c.withVar "g" ((u "gradBits" : Nat) : ℂ)

/-- the readouts' contexts -/
def cQ1 (c : Ctx) (u : String → Nat) : Ctx :=
  (((c.withVar "base" ((u "expBase" : Nat) : ℂ)).withVar "w" ((u "mx" : Nat) : ℂ)).withVar "g"
    ((u "gradBits" : Nat) : ℂ)).withVar "cb" ((q1B u : Nat) : ℂ)
def cQ2 (c : Ctx) (u : String → Nat) : Ctx :=
  (((c.withVar "base" ((u "expBase" + u "mx" : Nat) : ℂ)).withVar "w" ((u "my" : Nat) : ℂ)).withVar
    "g" ((u "gradBits" : Nat) : ℂ)).withVar "cb" ((q2B u : Nat) : ℂ)

section ctx
variable (c : Ctx) (u : String → Nat) (hu : ∀ s, c.lookupVar s = (u s : ℂ))
include hu

theorem cM_values : HoareMzFramedRow.Values (cM c u) (vM u) := by
  intro name hn
  simp only [HoareReadoutContracts.names, List.mem_cons, List.mem_nil_iff, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl <;>
    simp [cM, vM, FormalRV.QParamSpec.QParamSpec.CtxCongr.lookupVar_withVar, hu]

theorem cP_vals :
    GradientPrepFramed.Vals (u "dim") (u "gradBase") (u "gradBits") (cP c u) :=
  ⟨by simp [cP, FormalRV.QParamSpec.QParamSpec.CtxCongr.lookupVar_withVar, hu],
    by simp [cP, FormalRV.QParamSpec.QParamSpec.CtxCongr.lookupVar_withVar],
    by simp [cP, FormalRV.QParamSpec.QParamSpec.CtxCongr.lookupVar_withVar, hu]⟩

theorem cQ1_row (hrb : c.recBase = u "top") : HoareQftMeasureValues.RowCtx (v1 u) (cQ1 c u) := by
  refine ⟨fun name hn ↦ ?_, by simp [cQ1, Ctx.withVar, v1]; exact hrb⟩
  simp only [HoareQftMeasureValues.names, List.mem_cons, List.mem_nil_iff, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [cQ1, v1, FormalRV.QParamSpec.QParamSpec.CtxCongr.lookupVar_withVar, hu]

theorem cQ2_row (hrb : c.recBase = u "top") : HoareQftMeasureValues.RowCtx (v2 u) (cQ2 c u) := by
  refine ⟨fun name hn ↦ ?_, by simp [cQ2, Ctx.withVar, v2]; exact hrb⟩
  simp only [HoareQftMeasureValues.names, List.mem_cons, List.mem_nil_iff, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [cQ2, v2, FormalRV.QParamSpec.QParamSpec.CtxCongr.lookupVar_withVar, hu]

end ctx

end FormalRV.Audit.Gidney2025.TopFramed
