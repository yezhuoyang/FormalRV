import FormalRV.Compile.Lowering.Scoped.Placed.PlacedAllocation
import FormalRV.Compile.Lowering.Scoped.ScopedSurgeryLowering

/-!
# Exact surgery parent count from placed reservations

This module counts surgery parents exactly from separated placed reservations. Imported parents need not
precede the outer offset: disjointness of their actual bands supplies alias reflection. `Coherent` states that
logical-ancilla factors of a target at the same patch carry the same allocation depth, `coherent` derives it
from a separated ledger, `exact` gives the exact parent count, and `placed` and `parents` apply it to a
lowered surgery result (`ScopedSurgeryLowering.Result`).
-/

namespace FormalRV.Compile.PlacedParentCount

open FormalRV.QParamQEC.Syntax (LFactor LTarget)
open TranslationValidation (Environment)
open FormalRV.QEC.Parametric (IdxExpr)
open ScopedAllocationContext (State)

variable {state : State}

def Coherent (env : Environment) (target : LTarget) : Prop :=
  ∀ f ∈ target, ∀ g ∈ target, f.lfam = "LogicalAncilla" → g.lfam = "LogicalAncilla" →
    env.eval f.patch = env.eval g.patch → f.boundDepth = g.boundDepth

theorem coherent (env : Environment) (ledger : List OriginAllocationLedger.Reservation)
    (ports : List ScopedPortRelocation.Export)
    (covered : OriginAllocationLedger.Covers env ledger ports)
    (separated : PlacedAllocation.Separated env ledger) (target : LTarget)
    (origins : ∀ f ∈ target, f.lfam = "LogicalAncilla" →
      ∃ source, (⟨.prepared source f.patch, f.boundDepth⟩ : ScopedPortRelocation.Export) ∈ ports) :
    Coherent env target := by
  intro f hf g hg logical other same
  exact OriginAllocationLedger.regions env (f.boundDepth + g.boundDepth) ledger ports covered
    (fun a ha b hb different _ ↦ separated a ha b hb different) target origins
    f hf g hg logical other (by omega) same

theorem keys (consistent : Coherent env target) (f : LFactor) (hf : f ∈ target)
    (g : LFactor) (hg : g ∈ target) :
    ScopedParentCount.key env f = ScopedParentCount.key env g ↔
      ParentCount.key env f = ParentCount.key env g := by
  by_cases same : f.lfam = g.lfam
  · by_cases logical : f.lfam = "LogicalAncilla"
    · have other := same.symm.trans logical
      have depth := consistent f hf g hg logical other
      simp only [ScopedParentCount.key, ScopedParentCount.origin, logical, other, ↓reduceIte,
        Prod.mk.injEq, true_and, ParentCount.key]
      exact ⟨And.right, fun h ↦ ⟨depth h, h⟩⟩
    · simp [ScopedParentCount.key, ScopedParentCount.origin, ParentCount.key, ← same, logical]
  · have distinct : ScopedParentCount.key env f ≠ ScopedParentCount.key env g := by
      intro equal
      exact same (congrArg (fun key ↦ key.1.1) equal)
    simp [distinct, ParentCount.key, same]

theorem exact (env : Environment) (target : LTarget) (consistent : Coherent env target) :
    env.eval (ScopedParentCount.count [] target) =
      (TranslationValidation.parents env target).length := by
  have counted := LogicalRelocation.count_transport env id target
    (keys consistent) [] target (by simp) (by simp)
  simpa only [List.map_id, ParentCount.exact_count] using! counted

variable {code : FormalRV.QParamQEC.Syntax.CodeBlock}

theorem placed (result : ScopedSurgeryLowering.Result code dataFamily start state.ports source)
    (env : Environment) (base : IdxExpr) (above : Nat)
    (covered : OriginAllocationLedger.Covers env state.ledger state.ports)
    (separated : PlacedAllocation.Separated env (state.ledger.map
      (OriginAllocationLedger.move base above))) (data : dataFamily ≠ "LogicalAncilla") :
    Coherent env (LogicalRelocation.target base above result.factors) := by
  have operands := result.operands base above
  exact coherent env (state.ledger.map (OriginAllocationLedger.move base above))
    (state.ports.map (ScopedPortRelocation.move base above))
    (OriginAllocationLedger.covers_move env base above state.ledger state.ports covered) separated _
    (ScopedPortRelocation.list_origins code dataFamily start _ source _ data operands)

theorem parents (result : ScopedSurgeryLowering.Result code dataFamily start state.ports source)
    (env : Environment) (base : IdxExpr) (above : Nat)
    (ready : PlacedAllocation.Ready env base above state) (data : dataFamily ≠ "LogicalAncilla") :
    env.eval (ScopedParentCount.count [] result.factors) =
      (TranslationValidation.parents env
        (LogicalRelocation.target base above result.factors)).length :=
  (LogicalRelocation.scoped_count env base above result.factors).symm.trans
    (exact env _ (placed result env base above ready.covered ready.separated data))

#verify_clean coherent
#verify_clean keys
#verify_clean exact
#verify_clean placed
#verify_clean parents

end FormalRV.Compile.PlacedParentCount
