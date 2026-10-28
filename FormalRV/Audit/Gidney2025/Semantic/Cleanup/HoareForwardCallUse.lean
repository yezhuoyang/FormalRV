import FormalRV.Audit.Gidney2025.Semantic.Cleanup.HoareForwardSource
import FormalRV.QParamSpec.Hoare.LoweringEnv

/-!
# Forward-propagation calls and recursive source coverage

This module proves recursive source coverage and the actual forward-propagation branch applications.
`recursive_source_coverage` shows that every child in the core rows `coreRows` has both state columns and
resolves with the right arity. `prop_step_contract` shows that both branches of the actual loop body
`propStep` consume a proved placed source contract, the parent width at a placement supplying the child's
admission for every executed iteration, and `forward_calls_contract` reads the propagation's placed row at
every placement the forward caller `forwardCalls` can take. These assertions retain the current input
state as a premise; coverage is not an outcome proof.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.Gidney2025.HoareForwardCallUse

open FormalRV.Framework FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.Hoare
open ResourceProof (gDefs gGadgets)
open HoareForwardSource
open FormalRV.Audit.Gidney2025.PlacedWords (base_value dim_value)
open FormalRV.Arithmetic (shiftGate)
open FormalRV.Examples.MeasAdder (fpCell)

def coreRows : List SpecBlock := [gidneyFirstRow, gidneyInteriorRow, gidneyLastRow,
  finalCxCascadeRow, gidneyForwardPropRow, gidneyForwardRow]

/-- Restrict the actual environment to gadgets with one of these source rows. -/
def coreGadgets : GadgetEnv :=
  gGadgets.filter (fun d ↦ coreRows.any (fun row ↦ row.unit == d.name))

/-- Every child in this core has both state columns and resolves with the right arity. -/
theorem recursive_source_coverage : ∀ row ∈ coreRows,
    row.assumes.isSome = true ∧ row.ensures.isSome = true ∧
      ∃ d, GadgetEnv.find gGadgets row.unit = some d ∧
        d.body.callsWellFormed coreGadgets = true := by
  intro row hr
  simp only [coreRows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨rfl, rfl, _, rfl, rfl⟩

def propStep : Circ :=
  match GadgetEnv.find gGadgets "gidneyForwardProp" with
  | some d => match d.body with
    | .forRange _ _ _ step => step
    | _ => .skip
  | none => .skip

theorem prop_step_source : propStep = .ite (.nonzero (.var "i"))
    (.call "gidneyInterior" [.var "i"] .idM) (.call "gidneyFirst" [] .idM) := rfl

def callContext (c : Ctx) (dim m k : Nat) : Ctx :=
  { c with vars := [("dim", (dim : ℂ)), ("nSeg", (m : ℂ)), ("i", (k : ℂ))] ++ c.vars }

/-- Both branches of the actual loop body consume a proved placed source contract. The parent
width at a placement `off` supplies the child's admission there for every executed iteration. -/
theorem prop_step_contract (F dim m off : Nat) (c : Ctx) (hd : off + 3*m+2 ≤ dim)
    (k : Nat) (hk : k < m) :
    ∃ row ∈ coreRows, ∃ C : Nat → BaseCom dim,
      (∀ o, (elabAt gGadgets [] 8 [("i", k), ("nSeg", m)] propStep).toBaseCom
        [] dim [("i", k), ("nSeg", m)] o = some (C o)) ∧
      SProp'.holds gDefs (F+8) ((callContext c dim m k).withVar "base" (off : ℂ)) row.requires ∧
      PlacedRow row gDefs (F+8) (callContext c dim m k) dim C := by
  have hdim : ∀ k', (callContext c dim m k').lookupVar "dim" = (dim : ℂ) := fun k' ↦ by
    simp [callContext, Ctx.lookupVar]
  cases k with
  | zero =>
    refine ⟨gidneyFirstRow, by simp [coreRows], fun o ↦ gateCom dim (shiftGate o firstGate),
      fun o ↦ ?_, ?_, gidneyFirst_block (F+1) dim (callContext c dim m 0) (hdim 0)⟩
    · rw [prop_step_source]
      change some _ = some _
      simp [firstGate, gateCom, shiftGate, nexpr_eval, FormalRV.Symbolic.NExpr.subst,
        Nat.add_comm]
    · exact holds_le _ _ _ _ _ _ dim
        (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (base_value _ off)) (evalF_lit_any _ _ _ _))
        (valN_var _ _ _ _ _ (dim_value _ off dim (hdim 0))) (by omega)
  | succ k =>
    have hi : (callContext c dim m (k+1)).lookupVar "i" = ((k+1 : Nat) : ℂ) := by
      simp [callContext, Ctx.lookupVar]
    have hi' : ((callContext c dim m (k+1)).withVar "base" (off : ℂ)).lookupVar "i" =
        ((k+1 : Nat) : ℂ) := by
      rw [lookupVar_withVar_ne' _ _ _ _ (by decide)]; exact hi
    refine ⟨gidneyInteriorRow, by simp [coreRows],
      fun o ↦ gateCom dim (shiftGate o (interiorGate (k+1))), fun o ↦ ?_, ?_,
      gidneyInterior_block F dim (k+1) (callContext c dim m (k+1)) hi (hdim (k+1))⟩
    · rw [prop_step_source]
      change some _ = some _
      simp [interiorGate, gateCom, shiftGate, nexpr_eval, FormalRV.Symbolic.NExpr.subst,
        Nat.add_comm]
    · exact ⟨holds_le _ _ _ _ _ 1 (k+1) (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hi') (by omega),
        holds_le _ _ _ _ _ _ dim (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
          (valN_var _ _ _ _ _ (base_value _ off)) (evalF_mul_nat _ _ _ _ _ 3 (k+1)
            (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hi'))) (evalF_lit_any _ _ _ _))
          (valN_var _ _ _ _ _ (dim_value _ off dim (hdim (k+1)))) (by omega)⟩

#verify_clean recursive_source_coverage
#verify_clean prop_step_contract

def forwardCalls : Circ × Circ :=
  match GadgetEnv.find gGadgets "gidneyForward" with
  | some d => match d.body with
    | .seq first last => (first, last)
    | _ => (.skip, .skip)
  | none => (.skip, .skip)

theorem forward_calls_source : forwardCalls =
    (.call "gidneyForwardProp" [.sub (.var "n") (.lit 1)] .idM,
      .call "gidneyLast" [.sub (.var "n") (.lit 1)] .idM) := rfl

/-- The actual forward caller supplies each callee's parameters and size requirements; the
propagation's placed row is read at every placement its call can take. -/
theorem forward_calls_contract (F dim j : Nat) (c : Ctx) (hd : 3*(j+2) ≤ dim) :
    ∃ (prop : Nat → BaseCom dim) (last : BaseCom dim),
      (∀ off, (elabAt gGadgets [] 8 [("n", j+2)] forwardCalls.1).toBaseCom
        [] dim [("n", j+2)] off = some (prop off)) ∧
      (elabAt gGadgets [] 8 [("n", j+2)] forwardCalls.2).toBaseCom
        [] dim [("n", j+2)] 0 = some last ∧
      PlacedRow gidneyForwardPropRow gDefs (F+(2*((j+1)-1)+8))
        (callContext c dim (j+1) (j+1)) dim prop ∧
      Block gidneyLastRow gDefs (F+6) (callContext c dim (j+1) (j+1)) dim last := by
  refine ⟨fun off ↦ (List.range (j+1)).foldl (fun acc k ↦ Com.useq acc (fpCell dim off k))
      Com.cskip, gateCom dim (lastGate (j+1)), fun off ↦ ?_, ?_,
    gidneyForwardProp_block F dim (j+1) _
      (by simp [callContext, Ctx.lookupVar]) (by simp [callContext, Ctx.lookupVar]),
    gidneyLast_block F dim (j+1) _ (by simp [callContext, Ctx.lookupVar]) (by omega)
      (by omega)⟩
  · rw [forward_calls_source]
    have same : elabAt gGadgets [] 8 [("n", j+2)]
        (.call "gidneyForwardProp" [.sub (.var "n") (.lit 1)] .idM) =
        elabAt FormalRV.Examples.MeasAdder.maGadgets [] 8 [("m", j+1)]
          (.call "gidneyForwardProp" [.var "m"] .idM) := rfl
    change (elabAt gGadgets [] 8 [("n", j+2)]
      (.call "gidneyForwardProp" [.sub (.var "n") (.lit 1)] .idM)).toBaseCom
        [] dim [("n", j+2)] off = _
    rw [same]
    have lowered := FormalRV.Examples.MeasAdder.gidneyForwardProp_lower dim off (j+1)
    have hg : isGround (elabAt FormalRV.Examples.MeasAdder.maGadgets [] 8
        [("m", j+1)] (.call "gidneyForwardProp" [.var "m"] .idM)) = true := by
      change isGround (unrollAsc _ (j+1)) = true
      apply isGround_unrollAsc
      intro k
      cases k <;> rfl
    rw [toBaseCom_env_congr _ hg dim [] [("n", j+2)] [("m", j+1)] off]
    exact lowered
  · rw [forward_calls_source]
    change some _ = some _
    simp [lastGate, gateCom, nexpr_eval, FormalRV.Symbolic.NExpr.subst]

#verify_clean forward_calls_contract

end FormalRV.Audit.Gidney2025.HoareForwardCallUse
