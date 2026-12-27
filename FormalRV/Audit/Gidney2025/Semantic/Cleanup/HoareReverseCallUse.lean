import FormalRV.Audit.Gidney2025.Semantic.Cleanup.HoareReverseSource

/-!
# Reverse-loop branch applications inside the adder

This module applies the actual reverse-loop branches inside `gidneyAddNoCarry`. `step_source` reads the
loop body `reverseStep` from the source, `branch_geometry` shows that every executed branch receives an
in-range, disjoint record from the parent's interval, and `step_contract` shows that both actual branches
consume their placed source rows, the step lowering to the branch's placed command at every placement.
The parent supplies numeric admission at its own placement; this is not the complete parent loop
invariant.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareReverseCallUse

open FormalRV.Framework FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open HoareReverseSource
open ResourceProof (gDefs gGadgets)

def reverseStep : Circ :=
  match GadgetEnv.find gGadgets "gidneyAddNoCarry" with
  | some d => match d.body with
    | .seq _ (.seq _ (.forRange _ _ _ step)) => step
    | _ => .skip
  | none => .skip

theorem step_source : reverseStep =
    .ite (.nonzero (.sub (.sub (.var "n") (.lit 2)) (.var "k")))
      (.call "gidneyMeasInteriorRev"
        [.sub (.sub (.var "n") (.lit 2)) (.var "k"), .add (.var "cb") (.var "k")] .idM)
      (.call "gidneyMeasFirstRev" [.add (.var "cb") (.var "k")] .idM) := rfl

def branch (n j : Nat) : ReverseCell := if n-2-j = 0 then .first else .interior

def values (dim n cb j : Nat) : String → Nat := fun s ↦
  if s = "dim" then dim else if s = "i" then n-2-j else if s = "cb" then cb+j else 0

def environment (n cb j : Nat) (env : VarEnv) : VarEnv :=
  [("n", n), ("cb", cb), ("k", j)] ++ env

/-- Every executed branch receives an in-range, disjoint record from the parent's interval. -/
theorem branch_geometry (dim n cb j : Nat) (hn : 2 ≤ n) (hj : j < n-1)
    (hcb : 3*n ≤ cb) (hd : cb+(n-1) ≤ dim) :
    Geometry (branch n j) (values dim n cb j) := by
  by_cases h : n-2-j = 0 <;> simp [branch, h, Geometry, values, width] <;> omega

theorem step_lower (G dim n cb j : Nat) (aenv : ArrEnv) (env : VarEnv) :
    elabAt gGadgets aenv (G+13) (environment n cb j env) reverseStep =
      elabAt gGadgets aenv (G+12) (environment n cb j env)
        (call (branch n j) (values dim n cb j)) := by
  rw [step_source, elab_ite]
  by_cases h : n-2-j = 0
  · have hp : (GPred.nonzero (.sub (.sub (.var "n") (.lit 2)) (.var "k"))).eval
        (environment n cb j env) aenv = false := by
      simp [GPred.eval, nexpr_eval, environment, h]
    rw [hp]
    simp only [Bool.false_eq_true, ite_false, branch, h, ite_eq_left, call, values]
    rfl
  · have hp : (GPred.nonzero (.sub (.sub (.var "n") (.lit 2)) (.var "k"))).eval
        (environment n cb j env) aenv = true := by
      simp [GPred.eval, nexpr_eval, environment, h]
    rw [hp]
    simp only [ite_true, branch, h, ite_false, call, values]
    rfl

theorem branch_ne_last (n j : Nat) : branch n j ≠ .last := by
  unfold branch
  split <;> simp

/-- Both actual branches consume their placed source rows, the step lowering to the branch's
placed command at every placement. -/
theorem step_contract (F G dim n cb j : Nat) (c : Ctx) (aenv : ArrEnv) (env : VarEnv) :
    ∃ C : Nat → BaseCom dim,
      (∀ off, (elabAt gGadgets aenv (G+13) (environment n cb j env) reverseStep).toBaseCom
        aenv dim (environment n cb j env) off = some (C off)) ∧
      PlacedRow (row (branch n j)) gDefs (F+8) (context c (values dim n cb j)) dim C := by
  let extra := if n-2-j = 0 then G+1 else G
  have he : extra + elabDepth (branch n j) = G+12 := by
    by_cases h : n-2-j = 0 <;> simp [extra, branch, h, elabDepth, Nat.add_assoc]
  obtain ⟨hl, hp⟩ := parsedP (branch n j) (branch_ne_last n j) F extra c (values dim n cb j)
    aenv (environment n cb j env)
  refine ⟨commandAt (branch n j) (values dim n cb j), fun off ↦ ?_, hp⟩
  rw [step_lower G dim n cb j aenv env, ← he]
  exact hl off

#verify_clean step_contract

end FormalRV.Audit.Gidney2025.HoareReverseCallUse
