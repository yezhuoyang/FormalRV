import FormalRV.Compile.Lowering.Records.SymbolicPorts
import FormalRV.Compile.Artifact.ArtifactSurface

/-!
# Production loop port barriers

This module defines the production loop port barriers: `escape` replaces an export by a barrier that keeps a
constant source slot (`source`) when folding proves it constant (`literal`). Their meaning is independent of
the body compiler and of the number of loop iterations: `represented` keeps the representation, and
`repeated`, `passes`, `resolve_prefix` and `accepted_repeat` show that lookups crossing repeated barriers
behave as one copy. The declarations share the namespace `LoopPortReturn`.
-/

namespace FormalRV.Compile.LoopPortReturn

open TranslationValidation (Environment)
open FormalRV.QEC.Parametric (IdxExpr)
open SymbolicPorts (Export Tracks Represents)

def source (e : Export) : Option IdxExpr :=
  match e with
  | .prepared index _ | .barrier (some index) =>
      match ArtifactSurface.foldIndex index with
      | .lit n => some (.lit n)
      | _ => none
  | .barrier none => none

def escape (e : Export) : Export := .barrier (source e)

theorem literal (env : Environment) (index : IdxExpr) (n : Nat)
    (folded : ArtifactSurface.foldIndex index = .lit n) : env.eval index = n := by
  have h := ArtifactSurface.foldIndex_correct index
    (fun name ↦ (env.vars.lookup name).getD 0) env.arrays
  rw [folded] at h
  exact h.symm

theorem represented (inside outside : Environment) (family : String) (e : Export)
    (writes : List PortHistory.Write) (valid : Represents inside family e writes) :
    Represents outside family (escape e) writes := by
  cases e with
  | prepared index patch =>
      change writes = _ at valid
      subst writes
      simp only [escape, source]
      split
      · rename_i n folded
        intro w member
        obtain rfl := List.mem_singleton.mp member
        exact literal inside index n folded
      · trivial
  | barrier index =>
      cases index with
      | none => trivial
      | some index =>
          simp only [escape, source]
          split
          · rename_i n folded
            intro w member
            exact (valid w member).trans (literal inside index n folded)
          · trivial

def repeated (markers : List Export) : Nat → List Export → List Export
  | 0, older => older
  | n + 1, older => markers ++ repeated markers n older

def passes (index : IdxExpr) : List (Option IdxExpr) → Bool
  | [] => true
  | none :: _ => false
  | some key :: rest => match SymbolicRecordLookup.compare key index with
    | .apart _ => passes index rest
    | _ => false

theorem resolve_prefix (index : IdxExpr) (markers : List (Option IdxExpr))
    (older : List Export) :
    SymbolicPorts.resolve index (markers.map Export.barrier ++ older) =
      if passes index markers then SymbolicPorts.resolve index older else .error () := by
  induction markers with
  | nil => rfl
  | cons marker rest ih =>
      cases marker with
      | none => rfl
      | some key =>
          cases h : SymbolicRecordLookup.compare key index <;>
            simp [passes, SymbolicPorts.resolve, h, ih]

theorem accepted_repeat (index patch : IdxExpr) (markers : List (Option IdxExpr))
    (older : List Export)
    (accepted : SymbolicPorts.resolve index (markers.map Export.barrier ++ older) = .ok patch)
    (count : Nat) :
    SymbolicPorts.resolve index (repeated (markers.map Export.barrier) count older) =
      .ok patch := by
  rw [resolve_prefix] at accepted
  cases h : passes index markers with
  | false => simp [h] at accepted
  | true =>
      simp only [h, ite_true] at accepted
      induction count with
      | zero => exact accepted
      | succ count ih => simpa only [repeated, resolve_prefix, h, ite_true] using! ih


#verify_clean literal
#verify_clean represented
#verify_clean resolve_prefix
#verify_clean accepted_repeat

end FormalRV.Compile.LoopPortReturn
