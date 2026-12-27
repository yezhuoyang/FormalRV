import FormalRV.Compile.Source.LoopRenaming
import FormalRV.Compile.Artifact.SourceFileEquality

/-!
# Renaming gadget formals apart from global dimensions

This module gives the resource boundary for separating gadget formals from global dimensions. The
checker (`gadgetCheck`, `checkFile`) retains the public source header and positional interface, and
checks the entire rewritten body against the language's capture-avoiding `substitution`. It
deliberately rejects additional loop alpha-renaming; that requires its own source connection.

The numerical theorems `global_capacity` and `simultaneous` cover simultaneous fresh renamings,
including arbitrary arrays and nonmonotone resource expressions, and `gadget_body`, `gadget_fresh`,
`body_index`, `public_header` and `declared_body` derive their premises from an accepted check. The
module does not assert full recursive instrument equivalence.
-/

namespace FormalRV.Compile.SourceFormalRenaming
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamQEC.Syntax

def substitution (aliases : List (String × String)) : List (String × GExpr) :=
  aliases.map fun p ↦ (p.1, .var p.2)

def bindings (aliases : List (String × String)) (values : String → Nat) : VarEnv :=
  aliases.map fun p ↦ (p.2, values p.1)

theorem binding_value (aliases : List (String × String)) (values : String → Nat)
    (env : VarEnv) (old fresh : String) (unique : (aliases.map Prod.snd).Nodup)
    (member : (old, fresh) ∈ aliases) :
    SourceScope.scalar (bindings aliases values ++ env) fresh = values old := by
  induction aliases with
  | nil => simp at member
  | cons p rest ih =>
      obtain ⟨key, name⟩ := p
      have distinct := List.nodup_cons.mp unique
      rcases List.mem_cons.mp member with same | tail
      · cases same
        simp [bindings, SourceScope.scalar]
      · have different : name ≠ fresh := by
          intro same
          apply distinct.1
          exact same ▸ List.mem_map.mpr ⟨(old, fresh), tail, rfl⟩
        simpa [bindings, SourceScope.scalar, different] using! ih distinct.2 tail

/-- Renamed formal bindings leave every global capacity expression untouched. -/
theorem global_capacity (e : GExpr) (aliases : List (String × String))
    (values : String → Nat) (env : VarEnv) (arrays : ArrEnv)
    (fresh : ∀ name ∈ e.freeVars [], name ∉ aliases.map Prod.snd) :
    e.eval (bindings aliases values ++ env) arrays = e.eval env arrays := by
  apply SourceScope.eval_congr
  exact fun name member ↦ (SourceScope.hidden (e.freeVars []) env env
    (bindings aliases values) (by intro _ _; rfl)
    (by simpa [bindings, List.map_map] using! fresh) name member).symm

/-- All local numeric fields keep the values of their positional source arguments. -/
theorem simultaneous (e : GExpr) (aliases : List (String × String))
    (values : String → Nat) (env : VarEnv) (arrays : ArrEnv)
    (unique : (aliases.map Prod.snd).Nodup)
    (fresh : ∀ name ∈ e.freeVars [], name ∉ aliases.map Prod.snd) :
    (e.subst (substitution aliases)).eval (bindings aliases values ++ env) arrays =
      e.eval (aliases.map (fun p ↦ (p.1, values p.1)) ++ env) arrays := by
  rw [FormalRV.Contract.CircIR.eval_subst]
  have evaluated : (substitution aliases).map
      (fun p ↦ (p.1, p.2.eval (bindings aliases values ++ env) arrays)) =
      aliases.map (fun p ↦ (p.1, values p.1)) := by
    simp only [substitution, List.map_map]
    apply List.map_congr_left
    intro p member
    have value := binding_value aliases values env p.1 p.2 unique member
    exact congrArg (fun n ↦ (p.1, n)) value
  rw [evaluated]
  apply SourceScope.eval_congr
  have hidden := SourceScope.hidden (e.freeVars []) env env (bindings aliases values)
    (by intro _ _; rfl) (by simpa [bindings, List.map_map] using! fresh)
  have agreed := SourceScope.prepend (e.freeVars []) env (bindings aliases values ++ env)
    (aliases.map (fun p ↦ (p.1, values p.1))) hidden
  exact fun name member ↦ (agreed name (List.mem_append_right _ member)).symm

def renames (source target : PPMGadget) : List (String × String) :=
  (source.params.zip target.params).filter fun p ↦ p.1 != p.2

def gadgetCheck (globals : List String) (source target : PPMGadget) : Bool :=
  let aliases := renames source target
  source.name == target.name && source.params.length == target.params.length &&
    decide source.params.Nodup && decide target.params.Nodup &&
    decide (aliases.map Prod.snd).Nodup &&
    aliases.all (fun p ↦ !(globals ++ source.params ++ source.body.scalarNames).contains p.2) &&
    target.body == source.body.substE (substitution aliases)

def checkFile (source target : SourceFile) : Bool :=
  ({ target with gadgets := source.gadgets } == source) &&
    source.gadgets.length == target.gadgets.length &&
    (source.gadgets.zip target.gadgets).all
      (fun p ↦ gadgetCheck source.params p.1 p.2)

theorem gadget_body (accepted : gadgetCheck globals source target = true) :
    target.body = source.body.substE (substitution (renames source target)) := by
  simp only [gadgetCheck, Bool.and_eq_true] at accepted
  exact beq_iff_eq.mp accepted.2

theorem gadget_fresh (accepted : gadgetCheck globals source target = true) :
    ((renames source target).map Prod.snd).Nodup ∧
      ∀ name ∈ source.body.scalarNames, name ∉ (renames source target).map Prod.snd := by
  simp only [gadgetCheck, Bool.and_eq_true] at accepted
  refine ⟨of_decide_eq_true accepted.1.1.2, ?_⟩
  intro name member captured
  obtain ⟨p, present, same⟩ := List.mem_map.mp captured
  have fresh := List.all_eq_true.mp accepted.1.2 p present
  have absent : p.2 ∉ globals ++ source.params ++ source.body.scalarNames := by
    simpa using! fresh
  exact absent (List.mem_append_right _ (same ▸ member))

/-- The syntactic pass checks supply the numerical renaming premises, for any body index. -/
theorem body_index (accepted : gadgetCheck globals source target = true)
    (e : GExpr) (within : ∀ name ∈ e.freeVars [], name ∈ source.body.scalarNames)
    (values : String → Nat) (env : VarEnv) (arrays : ArrEnv) :
    (e.subst (substitution (renames source target))).eval
        (bindings (renames source target) values ++ env) arrays =
      e.eval ((renames source target).map (fun p ↦ (p.1, values p.1)) ++ env) arrays :=
  simultaneous e _ values env arrays (gadget_fresh accepted).1
    (fun name member ↦ (gadget_fresh accepted).2 name (within name member))

theorem public_header (accepted : checkFile source target = true) :
    { target with gadgets := source.gadgets } = source := by
  simp only [checkFile, Bool.and_eq_true] at accepted
  exact beq_iff_eq.mp accepted.1.1

theorem declared_body (accepted : checkFile source target = true)
    (member : (original, renamed) ∈ source.gadgets.zip target.gadgets) :
    renamed.body = original.body.substE (substitution (renames original renamed)) := by
  simp only [checkFile, Bool.and_eq_true] at accepted
  exact gadget_body (List.all_eq_true.mp accepted.2 _ member)

#verify_clean binding_value
#verify_clean global_capacity
#verify_clean simultaneous
#verify_clean gadget_body
#verify_clean gadget_fresh
#verify_clean body_index
#verify_clean public_header
#verify_clean declared_body
end FormalRV.Compile.SourceFormalRenaming
