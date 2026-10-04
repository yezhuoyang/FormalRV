import FormalRV.Compile.Admission.QecOperandFamilies

/-! Source target selection for extraction. Explicit parent lists retain their source meaning.
Otherwise a named register selects consecutive blocks of that register, independently of
the open seam. A merged name must match the active binding. This is a selection rule;
allocation layout, scratch bounds, timing and decoder services are separate obligations.
-/
namespace FormalRV.Compile.ExtractionTargets
open FormalRV.QParamQEC.Syntax FormalRV.QEC.Parametric

inductive Plan where
  | direct (address : SAddr) (count : Nat)
  | parents (factors : LTarget)
  deriving DecidableEq, Repr

def directFamily (data : String) (site : ExtractSite) : Bool :=
  site.eblk.fam == data || site.eblk.fam == "LogicalAncilla"

def resolve (data : String) (lastName : Option String) (lastParents : Option LTarget) :
    Option ExtractSite → Option Plan
  | some site => match site.eparents with
    | some parents => some (.parents parents)
    | none =>
        if directFamily data site then
          if 0 < site.eblocks then some (.direct site.eblk site.eblocks) else none
        else match lastName, lastParents with
          | some name, some parents =>
              if name = site.eblk.fam then some (.parents parents) else none
          | _, _ => none
  | none => match lastParents with
    | some parents => some (.parents parents)
    | none => some (.direct ⟨data, .lit 0, .lit 0⟩ 1)

def directFactor (address : SAddr) (i : Nat) : LFactor :=
  ⟨address.fam, .add address.blk (.lit i), address.log, .z, 0⟩

def targets : Plan → LTarget
  | .parents ps => ps
  | .direct address count => (List.range count).map (directFactor address)

/-- Direct blocks use consecutive slots, without a pairwise symbolic alias search. -/
def directSlots (address : SAddr) (count : Nat) : List (LFactor × IdxExpr × IdxExpr) :=
  (List.range count).map fun i ↦ (directFactor address i, .lit 1, .lit i)

theorem explicit_parents (data : String) (lastName : Option String)
    (lastParents : Option LTarget) (site : ExtractSite) (ps : LTarget)
    (h : site.eparents = some ps) :
    resolve data lastName lastParents (some site) = some (.parents ps) := by
  simp [resolve, h]

theorem direct_ignores_seam (data : String) (lastName : Option String)
    (lastParents : Option LTarget) (site : ExtractSite)
    (plain : site.eparents = none) (register : directFamily data site = true)
    (positive : 0 < site.eblocks) :
    resolve data lastName lastParents (some site) = some (.direct site.eblk site.eblocks) := by
  simp [resolve, plain, register, positive]

theorem named_merge (data name : String) (ps : LTarget) (site : ExtractSite)
    (plain : site.eparents = none) (merged : directFamily data site = false)
    (same : name = site.eblk.fam) :
    resolve data (some name) (some ps) (some site) = some (.parents ps) := by
  simp [resolve, plain, merged, same]

theorem wrong_merge_refused (data : String) (lastName : Option String)
    (lastParents : Option LTarget) (site : ExtractSite)
    (plain : site.eparents = none) (merged : directFamily data site = false)
    (wrong : lastName ≠ some site.eblk.fam) :
    resolve data lastName lastParents (some site) = none := by
  cases lastName <;> cases lastParents <;> simp_all [resolve]

theorem direct_zero_refused (data : String) (lastName : Option String)
    (lastParents : Option LTarget) (site : ExtractSite)
    (plain : site.eparents = none) (register : directFamily data site = true)
    (empty : site.eblocks = 0) : resolve data lastName lastParents (some site) = none := by
  simp [resolve, plain, register, empty]

/-- Exhaustive characterization of the successful named-request branches. -/
theorem resolved_named {data : String} {lastName : Option String}
    {lastParents : Option LTarget} {site : ExtractSite} {plan : Plan}
    (accepted : resolve data lastName lastParents (some site) = some plan) :
    (∃ ps, site.eparents = some ps ∧ plan = .parents ps) ∨
    (site.eparents = none ∧ directFamily data site = true ∧ 0 < site.eblocks ∧
      plan = .direct site.eblk site.eblocks) ∨
    (∃ ps, site.eparents = none ∧ directFamily data site = false ∧
      lastName = some site.eblk.fam ∧ lastParents = some ps ∧ plan = .parents ps) := by
  cases hp : site.eparents with
  | some ps =>
      simp only [resolve, hp, Option.some.injEq] at accepted
      exact Or.inl ⟨ps, rfl, accepted.symm⟩
  | none =>
      simp only [resolve, hp] at accepted
      split at accepted
      next direct =>
        split at accepted
        next positive => exact Or.inr (Or.inl ⟨rfl, direct, positive,
          (Option.some.inj accepted).symm⟩)
        next => contradiction
      next merged =>
        cases lastName with
        | none => simp at accepted
        | some name =>
          cases lastParents with
          | none => simp at accepted
          | some ps =>
              change (if name = site.eblk.fam then some (.parents ps) else none) =
                some plan at accepted
              split at accepted
              next same =>
                exact Or.inr (Or.inr ⟨ps, rfl, Bool.eq_false_iff.mpr merged,
                  congrArg some same, rfl, (Option.some.inj accepted).symm⟩)
              next => contradiction

theorem direct_length (address : SAddr) (count : Nat) :
    (targets (.direct address count)).length = count := by simp [targets]

theorem direct_slots_targets (address : SAddr) (count : Nat) :
    (directSlots address count).map Prod.fst = targets (.direct address count) := by
  simp [directSlots, targets, List.map_map, Function.comp_def]

theorem direct_factor_address (address : SAddr) (env : String → Nat) (i : Nat) :
    (directFactor address i).lfam = address.fam ∧
      (directFactor address i).patch.eval env = address.blk.eval env + i := by
  simp [directFactor, nexpr_eval]

theorem direct_no_alias (address : SAddr) (env : String → Nat) {i j : Nat}
    (same : (directFactor address i).patch.eval env =
      (directFactor address j).patch.eval env) : i = j := by
  simpa [directFactor, nexpr_eval] using same

#verify_clean explicit_parents
#verify_clean direct_ignores_seam
#verify_clean named_merge
#verify_clean wrong_merge_refused
#verify_clean direct_zero_refused
#verify_clean resolved_named
#verify_clean direct_length
#verify_clean direct_slots_targets
#verify_clean direct_factor_address
#verify_clean direct_no_alias
end FormalRV.Compile.ExtractionTargets
