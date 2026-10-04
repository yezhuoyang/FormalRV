import FormalRV.Compile.Validation.TranslationValidation

/-! A source binding for split, shared by local contracts and conditional scope joins.
The source's returned factors must be exactly those of its active merge, including lexical
origins. Physical payloads stay opaque: a caller may carry a proved carrier/record contract
without inspecting its internal circuit. Resource and quantum validity of that payload are
separate premises. The named-site predicate mirrors `qec_split_binding.ml`.
-/
namespace FormalRV.Compile.QecSplitBinding
open FormalRV.QParamQEC.Syntax

def accepts (name : Option String) (parents : Option LTarget) : Option SplitSite → Bool
  | none => true
  | some site => name == some site.sblk && parents == some site.yields

theorem named_iff (name : Option String) (parents : Option LTarget) (site : SplitSite) :
    accepts name parents (some site) = true ↔
      name = some site.sblk ∧ parents = some site.yields := by
  simp [accepts]

theorem ground_returns {name : Option String} {parents : LTarget} {site : SplitSite}
    (accepted : accepts name (some parents) (some site) = true)
    (env : TranslationValidation.Environment) :
    TranslationValidation.groundTarget env site.yields =
      TranslationValidation.groundTarget env parents := by
  have exactParents := (named_iff _ _ _).mp accepted |>.2
  cases Option.some.inj exactParents
  rfl

/-- Source identity travels together with the caller's opaque physical contract. -/
structure Binding (α : Type) where
  name : Option String
  parents : LTarget
  payload : α
  deriving DecidableEq, Repr

def close {α : Type} (state : Option (Binding α)) (site : Option SplitSite) :
    Option (Binding α × Option (Binding α)) := do
  let active ← state
  if accepts active.name (some active.parents) site then some (active, none) else none

theorem close_exact {α : Type} {before after : Option (Binding α)}
    {site : Option SplitSite} {used : Binding α}
    (accepted : close before site = some (used, after)) :
    before = some used ∧ after = none ∧ accepts used.name (some used.parents) site = true := by
  cases before with
  | none => simp [close] at accepted
  | some active =>
      change (if accepts active.name (some active.parents) site then
        some (active, none) else none) = some (used, after) at accepted
      split at accepted
      next valid =>
        have equal := Option.some.inj accepted
        cases equal
        exact ⟨rfl, rfl, valid⟩
      next => contradiction

theorem close_closed {α : Type} (site : Option SplitSite) :
    close (α := α) none site = none := rfl

theorem no_second_close {α : Type} {before after : Option (Binding α)}
    {first : Option SplitSite} {used : Binding α}
    (accepted : close before first = some (used, after)) (second : Option SplitSite) :
    close after second = none := by
  rw [(close_exact accepted).2.1]
  rfl

/-- Joining alternative control paths preserves an unchanged complete contract only. -/
def join {α : Type} [DecidableEq α] (before after : Option (Binding α)) : Option (Binding α) :=
  if before = after then before else none

theorem join_live {α : Type} [DecidableEq α] {before after : Option (Binding α)}
    {active : Binding α} (live : join before after = some active) :
    before = some active ∧ after = some active := by
  unfold join at live
  split at live
  next equal => exact ⟨live, equal ▸ live⟩
  next => contradiction

/-- One continuation split is justified in either execution of the guarded scope. -/
theorem close_join {α : Type} [DecidableEq α] {before after result : Option (Binding α)}
    {site : Option SplitSite} {used : Binding α}
    (accepted : close (join before after) site = some (used, result)) :
    close before site = some (used, result) ∧ close after site = some (used, result) := by
  have exactState := close_exact accepted
  have alternatives := join_live exactState.1
  rw [alternatives.1, alternatives.2]
  rw [exactState.1] at accepted
  exact ⟨accepted, accepted⟩

/-- A live contract at a many-way join belonged to every incoming path. -/
theorem joined_live {α : Type} [DecidableEq α] (paths : List (Option (Binding α)))
    {entry : Option (Binding α)} {active : Binding α}
    (live : paths.foldl join entry = some active) :
    entry = some active ∧ ∀ state ∈ paths, state = some active := by
  induction paths generalizing entry with
  | nil => exact ⟨live, by simp⟩
  | cons path paths ih =>
      have tail := ih live
      have head := join_live tail.1
      exact ⟨head.1, fun state member ↦ by
        rcases List.mem_cons.mp member with rfl | member
        · exact head.2
        · exact tail.2 state member⟩

/-- An arbitrary number of locally unchanged contracts reconstructs the caller's binding. -/
theorem joined_complete {α : Type} [DecidableEq α] (active : Binding α)
    (paths : List (Option (Binding α)))
    (unchanged : ∀ state ∈ paths, state = some active) :
    paths.foldl join (some active) = some active := by
  induction paths with
  | nil => rfl
  | cons path paths ih =>
      have same := unchanged path (by simp)
      simp only [List.foldl_cons, same, join, ↓reduceIte]
      exact ih (fun state member ↦ unchanged state (by simp [member]))

/-- Reuse the canonical source protocol's existing split obligations. -/
theorem checked_protocol {α : Type} (payload : α) (protocol : TranslationValidation.Protocol)
    (code : CodeBlock) (decls : List (String × String × Nat))
    (env : TranslationValidation.Environment)
    (valid : protocol.check code decls env = true) :
    close (some ⟨some protocol.merged.mname, protocol.target, payload⟩)
      (some protocol.split) =
      some (⟨some protocol.merged.mname, protocol.target, payload⟩, none) := by
  have sourceValid := (TranslationValidation.Protocol.check_iff _ _ _ _).mp valid
  rcases sourceValid with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, names, yields, _⟩
  simp [close, accepts, names, yields]

#verify_clean named_iff
#verify_clean ground_returns
#verify_clean close_exact
#verify_clean close_closed
#verify_clean no_second_close
#verify_clean join_live
#verify_clean close_join
#verify_clean joined_live
#verify_clean joined_complete
#verify_clean checked_protocol
end FormalRV.Compile.QecSplitBinding
