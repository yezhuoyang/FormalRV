import FormalRV.QParamSpecSys.CallMemory.BorrowedInputReverse

/-! Check borrowed-input accumulation in bounded pieces. Candidate states are produced by the
same fold and each transition is checked synchronously by the kernel. Joining uses foldl_append;
reflection supplies no proof and the final exact first-use list still has to match the goal. -/
namespace FormalRV.QParamSpecSys.BorrowedInputParts
open BorrowedInputAssembly BorrowedInputReverse
set_option autoImplicit false

def fold (items : List Footprint) (state : State) : State := items.foldl reverseStep state

theorem append (front rest : List Footprint) (before middle after : State)
    (first : fold front before = middle) (second : fold rest middle = after) :
    fold (front ++ rest) before = after := by
  simp only [fold, List.foldl_append] at first second ⊢
  rw [first]
  exact second

theorem exact_fold (original pieces : List Footprint) (before after : State)
    (same : original = pieces) (executed : fold pieces before = after) :
    fold original before = after := by rw [same]; exact executed

theorem infer_fold (items : List Footprint) (after : State)
    (executed : fold items ([], []) = after) :
    BorrowedInputReverse.infer items = after.2.reverse.eraseDups := by
  change (fold items ([], [])).2.reverse.eraseDups = after.2.reverse.eraseDups
  rw [executed]

theorem checked_append {α β : Type} (step : β → α → β) (front rest : List α)
    (before middle after : β)
    (first : front.foldl step before = middle) (second : rest.foldl step middle = after) :
    (front ++ rest).foldl step before = after := by
  rw [List.foldl_append, first]
  exact second

theorem checked_exact {α β : Type} (step : β → α → β) (original pieces : List α)
    (before after : β) (same : original = pieces) (executed : pieces.foldl step before = after) :
    original.foldl step before = after := by rw [same]; exact executed

def dedupStep (seen : List Lifetimes.Key) (key : Lifetimes.Key) : List Lifetimes.Key :=
  match seen.any (fun present ↦ key == present) with
  | true => seen
  | false => key :: seen

theorem dedup_loop (keys seen : List Lifetimes.Key) :
    List.eraseDupsBy.loop (· == ·) keys seen = (keys.foldl dedupStep seen).reverse := by
  induction keys generalizing seen with
  | nil => rfl
  | cons key keys ih =>
      cases present : seen.any (fun item ↦ key == item) with
      | false =>
          simpa only [List.eraseDupsBy.loop, List.foldl_cons, dedupStep, present] using
            ih (key :: seen)
      | true =>
          simpa only [List.eraseDupsBy.loop, List.foldl_cons, dedupStep, present] using ih seen

theorem dedup_fold (keys after : List Lifetimes.Key)
    (executed : keys.foldl dedupStep [] = after) : keys.eraseDups = after.reverse := by
  change List.eraseDupsBy.loop (· == ·) keys [] = after.reverse
  rw [dedup_loop, executed]

open Lean Meta Elab Tactic

register_option sys.borrowedAssembly.progressFile : String := {
  defValue := ""
  descr := "optional file for borrowed-input assembly progress"
}

private def report (message : String) : TacticM Unit := do
  let path := sys.borrowedAssembly.progressFile.get (← getOptions)
  unless path.isEmpty do IO.FS.writeFile path (message ++ "\n")

private def data (value : Expr) : MetaM Expr := do
  mkAuxDefinitionFor (← mkAuxDeclName `borrowed_data) value (compile := false)

private def proof (type value : Expr) : MetaM Expr :=
  mkAuxTheorem type value (kind? := some `borrowed_piece)

private def close (type : Expr) : TacticM Expr := do
  unless type.isAppOfArity ``Eq 3 && !type.hasMVar do
    throwError "borrowed-input assembly requires a fully specified equality"
  withOptions (Lean.Elab.async.set · false) do
    proof type (← mkEqRefl type.getAppArgs[2]!)

private structure Segment where
  items : Expr
  before : Expr
  after : Expr
  exact : Expr

private def foldExpr (step items state : Expr) : MetaM Expr :=
  mkAppM ``List.foldl #[step, state, items]

register_option sys.checkedFold.segmentItems : Nat := {
  defValue := 32
  descr := "maximum items per kernel-checked fold segment (must be positive)"
}

private def buildFold {α β : Type} [ToExpr α] [ToExpr β]
    (label : String) (step : β → α → β) (stepExpr original : Expr)
    (values : List α) (initialValue : β) : TacticM (Expr × Expr × β) := do
  let segmentItems := sys.checkedFold.segmentItems.get (← getOptions)
  if segmentItems == 0 then throwError "checked fold segment size must be positive"
  let mut chunks : Array Expr := #[]
  let mut remaining := values
  while !remaining.isEmpty do
    chunks := chunks.push (← data (toExpr (remaining.take segmentItems)))
    remaining := remaining.drop segmentItems
  let mut suffixes := #[toExpr ([] : List α)]
  for chunk in chunks.reverse do
    suffixes := suffixes.push (← data (← mkAppM ``List.append #[chunk, suffixes.back!]))
  let pieces := suffixes.back!
  report s!"{label}: checking partition"
  let partition ← close (← mkEq original pieces)
  let initial := toExpr initialValue
  let mut before := initial
  let mut state := initialValue
  let mut segments : Array Segment := #[]
  remaining := values
  for chunk in chunks do
    report s!"{label}: checking segment {segments.size} of {chunks.size}"
    let part := remaining.take segmentItems
    state := part.foldl step state
    let segment ← Meta.withFreshCache do
      let after ← data (toExpr state)
      let exact ← close (← mkEq (← foldExpr stepExpr chunk before) after)
      pure (⟨chunk, before, after, exact⟩ : Segment)
    segments := segments.push segment
    before := segment.after
    remaining := remaining.drop segmentItems
  let final := before
  report s!"{label}: joining checked segments"
  let mut tail := suffixes[0]!
  let mut executed ← close (← mkEq (← foldExpr stepExpr tail final) final)
  for i in [:segments.size] do
    let some segment := segments[segments.size - 1 - i]?
      | throwError "borrowed-input assembly lost a checked segment"
    let joined ← mkAppM ``checked_append
      #[stepExpr, segment.items, tail, segment.before, segment.after, final, segment.exact, executed]
    tail := suffixes[i + 1]!
    executed ← proof (← mkEq (← foldExpr stepExpr tail segment.before) final) joined
  let whole ← mkAppM ``checked_exact #[stepExpr, original, pieces, initial, final, partition, executed]
  return (final, whole, state)

/-- Reuse the same checked fold engine for other finite-state admission interpreters.
The supplied native values are candidates only: the original partition and every state
transition must pass the kernel's equality check before the returned proof can be used. -/
def checkedFold {α β : Type} [ToExpr α] [ToExpr β]
    (label : String) (step : β → α → β) (stepExpr original : Expr)
    (values : List α) (initialValue : β) : TacticM (Expr × Expr × β) :=
  buildFold label step stepExpr original values initialValue

private def buildDedup (keys : Expr) (values : List Lifetimes.Key) : TacticM Expr := do
  let (final, executed, _) ← buildFold "deduplication" dedupStep (mkConst ``dedupStep)
    keys values ([] : List Lifetimes.Key)
  return mkAppN (mkConst ``dedup_fold) #[keys, final, executed]

private def build (original result : Expr) : TacticM Expr := do
  report "evaluating compact footprints"
  let values ← unsafe Meta.evalExpr (List Footprint) (toTypeExpr (List Footprint)) original
  let (final, whole, state) ← buildFold "accumulation" reverseStep (mkConst ``reverseStep)
    original values (([], []) : BorrowedInputReverse.State)
  let inferred := mkAppN (mkConst ``infer_fold) #[original, final, whole]
  let rhs := (← inferType inferred).getAppArgs[2]!
  let keys := rhs.getAppArgs.back!
  let dedup ← buildDedup keys state.2.reverse
  let combined ← mkAppM ``Eq.trans #[inferred, dedup]
  let expected := (← inferType dedup).getAppArgs[2]!
  report "checking final first-use keys"
  let finalKeys ← close (← mkEq result expected)
  report "borrowed-input equality complete"
  mkAppM ``Eq.trans #[finalKeys, ← mkAppM ``Eq.symm #[combined]]

syntax "borrowed_inputs_by_parts" : tactic
elab_rules : tactic
  | `(tactic| borrowed_inputs_by_parts) => withMainContext do
    let goal ← getMainGoal
    let target ← instantiateMVars (← goal.getType)
    unless target.isAppOfArity ``Eq 3 do
      throwError "expected an exact borrowed-input equality"
    let args := target.getAppArgs
    unless args[2]!.isAppOfArity ``BorrowedInputReverse.infer 1 do
      throwError "expected `inputs = BorrowedInputReverse.infer footprints`"
    let result ← build args[2]!.getAppArgs[0]! args[1]!
    goal.assign result
    replaceMainGoal []

syntax "dedup_keys_by_parts" : tactic
elab_rules : tactic
  | `(tactic| dedup_keys_by_parts) => withMainContext do
    let goal ← getMainGoal
    let target ← instantiateMVars (← goal.getType)
    unless target.isAppOfArity ``Eq 3 do
      throwError "expected an exact key-list equality"
    let args := target.getAppArgs
    unless args[2]!.isAppOf ``List.eraseDups do
      throwError "expected `keys = original.eraseDups`"
    unless ← isDefEq args[0]! (toTypeExpr (List Lifetimes.Key)) do
      throwError "expected lists of physical qubit identities"
    let original := args[2]!.getAppArgs.back!
    let values ← unsafe Meta.evalExpr (List Lifetimes.Key) (toTypeExpr (List Lifetimes.Key)) original
    let dedup ← buildDedup original values
    let expected := (← inferType dedup).getAppArgs[2]!
    let finalKeys ← close (← mkEq args[1]! expected)
    let result ← mkAppM ``Eq.trans #[finalKeys, ← mkAppM ``Eq.symm #[dedup]]
    goal.assign result
    replaceMainGoal []

#verify_clean append
#verify_clean exact_fold
#verify_clean infer_fold
#verify_clean checked_append
#verify_clean checked_exact
#verify_clean dedup_loop
#verify_clean dedup_fold
end FormalRV.QParamSpecSys.BorrowedInputParts
