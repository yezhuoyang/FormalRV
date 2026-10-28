import FormalRV.QParamSpecSys.CallMemory.CallMemory
import FormalRV.QParamSpecSys.Certificate.ResourceReflection
import FormalRV.QParamSpecSys.CallMemory.CallEventOrder
import FormalRV.QParamSpecSys.CallMemory.WholeAllocationRelease
import FormalRV.QParamSpecSys.CallMemory.ClosedCallMemoryOne

/-!
# Assembly of opaque-memory execution from checked segments

This module defines the tactics `call_memory_by_parts` and `call_memory_cached`, which assemble the
canonical opaque-memory execution from kernel-checked bounded segments (`executed_append`, `executed_exact`,
`certify_eq`, `reindex`). Reflected events and states are only candidate data: each segment's interpreter
equation and the exact connection to the original sorted events must be proved before a certificate exists.
No service, source, lifetime-contract or quantum-correctness obligation is discharged here.
-/
namespace FormalRV.QParamSpecSys.CallMemoryAssembly
open FormalRV.System.SysProg CallMemory
set_option autoImplicit false

theorem executed_append (timing : SysParams) (env : String → Nat)
    (front rest : List Event) (before middle after : State)
    (first : run timing env front before = some middle)
    (second : run timing env rest middle = some after) :
    run timing env (front ++ rest) before = some after := by
  rw [run_append, first, Option.bind_some, second]

theorem executed_exact (timing : SysParams) (env : String → Nat)
    (original pieces : List Event) (before after : State)
    (partition : original = pieces)
    (executed : run timing env pieces before = some after) :
    run timing env original before = some after := by
  rw [partition]
  exact executed

/-- The assembled object is also exactly the result of the existing executable checker. -/
theorem certify_eq {timing : SysParams} {env : String → Nat}
    {actions : List Action} {inputs : List Lifetimes.Key}
    (certificate : Certificate timing env actions inputs) :
    certify timing env actions inputs = some certificate := CallMemory.certify_eq certificate

/-- Keep a saved boundary execution while connecting its cached actions to the source. -/
def reindex {timing : SysParams} {env : String → Nat} {cached : List Action}
    {inputs : List Lifetimes.Key} (saved : Certificate timing env cached inputs)
    (actions : List Action) (same : cached = actions) : Certificate timing env actions inputs where
  final := saved.final
  executed := by rw [← same]; exact saved.executed
  uniqueInputs := saved.uniqueInputs
  closed := saved.closed

open Lean Meta Elab Tactic

register_option sys.memoryAssembly.diagnostics : Bool := {
  defValue := false
  descr := "print opaque-memory assembly stage diagnostics"
}

register_option sys.memoryAssembly.progressFile : String := {
  defValue := ""
  descr := "optional file for the current opaque-memory assembly stage"
}

register_option sys.memoryAssembly.segmentEvents : Nat := {
  defValue := 32
  descr := "maximum events per kernel-checked memory execution segment (must be positive)"
}

private def report (message : String) : TacticM Unit := do
  if sys.memoryAssembly.diagnostics.get (← getOptions) then
    IO.eprintln ("memory assembly: " ++ message)
  let path := sys.memoryAssembly.progressFile.get (← getOptions)
  unless path.isEmpty do IO.FS.writeFile path (message ++ "\n")

deriving instance Lean.ToExpr for CallMemory.Summary
deriving instance Lean.ToExpr for CallMemory.Action
deriving instance Lean.ToExpr for CallMemory.Event
deriving instance Lean.ToExpr for CallMemory.State

private def saveData (value : Expr) : MetaM Expr := do
  -- Intermediate events, states and list partitions occur only in proof terms. The kernel
  -- checks these ordinary definitions; generating native code for each is unnecessary.
  mkAuxDefinitionFor (← mkAuxDeclName `memory_data) value (compile := false)

-- Adjacent transitions usually change only a few leases. Share identical literal chunks
-- and balanced concatenations instead of copying the full allocation into every declaration.
-- These are transparent data definitions; the canonical run equation is still kernel-checked.
private def saveShared (cache : IO.Ref (Std.HashMap Expr Expr)) (value : Expr) : TacticM Expr := do
  if let some previous := (← cache.get)[value]? then return previous
  let saved ← saveData value
  cache.modify (·.insert value saved)
  return saved

private partial def quoteTree (cache : IO.Ref (Std.HashMap Expr Expr))
    (chunks : Array Expr) : TacticM Expr := do
  if chunks.isEmpty then return toExpr ([] : List Lifetimes.Lease)
  if chunks.size == 1 then return chunks[0]!
  let middle := chunks.size / 2
  let left ← quoteTree cache (chunks.extract 0 middle)
  let right ← quoteTree cache (chunks.extract middle chunks.size)
  saveShared cache (← mkAppM ``List.append #[left, right])

private def quoteState (cache : IO.Ref (Std.HashMap Expr Expr))
    (value : CallMemory.State) : TacticM Expr := do
  let mut remaining := value.outside.live
  let mut chunks : Array Expr := #[]
  while !remaining.isEmpty do
    let first :: _ := remaining | throwError "memory sharing lost its next lease"
    -- Identity buckets do not shift when an earlier qubit is released. The size cap
    -- also bounds chunks for arbitrary incoming identity orders, including duplicates.
    let chunk := (remaining.take 32).takeWhile fun lease ↦
      lease.key.1 == first.key.1 && lease.key.2 / 32 == first.key.2 / 32
    if chunk.isEmpty then throwError "memory sharing produced an empty lease chunk"
    chunks := chunks.push (← saveShared cache (toExpr chunk))
    remaining := remaining.drop chunk.length
  -- A balanced concatenation replaces only a logarithmic path for a changed chunk.
  let live ← quoteTree cache chunks
  let ledger := mkApp3 (mkConst ``Lifetimes.Ledger.mk) live
    (toExpr value.outside.peak) (toExpr value.outside.lastStart)
  let frames ← saveShared cache (toExpr value.frames)
  saveShared cache (mkApp3 (mkConst ``CallMemory.State.mk) ledger frames (toExpr value.peak))

private def saveProof (type value : Expr) : MetaM Expr :=
  mkAuxTheorem type value (kind? := some `memory_piece)

private def close (type : Expr) : TacticM Expr := do
  unless type.isAppOfArity ``Eq 3 && !type.hasMVar do
    throwError "memory assembly expects a fully specified equality"
  -- Check reflexivity against the requested equality directly in the kernel, once.
  -- Synchronous checking propagates a false candidate as an immediate tactic failure.
  withOptions (Lean.Elab.async.set · false) do
    saveProof type (← mkEqRefl type.getAppArgs[2]!)

private def uniqueInputs (inputs : Expr) : TacticM Expr := do
  let target ← mkEq (mkApp (mkConst ``Lifetimes.unique) inputs) (toExpr true)
  -- The usual input register already has a generic uniqueness proof. Replaying a
  -- quadratic duplicate scan here needlessly couples proof cost to the data width.
  let width ← mkFreshExprMVar (mkConst ``Nat)
  let candidate := mkApp (mkConst ``VerifiedResources.dataInputs_unique) width
  if ← isDefEq (← inferType candidate) target then
    let proof ← instantiateMVars candidate
    unless proof.hasMVar do return ← saveProof target proof
  close target

private def runExpr (timing env events state : Expr) : Expr :=
  mkApp4 (mkConst ``CallMemory.run) timing env events state

private def someState (state : Expr) : Expr :=
  mkApp2 (mkConst ``Option.some [levelZero]) (mkConst ``CallMemory.State) state

-- A complete primitive return has a linear proof rule. The native shape check selects a
-- candidate rule only: every premise and its agreement with the original event/state is checked.
private def wholeRelease? (timing env events before after : Expr)
    (envValue : String → Nat) (values : List Event)
    (state : CallMemory.State) : TacticM (Option Expr) := do
  let [.primitive op] := values | return none
  let .releaseAncilla count := op.kind | return none
  let keys := state.outside.live.map Lifetimes.Lease.key
  unless state.frames.isEmpty && state.peak == state.outside.peak &&
      Lifetimes.releasedKeys envValue op == keys &&
      WholeTraceSSA.ascending (keys.map (fun key ↦ (WholeTraceSSA.quantum key).code)) do
    return none
  let target ← mkEq (runExpr timing env events before) (someState after)
  let goal ← mkFreshExprMVar target
  let rule ← mkAppM ``WholeAllocationRelease.memory #[timing, env, before, toExpr op, toExpr count]
  let goals ← goal.mvarId!.apply rule
  let saved ← getGoals
  for premise in goals do
    setGoals [premise]
    evalTactic (← `(tactic| first | rfl | decide +kernel))
    unless (← getGoals).isEmpty do throwError "whole-allocation return has an unsolved premise"
  setGoals saved
  let proof ← instantiateMVars goal
  if proof.hasMVar then throwError "whole-allocation return has unresolved proof inputs"
  return some (← saveProof target proof)

private structure Segment where
  events : Expr
  before : Expr
  after : Expr
  executed : Expr

private structure Partition where
  chunks : Array Expr
  -- Reverse suffixes: element zero is [], and the last element is the full event list.
  suffixes : Array Expr
  exact : Expr

private def preparePartition (env actions : Expr) (envValue : String → Nat)
    (values : List CallMemory.Event) (segmentEvents : Nat) : TacticM Partition := do
  let original := mkApp2 (mkConst ``CallMemory.events) env actions
  let raw := mkApp (mkConst ``CallMemory.unsorted) actions
  let mut chunks : Array Expr := #[]
  let mut remaining := values
  while !remaining.isEmpty do
    chunks := chunks.push (← saveData (toExpr (remaining.take segmentEvents)))
    remaining := remaining.drop segmentEvents
  let mut suffixes := #[toExpr ([] : List CallMemory.Event)]
  for chunk in chunks.reverse do
    suffixes := suffixes.push (← saveData (← mkAppM ``List.append #[chunk, suffixes.back!]))
  let pieces := suffixes.back!
  let rawValues ← unsafe Meta.evalExpr (List CallMemory.Event)
    (toTypeExpr (List CallMemory.Event)) raw
  let partition ← if CallEventOrder.check envValue rawValues then do
      report "checking adjacent original event order"
      let checked ← close (← mkEq (mkApp2 (mkConst ``CallEventOrder.check) env raw) (toExpr true))
      let canonical := mkAppN (mkConst ``CallEventOrder.canonical) #[env, actions, checked]
      report "checking exact original event partition"
      let exactPieces ← close (← mkEq raw pieces)
      let trans ← mkAppM ``Eq.trans #[canonical, exactPieces]
      saveProof (← mkEq original pieces) trans
    else do
      report "checking exact canonical sorted event partition"
      close (← mkEq original pieces)
  pure ⟨chunks, suffixes, partition⟩

private def build (timing env actions inputs : Expr) : TacticM Expr := do
  let segmentEvents := sys.memoryAssembly.segmentEvents.get (← getOptions)
  if segmentEvents == 0 then throwError "memory assembly segment size must be positive"
  report "evaluating canonical sorted events"
  let original := mkApp2 (mkConst ``CallMemory.events) env actions
  let eventType := toTypeExpr (List CallMemory.Event)
  let values ← unsafe Meta.evalExpr (List CallMemory.Event) eventType original
  report s!"checking {values.length} events in segments of {segmentEvents}"
  let initial := mkApp (mkConst ``CallMemory.initial) inputs
  -- Evaluate the parameters once. Candidates then use the very same interpreter directly,
  -- without compiling a temporary native expression for every proof segment. Each candidate
  -- still has to satisfy the original run equation in the kernel below.
  let timingValue ← unsafe Meta.evalExpr SysParams (mkConst ``SysParams) timing
  let envValue ← unsafe Meta.evalExpr (String → Nat)
    (mkForall `key .default (mkConst ``String) (mkConst ``Nat)) env
  let initialValue ← unsafe Meta.evalExpr CallMemory.State (mkConst ``CallMemory.State) initial
  -- Discharge source ordering before accumulating thousands of state/proof declarations.
  -- Already ordered inputs use the proved stable-order identity, including exact tie ranks.
  let partition ← preparePartition env actions envValue values segmentEvents
  let dataCache ← IO.mkRef ({} : Std.HashMap Expr Expr)
  let mut before := initial
  let mut beforeValue := initialValue
  let mut remaining := values
  let mut segments : Array Segment := #[]
  while !remaining.isEmpty do
    if segments.size % 16 == 0 then report s!"checking segment {segments.size}"
    let eventValues := remaining.take segmentEvents
    let rest := remaining.drop segmentEvents
    let some value := CallMemory.run timingValue envValue eventValues beforeValue
      | throwError "memory assembly: canonical interpreter rejected segment {segments.size}"
    let segment ← Meta.withFreshCache do
      let events := partition.chunks[segments.size]!
      let computation := runExpr timing env events before
      -- Later contract admission computes with the final state. Compile that one literal
      -- independently, so it has no runtime dependency on intermediate proof-only data.
      let after ← if rest.isEmpty then
          mkAuxDefinitionFor (← mkAuxDeclName `memory_final) (toExpr value)
        else quoteState dataCache value
      let executed ← match ← wholeRelease? timing env events before after envValue
          eventValues beforeValue with
        | some proof => pure proof
        | none => close (← mkEq computation (someState after))
      pure (⟨events, before, after, executed⟩ : Segment)
    remaining := rest
    segments := segments.push segment
    before := segment.after
    beforeValue := value
    if segments.size % 16 == 0 then report s!"checked {segments.size} segments"
  report "joining checked segments"
  let final := before
  let mut pieces := partition.suffixes[0]!
  let mut executed ← close (← mkEq (runExpr timing env pieces final) (someState final))
  for i in [:segments.size] do
    let some segment := segments[segments.size - 1 - i]?
      | throwError "memory assembly lost a checked segment"
    let proof := mkAppN (mkConst ``executed_append)
      #[timing, env, segment.events, pieces, segment.before, segment.after, final,
        segment.executed, executed]
    -- Reuse the exact data partition already connected to the canonical event list.
    pieces := partition.suffixes[i + 1]!
    executed ← saveProof
      (← mkEq (runExpr timing env pieces segment.before) (someState final)) proof
  report "checking unique inputs"
  let exactRun := mkAppN (mkConst ``executed_exact)
    #[timing, env, original, pieces, initial, final, partition.exact, executed]
  let unique ← uniqueInputs inputs
  report "checking closed frames"
  let closed ← close (← mkEq (mkApp (mkConst ``State.frames) final)
    (toExpr ([] : List (Nat × Summary))))
  return mkAppN (mkConst ``Certificate.mk)
    #[timing, env, actions, inputs, final, exactRun, unique, closed]

private def singleDataCall? (timing env actions inputs : Expr)
    (values : List CallMemory.Action) : TacticM (Option Expr) := do
  let [.call summary] := values | return none
  unless summary.outputs.isEmpty do return none
  let width ← mkFreshExprMVar (mkConst ``Nat)
  unless ← isDefEq (mkApp (mkConst ``VerifiedResources.dataInputs) width) inputs do return none
  let width ← instantiateMVars width
  if width.hasMVar then return none
  report "applying the closed-call theorem to the caller register"
  let target := mkAppN (mkConst ``Certificate) #[timing, env, actions, inputs]
  let result ← mkFreshExprMVar target
  let rule := mkAppN (mkConst ``ClosedCallMemoryOne.certificate)
    #[timing, env, width, toExpr summary]
  let obligations ← result.mvarId!.apply rule
  for obligation in obligations do
    let statement ← instantiateMVars (← obligation.getType)
    obligation.assign (← close statement)
  let proof ← instantiateMVars result
  if proof.hasMVar then throwError "closed call admission has unresolved obligations"
  return some proof

syntax "call_memory_by_parts" : tactic
syntax "call_memory_cached" : tactic
elab_rules : tactic
  | `(tactic| call_memory_by_parts) => do
    let goal ← getMainGoal
    let pending := (← getGoals).drop 1
    goal.withContext do
      let target ← whnf (← goal.getType)
      unless target.isAppOfArity ``Certificate 4 do
        throwError "call_memory_by_parts expects the canonical CallMemory.Certificate"
      let args := target.getAppArgs
      goal.assign (← build args[0]! args[1]! args[2]! args[3]!)
    setGoals pending

elab_rules : tactic
  | `(tactic| call_memory_cached) => do
    let goal ← getMainGoal
    let pending := (← getGoals).drop 1
    goal.withContext do
      let target ← whnf (← goal.getType)
      unless target.isAppOfArity ``Certificate 4 do
        throwError "call_memory_cached expects the canonical CallMemory.Certificate"
      let args := target.getAppArgs
      let type := toTypeExpr (List CallMemory.Action)
      let values ← unsafe Meta.evalExpr (List CallMemory.Action) type args[2]!
      report s!"caching {values.length} immediate memory actions"
      let cached ← mkAuxDefinitionFor (← mkAuxDeclName `memory_actions) (toExpr values)
      -- Exactly one source equality is checked before boundary replay. Reflected
      -- data alone cannot authorize different borrowing, private slots or returns.
      report "checking cached actions against the source"
      let same ← close (← mkEq cached args[2]!)
      report "cached actions agree with the source"
      let saved ← match ← singleDataCall? args[0]! args[1]! cached args[3]! values with
        | some proof => pure proof
        | none => build args[0]! args[1]! cached args[3]!
      goal.assign (← mkAppM ``reindex #[saved, args[2]!, same])
    setGoals pending

#verify_clean executed_append
#verify_clean executed_exact
#verify_clean certify_eq
#verify_clean reindex
end FormalRV.QParamSpecSys.CallMemoryAssembly
