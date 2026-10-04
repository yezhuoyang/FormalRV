import FormalRV.Compile.System.Physical.SystemPhysicalWord
import FormalRV.QParamSpecSys.Instrument.SystemInstrumentFlatten

/-! Reconstruct a live preparation boundary without instruction indices. Every allocation,
gate, service and continuation instruction is retained in the original order and checked by
the same physical reader as execution. This reconstructs straight-line physical preparation;
source binding, complete initialization, logical correctness and resource admission are
separate local contracts, never inferred just from an opcode split. -/
namespace FormalRV.Compile.SystemPreparationPlan

set_option autoImplicit false

open Matrix FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.QParamPPM.Instrument
open SystemPhysicalInstrument SystemInstrument SystemInstrumentQuantum SystemControlled
open SystemInstrumentSequence SystemInstrumentTransport

def isAllocation (op : SysOp) : Bool :=
  match op.kind with
  | .requestAncilla _ => true
  | _ => false

def isWord (op : SysOp) : Bool :=
  match op.kind with
  | .gate1q _ | .gate2q _ | .route => true
  | _ => false

def allocations {n : Nat} (env : String → Nat) (block : SystemEncoder.Block n) :
    List SysOp → Option (List (Fin (n + 2)))
  | [] => some []
  | op :: ops => do
    match ← SystemPhysicalInstrument.read env block op with
    | .prepare qs => return qs ++ (← allocations env block ops)
    | _ => none

theorem resets_append {width : Nat} (xs ys : List (Fin width))
    (ρ : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ) :
    resetWires (xs ++ ys) ρ = resetWires ys (resetWires xs ρ) := by
  exact List.foldl_append

theorem allocations_run {n : Nat} (env : String → Nat) (block : SystemEncoder.Block n)
    (ops : List SysOp) (qs : List (Fin (n + 2)))
    (accepted : allocations env block ops = some qs)
    (calls : Calls (Matrix (Fin (2 ^ (n + 2))) (Fin (2 ^ (n + 2))) ℂ))
    (offset : Nat) (state : DensityState (Fin (2 ^ (n + 2)))) :
    run (leaf block) calls env offset (Materialize.asProgram ops) state =
      channel (resetWires qs) state := by
  induction ops generalizing qs state with
  | nil => cases Option.some.inj accepted; rfl
  | cons op ops ih =>
    obtain ⟨action, ha, rest⟩ := Option.bind_eq_some_iff.mp accepted
    cases action <;> simp only at rest <;> try contradiction
    case prepare head =>
      obtain ⟨tail, ht, he⟩ := Option.bind_eq_some_iff.mp rest
      cases Option.some.inj he
      change follow (leaf block env offset op state)
        (run (leaf block) calls env offset (Materialize.asProgram ops)) = _
      simp only [leaf, ha, Action.step, channel, follow, collect]
      rw [ih tail ht]
      simp only [channel, List.append_nil, resets_append]

structure Plan {n : Nat} (env : String → Nat) (block : SystemEncoder.Block n)
    (ops : List SysOp) where
  initial : List SysOp
  word : List SysOp
  continuation : List SysOp
  prepared : List (Fin (n + 2))
  gates : List (SignedEncoderTableau.Instruction n)
  exactSplit : ops = (initial ++ word) ++ continuation
  initialRead : allocations env block initial = some prepared
  wordRead : SystemPhysicalWord.read env block word = some gates
  recognized : ops.all (fun op ↦ (SystemPhysicalInstrument.read env block op).isSome) = true

/-- A strict physical scan supplies both boundaries. No unrecognized suffix is discarded. -/
def read {n : Nat} (env : String → Nat) (block : SystemEncoder.Block n) (ops : List SysOp) :
    Option (Plan env block ops) := do
  if recognized : ops.all (fun op ↦ (SystemPhysicalInstrument.read env block op).isSome) = true then
    let initial := ops.takeWhile isAllocation
    let remaining := ops.dropWhile isAllocation
    let word := remaining.takeWhile isWord
    let continuation := remaining.dropWhile isWord
    match initialRead : allocations env block initial with
    | none => none
    | some prepared =>
      match wordRead : SystemPhysicalWord.read env block word with
      | none => none
      | some gates => some {
          initial, word, continuation, prepared, gates, initialRead, wordRead, recognized
          exactSplit := by
            dsimp only [initial, word, continuation, remaining]
            rw [List.append_assoc, List.takeWhile_append_dropWhile,
              List.takeWhile_append_dropWhile] }
  else none

def Plan.live {n : Nat} {env : String → Nat} {block : SystemEncoder.Block n} {ops : List SysOp}
    (plan : Plan env block ops) : List SysOp := plan.initial ++ plan.word

noncomputable def Plan.operator {n : Nat} {env : String → Nat} {block : SystemEncoder.Block n}
    {ops : List SysOp} (plan : Plan env block ops) :=
  chronologicalProduct (plan.gates.map EncoderExecution.operator)

theorem Plan.leaves {n : Nat} {env : String → Nat} {block : SystemEncoder.Block n}
    {ops : List SysOp} (plan : Plan env block ops) (offset : Nat) :
    ∀ op ∈ ops, Succeeds (leaf block env offset op) := by
  intro op member
  have known := List.all_eq_true.mp plan.recognized op member
  exact SystemPhysicalWord.read_succeeds env block op _ (Option.some_get known).symm offset

theorem Plan.live_leaves {n : Nat} {env : String → Nat} {block : SystemEncoder.Block n}
    {ops : List SysOp} (plan : Plan env block ops) (offset : Nat) :
    ∀ op ∈ plan.live, Succeeds (leaf block env offset op) := by
  intro op member
  apply plan.leaves offset op
  rw [plan.exactSplit]
  exact List.mem_append_left _ member

theorem Plan.live_run {n : Nat} {env : String → Nat} {block : SystemEncoder.Block n}
    {ops : List SysOp} (plan : Plan env block ops)
    (calls : Calls (Matrix (Fin (2 ^ (n + 2))) (Fin (2 ^ (n + 2))) ℂ))
    (offset : Nat) (state : DensityState (Fin (2 ^ (n + 2)))) :
    run (leaf block) calls env offset (Materialize.asProgram plan.live) state =
      unitary plan.operator (⟨resetWires plan.prepared state.quantum, state.records⟩) := by
  rw [Plan.live, program_append _ _ _ _ _ _
    (fun op member ↦ plan.live_leaves offset op (List.mem_append_left _ member)),
    allocations_run _ _ _ _ plan.initialRead]
  simp only [channel, follow, collect]
  rw [SystemPhysicalWord.execute_word _ _ _ _ plan.wordRead]
  simp only [SystemInstrumentQuantum.unitary, List.append_nil]
  rfl

/-- Caller composition uses the checked live contract and keeps the complete continuation. -/
theorem Plan.run {n : Nat} {env : String → Nat} {block : SystemEncoder.Block n}
    {ops : List SysOp} (plan : Plan env block ops)
    (calls : Calls (Matrix (Fin (2 ^ (n + 2))) (Fin (2 ^ (n + 2))) ℂ))
    (offset : Nat) (state : DensityState (Fin (2 ^ (n + 2)))) :
    run (leaf block) calls env offset (Materialize.asProgram ops) state =
      follow (unitary plan.operator
        ⟨resetWires plan.prepared state.quantum, state.records⟩)
        (run (leaf block) calls env offset (Materialize.asProgram plan.continuation)) := by
  conv_lhs => rw [plan.exactSplit]
  change SystemInstrument.run (leaf block) calls env offset
    (Materialize.asProgram (plan.live ++ plan.continuation)) state = _
  rw [program_append _ _ _ _ _ _ (plan.live_leaves offset), plan.live_run]

#verify_clean resets_append
#verify_clean allocations_run
#verify_clean read
#verify_clean Plan.leaves
#verify_clean Plan.live_leaves
#verify_clean Plan.live_run
#verify_clean Plan.run

end FormalRV.Compile.SystemPreparationPlan
