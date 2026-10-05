import FormalRV.Compile.System.Physical.SystemInterleavedPreparation
import FormalRV.Compile.System.Physical.SystemPreparationContract

/-! A checked mixed live prefix and its original continuation. Only the quantum proof groups
disjoint preparations before gates; every scheduled instruction and its timestamp remains in
the input list. Complete initialization and machine admission are separate local obligations. -/
namespace FormalRV.Compile.SystemInterleavedPlan

set_option autoImplicit false

open Matrix FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.QParamPPM.Instrument
open SystemPhysicalInstrument SystemInstrument SystemInstrumentQuantum SystemInstrumentSequence
open SystemInterleavedPreparation

structure Plan {n : Nat} (env : String → Nat) (block : SystemEncoder.Block n)
    (ops : List SysOp) where
  live : List SysOp
  continuation : List SysOp
  view : View n
  exactSplit : ops = live ++ continuation
  liveRead : SystemInterleavedPreparation.read env block live = some view
  recognized : ops.all (fun op ↦ (SystemPhysicalInstrument.read env block op).isSome) = true

def isLive (op : SysOp) : Bool :=
  SystemPreparationPlan.isAllocation op || SystemPreparationPlan.isWord op

def read {n : Nat} (env : String → Nat) (block : SystemEncoder.Block n) (ops : List SysOp) :
    Option (Plan env block ops) := do
  if recognized : ops.all (fun op ↦ (SystemPhysicalInstrument.read env block op).isSome) = true then
    let live := ops.takeWhile isLive
    let continuation := ops.dropWhile isLive
    match liveRead : SystemInterleavedPreparation.read env block live with
    | none => none
    | some view => some {
        live, continuation, view, liveRead, recognized
        exactSplit := List.takeWhile_append_dropWhile.symm }
  else none

variable {n : Nat} {env : String → Nat} {block : SystemEncoder.Block n} {ops : List SysOp}

def Initializes (plan : Plan env block ops) : Prop :=
  ∀ ρ, resetWires plan.view.prepared ρ =
    Matrix.trace ρ • PreparationExecution.pureDensity (EncoderZeroState.state (n + 2))

/-- The mixed reader's reset inventory supplies the complete initialization proof. -/
theorem initializes_checked (plan : Plan env block ops)
    (accepted : SystemResetCoverage.covers plan.view.prepared = true) : Initializes plan :=
  SystemResetCoverage.checked plan.view.prepared accepted

noncomputable def density (plan : Plan env block ops) :=
  PreparationExecution.pureDensity (plan.view.operator *ᵥ EncoderZeroState.state (n + 2))

theorem Plan.leaves (plan : Plan env block ops) (offset : Nat) :
    ∀ op ∈ ops, Succeeds (leaf block env offset op) := by
  intro op member
  have known := List.all_eq_true.mp plan.recognized op member
  exact SystemPhysicalWord.read_succeeds env block op _ (Option.some_get known).symm offset

theorem live_initialized (plan : Plan env block ops) (initializes : Initializes plan)
    (calls : Calls (Matrix (Fin (2 ^ (n + 2))) (Fin (2 ^ (n + 2))) ℂ))
    (offset : Nat) (state : DensityState (Fin (2 ^ (n + 2)))) :
    run (leaf block) calls env offset (Materialize.asProgram plan.live) state =
      .ok [{quantum := Matrix.trace state.quantum • density plan, records := state.records}] := by
  rw [SystemInterleavedPreparation.read_run _ _ _ _ plan.liveRead]
  exact SystemPreparationContract.unitary_initialized _ _ initializes state

theorem run_initialized (plan : Plan env block ops) (initializes : Initializes plan)
    (calls : Calls (Matrix (Fin (2 ^ (n + 2))) (Fin (2 ^ (n + 2))) ℂ))
    (offset : Nat) (state : DensityState (Fin (2 ^ (n + 2)))) :
    run (leaf block) calls env offset (Materialize.asProgram ops) state =
      run (leaf block) calls env offset (Materialize.asProgram plan.continuation)
        ⟨Matrix.trace state.quantum • density plan, state.records⟩ := by
  conv_lhs => rw [plan.exactSplit]
  rw [program_append _ _ _ _ _ _ (fun op member ↦ plan.leaves offset op (by
      rw [plan.exactSplit]; exact List.mem_append_left _ member)),
    live_initialized plan initializes]
  simp only [follow, collect]
  obtain ⟨outputs, h⟩ := program_succeeds (leaf block) calls env offset plan.continuation
    (fun op member ↦ plan.leaves offset op (by
      rw [plan.exactSplit]; exact List.mem_append_right _ member))
      ⟨Matrix.trace state.quantum • density plan, state.records⟩
  simp only [h, List.append_nil]

#verify_clean read
#verify_clean initializes_checked
#verify_clean Plan.leaves
#verify_clean live_initialized
#verify_clean run_initialized

end FormalRV.Compile.SystemInterleavedPlan
