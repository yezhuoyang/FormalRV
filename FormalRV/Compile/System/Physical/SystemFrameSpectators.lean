import FormalRV.Compile.System.Physical.SystemFrameExecution
import FormalRV.Compile.System.Physical.SystemFramedInstrument
import FormalRV.QParamSpecSys.Instrument.SystemInstrumentSummary

/-! Lift the executable data-frame extension to arbitrary coherent caller spectators.
All diagonal and off-diagonal blocks commute with the existing executor, including records,
guards, loops, opaque calls and errors. A local gadget summary can be reused without assuming
that its data are unentangled. This is quantum transport, not resource admission. -/
namespace FormalRV.Compile.SystemFrameSpectators

open Matrix FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.QParamPPM.Instrument
open FormalRV.Framework.PauliSem SystemInstrument SystemInstrumentTransport
open SystemInstrumentSummary SignedPauliMatrix
open scoped Kronecker
set_option autoImplicit false

variable {S : Type*} [Fintype S] [DecidableEq S]

abbrev Density (width : Nat) := Matrix (S × Fin (2 ^ width)) (S × Fin (2 ^ width)) ℂ

noncomputable def step (width : Nat) (env : Environment) (op : SysOp) (word : PauliString) :
    Step (Density (S := S) width) := fun state ↦
  if selected env op.reads state.records then
    SystemInstrumentQuantum.unitary (1 ⊗ₖ signedMatrix width word) state
  else pureStep state

noncomputable def leaf (width base : Nat) (fallback : Leaf (Density (S := S) width)) :
    Leaf (Density (S := S) width) := fun env offset op ↦
  if op.kind = .pauliFrameUpdate then
    match SystemFrameExecution.read width base env op with
    | none => fun _ ↦ .error .unsupportedLeaf
    | some word => step width env op word
  else fallback env offset op

theorem step_block (width : Nat) (env : Environment) (op : SysOp) (word : PauliString)
    (a b : S) :
    Transports (fun ρ ↦ SystemChannelFrame.block ρ a b) (step width env op word)
      (SystemFrameExecution.step width env op word) := by
  intro state
  dsimp only [step, SystemFrameExecution.step, stateMap]
  split
  · exact SystemInstrumentBlock.unitary_block (signedMatrix width word) a b state
  · exact SystemInstrumentTransport.pure _ state

theorem leaf_block (width base : Nat) (large : Leaf (Density (S := S) width))
    (small : Leaf (AddressedPauliMatrix.Density width)) (a b : S)
    (fallback : ∀ env offset op, Transports (fun ρ ↦ SystemChannelFrame.block ρ a b)
      (large env offset op) (small env offset op))
    (env : Environment) (offset : Nat) (op : SysOp) :
    Transports (fun ρ ↦ SystemChannelFrame.block ρ a b)
      (leaf width base large env offset op)
      (SystemFrameExecution.leaf width base small env offset op) := by
  unfold leaf SystemFrameExecution.leaf
  split
  · cases SystemFrameExecution.read width base env op with
    | none => exact SystemInstrumentTransport.error _ _
    | some word => exact step_block width env op word a b
  · exact fallback env offset op

/-- Arbitrary control syntax reuses the generic interpreter theorem; call contracts stay local. -/
theorem run_block (width base : Nat) (large : Leaf (Density (S := S) width))
    (small : Leaf (AddressedPauliMatrix.Density width)) (a b : S)
    (fallback : ∀ env offset op, Transports (fun ρ ↦ SystemChannelFrame.block ρ a b)
      (large env offset op) (small env offset op))
    (ca : Calls (Density (S := S) width)) (cb : Calls (AddressedPauliMatrix.Density width))
    (calls : ∀ name args offset, Transports (fun ρ ↦ SystemChannelFrame.block ρ a b)
      (ca name args offset) (cb name args offset))
    (env : Environment) (offset : Nat) (program : SysProg) :
    Transports (fun ρ ↦ SystemChannelFrame.block ρ a b)
      (run (leaf width base large) ca env offset program)
      (run (SystemFrameExecution.leaf width base small) cb env offset program) :=
  run_all _ _ _ ca cb (leaf_block width base large small a b fallback) calls env offset program

theorem execute_block (width base : Nat) (large : Leaf (Density (S := S) width))
    (small : Leaf (AddressedPauliMatrix.Density width)) (a b : S)
    (fallback : ∀ env offset op, Transports (fun ρ ↦ SystemChannelFrame.block ρ a b)
      (large env offset op) (small env offset op))
    (gadgets : List SysGadget) (globals : Materialize.Bindings) (fuel : Nat)
    (env : Environment) (offset : Nat) (program : SysProg) :
    Transports (fun ρ ↦ SystemChannelFrame.block ρ a b)
      (execute (leaf width base large) gadgets globals fuel env offset program)
      (execute (SystemFrameExecution.leaf width base small) gadgets globals fuel env offset
        program) :=
  execute_all _ _ _ gadgets globals (leaf_block width base large small a b fallback)
    fuel env offset program

/-- A proved local summary determines the complete caller result through all coherent blocks. -/
theorem summary [Nonempty S] (width base : Nat) (large : Leaf (Density (S := S) width))
    (small : Leaf (AddressedPauliMatrix.Density width))
    (fallback : ∀ a b env offset op, Transports (fun ρ ↦ SystemChannelFrame.block ρ a b)
      (large env offset op) (small env offset op))
    (gadgets : List SysGadget) (globals : Materialize.Bindings) (fuel : Nat)
    (env : Environment) (offset : Nat) (program : SysProg)
    (localSummary : Summary (AddressedPauliMatrix.Density width))
    (callerSummary : Summary (Density (S := S) width))
    (proved : Realizes (execute (SystemFrameExecution.leaf width base small) gadgets globals
      fuel env offset program) localSummary)
    (images : ∀ state a b,
      resultMap (fun ρ ↦ SystemChannelFrame.block ρ a b) (.ok (callerSummary state)) =
        .ok (localSummary (stateMap (fun ρ ↦ SystemChannelFrame.block ρ a b) state))) :
    Realizes (execute (leaf width base large) gadgets globals fuel env offset program)
      callerSummary := by
  intro state
  apply SystemInstrumentBlock.results_joint
  intro a b
  rw [execute_block width base large small a b (fallback a b) gadgets globals fuel env offset
    program, proved]
  exact (images state a b).symm

#verify_clean step_block
#verify_clean leaf_block
#verify_clean run_block
#verify_clean execute_block
#verify_clean summary

end FormalRV.Compile.SystemFrameSpectators
