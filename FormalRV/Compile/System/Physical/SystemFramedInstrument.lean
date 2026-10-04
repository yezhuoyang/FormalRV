import FormalRV.Compile.System.Physical.SystemInstrumentBlock

/-! The strict physical reader with identity caller spectators. The same branch-sensitive
executor interprets control and lexical calls. Every coherent caller block simulates the local
instrument, including unsupported-instruction errors; no outcome or record is discarded. -/
namespace FormalRV.Compile.SystemFramedInstrument

set_option autoImplicit false

open Matrix FormalRV.QParamPPM.Instrument FormalRV.QParamSpecSys FormalRV.System.SysProg
open SystemInstrumentTransport SystemInstrumentQuantum SystemChannelFrame
open SystemPhysicalInstrument SystemInstrumentBlock
open scoped Kronecker

variable {S : Type*} [Fintype S] [DecidableEq S]

noncomputable def step {n : Nat} : Action n →
    Step (Matrix (S × Fin (2 ^ (n + 2))) (S × Fin (2 ^ (n + 2))) ℂ)
  | .gate instruction => unitary (1 ⊗ₖ EncoderExecution.operator instruction)
  | .prepare qs | .retire qs => channel (frame (SystemPhysicalKraus.resets qs)).run
  | .measure q reg index => measure
      (1 ⊗ₖ FormalRV.PauliRotation.axisMat (n + 2) [⟨q.val, .z⟩]) reg index
  | .service => pureStep

theorem step_block {n : Nat} (action : Action n) (a b : S) :
    Transports (fun ρ ↦ SystemChannelFrame.block ρ a b) (step action) action.step := by
  cases action with
  | gate instruction => exact unitary_block _ a b
  | prepare qs | retire qs =>
    have h := kraus_block (SystemPhysicalKraus.resets qs) a b
    have same : (SystemPhysicalKraus.resets qs).run = resetWires qs :=
      funext (SystemPhysicalKraus.resets_run qs)
    simpa only [same, step, Action.step] using h
  | measure q reg index => exact measurement_block _ a b reg index
  | service => exact SystemInstrumentTransport.pure _

noncomputable def leaf {n : Nat} (arena : SystemEncoder.Block n) :
    SystemInstrument.Leaf (Matrix (S × Fin (2 ^ (n + 2))) (S × Fin (2 ^ (n + 2))) ℂ) :=
  fun env _ op ↦ match SystemPhysicalInstrument.read env arena op with
    | none => fun _ ↦ .error .unsupportedLeaf
    | some action => step action

theorem leaf_block {n : Nat} (arena : SystemEncoder.Block n) (a b : S)
    (env : String → Nat) (offset : Nat) (op : SysOp) :
    Transports (fun ρ ↦ SystemChannelFrame.block ρ a b) (leaf arena env offset op)
      (SystemPhysicalInstrument.leaf arena env offset op) := by
  unfold leaf SystemPhysicalInstrument.leaf
  cases found : SystemPhysicalInstrument.read env arena op with
  | none => simp only [found]; exact SystemInstrumentTransport.error _ _
  | some action => simp only [found]; exact step_block action a b

/-- Local call contracts suffice: callers do not reopen the callee's implementation. -/
theorem run_block {n : Nat} (arena : SystemEncoder.Block n) (a b : S)
    (ca : SystemInstrument.Calls
      (Matrix (S × Fin (2 ^ (n + 2))) (S × Fin (2 ^ (n + 2))) ℂ))
    (cb : SystemInstrument.Calls (Matrix (Fin (2 ^ (n + 2))) (Fin (2 ^ (n + 2))) ℂ))
    (calls : ∀ name args offset, Transports (fun ρ ↦ SystemChannelFrame.block ρ a b)
      (ca name args offset) (cb name args offset))
    (env : String → Nat) (offset : Nat) (program : SysProg) :
    Transports (fun ρ ↦ SystemChannelFrame.block ρ a b)
      (SystemInstrument.run (leaf arena) ca env offset program)
      (SystemInstrument.run (SystemPhysicalInstrument.leaf arena) cb env offset program) :=
  SystemInstrumentTransport.run_all _ _ _ ca cb (leaf_block arena a b) calls env offset program

/-- Actual dispatch handles every control constructor, including failed and recursive calls. -/
theorem execute_block {n : Nat} (arena : SystemEncoder.Block n) (a b : S)
    (gadgets : List SysGadget) (globals : Materialize.Bindings) (fuel : Nat)
    (env : String → Nat) (offset : Nat) (program : SysProg) :
    Transports (fun ρ ↦ SystemChannelFrame.block ρ a b)
      (SystemInstrument.execute (leaf arena) gadgets globals fuel env offset program)
      (SystemInstrument.execute (SystemPhysicalInstrument.leaf arena) gadgets globals fuel
        env offset program) :=
  execute_all _ _ _ gadgets globals (leaf_block arena a b) fuel env offset program

#verify_clean step_block
#verify_clean leaf_block
#verify_clean run_block
#verify_clean execute_block

end FormalRV.Compile.SystemFramedInstrument
