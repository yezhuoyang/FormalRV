import FormalRV.Compile.System.Physical.SystemNativeInstrument

/-! A common, decidable physical identity for local gadget readers of different widths.
Unused partner wires in one-site tableau instructions are erased; actual gate operands,
measurement destinations and allocation order are retained. Routing/decoding remain ideal
services here, with independent resource and protocol obligations on the original trace. -/
namespace FormalRV.Compile.SystemNativeIdentity

set_option autoImplicit false

open Matrix FormalRV.Framework FormalRV.QParamSpecSys FormalRV.QParamPPM.Instrument
open SystemPhysicalArena SystemPhysicalInstrument SystemInstrumentTransport SystemInstrumentQuantum

inductive Identity (width : Nat) where
  | single (q : Fin width) (gate : SignedEncoderPrimitives.Single)
  | cnot (control target : Fin width)
  | prepare (qs : List (Fin width))
  | retire (qs : List (Fin width))
  | measure (q : Fin width) (reg : FormalRV.QParamPPM.CReg) (index : Nat)
  | service
  deriving DecidableEq

def identify {n : Nat} {space : Space} {arena : SystemEncoder.Block n}
    (c : Certificate space arena) : Action n → Identity space.width
  | .gate a => match a.gate with
    | .control g => .single (c.ports a.control) g
    | .target g => .single (c.ports a.target) g
    | .cnot => .cnot (c.ports a.control) (c.ports a.target)
  | .prepare qs => .prepare (qs.map c.ports)
  | .retire qs => .retire (qs.map c.ports)
  | .measure q reg index => .measure (c.ports q) reg index
  | .service => .service

noncomputable def Identity.step {width : Nat} : Identity width →
    Step (Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ)
  | .single q g => unitary (pad_u width (width - q.val - 1) (SignedEncoderPrimitives.gate g))
  | .cnot c t => unitary (FormalRV.PauliRotation.applyMat width (.CX c.val t.val))
  | .prepare qs | .retire qs => channel (resetWires qs)
  | .measure q reg index => SystemInstrumentQuantum.measure
      (FormalRV.PauliRotation.axisMat width [⟨q.val, .z⟩]) reg index
  | .service => pureStep

theorem identify_step {n : Nat} {space : Space} {arena : SystemEncoder.Block n}
    (c : Certificate space arena) (action : Action n) :
    (identify c action).step = SystemNativeInstrument.step c action := by
  cases action with
  | gate a => rcases a with ⟨control, target, distinct, gate⟩; cases gate <;> rfl
  | prepare | retire | measure | service => rfl

def read {n : Nat} {space : Space} {arena : SystemEncoder.Block n}
    (c : Certificate space arena) (env : String → Nat) (op : FormalRV.System.SysProg.SysOp) :=
  (SystemPhysicalInstrument.read env arena op).map (identify c)

theorem leaf_read {n : Nat} {space : Space} {arena : SystemEncoder.Block n}
    (c : Certificate space arena) (env : String → Nat) (offset : Nat)
    (op : FormalRV.System.SysProg.SysOp) :
    SystemNativeInstrument.leaf c env offset op =
      match read c env op with
      | none => fun _ ↦ .error .unsupportedLeaf
      | some identity => identity.step := by
  unfold SystemNativeInstrument.leaf read
  cases SystemPhysicalInstrument.read env arena op with
  | none => rfl
  | some action => exact (identify_step c action).symm

variable {n m : Nat} {space : Space}
  {localArena : SystemEncoder.Block n} {callerArena : SystemEncoder.Block m}

/-- Failure on both sides is not an admission: the local reader must accept the operation. -/
def agrees (localProof : Certificate space localArena) (caller : Certificate space callerArena)
    (env : String → Nat) (op : FormalRV.System.SysProg.SysOp) : Bool :=
  match read localProof env op with
  | none => false
  | some identity => decide (read caller env op = some identity)

theorem agrees_sound (localProof : Certificate space localArena)
    (caller : Certificate space callerArena) (env : String → Nat)
    (op : FormalRV.System.SysProg.SysOp) (accepted : agrees localProof caller env op = true) :
    ∃ identity, read localProof env op = some identity ∧ read caller env op = some identity := by
  unfold agrees at accepted
  split at accepted
  · contradiction
  next identity found => exact ⟨identity, found, of_decide_eq_true accepted⟩

theorem agrees_leaf (localProof : Certificate space localArena)
    (caller : Certificate space callerArena) (env : String → Nat) (offset : Nat)
    (op : FormalRV.System.SysProg.SysOp) (accepted : agrees localProof caller env op = true) :
    SystemNativeInstrument.leaf localProof env offset op =
      SystemNativeInstrument.leaf caller env offset op := by
  obtain ⟨identity, localRead, callerRead⟩ := agrees_sound localProof caller env op accepted
  rw [leaf_read, leaf_read, localRead, callerRead]

#verify_clean identify_step
#verify_clean leaf_read
#verify_clean agrees_sound
#verify_clean agrees_leaf

end FormalRV.Compile.SystemNativeIdentity
