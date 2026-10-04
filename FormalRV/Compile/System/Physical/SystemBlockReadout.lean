import FormalRV.Compile.System.Physical.SystemPhysicalSuccess

/-! Bounded readout from the existing strict physical reader into a block of any width.
The encoder-oriented reader uses two extra mathematical coordinates. This adapter admits
only measurements within the actual block width, so zero/one-qubit blocks do not require
extra declared storage. All operand, annotation, record-band and decoder checks are reused.
Quantum actions are the existing projective instrument and identity service. Lifetime,
decoded readiness, bandwidth and machine admission remain separate canonical obligations.
-/
namespace FormalRV.Compile.SystemBlockReadout
open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.QParamPPM.Instrument
open SystemInstrument SystemInstrumentQuantum

inductive Action (width : Nat) where
  | measure (wire : Fin width) (reg : FormalRV.QParamPPM.CReg) (index : Nat)
  | service

def handled : SysOpKind → Bool
  | .measure 1 | .decodeSyndrome _ => true
  | _ => false

def read {width : Nat} (env : Environment) (block : SystemEncoder.Block width)
    (op : SysOp) : Option (Action width) :=
  match op.kind with
  | .measure 1 => match SystemPhysicalInstrument.read env block op with
      | some (.measure q reg index) =>
          if inside : q.val < width then some (.measure ⟨q.val, inside⟩ reg index) else none
      | _ => none
  | .decodeSyndrome _ => match SystemPhysicalInstrument.read env block op with
      | some .service => some .service
      | _ => none
  | _ => none

noncomputable def Action.step {width : Nat} : Action width →
    Step (AddressedPauliMatrix.Density width)
  | .measure q reg index => SystemInstrumentQuantum.measure
      (FormalRV.PauliRotation.axisMat width [⟨q.val, .z⟩]) reg index
  | .service => pureStep

noncomputable def leaf {width : Nat} (block : SystemEncoder.Block width)
    (fallback : Leaf (AddressedPauliMatrix.Density width)) :
    Leaf (AddressedPauliMatrix.Density width) := fun env offset op ↦
  if handled op.kind then
    match read env block op with
    | none => fun _ ↦ .error .unsupportedLeaf
    | some action => action.step
  else fallback env offset op

theorem measurement {width : Nat} (env : Environment) (block : SystemEncoder.Block width)
    (op : SysOp) (q : Fin (width + 2)) (reg : FormalRV.QParamPPM.CReg) (index : Nat)
    (kind : op.kind = .measure 1)
    (accepted : SystemPhysicalInstrument.read env block op = some (.measure q reg index))
    (inside : q.val < width) :
    read env block op = some (.measure ⟨q.val, inside⟩ reg index) := by
  simp only [read, kind, accepted, dif_pos inside]

theorem outside_rejected {width : Nat} (env : Environment) (block : SystemEncoder.Block width)
    (op : SysOp) (q : Fin (width + 2)) (reg : FormalRV.QParamPPM.CReg) (index : Nat)
    (kind : op.kind = .measure 1)
    (accepted : SystemPhysicalInstrument.read env block op = some (.measure q reg index))
    (outside : width ≤ q.val) : read env block op = none := by
  simp only [read, kind, accepted, dif_neg (Nat.not_lt.mpr outside)]

theorem decoder {width : Nat} (env : Environment) (block : SystemEncoder.Block width)
    (op : SysOp) (rounds : FormalRV.QEC.Parametric.IdxExpr)
    (kind : op.kind = .decodeSyndrome rounds)
    (accepted : SystemPhysicalInstrument.read env block op = some .service) :
    read env block op = some .service := by simp only [read, kind, accepted]

/-- Every successful bounded read retains a successful validation by the existing reader. -/
theorem original_accepts {width : Nat} (env : Environment) (block : SystemEncoder.Block width)
    (op : SysOp) (action : Action width) (accepted : read env block op = some action) :
    (SystemPhysicalInstrument.read env block op).isSome = true := by
  unfold read at accepted
  split at accepted
  all_goals first
    | contradiction
    | cases found : SystemPhysicalInstrument.read env block op with
      | none => simp [found] at accepted
      | some old => rfl

theorem checked_execution {width : Nat} (block : SystemEncoder.Block width)
    (fallback : Leaf (AddressedPauliMatrix.Density width)) (env : Environment)
    (offset : Nat) (op : SysOp) (action : Action width)
    (selected : handled op.kind = true) (accepted : read env block op = some action) :
    leaf block fallback env offset op = action.step := by
  simp only [leaf, selected, if_true, accepted]

theorem checked_succeeds {width : Nat} (block : SystemEncoder.Block width)
    (fallback : Leaf (AddressedPauliMatrix.Density width)) (env : Environment)
    (offset : Nat) (op : SysOp) (action : Action width)
    (selected : handled op.kind = true) (accepted : read env block op = some action) :
    SystemInstrumentSequence.Succeeds (leaf block fallback env offset op) := by
  rw [checked_execution block fallback env offset op action selected accepted]
  intro state
  cases action <;> exact ⟨_, rfl⟩

#verify_clean measurement
#verify_clean outside_rejected
#verify_clean decoder
#verify_clean original_accepts
#verify_clean checked_execution
#verify_clean checked_succeeds
end FormalRV.Compile.SystemBlockReadout
