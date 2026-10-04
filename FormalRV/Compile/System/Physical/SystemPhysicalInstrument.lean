import FormalRV.QParamSpecSys.Instrument.SystemInstrumentCoordinates
import FormalRV.Compile.Injection.CanonicalPaddedOperator

/-! A strict physical leaf adapter for explicit Clifford preparation/maintenance listings.
It plugs into SystemInstrument.execute, not another control interpreter. Routing and decoding
have identity ideal quantum action but retain their separate resource/protocol obligations.
Retirement discards a wire and represents its now-inactive coordinate by zero; this is a
fixed-ambient representation of partial trace, not a charged reset instruction at release.
Unsupported magic, rotations, frames and implicit idle extraction fail explicitly. -/
namespace FormalRV.Compile.SystemPhysicalInstrument

open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.QParamPPM.Instrument
open FormalRV.Framework FormalRV.QParamSpec.Hoare SignedEncoderTableau
open SystemInstrumentTransport SystemInstrumentQuantum

inductive Action (n : Nat) where
  | gate (instruction : Instruction n)
  | prepare (wires : List (Fin (n + 2)))
  | retire (wires : List (Fin (n + 2)))
  | measure (wire : Fin (n + 2)) (reg : FormalRV.QParamPPM.CReg) (index : Nat)
  | service

noncomputable def resetTerms : List (Matrix (Fin 2) (Fin 2) ℂ) :=
  [CanonicalPaddedOperator.reset (EncoderZeroState.state 1) 0,
    CanonicalPaddedOperator.reset (EncoderZeroState.state 1) 1]

noncomputable def resetAt {width : Nat} (q : Fin width) :=
  krausApply (resetTerms.map (pad_u width (width - q.val - 1)))

noncomputable def resetWires {width : Nat} (qs : List (Fin width))
    (ρ : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ) :=
  qs.foldl (fun state q ↦ resetAt q state) ρ

noncomputable def Action.step {n : Nat} : Action n →
    Step (Matrix (Fin (2 ^ (n + 2))) (Fin (2 ^ (n + 2))) ℂ)
  | .gate instruction => unitary (EncoderExecution.operator instruction)
  | .prepare qs => channel (resetWires qs)
  | .retire qs => channel (resetWires qs)
  | .measure q reg index => SystemInstrumentQuantum.measure
      (FormalRV.PauliRotation.axisMat (n + 2) [⟨q.val, .z⟩]) reg index
  | .service => pureStep

def Action.move {n : Nat} (σ : Equiv.Perm (Fin (n + 2))) : Action n → Action n
  | .gate instruction => .gate (SystemChannelPermutation.move σ instruction)
  | .prepare qs => .prepare (qs.map σ)
  | .retire qs => .retire (qs.map σ)
  | .measure q reg index => .measure (σ q) reg index
  | .service => .service

/-- All operands are decoded, with count-sensitive inclusive spans and separate record spaces. -/
def read {n : Nat} (env : String → Nat) (block : SystemEncoder.Block n) (op : SysOp) :
    Option (Action n) := do
  let count := match op.kind with
    | .requestAncilla count | .releaseAncilla count => count.eval env
    | _ => 1
  if op.adaptive || !op.work.isEmpty || !op.consumes.isEmpty ||
      !SystemSurgery.annotationsValid op || !Lifetimes.validSites env count op.qubits ||
      !Protocol.bandsValid env op.reads || !Protocol.bandsValid env op.writes ||
      decide (block.reg = .patch) then none
  else
    let qs ← (Lifetimes.keysOf env count op.qubits).mapM (SystemEncoder.wire block)
    if !decide qs.Nodup then none
    else match op.kind with
    | .requestAncilla _ | .releaseAncilla _ =>
      if count = 0 || count != qs.length || block.reg != .anc ||
          !op.reads.isEmpty || !op.writes.isEmpty then none
      else match op.kind with
        | .requestAncilla _ => some (.prepare qs)
        | _ => some (.retire qs)
    | .measure 1 =>
      if !op.reads.isEmpty then none
      else match qs, Protocol.recordKeys env op.writes with
        | [q], [(reg, index)] => some (.measure q (RecordChannelSchedule.register reg) index)
        | _, _ => none
    | .decodeSyndrome rounds =>
      if !qs.isEmpty || !op.writes.isEmpty || op.reads.isEmpty || rounds.eval env = 0 then none
      else some .service
    | .pauliFrameUpdate =>
      -- An empty Pauli target is a classical-only selector read. Resource/protocol
      -- admission still charges its frame latency and requires decoded records.
      if !qs.isEmpty || !op.writes.isEmpty then none else some .service
    | _ =>
      match ← SystemEncoder.tokenOf env block op with
      | .single q g => some (.gate ⟨q, SystemEncoder.partner q,
          SystemEncoder.partner_distinct q, .control g⟩)
      | .cnot c t h => some (.gate ⟨c, t, h, .cnot⟩)
      | .route _ => some .service

noncomputable def leaf {n : Nat} (block : SystemEncoder.Block n) :
    SystemInstrument.Leaf (Matrix (Fin (2 ^ (n + 2))) (Fin (2 ^ (n + 2))) ℂ) :=
  fun env _ op ↦ match read env block op with
    | none => fun _ ↦ .error .unsupportedLeaf
    | some action => action.step

noncomputable def movedLeaf {n : Nat} (block : SystemEncoder.Block n)
    (σ : Equiv.Perm (Fin (n + 2))) :
    SystemInstrument.Leaf (Matrix (Fin (2 ^ (n + 2))) (Fin (2 ^ (n + 2))) ℂ) :=
  fun env _ op ↦ match read env block op with
    | none => fun _ ↦ .error .unsupportedLeaf
    | some action => (action.move σ).step

theorem reset_wires_map {width : Nat} (σ : Equiv.Perm (Fin width)) (qs : List (Fin width))
    (ρ : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ) :
    SystemChannelPermutation.coordinates σ (resetWires qs ρ) =
      resetWires (qs.map σ) (SystemChannelPermutation.coordinates σ ρ) := by
  induction qs generalizing ρ with
  | nil => rfl
  | cons q qs ih =>
    change SystemChannelPermutation.coordinates σ (resetWires qs (resetAt q ρ)) =
      resetWires (qs.map σ) (resetAt (σ q) (SystemChannelPermutation.coordinates σ ρ))
    rw [ih]
    congr 1
    exact SystemChannelPermutation.single_channel σ q resetTerms ρ

theorem action_map {n : Nat} (σ : Equiv.Perm (Fin (n + 2))) (action : Action n) :
    Transports (SystemChannelPermutation.coordinates σ) action.step (action.move σ).step := by
  cases action with
  | gate instruction =>
    have h := SystemInstrumentCoordinates.unitary_map σ (EncoderExecution.operator instruction)
    rwa [SystemChannelPermutation.encoder] at h
  | prepare qs | retire qs => exact channel_map _ _ _ (reset_wires_map σ qs)
  | measure q reg index =>
    have h := SystemInstrumentCoordinates.measurement_map σ
      (FormalRV.PauliRotation.axisMat (n + 2) [⟨q.val, .z⟩]) reg index
    have he := SystemTensorEmbedding.axisMat_reindex σ q .z
    change SystemChannelPermutation.coordinates σ
      (FormalRV.PauliRotation.axisMat (n + 2) [⟨q.val, .z⟩]) = _ at he
    rwa [he] at h
  | service => exact SystemInstrumentTransport.pure _

/-- Physical leaf covariance includes explicit failure rather than dropping unsupported nodes. -/
theorem leaf_map {n : Nat} (block : SystemEncoder.Block n)
    (σ : Equiv.Perm (Fin (n + 2))) (env : String → Nat) (offset : Nat) (op : SysOp) :
    Transports (SystemChannelPermutation.coordinates σ)
      (leaf block env offset op) (movedLeaf block σ env offset op) := by
  unfold leaf movedLeaf
  split
  · exact SystemInstrumentTransport.error _ _
  · exact action_map σ _

theorem execution_map {n : Nat} (block : SystemEncoder.Block n)
    (σ : Equiv.Perm (Fin (n + 2))) (gadgets : List SysGadget)
    (globals : Materialize.Bindings) (fuel : Nat) (env : String → Nat) (offset : Nat)
    (program : SysProg) :
    Transports (SystemChannelPermutation.coordinates σ)
      (SystemInstrument.execute (leaf block) gadgets globals fuel env offset program)
      (SystemInstrument.execute (movedLeaf block σ) gadgets globals fuel env offset program) :=
  execute_all _ _ _ _ _ (leaf_map block σ) fuel env offset program

#verify_clean reset_wires_map
#verify_clean action_map
#verify_clean leaf_map
#verify_clean execution_map

end FormalRV.Compile.SystemPhysicalInstrument
