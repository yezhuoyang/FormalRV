import FormalRV.Compile.System.Physical.SystemFramePairs

/-! A reader extension of the existing physical identity alphabet, retaining conditional
frames and their original record bands. All execution is the existing native instrument. -/
namespace FormalRV.Compile.SystemMixedIdentity

open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.QParamPPM.Instrument
open FormalRV.Framework.PauliSem SignedPauliMatrix SystemPhysicalArena SystemInstrument
open SystemInstrumentQuantum SystemInstrumentTransport SystemInstrumentOutcomes
open SystemInstrumentSequence
set_option autoImplicit false

inductive Action (width : Nat) where
  | physical (action : SystemNativeIdentity.Identity width)
  | frame (word : PauliString) (bands : List RecordBand)

variable {width : Nat}

noncomputable def step (env : Environment) :
    Action width → Step (AddressedPauliMatrix.Density width)
  | .physical action => action.step
  | .frame word bands => SystemGuardCommutation.guarded
      (fun state ↦ selected env bands state.records) (unitary (signedMatrix width word))

def wires : Action width → List (Fin width)
  | .physical action => SystemNativePairs.wires action
  | .frame word _ => (List.finRange width).filter (fun q ↦ decide (pauliAt word q.val ≠ .I))

def records (env : Environment) : Action width → List Protocol.RecordKey
  | .physical action => (SystemNativePairs.records action).map SystemNativeOrdering.recordOrigin
  | .frame _ bands => Protocol.recordKeys env bands

def Valid : Action width → Prop
  | .physical action => SystemNativePairs.Valid action
  | .frame _ _ => True

instance (action : Action width) : Decidable (Valid action) := by
  cases action <;> unfold Valid <;> infer_instance

theorem frame_outside (word : PauliString) (bands : List RecordBand) (q : Fin width)
    (outside : q ∉ wires (.frame word bands)) : pauliAt word q.val = .I := by
  simpa [wires] using outside

def frameOp (bands : List RecordBand) : SysOp :=
  { kind := .pauliFrameUpdate, qubits := [], reads := bands, startAt := ⟨.lit 0, .ns⟩ }

theorem commutes (env : Environment) (left right : Action width)
    (vl : Valid left) (vr : Valid right) (quantum : List.Disjoint (wires left) (wires right))
    (classical : List.Disjoint (records env left) (records env right)) :
    Commutes (step env left) (step env right) := by
  cases left with
  | physical a =>
    cases right with
    | physical b =>
      apply SystemNativePairs.sound a b
      simp only [SystemNativePairs.check, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨⟨vl, vr⟩, ?_⟩, ?_⟩
      · apply List.all_eq_true.mpr
        intro q member
        have absent : q ∉ SystemNativePairs.wires b := fun h ↦ quantum member h
        simpa [List.contains_iff_mem] using absent
      · apply List.all_eq_true.mpr
        intro key member
        have absent : key ∉ SystemNativePairs.records b := fun h ↦ classical
          (List.mem_map.mpr ⟨key, member, rfl⟩) (List.mem_map.mpr ⟨key, h, rfl⟩)
        simpa [List.contains_iff_mem] using absent
    | frame word bands =>
      intro state
      exact (SystemFramePairs.mixed env (frameOp bands) word a vl
        (fun q member ↦ frame_outside word bands q (fun h ↦ quantum member h))
        (fun key member h ↦ classical (List.mem_map.mpr ⟨key, member, rfl⟩) h) state).symm
  | frame word bands =>
    cases right with
    | physical b =>
      exact SystemFramePairs.mixed env (frameOp bands) word b vr
        (fun q member ↦ frame_outside word bands q (fun h ↦ quantum h member))
        (fun key member h ↦ classical h (List.mem_map.mpr ⟨key, member, rfl⟩))
    | frame other otherBands =>
      apply SystemGuardLocality.guarded_channels env bands otherBands
        (fun ρ ↦ signedMatrix width word * ρ * (signedMatrix width word).conjTranspose)
        (fun ρ ↦ signedMatrix width other * ρ * (signedMatrix width other).conjTranspose)
      apply FormalRV.QParamSpec.Hoare.KrausCommutation.conjugations
      apply SystemFrameLocality.frames word other
      intro q
      by_cases first : pauliAt word q.val = .I
      · exact Or.inl first
      · exact Or.inr (frame_outside other otherBands q (fun h ↦ quantum
          (by simp [wires, first]) h))

theorem succeeds (env : Environment) (action : Action width) : Succeeds (step env action) := by
  cases action with
  | physical action => exact SystemNativeCommutation.succeeds action
  | frame word bands =>
    exact SystemGuardCommutation.guarded_succeeds _ _ (fun state ↦ ⟨_, rfl⟩)

def read {n : Nat} {space : Space} {arena : SystemEncoder.Block n}
    (c : Certificate space arena) (env : Environment) (op : SysOp) : Option (Action space.width) :=
  if op.kind = .pauliFrameUpdate then
    (SystemFrameNative.read space env op).map (fun word ↦ .frame word op.reads)
  else (SystemNativeIdentity.read c env op).map .physical

theorem leaf_read {n : Nat} {space : Space} {arena : SystemEncoder.Block n}
    (c : Certificate space arena) (env : Environment) (offset : Nat) (op : SysOp) :
    SystemFrameNative.leaf space (SystemNativeInstrument.leaf c) env offset op =
      match read c env op with
      | none => fun _ ↦ .error .unsupportedLeaf
      | some action => step env action := by
  unfold SystemFrameNative.leaf read
  split
  · cases SystemFrameNative.read space env op <;> rfl
  · rw [SystemNativeIdentity.leaf_read]
    cases SystemNativeIdentity.read c env op <;> rfl

#verify_clean frame_outside
#verify_clean commutes
#verify_clean succeeds
#verify_clean leaf_read

end FormalRV.Compile.SystemMixedIdentity
