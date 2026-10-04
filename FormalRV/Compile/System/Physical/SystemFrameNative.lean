import FormalRV.Compile.System.Physical.SystemFrameSubstitution
import FormalRV.Compile.System.Physical.SystemNativeCommutation

/-! Native frame execution uses the declared register layout: ancillas precede data.
The strict data-only reader checks data capacity before embedding its word at that offset.
Closed substitution and actual materializer expansion reuse the canonical scope proof.
Scheduling commutation and local-to-native chart agreement are separate obligations. -/
namespace FormalRV.Compile.SystemFrameNative

open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.QParamPPM.Instrument
open FormalRV.Framework.PauliSem SystemPhysicalArena SystemInstrument Materialize
open SystemInstrumentSequence
set_option autoImplicit false

def read (space : Space) (env : Environment) (op : SysOp) : Option PauliString :=
  (SystemFrameExecution.read space.data 0 env op).map
    (AddressedPauliMatrix.ambient space.width space.data (fun i ↦ space.ancillas + i))

noncomputable def leaf (space : Space)
    (fallback : Leaf (AddressedPauliMatrix.Density space.width)) :
    Leaf (AddressedPauliMatrix.Density space.width) := fun env offset op ↦
  if op.kind = .pauliFrameUpdate then
    match read space env op with
    | none => fun _ ↦ .error .unsupportedLeaf
    | some word => SystemFrameExecution.step space.width env op word
  else fallback env offset op

theorem read_substituted (space : Space) (bindings : Bindings) (later : Environment)
    (offset : Nat) (op : SysOp) (closed : opClosed bindings op = true) :
    read space later (instantiateOp bindings offset op) = read space (envOf bindings) op := by
  unfold read
  rw [SystemFrameSubstitution.read space.data 0 bindings later offset op closed]

theorem compatible (space : Space)
    (fallback : Leaf (AddressedPauliMatrix.Density space.width)) (later : Environment)
    (preserved : SystemInstrumentExpansion.Compatible fallback later) :
    SystemInstrumentExpansion.Compatible (leaf space fallback) later := by
  intro bindings offset op closed
  have rc := fun r (member : r ∈ op.reads) ↦
    SystemScalarSubstitution.bands_closed closed
      (by simp [member] : r ∈ op.writes ++ op.reads)
  have kind : (instantiateOp bindings offset op).kind = .pauliFrameUpdate ↔
      op.kind = .pauliFrameUpdate := by
    cases h : op.kind <;> simp [instantiateOp, substOp, h]
  unfold leaf
  simp only [kind, read_substituted space bindings later offset op closed]
  split
  · cases read space (envOf bindings) op with
    | none => rfl
    | some word =>
      funext state
      unfold SystemFrameExecution.step
      change (if selected (envOf bindings) op.reads state.records then _ else _) =
        (if selected later (op.reads.map (SystemScalarSubstitution.band bindings)) state.records
          then _ else _)
      rw [SystemFrameSubstitution.selected bindings later op.reads rc]
  · exact preserved bindings offset op closed

def check (space : Space) (fallbackCheck : Environment → SysOp → Bool)
    (env : Environment) (op : SysOp) : Bool :=
  if op.kind = .pauliFrameUpdate then (read space env op).isSome else fallbackCheck env op

theorem succeeds (space : Space) (fallback : Leaf (AddressedPauliMatrix.Density space.width))
    (fallbackCheck : Environment → SysOp → Bool)
    (good : ∀ env op, fallbackCheck env op = true → Succeeds (fallback env 0 op))
    (env : Environment) (op : SysOp) (accepted : check space fallbackCheck env op = true) :
    Succeeds (leaf space fallback env 0 op) := by
  unfold check at accepted
  unfold leaf
  split
  · rename_i frame
    rw [if_pos frame] at accepted
    cases found : read space env op with
    | none => simp [found] at accepted
    | some word =>
      intro state
      change ∃ outputs, SystemFrameExecution.step space.width env op word state = .ok outputs
      by_cases chosen : selected env op.reads state.records = true
      · exact ⟨_, by simp only [SystemFrameExecution.step, if_pos chosen]; rfl⟩
      · exact ⟨_, by simp only [SystemFrameExecution.step, if_neg chosen]; rfl⟩
  · rename_i other
    exact good env op (by simpa only [if_neg other] using accepted)

/-- The full existing finite expansion has the same quantum result, including calls and loops.
Each accepted primitive is proved successful; errors cannot justify reassociation. -/
theorem materialized (space : Space)
    (fallback : Leaf (AddressedPauliMatrix.Density space.width))
    (fallbackCheck : Environment → SysOp → Bool)
    (good : ∀ env op, fallbackCheck env op = true → Succeeds (fallback env 0 op))
    (later : Environment) (preserved : SystemInstrumentExpansion.Compatible fallback later)
    (gadgets : List SysGadget) (globals : Bindings) (depth fuel : Nat) (enough : depth ≤ fuel)
    (program : SysProg) (ops : List SysOp)
    (expanded : Materialize.materialize depth globals gadgets program = some ops)
    (accepted : ops.all (check space fallbackCheck later) = true)
    (calls : Calls (AddressedPauliMatrix.Density space.width)) :
    execute (leaf space fallback) gadgets globals fuel (envOf globals) 0 program =
      run (leaf space fallback) calls later 0 (asProgram ops) :=
  SystemInstrumentExpansion.materialized _ calls later (compatible space fallback later preserved)
    gadgets globals depth fuel enough program ops expanded (fun op member ↦
      succeeds space fallback fallbackCheck good later op (List.all_eq_true.mp accepted op member))

/-- Native physical fallback uses its actual reader, including success for every accepted action. -/
theorem physical_succeeds {n : Nat} {space : Space} {arena : SystemEncoder.Block n}
    (c : Certificate space arena) (env : Environment) (op : SysOp)
    (accepted : (SystemNativeIdentity.read c env op).isSome = true) :
    Succeeds (SystemNativeInstrument.leaf c env 0 op) := by
  rw [SystemNativeIdentity.leaf_read]
  cases found : SystemNativeIdentity.read c env op with
  | none => simp [found] at accepted
  | some action => exact SystemNativeCommutation.succeeds action

#verify_clean read_substituted
#verify_clean compatible
#verify_clean succeeds
#verify_clean materialized
#verify_clean physical_succeeds

end FormalRV.Compile.SystemFrameNative
