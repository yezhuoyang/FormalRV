import FormalRV.Compile.System.Physical.SystemFrameExecution
import FormalRV.Compile.System.Physical.SystemNativeSubstitution

/-! Closed scalar substitution preserves annotated frame words and grouped read predicates.
The existing materializer can therefore expand frame-bearing loops and calls with the same
quantum behavior. This reuses its scope/closure checks and refuses unsupported guard expansion.
No whole-program substitution correctness is assumed. -/
namespace FormalRV.Compile.SystemFrameSubstitution

open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.QParamPPM.Instrument
open SystemInstrument SystemScalarSubstitution Materialize
set_option autoImplicit false

theorem selected (bindings : Bindings) (later : Environment) (bands : List RecordBand)
    (closed : ∀ band ∈ bands, ∀ e ∈ recordExprs band, exprClosed bindings e = true)
    (records : RecordChannelSchedule.Records) :
    SystemInstrument.selected later (bands.map (band bindings)) records =
      SystemInstrument.selected (envOf bindings) bands records := by
  induction bands with
  | nil => rfl
  | cons head tail ih =>
    simp only [SystemInstrument.selected, List.map_cons, List.all_cons, parity,
      band_keys bindings later head (closed head (by simp))]
    exact congrArg (_ && ·) (ih (fun b member ↦ closed b (by simp [member])))

theorem word (width base : Nat) (bindings : Bindings) (later : Environment) (offset : Nat)
    (op : SysOp) (closed : opClosed bindings op = true) :
    SystemConsumer.frameWord width base later (instantiateOp bindings offset op) =
      SystemConsumer.frameWord width base (envOf bindings) op := by
  have qc := fun q (member : q ∈ op.qubits) ↦
    sites_closed closed (by simp [member] : q ∈ op.qubits ++ op.work ++ op.consumes)
  have groups (qs : List Site)
      (valid : ∀ q ∈ qs, ∀ e ∈ siteExprs q, exprClosed bindings e = true) :
      ((qs.map (site bindings)).mapM fun q ↦ do
        let axis ← q.pauli >>= SystemConsumer.pauliOfAxis
        return (Lifetimes.siteKeys later 1 q).map fun key ↦ (key, axis)) =
      (qs.mapM fun q ↦ do
        let axis ← q.pauli >>= SystemConsumer.pauliOfAxis
        return (Lifetimes.siteKeys (envOf bindings) 1 q).map fun key ↦ (key, axis)) := by
    induction qs with
    | nil => rfl
    | cons head tail ih =>
      simp only [List.map_cons, List.mapM_cons,
        site_keys bindings later 1 head (valid head (by simp)),
        ih (fun q member ↦ valid q (by simp [member]))]
      rfl
  unfold SystemConsumer.frameWord
  change ((do
    let axes ← (op.qubits.map (site bindings)).mapM fun (q : Site) ↦ do
      let axis ← q.pauli >>= SystemConsumer.pauliOfAxis
      return (Lifetimes.siteKeys later 1 q).map fun key ↦ (key, axis)
    if Lifetimes.validSites later 1 (op.qubits.map (site bindings)) &&
        Lifetimes.unique (axes.flatten.map Prod.fst) &&
        axes.flatten.all (fun (key, _) ↦ key.1 == .data && base ≤ key.2 && key.2 < base + width)
      then some ⟨.plus, (List.range width).map fun i ↦
        (axes.flatten.lookup (.data, base + i)).getD .I⟩ else none) :
          Option FormalRV.Framework.PauliSem.PauliString) = _
  rw [groups op.qubits qc, sites_valid bindings later 1 op.qubits qc]
  rfl

theorem clean (bindings : Bindings) (offset : Nat) (op : SysOp) :
    DirectFrame.clean {instantiateOp bindings offset op with reads := []} =
      DirectFrame.clean {op with reads := []} := by
  cases kind : op.kind <;>
    simp only [instantiateOp, substOp, kind, DirectFrame.clean, List.isEmpty_map] <;> rfl

theorem read (width base : Nat) (bindings : Bindings) (later : Environment) (offset : Nat)
    (op : SysOp) (closed : opClosed bindings op = true) :
    SystemFrameExecution.read width base later (instantiateOp bindings offset op) =
      SystemFrameExecution.read width base (envOf bindings) op := by
  have rc := fun r (member : r ∈ op.reads) ↦
    bands_closed closed (by simp [member] : r ∈ op.writes ++ op.reads)
  unfold SystemFrameExecution.read
  rw [clean, word width base bindings later offset op closed]
  change (if DirectFrame.clean {op with reads := []} &&
    Protocol.bandsValid later (op.reads.map (band bindings)) then _ else none) = _
  rw [bands_valid bindings later op.reads rc]

theorem compatible (width base : Nat) (fallback : Leaf (AddressedPauliMatrix.Density width))
    (later : Environment) (preserved : SystemInstrumentExpansion.Compatible fallback later) :
    SystemInstrumentExpansion.Compatible (SystemFrameExecution.leaf width base fallback) later := by
  intro bindings offset op closed
  have rc := fun r (member : r ∈ op.reads) ↦
    bands_closed closed (by simp [member] : r ∈ op.writes ++ op.reads)
  have kind : (instantiateOp bindings offset op).kind = .pauliFrameUpdate ↔
      op.kind = .pauliFrameUpdate := by
    cases h : op.kind <;> simp [instantiateOp, substOp, h]
  unfold SystemFrameExecution.leaf
  simp only [kind, read width base bindings later offset op closed]
  split
  · cases SystemFrameExecution.read width base (envOf bindings) op with
    | none => rfl
    | some word =>
      funext state
      unfold SystemFrameExecution.step
      change (if SystemInstrument.selected (envOf bindings) op.reads state.records then _ else _) =
        (if SystemInstrument.selected later (op.reads.map (band bindings)) state.records
          then _ else _)
      rw [selected bindings later op.reads rc]
  · exact preserved bindings offset op closed

#verify_clean selected
#verify_clean word
#verify_clean clean
#verify_clean read
#verify_clean compatible

end FormalRV.Compile.SystemFrameSubstitution
