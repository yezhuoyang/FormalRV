import FormalRV.QParamSpecSys.Normalization.NamedOperandTemplate
import FormalRV.QParamSpecSys.Materialize.BindingExtension
import FormalRV.QParamSpecSys.SourceAssembly.IdentitySourceSummary

/-! Materialized closed instructions do not depend on a later caller's global environment.
The bridge uses the canonical instruction and opaque-memory image rules, retaining every
operand field, allocation count, classical record and return lease.
-/
namespace FormalRV.QParamSpecSys.ClosedOperationEnvironment
open FormalRV.System.SysProg FormalRV.QEC.Parametric Materialize IdentityTransport
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable (left right : String → Nat)

private theorem site_keys (site : Site) (fallback : Nat)
    (same : ∀ expr ∈ siteExprs site, expr.eval right = expr.eval left) :
    Lifetimes.siteKeys right fallback site = Lifetimes.siteKeys left fallback site := by
  have index := same site.idx (by simp [siteExprs])
  cases endpoint : site.hi with
  | none => simp only [Lifetimes.siteKeys, siteKeysAt, endpoint, index]
  | some hi =>
      have upper := same hi (by simp [siteExprs, endpoint])
      simp only [Lifetimes.siteKeys, siteKeysAt, endpoint, index, upper]

private theorem band_keys (band : RecordBand)
    (same : ∀ expr ∈ recordExprs band, expr.eval right = expr.eval left) :
    Protocol.bandKeys right band = Protocol.bandKeys left band := by
  have base := same band.base (by simp [recordExprs])
  have hi := same band.hi (by simp [recordExprs])
  simp only [Protocol.bandKeys, RecordBand.lenOf, base, hi]

/-- Local equality of every evaluated expression supplies all canonical instruction-image fields. -/
theorem image_of_values (op : SysOp)
    (same : ∀ expr ∈ opExprs op, expr.eval right = expr.eval left) :
    OpImage OperandNormalization.identity left right op op := by
  have sites (items : List Site) (included : items ⊆ op.qubits ++ op.work ++ op.consumes)
      (fallback : Nat) (site : Site) (member : site ∈ items) :
      Lifetimes.siteKeys right fallback site = Lifetimes.siteKeys left fallback site := by
    apply site_keys left right site fallback
    intro expr inside
    apply same
    have found := List.mem_flatMap.mpr ⟨site, included member, inside⟩
    simp only [opExprs, List.mem_cons, List.mem_append]
    tauto
  have keys (items : List Site) (included : items ⊆ op.qubits ++ op.work ++ op.consumes)
      (fallback : Nat) :
      Lifetimes.keysOf right fallback items = Lifetimes.keysOf left fallback items := by
    apply List.flatMap_congr
    exact sites items included fallback
  have valid (items : List Site) (included : items ⊆ op.qubits ++ op.work ++ op.consumes)
      (fallback : Nat) :
      Lifetimes.validSites right fallback items = Lifetimes.validSites left fallback items := by
    unfold Lifetimes.validSites
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    apply forall_congr'
    intro site
    apply forall_congr'
    intro member
    rw [sites items included fallback site member]
  have bands (items : List RecordBand) (included : items ⊆ op.writes ++ op.reads)
      (band : RecordBand) (member : band ∈ items) :
      Protocol.bandKeys right band = Protocol.bandKeys left band := by
    apply band_keys left right band
    intro expr inside
    apply same
    have found := List.mem_flatMap.mpr ⟨band, included member, inside⟩
    simp only [opExprs, List.mem_cons, List.mem_append]
    tauto
  have records (items : List RecordBand) (included : items ⊆ op.writes ++ op.reads) :
      Protocol.recordKeys right items = Protocol.recordKeys left items := by
    apply List.flatMap_congr
    exact bands items included
  have bandsValid (items : List RecordBand) (included : items ⊆ op.writes ++ op.reads) :
      Protocol.bandsValid right items = Protocol.bandsValid left items := by
    have itemsSame : items.all (fun band ↦ !(Protocol.bandKeys right band).isEmpty) =
        items.all (fun band ↦ !(Protocol.bandKeys left band).isEmpty) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true]
      apply forall_congr'
      intro band
      apply forall_congr'
      intro member
      rw [bands items included band member]
    simp only [Protocol.bandsValid, itemsSame, records items included]
  have qubits := keys op.qubits (by intro q h; simp [h])
  have qubitsValid := valid op.qubits (by intro q h; simp [h])
  have workspace := keys op.work (by intro q h; simp [h])
  have workspaceValid := valid op.work (by intro q h; simp [h])
  have reads := records op.reads (by intro q h; simp [h])
  have writes := records op.writes (by intro q h; simp [h])
  have readsValid := bandsValid op.reads (by intro q h; simp [h])
  have writesValid := bandsValid op.writes (by intro q h; simp [h])
  have payload : ∀ expr ∈ kindExprs op.kind, expr.eval right = expr.eval left :=
    fun expr member ↦ same expr (by simp [opExprs, member])
  have start := same op.startAt.value (by simp [opExprs])
  constructor
  · rfl
  · exact List.map_congr_left payload
  · simp only [Time.toNs, start]
  · rfl
  · simpa only [OperandNormalization.qubit_fn, List.map_id] using qubits 1
  · cases kind : op.kind <;> simp only [kind, kindExprs, List.mem_singleton] at payload <;>
      simp [Lifetimes.allocationKeys, kind, OperandNormalization.qubit_fn, qubits, payload]
  · cases kind : op.kind <;> simp only [kind, kindExprs, List.mem_singleton] at payload <;>
      simp [Lifetimes.releasedKeys, kind, OperandNormalization.qubit_fn, qubits, payload]
  · simpa only [OperandNormalization.qubit_fn, List.map_id, Lifetimes.workspaceKeys]
      using workspace 1
  · cases kind : op.kind <;> simp only [kind, kindExprs, List.mem_singleton] at payload <;>
      simp only [Lifetimes.shapeOK, kind, Lifetimes.workspaceKeys,
        qubits, qubitsValid, workspace, workspaceValid] <;> simp_all
  · exact qubitsValid 1
  · simpa only [OperandNormalization.classical_fn, List.map_id] using reads
  · simpa only [OperandNormalization.classical_fn, List.map_id] using writes
  · exact readsValid
  · exact writesValid

theorem image (op : SysOp) (closed : opClosed [] op = true) :
    OpImage OperandNormalization.identity left right op op :=
  image_of_values left right op (fun expr member ↦
    NamedOperandTemplate.static_eval (List.all_eq_true.mp closed expr member) right left)

theorem images (ops : List SysOp) (closed : ops.all (opClosed []) = true) :
    List.Forall₂ (OpImage OperandNormalization.identity left right) ops ops := by
  induction ops with
  | nil => exact .nil
  | cons op rest ih =>
      simp only [List.all_cons, Bool.and_eq_true] at closed
      exact .cons (image left right op closed.1) (ih closed.2)

theorem lease_identity (item : Lifetimes.Lease) :
    IdentityTransport.lease OperandNormalization.identity item = item := by
  cases item
  simp [IdentityTransport.lease, OperandNormalization.qubit]

theorem summary_identity (item : CallMemory.Summary) :
    frameSummary OperandNormalization.identity item = item := by
  have leases : IdentityTransport.lease OperandNormalization.identity = id :=
    funext lease_identity
  cases item
  simp [frameSummary, OperandNormalization.qubit_fn, leases]

theorem state_identity (state : CallMemory.State) :
    frameState OperandNormalization.identity state = state := by
  have entries : frameEntry OperandNormalization.identity = id := by
    funext item
    simp [frameEntry, summary_identity]
  cases state
  simp [frameState, OperandNormalization.memory, entries]

def actionsClosed (actions : List CallMemory.Action) : Bool :=
  actions.all (fun action ↦ match action with
    | .primitive op => opClosed [] op
    | .call _ => true)

theorem action_images (actions : List CallMemory.Action) (closed : actionsClosed actions = true) :
    List.Forall₂ (ActionImage OperandNormalization.identity left right) actions actions := by
  induction actions with
  | nil => exact .nil
  | cons action rest ih =>
      simp only [actionsClosed, List.all_cons, Bool.and_eq_true] at closed
      apply List.Forall₂.cons ?_ (ih closed.2)
      cases action with
      | primitive op => exact image left right op closed.1
      | call summary => exact (summary_identity summary).symm

/-- Only proof indices change; the actual caller memory state is reused directly. -/
def memory {timing : SysParams} {actions : List CallMemory.Action} {inputs : List Lifetimes.Key}
    (saved : CallMemory.Certificate timing left actions inputs)
    (closed : actionsClosed actions = true) :
    CallMemory.Certificate timing right actions inputs where
  final := saved.final
  executed := by
    let moved := memoryCertificate OperandNormalization.identity left right
      (action_images left right actions closed) saved
    simpa only [OperandNormalization.qubit_fn, List.map_id, moved, memoryCertificate,
      state_identity]
      using moved.executed
  uniqueInputs := saved.uniqueInputs
  closed := saved.closed

#verify_clean image_of_values
#verify_clean image
#verify_clean images
#verify_clean lease_identity
#verify_clean summary_identity
#verify_clean state_identity
#verify_clean action_images
#verify_clean memory

end FormalRV.QParamSpecSys.ClosedOperationEnvironment
