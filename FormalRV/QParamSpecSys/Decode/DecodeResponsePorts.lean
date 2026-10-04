import FormalRV.QParamSpecSys.Decode.DecodeResponseBounds
import FormalRV.QParamSpecSys.Composition.ClockTranslation

/-! Source-linked syndrome output summaries for opaque calls. These certificates supplement
the existing resource, ownership, SSA, and protocol certificates; they do not replace them.
Local proofs describe every measurement output. A parent composes those summaries and checks
only dependencies crossing call boundaries. Moving a call earlier is explicitly supported.
-/
namespace FormalRV.QParamSpecSys.DecodeResponsePorts
open FormalRV.System.SysProg DecodeResponseBounds
set_option autoImplicit false

structure Port where
  key : Nat
  readyNs : Nat
  deriving DecidableEq, Repr

/-- The exact local producer and its machine-dependent completion time. -/
def Produced (timing : SysParams) (env : String → Nat) (body : List SysOp)
    (port : Port) : Prop :=
  ∃ op ∈ body, ∃ basis, op.kind = .measure basis ∧
    (.syndrome, port.key) ∈ Protocol.recordKeys env op.writes ∧
    port.readyNs = finish timing env op

/-- Both directions matter: no omitted output and no fabricated identity or readiness. -/
def Contract (timing : SysParams) (env : String → Nat) (body : List SysOp)
    (ports : List Port) : Prop :=
  ∀ port, port ∈ ports ↔ Produced timing env body port

/-- Reference inference for a bounded primitive leaf, never for an expanded paper caller. -/
def ofOp (timing : SysParams) (env : String → Nat) (op : SysOp) : List Port :=
  match op.kind with
  | .measure _ => (Protocol.recordKeys env op.writes).flatMap fun
      | (.syndrome, key) => [⟨key, finish timing env op⟩]
      | (.c, _) => []
  | _ => []

def infer (timing : SysParams) (env : String → Nat) (body : List SysOp) : List Port :=
  body.flatMap (ofOp timing env)

theorem ofOp_correct (timing : SysParams) (env : String → Nat) (op : SysOp) (port : Port) :
    port ∈ ofOp timing env op ↔ ∃ basis, op.kind = .measure basis ∧
      (.syndrome, port.key) ∈ Protocol.recordKeys env op.writes ∧
      port.readyNs = finish timing env op := by
  cases kind : op.kind <;> simp only [ofOp, kind, List.not_mem_nil, reduceCtorEq,
    false_and, exists_false, SysOpKind.measure.injEq]
  constructor
  · intro member
    obtain ⟨⟨reg, key⟩, written, member⟩ := List.mem_flatMap.mp member
    cases reg with
    | c => simp at member
    | syndrome =>
      have equal : port = ⟨key, finish timing env op⟩ := List.mem_singleton.mp member
      subst port
      exact ⟨_, rfl, written, rfl⟩
  · rintro ⟨_, _, written, ready⟩
    apply List.mem_flatMap.mpr
    refine ⟨(.syndrome, port.key), written, ?_⟩
    cases port
    simpa using ready

/-- The inferred leaf interface is complete by construction, with no caller-supplied edge list. -/
theorem infer_correct (timing : SysParams) (env : String → Nat) (body : List SysOp) :
    Contract timing env body (infer timing env body) := by
  intro port
  simp only [infer, List.mem_flatMap, ofOp_correct, Produced]

/-- Imported compiler metadata is accepted only after equality with the local reference output. -/
theorem checked {timing : SysParams} {env : String → Nat} {body : List SysOp}
    {ports : List Port} (same : decide (ports = infer timing env body) = true) :
    Contract timing env body ports := by
  have equal : ports = infer timing env body := of_decide_eq_true same
  rw [equal]
  exact infer_correct timing env body

def shift (delta : Nat) (port : Port) : Port := ⟨port.key, port.readyNs + delta⟩

/-- A proved local completion bound also bounds every exported readiness timestamp. -/
theorem within_span {timing : SysParams} {env : String → Nat} {body : List SysOp}
    {ports : List Port} (cert : Contract timing env body ports) {span : Nat}
    (completed : ∀ op ∈ body, finish timing env op ≤ span) :
    ∀ port ∈ ports, port.readyNs ≤ span := by
  intro port member
  obtain ⟨op, opMember, _, _, _, ready⟩ := (cert port).mp member
  rw [ready]
  exact completed op opMember

theorem append {timing : SysParams} {env : String → Nat} {left right : List SysOp}
    {lp rp : List Port} (lc : Contract timing env left lp)
    (rc : Contract timing env right rp) :
    Contract timing env (left ++ right) (lp ++ rp) := by
  intro port
  simp only [List.mem_append, lc port, rc port, Produced, List.mem_append]
  constructor
  · rintro (⟨op, mem, rest⟩ | ⟨op, mem, rest⟩)
    · exact ⟨op, Or.inl mem, rest⟩
    · exact ⟨op, Or.inr mem, rest⟩
  · rintro ⟨op, mem | mem, rest⟩
    · exact Or.inl ⟨op, mem, rest⟩
    · exact Or.inr ⟨op, mem, rest⟩

theorem finish_shift (timing : SysParams) (env : String → Nat) (delta : Nat)
    (op : SysOp) :
    finish timing env (ClockTranslation.operation env delta op) =
      finish timing env op + delta := by
  change (op.startAt.toNs env + delta) + opHoldNsAt timing env op.kind =
    (op.startAt.toNs env + opHoldNsAt timing env op.kind) + delta
  omega

/-- Reuse a child's certificate at an arbitrary nonnegative parent offset. -/
theorem translated {timing : SysParams} {env : String → Nat} {body : List SysOp}
    {ports : List Port} (cert : Contract timing env body ports) (delta : Nat) :
    Contract timing env (body.map (ClockTranslation.operation env delta))
      (ports.map (shift delta)) := by
  intro port
  constructor
  · intro member
    obtain ⟨p, portMember, rfl⟩ := List.mem_map.mp member
    obtain ⟨op, opMember, basis, kind, written, ready⟩ := (cert p).mp portMember
    refine ⟨ClockTranslation.operation env delta op, List.mem_map.mpr ⟨op, opMember, rfl⟩,
      basis, kind, written, ?_⟩
    simp only [shift, finish_shift, ready]
  · rintro ⟨op, member, basis, kind, written, ready⟩
    obtain ⟨original, originalMember, rfl⟩ := List.mem_map.mp member
    have originalPort : Produced timing env body ⟨port.key, finish timing env original⟩ :=
      ⟨original, originalMember, basis, kind, written, rfl⟩
    apply List.mem_map.mpr
    refine ⟨⟨port.key, finish timing env original⟩, (cert _).mpr originalPort, ?_⟩
    have ready' := ready
    rw [finish_shift] at ready'
    cases port
    simp_all [shift]

/-- The caller's port checks cover every actual linked producer, including outputs unused
by other callers. Internal operation lists occur only in the theorem, not in its proof work. -/
theorem boundary {timing : SysParams} {env : String → Nat} {body : List SysOp}
    {ports : List Port} (cert : Contract timing env body ports)
    (sourceStart scheduledStart sourceDone scheduledDone : Nat) (consumer : SysOp)
    (checked : ∀ port ∈ ports,
      (.syndrome, port.key) ∈ Protocol.recordKeys env consumer.reads →
      retained (sourceDone - (sourceStart + port.readyNs))
        (scheduledStart + port.readyNs) scheduledDone = true)
    {producer : SysOp} (member : producer ∈ body)
    (edge : linked env producer consumer = true) :
    retained (sourceDone - (sourceStart + finish timing env producer))
      (scheduledStart + finish timing env producer) scheduledDone = true := by
  cases pk : producer.kind <;> cases ck : consumer.kind <;>
    simp only [linked, pk, ck, Bool.false_eq_true] at edge
  all_goals
    obtain ⟨key, written, keep⟩ := List.any_eq_true.mp edge
    have both : key.1 = .syndrome ∧ key ∈ Protocol.recordKeys env consumer.reads := by
      simpa using keep
    obtain ⟨keyKind, reads'⟩ := both
    rcases key with ⟨reg, index⟩
    dsimp at keyKind
    subst reg
    have port : Produced timing env body ⟨index, finish timing env producer⟩ :=
      ⟨producer, member, _, pk, written, rfl⟩
    exact checked _ ((cert _).mpr port) reads'

/-- Arbitrary old/new call origins, including moving earlier. Internal response obligations
cancel the common origin; only cross-call obligations need the parent's port checks. -/
theorem compose_at {timing : SysParams} {env : String → Nat} {raw : List SysOp}
    (owner : Fin raw.length → Nat) (sourceStart scheduledStart : Nat → Nat)
    (relative completed : Fin raw.length → Nat)
    (source : ∀ i, finish timing env (raw.get i) = sourceStart (owner i) + relative i)
    (placed : ∀ i, completed i = scheduledStart (owner i) + relative i)
    (ordered : ∀ a b, linked env (raw.get a) (raw.get b) = true →
      finish timing env (raw.get a) ≤ finish timing env (raw.get b))
    (crossing : ∀ a b, linked env (raw.get a) (raw.get b) = true → owner a ≠ owner b →
      retained (finish timing env (raw.get b) - finish timing env (raw.get a))
        (completed a) (completed b) = true) :
    Preserves timing env raw completed := by
  intro a b edge
  by_cases same : owner a = owner b
  · have order := ordered a b edge
    rw [source a, source b, same] at order ⊢
    rw [placed a, placed b, same]
    omega
  · simpa only [retained, decide_eq_true_eq] using crossing a b edge same

#verify_clean ofOp_correct
#verify_clean infer_correct
#verify_clean checked
#verify_clean within_span
#verify_clean append
#verify_clean finish_shift
#verify_clean translated
#verify_clean boundary
#verify_clean compose_at
end FormalRV.QParamSpecSys.DecodeResponsePorts
