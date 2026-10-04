import FormalRV.QParamSpecSys.LowerBounds.ProtocolCausalBounds

/-! Source-derived measurement-to-decoder completion bounds for retiming acceptance.
The reference checker is intended for bounded local contracts. Large callers reuse the
translation/composition lemmas; they need not enumerate all pairs inside every gadget call.
This is an extra scheduling contract, not a continuous error-correction coverage theorem.
-/
namespace FormalRV.QParamSpecSys.DecodeResponseBounds
open FormalRV.System.SysProg SourceScheduleBounds
set_option autoImplicit false

def linked (env : String → Nat) (producer consumer : SysOp) : Bool :=
  match producer.kind, consumer.kind with
  | .measure _, .decodeSyndrome _ | .measure _, .decodeSyndromeInput _ _ =>
    (Protocol.recordKeys env producer.writes).any fun key ↦
      key.1 == .syndrome && (Protocol.recordKeys env consumer.reads).contains key
  | _, _ => false

def finish (timing : SysParams) (env : String → Nat) (op : SysOp) : Nat :=
  op.startAt.toNs env + opHoldNsAt timing env op.kind

def retained (original produced consumed : Nat) : Bool :=
  decide (produced ≤ consumed ∧ consumed - produced ≤ original)

def Preserves (timing : SysParams) (env : String → Nat) (raw : List SysOp)
    (completed : Fin raw.length → Nat) : Prop :=
  ∀ a b, linked env (raw.get a) (raw.get b) = true →
    completed a ≤ completed b ∧ completed b - completed a ≤
      finish timing env (raw.get b) - finish timing env (raw.get a)

/-- Every actual linked pair is checked: a caller cannot supply an incomplete edge list. -/
def check (timing : SysParams) (env : String → Nat) (raw : List SysOp)
    (completed : Fin raw.length → Nat) : Bool :=
  (List.finRange raw.length).all fun a ↦ (List.finRange raw.length).all fun b ↦
    !linked env (raw.get a) (raw.get b) || retained
      (finish timing env (raw.get b) - finish timing env (raw.get a))
      (completed a) (completed b)

theorem check_iff {timing : SysParams} {env : String → Nat} {raw : List SysOp}
    {completed : Fin raw.length → Nat} :
    check timing env raw completed = true ↔ Preserves timing env raw completed := by
  constructor
  · intro accepted a b edge
    have outer := List.all_eq_true.mp accepted a (List.mem_finRange a)
    have inner := List.all_eq_true.mp outer b (List.mem_finRange b)
    simpa only [edge, Bool.not_true, Bool.false_or, retained, decide_eq_true_eq] using inner
  · intro preserved
    apply List.all_eq_true.mpr
    intro a _
    apply List.all_eq_true.mpr
    intro b _
    cases edge : linked env (raw.get a) (raw.get b) with
    | false => simp [edge]
    | true => simpa [edge, retained] using preserved a b edge

theorem linked_of_record {env : String → Nat} {producer consumer : SysOp}
    {basis : Nat} {rounds : FormalRV.QEC.Parametric.IdxExpr} {key : Nat}
    (measured : producer.kind = .measure basis)
    (decoded : consumer.kind = .decodeSyndrome rounds)
    (written : (.syndrome, key) ∈ Protocol.recordKeys env producer.writes)
    (reads : (.syndrome, key) ∈ Protocol.recordKeys env consumer.reads) :
    linked env producer consumer = true := by
  simp only [linked, measured, decoded, List.any_eq_true]
  exact ⟨(.syndrome, key), written, by simpa using reads⟩

/-- A checked retiming inherits any separately proved source response bound. -/
theorem source_bound {timing : SysParams} {env : String → Nat} {raw : List SysOp}
    (schedule : Retiming env raw)
    (accepted : check timing env raw (fun i ↦ finish timing env (schedule.operation i)) = true)
    {a b : Fin raw.length} (edge : linked env (raw.get a) (raw.get b) = true)
    {bound : Nat}
    (source : finish timing env (raw.get b) - finish timing env (raw.get a) ≤ bound) :
    finish timing env (schedule.operation a) ≤ finish timing env (schedule.operation b) ∧
      finish timing env (schedule.operation b) - finish timing env (schedule.operation a) ≤
        bound := by
  have preserved := check_iff.mp accepted a b edge
  exact ⟨preserved.1, preserved.2.trans source⟩

theorem translated {produced consumed shift : Nat} (ordered : produced ≤ consumed) :
    retained (consumed - produced) (produced + shift) (consumed + shift) = true := by
  simp only [retained, decide_eq_true_eq]
  omega

/-- Internal bounds travel with a sealed gadget, even when other disjoint gadgets overlap. -/
theorem uniform {timing : SysParams} {env : String → Nat} {raw : List SysOp} (shift : Nat)
    (ordered : ∀ a b : Fin raw.length, linked env (raw.get a) (raw.get b) = true →
      finish timing env (raw.get a) ≤ finish timing env (raw.get b)) :
    Preserves timing env raw (fun i ↦ finish timing env (raw.get i) + shift) := by
  intro a b edge
  have result := translated (shift := shift) (ordered a b edge)
  simpa only [retained, decide_eq_true_eq] using result

/-- Only cross-frame dependencies need new response checks at the caller boundary. -/
theorem compose {timing : SysParams} {env : String → Nat} {raw : List SysOp}
    (owner : Fin raw.length → Nat) (shift : Nat → Nat) (completed : Fin raw.length → Nat)
    (placed : ∀ i, completed i = finish timing env (raw.get i) + shift (owner i))
    (ordered : ∀ a b : Fin raw.length, linked env (raw.get a) (raw.get b) = true →
      finish timing env (raw.get a) ≤ finish timing env (raw.get b))
    (boundary : ∀ a b, linked env (raw.get a) (raw.get b) = true → owner a ≠ owner b →
      retained (finish timing env (raw.get b) - finish timing env (raw.get a))
        (completed a) (completed b) = true) :
    Preserves timing env raw completed := by
  intro a b edge
  by_cases localFrame : owner a = owner b
  · rw [placed a, placed b, localFrame]
    simpa only [retained, decide_eq_true_eq] using
      translated (shift := shift (owner b)) (ordered a b edge)
  · simpa only [retained, decide_eq_true_eq] using boundary a b edge localFrame

#verify_clean check_iff
#verify_clean linked_of_record
#verify_clean source_bound
#verify_clean translated
#verify_clean uniform
#verify_clean compose
end FormalRV.QParamSpecSys.DecodeResponseBounds
