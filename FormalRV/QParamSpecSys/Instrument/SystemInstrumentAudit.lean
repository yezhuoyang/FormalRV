import FormalRV.QParamSpecSys.Instrument.SystemInstrumentTransport

/-! A Boolean source walk discharges the existing scoped transport requirements. Call checks
are opaque contract lookups supplied by the caller; this checker does not unfold their bodies.
Guards check both possibilities conservatively. This is quantum agreement, not resource
admission. -/
namespace FormalRV.QParamSpecSys.SystemInstrumentAudit

set_option autoImplicit false

open FormalRV.System.SysProg FormalRV.QParamPPM.Instrument SystemInstrument
open SystemInstrumentTransport

def check (onLeaf : Environment → Nat → SysOp → Bool)
    (onCall : String → List Nat → Nat → Bool) (env : Environment) (offset : Nat) : SysProg → Bool
  | .skip => true
  | .op op => onLeaf env offset op
  | .seq first second => check onLeaf onCall env offset first &&
      check onLeaf onCall env offset second
  | .guard _ body => check onLeaf onCall env offset body
  | .forRange name lo hi period body =>
      (List.range (hi.eval env - lo.eval env)).all (fun j ↦
        check onLeaf onCall (bind env name (lo.eval env + j)) (offset + j * period.toNs env) body)
  | .call name args startAt => onCall name (args.map (fun arg ↦ arg.eval env))
      (offset + startAt.toNs env)

theorem requirements {α β : Type*} (f : α → β) (left : Leaf α) (right : Leaf β)
    (ca : Calls α) (cb : Calls β) (onLeaf : Environment → Nat → SysOp → Bool)
    (onCall : String → List Nat → Nat → Bool)
    (leaves : ∀ env offset op, onLeaf env offset op = true →
      Transports f (left env offset op) (right env offset op))
    (calls : ∀ name args start, onCall name args start = true →
      Transports f (ca name args start) (cb name args start))
    (env : Environment) (offset : Nat) (program : SysProg)
    (accepted : check onLeaf onCall env offset program = true) :
    Requirements f left right ca cb env offset program := by
  induction program generalizing env offset with
  | skip => trivial
  | op op => exact leaves env offset op accepted
  | seq first second ihFirst ihSecond =>
    simp only [check, Bool.and_eq_true] at accepted
    exact ⟨ihFirst env offset accepted.1, ihSecond env offset accepted.2⟩
  | guard bands body ih => exact ih env offset accepted
  | forRange name lo hi period body ih =>
    intro j member
    exact ih _ _ ((List.all_eq_true.mp accepted) j member)
  | call name args startAt => exact calls name _ _ accepted

theorem run_checked {α β : Type*} (f : α → β) (left : Leaf α) (right : Leaf β)
    (ca : Calls α) (cb : Calls β) (onLeaf : Environment → Nat → SysOp → Bool)
    (onCall : String → List Nat → Nat → Bool)
    (leaves : ∀ env offset op, onLeaf env offset op = true →
      Transports f (left env offset op) (right env offset op))
    (calls : ∀ name args start, onCall name args start = true →
      Transports f (ca name args start) (cb name args start))
    (env : Environment) (offset : Nat) (program : SysProg)
    (accepted : check onLeaf onCall env offset program = true) :
    Transports f (run left ca env offset program) (run right cb env offset program) :=
  run_scoped f left right ca cb env offset program
    (requirements f left right ca cb onLeaf onCall leaves calls env offset program accepted)

/-- A stronger executable leaf/call check can reuse the same scoped audit and contracts. -/
theorem check_imp (first second : Environment → Nat → SysOp → Bool)
    (ca cb : String → List Nat → Nat → Bool)
    (leaves : ∀ env offset op, first env offset op = true → second env offset op = true)
    (calls : ∀ name args start, ca name args start = true → cb name args start = true)
    (env : Environment) (offset : Nat) (program : SysProg)
    (accepted : check first ca env offset program = true) :
    check second cb env offset program = true := by
  induction program generalizing env offset with
  | skip => rfl
  | op op => exact leaves env offset op accepted
  | seq a b iha ihb =>
    simp only [check, Bool.and_eq_true] at accepted ⊢
    exact ⟨iha _ _ accepted.1, ihb _ _ accepted.2⟩
  | guard bands body ih => exact ih _ _ accepted
  | forRange name lo hi period body ih =>
    exact List.all_eq_true.mpr (fun j member ↦
      ih _ _ (List.all_eq_true.mp accepted j member))
  | call name args startAt => exact calls name _ _ accepted

#verify_clean check_imp
#verify_clean requirements
#verify_clean run_checked

end FormalRV.QParamSpecSys.SystemInstrumentAudit
