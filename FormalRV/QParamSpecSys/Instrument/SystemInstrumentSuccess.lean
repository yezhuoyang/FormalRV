import FormalRV.QParamSpecSys.Instrument.SystemInstrumentAudit
import FormalRV.QParamSpecSys.Instrument.SystemInstrumentSequence

/-! Successful local physical or opaque-call contracts lift through the existing source checker.
This proves success, not quantum conservation; no zero weight or error equality is used as a
substitute for an actual successful output list. -/
namespace FormalRV.QParamSpecSys.SystemInstrumentSuccess
open FormalRV.QParamPPM.Instrument FormalRV.System.SysProg SystemInstrument
open SystemInstrumentSequence
set_option autoImplicit false
variable {α : Type*}

theorem sequence {a b : Step α} (first : Succeeds a) (second : Succeeds b) :
    Succeeds (fun state ↦ follow (a state) b) := by
  intro state
  obtain ⟨middle, start⟩ := first state
  obtain ⟨outputs, finish⟩ := collect_succeeds b second middle
  exact ⟨outputs, by simpa only [start, follow] using finish⟩

theorem indices (body : Nat → Step α) (indices : List Nat)
    (localProof : ∀ i ∈ indices, Succeeds (body i)) : Succeeds (runIndices body indices) := by
  induction indices with
  | nil => exact fun state ↦ ⟨[state], rfl⟩
  | cons i rest ih =>
      exact sequence (localProof i (by simp)) (ih (fun j member ↦ localProof j (by simp [member])))

theorem checked (leaf : Leaf α) (calls : Calls α)
    (onLeaf : Environment → Nat → SysOp → Bool) (onCall : String → List Nat → Nat → Bool)
    (leaves : ∀ env offset op, onLeaf env offset op = true → Succeeds (leaf env offset op))
    (callees : ∀ name args start, onCall name args start = true → Succeeds (calls name args start))
    (env : Environment) (offset : Nat) (program : SysProg)
    (accepted : SystemInstrumentAudit.check onLeaf onCall env offset program = true) :
    Succeeds (run leaf calls env offset program) := by
  induction program generalizing env offset with
  | skip => exact fun state ↦ ⟨[state], rfl⟩
  | op op => exact leaves env offset op accepted
  | seq a b ia ib =>
      simp only [SystemInstrumentAudit.check, Bool.and_eq_true] at accepted
      exact sequence (ia env offset accepted.1) (ib env offset accepted.2)
  | guard bands body ih =>
      intro state
      simp only [run]
      split
      · exact ih env offset accepted state
      · exact ⟨[state], rfl⟩
  | forRange name lo hi period body ih =>
      exact indices _ _ (fun j member ↦ ih _ _ (List.all_eq_true.mp accepted j member))
  | call name args start => exact callees name _ _ accepted

theorem execute_checked (leaf : Leaf α) (gadgets : List SysGadget)
    (globals : Materialize.Bindings) (fuel : Nat)
    (onLeaf : Environment → Nat → SysOp → Bool) (onCall : String → List Nat → Nat → Bool)
    (leaves : ∀ env offset op, onLeaf env offset op = true → Succeeds (leaf env offset op))
    (callees : ∀ name args start, onCall name args start = true →
      Succeeds (SystemInstrumentConservation.dispatch leaf gadgets globals fuel name args start))
    (env : Environment) (offset : Nat) (program : SysProg)
    (accepted : SystemInstrumentAudit.check onLeaf onCall env offset program = true) :
    Succeeds (execute leaf gadgets globals fuel env offset program) := by
  rw [SystemInstrumentConservation.execute_eq_run_dispatch]
  exact checked leaf _ onLeaf onCall leaves callees env offset program accepted

#verify_clean sequence
#verify_clean indices
#verify_clean checked
#verify_clean execute_checked
end FormalRV.QParamSpecSys.SystemInstrumentSuccess
