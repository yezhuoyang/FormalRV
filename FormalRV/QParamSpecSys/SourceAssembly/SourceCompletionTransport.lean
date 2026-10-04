import FormalRV.QParamSpecSys.SourceAssembly.SourceClockCompletion
import FormalRV.QParamSpecSys.SourceChecks.CompletionAssembly

/-! Transport the original source-completion checker through clock shifts and larger deadlines.
The nested callee span checks stay unchanged; only the enclosing deadline is relaxed.
-/
namespace FormalRV.QParamSpecSys.SourceCompletionTransport
open FormalRV.System.SysProg Materialize SourceCompletion
set_option autoImplicit false

theorem op_end (timing : SysParams) (globals locals : Bindings) (offset delta : Nat)
    (op : SysOp) : opEnd timing globals locals (offset + delta) op =
      opEnd timing globals locals offset op + delta := by
  simp [opEnd, instantiateOp, Time.toNs, nexpr_eval,
    Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem start_time (globals locals : Bindings) (offset delta : Nat) (time : Time) :
    start globals locals (offset + delta) time = start globals locals offset time + delta := by
  simp only [start, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem shift (timing : SysParams) (gadgets : List SysGadget) (globals : Bindings)
    (fields : List (String × Nat)) (fuel : Nat) (locals : Bindings) (active : List String)
    (offset : Nat) (program : SysProg) (deadline delta : Nat) :
    check timing gadgets globals fields fuel locals active (offset + delta) program
      (deadline + delta) =
    check timing gadgets globals fields fuel locals active offset program deadline := by
  induction fuel generalizing locals active offset program deadline with
  | zero => rfl
  | succ fuel ih =>
      cases program with
      | skip | guard => rfl
      | op op => simp only [check, op_end, Nat.add_le_add_iff_right]
      | seq a b => simp only [check, ih]
      | forRange binder lo hi period body =>
          simp only [check]
          congr 1
          apply congrArg (List.all _)
          funext j
          rw [show offset + delta + j * period.toNs (envOf (locals ++ globals)) =
            (offset + j * period.toNs (envOf (locals ++ globals))) + delta by omega, ih]
      | call name args time =>
          simp only [check]
          split
          · rfl
          · split
            · rename_i gadget budget found named
              simp only [start_time]
              rw [show start globals locals offset time + delta +
                span globals locals gadget args =
                (start globals locals offset time + span globals locals gadget args) + delta by
                  omega]
              simp only [Nat.add_le_add_iff_right, ih]
            · rfl

theorem deadline_mono {timing : SysParams} {gadgets : List SysGadget} {globals : Bindings}
    {fields : List (String × Nat)} {fuel : Nat} {locals : Bindings} {active : List String}
    {offset : Nat} {program : SysProg} {deadline bound : Nat}
    (checked : check timing gadgets globals fields fuel locals active offset program deadline =
      true)
    (room : deadline ≤ bound) :
    check timing gadgets globals fields fuel locals active offset program bound = true := by
  induction fuel generalizing locals active offset program deadline bound with
  | zero => cases checked
  | succ fuel ih =>
      cases program with
      | skip => rfl
      | guard => cases checked
      | op op =>
          simp only [check, Bool.and_eq_true, decide_eq_true_eq] at checked ⊢
          exact ⟨checked.1, checked.2.trans room⟩
      | seq a b =>
          simp only [check, Bool.and_eq_true] at checked ⊢
          exact ⟨ih checked.1 room, ih checked.2 room⟩
      | forRange binder lo hi period body =>
          simp only [check, Bool.and_eq_true, List.all_eq_true] at checked ⊢
          exact ⟨checked.1, fun j member ↦ ih (checked.2 j member) room⟩
      | call name args time =>
          by_cases fresh : active.contains name = true
          · simp only [check, fresh, ↓reduceIte, Bool.false_eq_true] at checked
          · simp only [check, fresh, Bool.false_eq_true, ↓reduceIte] at checked ⊢
            cases found : gadgets.find? (fun g ↦ g.name == name) with
            | none => simp only [found, Bool.false_eq_true] at checked
            | some gadget =>
                cases named : AuthoredResourceSpec.readBudget fields (name ++ "_") with
                | none => simp only [found, named, Bool.false_eq_true] at checked
                | some budget =>
                    simp only [found, named, Bool.and_eq_true, decide_eq_true_eq] at checked ⊢
                    exact ⟨⟨checked.1.1, checked.1.2.1.trans room, checked.1.2.2⟩, checked.2⟩

#verify_clean op_end
#verify_clean start_time
#verify_clean shift
#verify_clean deadline_mono

end FormalRV.QParamSpecSys.SourceCompletionTransport
