import FormalRV.QParamSpecSys.SourceAssembly.SourceCompletionExtension

/-! Source expansion is stable when caller bindings are extended without changing old values.
This rule preserves the exact instruction list, including nested calls and loops. -/
namespace FormalRV.QParamSpecSys.MaterializeScopeExtension
open FormalRV.System.SysProg FormalRV.QEC.Parametric Materialize BindingExtension
set_option autoImplicit false

theorem expands {gadgets : List SysGadget} {globals targetGlobals locals : Bindings}
    {active : List String} {offset : Nat} {program : SysProg} {ops : List SysOp}
    (saved : Expands gadgets globals locals active offset program ops)
    (global : Extends globals targetGlobals) :
    ∀ targetLocals, Extends (locals ++ globals) (targetLocals ++ targetGlobals) →
      Expands gadgets targetGlobals targetLocals active offset program ops := by
  induction saved using Expands.rec
      (motive_2 := fun locals active offset binder first step body indices ops _ ↦
        ∀ targetLocals, Extends (locals ++ globals) (targetLocals ++ targetGlobals) →
          Trips gadgets targetGlobals targetLocals active offset binder first step body
            indices ops) with
  | skip => intros; exact .skip
  | nil => intros; exact .nil
  | op original =>
      intro targetLocals same
      rw [instantiate same original]
      exact .op (operation_closed same original)
  | seq _ _ first second =>
      intro targetLocals same
      exact .seq (first targetLocals same) (second targetLocals same)
  | loop exprs _ trips =>
      intro targetLocals same
      simp only [Bool.and_eq_true] at exprs
      have loSame := value same exprs.1.1
      have hiSame := value same exprs.1.2
      have periodSame := value same exprs.2
      apply Expands.loop (by simp only [Bool.and_eq_true]; exact
        ⟨⟨closed same exprs.1.1, closed same exprs.1.2⟩, closed same exprs.2⟩)
      simpa only [loSame, hiSame, Time.toNs, periodSame] using trips targetLocals same
  | cons _ _ one rest =>
      rename_i targetLocals same
      exact .cons (one (_ :: targetLocals) (BindingExtension.cons same _))
        (rest targetLocals same)
  | @call locals active offset name args time gadget ops fresh found exprs _ child =>
      intro targetLocals same
      simp only [Bool.and_eq_true] at exprs
      have scope := SourceCompletionExtension.arguments_extend global same gadget exprs.1.2
      have clock := SourceCompletionExtension.start_equal (offset := offset) same exprs.2
      apply Expands.call fresh found (by
        simp only [Bool.and_eq_true]
        exact ⟨⟨exprs.1.1, List.all_eq_true.mpr (fun arg member ↦
          closed same (List.all_eq_true.mp exprs.1.2 arg member))⟩, closed same exprs.2⟩)
      have moved := child (SourceCompletion.arguments targetGlobals targetLocals gadget args) scope
      simp only [SourceCompletion.start] at clock
      rw [← clock]
      exact moved

#verify_clean expands
end FormalRV.QParamSpecSys.MaterializeScopeExtension
