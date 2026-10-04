import FormalRV.QParamSpecSys.SourceAssembly.ClosedOperationEnvironment

/-! Preserve the canonical source completion check under an extension of lexical bindings.
Old names retain their values; new caller names do not enter a callee's formal argument list.
In particular the old completion evidence must establish closure of every executed call span.
-/
namespace FormalRV.QParamSpecSys.SourceCompletionExtension
open FormalRV.System.SysProg FormalRV.QEC.Parametric Materialize SourceCompletion BindingExtension
set_option autoImplicit false

variable {timing : SysParams} {gadgets : List SysGadget}
  {globals targetGlobals locals targetLocals : Bindings}
  {fields : List (String × Nat)} {offset : Nat} {active : List String}

theorem arguments_equal (same : Extends (locals ++ globals) (targetLocals ++ targetGlobals))
    (gadget : SysGadget) {args : List IdxExpr}
    (closed : args.all (exprClosed (locals ++ globals)) = true) :
    arguments globals locals gadget args = arguments targetGlobals targetLocals gadget args := by
  unfold arguments
  congr 1
  exact List.map_congr_left (fun arg member ↦ value same (List.all_eq_true.mp closed arg member))

theorem arguments_extend (global : Extends globals targetGlobals)
    (same : Extends (locals ++ globals) (targetLocals ++ targetGlobals)) (gadget : SysGadget)
    {args : List IdxExpr} (closed : args.all (exprClosed (locals ++ globals)) = true) :
    Extends (arguments globals locals gadget args ++ globals)
      (arguments targetGlobals targetLocals gadget args ++ targetGlobals) := by
  rw [← arguments_equal same gadget closed]
  exact prepend global _

theorem start_equal (same : Extends (locals ++ globals) (targetLocals ++ targetGlobals))
    {time : Time} (closed : exprClosed (locals ++ globals) time.value = true) :
    start globals locals offset time = start targetGlobals targetLocals offset time := by
  simp only [start, Time.toNs, value same closed]

theorem span_equal (global : Extends globals targetGlobals)
    (same : Extends (locals ++ globals) (targetLocals ++ targetGlobals)) (gadget : SysGadget)
    {args : List IdxExpr} (argsClosed : args.all (exprClosed (locals ++ globals)) = true)
    (spanClosed : exprClosed (arguments globals locals gadget args ++ globals)
      gadget.span.value = true) :
    span globals locals gadget args = span targetGlobals targetLocals gadget args := by
  simp only [span, Time.toNs, value (arguments_extend global same gadget argsClosed) spanClosed]

theorem op_end_equal (same : Extends (locals ++ globals) (targetLocals ++ targetGlobals))
    {op : SysOp} (closed : opClosed (locals ++ globals) op = true) :
    opEnd timing globals locals offset op = opEnd timing targetGlobals targetLocals offset op := by
  let image := ClosedOperationEnvironment.image (envOf globals) (envOf targetGlobals)
    (instantiateOp (locals ++ globals) offset op) (instantiate_closed closed offset)
  unfold opEnd
  rw [← instantiate same closed offset]
  dsimp only
  rw [image.start, image.hold timing]

/-- A source call's saved completion check contains both span closure and its child check. -/
theorem call_body {fuel deadline : Nat} {name : String} {args : List IdxExpr} {time : Time}
    {gadget : SysGadget} (fresh : active.contains name = false)
    (found : gadgets.find? (fun item ↦ item.name == name) = some gadget)
    (checked : check timing gadgets globals fields (fuel + 1) locals active offset
      (.call name args time) deadline = true) :
    exprClosed (arguments globals locals gadget args ++ globals) gadget.span.value = true ∧
      check timing gadgets globals fields fuel (arguments globals locals gadget args)
        (name :: active) (start globals locals offset time) gadget.body
        (start globals locals offset time + span globals locals gadget args) = true := by
  cases named : AuthoredResourceSpec.readBudget fields (name ++ "_") with
  | none => simp [check, fresh, found, named] at checked
  | some budget =>
      simp only [check, fresh, Bool.false_eq_true, ↓reduceIte, found, named,
        Bool.and_eq_true] at checked
      exact ⟨checked.1.1.2, checked.2⟩

theorem preserve (global : Extends globals targetGlobals)
    {fuel deadline : Nat} {program : SysProg}
    (same : Extends (locals ++ globals) (targetLocals ++ targetGlobals))
    (checked : check timing gadgets globals fields fuel locals active offset program deadline =
      true) :
    check timing gadgets targetGlobals fields fuel targetLocals active offset program deadline =
      true := by
  induction fuel generalizing locals targetLocals active offset program deadline with
  | zero => cases checked
  | succ fuel ih =>
      cases program with
      | skip => rfl
      | guard => cases checked
      | op op =>
          simp only [check, Bool.and_eq_true] at checked ⊢
          refine ⟨operation_closed same checked.1, ?_⟩
          rw [← op_end_equal same checked.1]
          exact checked.2
      | seq a b =>
          simp only [check, Bool.and_eq_true] at checked ⊢
          exact ⟨ih same checked.1, ih same checked.2⟩
      | forRange binder lo hi period body =>
          simp only [check, Bool.and_eq_true, List.all_eq_true] at checked ⊢
          obtain ⟨⟨⟨loClosed, hiClosed⟩, periodClosed⟩, trips⟩ := checked
          refine ⟨⟨⟨closed same loClosed, closed same hiClosed⟩, closed same periodClosed⟩, ?_⟩
          rw [← value same hiClosed, ← value same loClosed]
          intro j member
          have next := ih
            (targetLocals := (binder, lo.eval (envOf (locals ++ globals)) + j) :: targetLocals)
            (cons same (binder, lo.eval (envOf (locals ++ globals)) + j))
            (trips j member)
          simpa only [Time.toNs, value same loClosed, value same periodClosed] using next
      | call name args time =>
          by_cases activeCall : active.contains name = true
          · simp only [check, activeCall, ↓reduceIte, Bool.false_eq_true] at checked
          have fresh : active.contains name = false := Bool.eq_false_iff.mpr activeCall
          cases found : gadgets.find? (fun item ↦ item.name == name) with
          | none => simp [check, fresh, found] at checked
          | some gadget =>
              cases named : AuthoredResourceSpec.readBudget fields (name ++ "_") with
              | none => simp [check, fresh, found, named] at checked
              | some budget =>
                  simp only [check, fresh, Bool.false_eq_true, ↓reduceIte, found, named,
                    Bool.and_eq_true] at checked ⊢
                  obtain ⟨⟨⟨⟨⟨arity, argsClosed⟩, timeClosed⟩, spanClosed⟩, bounds⟩, body⟩ :=
                    checked
                  have argsNext : args.all (exprClosed (targetLocals ++ targetGlobals)) = true :=
                    List.all_eq_true.mpr (fun arg member ↦
                      closed same (List.all_eq_true.mp argsClosed arg member))
                  have scope := arguments_extend global same gadget argsClosed
                  refine ⟨⟨⟨⟨⟨arity, argsNext⟩, closed same timeClosed⟩,
                    closed scope spanClosed⟩, ?_⟩, ?_⟩
                  · rw [← start_equal same timeClosed,
                      ← span_equal global same gadget argsClosed spanClosed]
                    exact bounds
                  · rw [← start_equal same timeClosed,
                      ← span_equal global same gadget argsClosed spanClosed]
                    exact ih scope body

#verify_clean arguments_equal
#verify_clean arguments_extend
#verify_clean start_equal
#verify_clean span_equal
#verify_clean op_end_equal
#verify_clean call_body
#verify_clean preserve

end FormalRV.QParamSpecSys.SourceCompletionExtension
