import FormalRV.QParamSpecSys.CallContracts.SourceEnvironmentGroups
import FormalRV.QParamSpecSys.SourceAssembly.SourceCompletionExtension

/-! Extend the actual source caller scope while reusing every saved local contract.
The source layout and completion evidence establish closure before any old binding is reused.
The target keeps the same calls, operations, opaque actions and full service reservations.
-/
namespace FormalRV.QParamSpecSys.SourceEnvironmentLayout
open FormalRV.System.SysProg Materialize SourceServices GadgetServices ReservationAdmission
open BindingExtension SourceCompletionExtension ClosedOperationEnvironment
open SourceEnvironmentGroups IdentityTransport
set_option autoImplicit false
set_option maxHeartbeats 3000000

variable {timing : SysParams} {gadgets : List SysGadget} {globals targetGlobals locals : Bindings}
  {fields : List (String × Nat)} {factories : List VerifiedResources.FactoryFootprint}
  {active : List String} {offset : Nat} {program : SysProg}

theorem expanded_closed {ops : List SysOp}
    (saved : Expands gadgets globals locals active offset program ops) :
    ops.all (opClosed []) = true := by
  induction saved using Expands.rec
      (motive_2 := fun _ _ _ _ _ _ _ _ ops _ ↦ ops.all (opClosed []) = true) with
  | skip => rfl
  | nil => rfl
  | op closed => simpa using instantiate_closed closed _
  | seq _ _ first second => simp only [List.all_append, first, second, Bool.and_self]
  | loop _ _ trips => exact trips
  | call _ _ _ _ body => exact body
  | cons _ _ first second => simp only [List.all_append, first, second, Bool.and_self]

theorem groups_closed
    {items : Groups timing globals (VerifiedResources.factoryDemand factories)}
    {actions : List CallMemory.Action}
    (saved : Layout timing gadgets globals fields (VerifiedResources.factoryDemand factories)
      locals active offset program items actions) : Closed items := by
  have all := expanded_closed saved.expands
  intro item member
  apply List.all_eq_true.mpr
  intro op inside
  exact List.all_eq_true.mp all op (List.mem_flatMap.mpr ⟨item, member, inside⟩)

theorem actions_closed
    {items : Groups timing globals (VerifiedResources.factoryDemand factories)}
    {actions : List CallMemory.Action}
    (saved : Layout timing gadgets globals fields (VerifiedResources.factoryDemand factories)
      locals active offset program items actions) : actionsClosed actions = true := by
  induction saved using Layout.rec
      (motive_2 := fun _ _ _ _ _ _ _ _ _ actions _ ↦ actionsClosed actions = true) with
  | skip => rfl
  | nil => rfl
  | op closed actual => simpa [actionsClosed] using instantiate_closed closed _
  | seq _ _ first second =>
      simpa only [actionsClosed, List.all_append, Bool.and_eq_true] using And.intro first second
  | loop _ _ trips => exact trips
  | call => rfl
  | cons _ _ first second =>
      simpa only [actionsClosed, List.all_append, Bool.and_eq_true] using And.intro first second

private theorem closed_left
    {left right : Groups timing globals (VerifiedResources.factoryDemand factories)}
    (closed : Closed (left ++ right)) : Closed left :=
  fun item member ↦ closed item (List.mem_append_left _ member)

private theorem closed_right
    {left right : Groups timing globals (VerifiedResources.factoryDemand factories)}
    (closed : Closed (left ++ right)) : Closed right :=
  fun item member ↦ closed item (List.mem_append_right _ member)

theorem layout
    {items : Groups timing globals (VerifiedResources.factoryDemand factories)}
    {actions : List CallMemory.Action}
    (saved : Layout timing gadgets globals fields (VerifiedResources.factoryDemand factories)
      locals active offset program items actions) (global : Extends globals targetGlobals) :
    ∀ (targetLocals : Bindings), Extends (locals ++ globals) (targetLocals ++ targetGlobals) →
      ∀ (closed : Closed items) (fuel deadline : Nat),
      SourceCompletion.check timing gadgets globals fields fuel locals active offset
        program deadline = true →
      Layout timing gadgets targetGlobals fields (VerifiedResources.factoryDemand factories)
        targetLocals active offset program (groups items closed) actions := by
  induction saved using Layout.rec
      (motive_2 := fun locals active offset binder first step body indices items actions _ ↦
        ∀ (targetLocals : Bindings), Extends (locals ++ globals) (targetLocals ++ targetGlobals) →
          ∀ (closed : Closed items) (fuel deadline : Nat),
          indices.all (fun j ↦ SourceCompletion.check timing gadgets globals fields fuel
            ((binder, first + j) :: locals) active (offset + j * step) body deadline) = true →
          SourceServices.Trips timing gadgets targetGlobals fields
            (VerifiedResources.factoryDemand factories) targetLocals active offset binder first
            step body indices (groups items closed) actions) with
  | skip => intro _ _ _ _ _ _; exact .skip
  | nil => exact .nil
  | op opClosed actual =>
      intro targetLocals same closed fuel deadline checked
      rw [instantiate same opClosed]
      apply Layout.op (operation_closed same opClosed)
      simp only [SourceEnvironmentGroups.group, IdentityTransport.group]
      rw [actual, instantiate same opClosed]
  | @seq locals active offset a b left right leftActions rightActions _ _ first second =>
      intro targetLocals same closed fuel deadline checked
      cases fuel with
      | zero => cases checked
      | succ fuel =>
          simp only [SourceCompletion.check, Bool.and_eq_true] at checked
          rw [groups_append left right closed (closed_left closed) (closed_right closed)]
          exact .seq (first targetLocals same (closed_left closed) fuel deadline checked.1)
            (second targetLocals same (closed_right closed) fuel deadline checked.2)
  | @loop locals active offset binder lo hi period body items actions exprs _ trips =>
      intro targetLocals same closed fuel deadline checked
      cases fuel with
      | zero => cases checked
      | succ fuel =>
          simp only [SourceCompletion.check, Bool.and_eq_true, List.all_eq_true] at checked
          simp only [Bool.and_eq_true] at exprs
          have loSame := value same exprs.1.1
          have hiSame := value same exprs.1.2
          have periodSame := value same exprs.2
          apply Layout.loop (by simp only [Bool.and_eq_true]; exact
            ⟨⟨BindingExtension.closed same exprs.1.1, BindingExtension.closed same exprs.1.2⟩,
              BindingExtension.closed same exprs.2⟩)
          have next := trips targetLocals same closed fuel deadline
            (List.all_eq_true.mpr checked.2)
          simpa only [loSame, hiSame, Time.toNs, periodSame] using next
  | @cons locals active offset binder first step body j js head tail headActions tailActions
      _ _ one rest =>
      rename_i targetLocals same closed fuel deadline checked
      simp only [List.all_cons, Bool.and_eq_true] at checked
      rw [groups_append head tail closed (closed_left closed) (closed_right closed)]
      exact .cons (one ((binder, first + j) :: targetLocals) (BindingExtension.cons same _)
        (closed_left closed) fuel deadline checked.1)
        (rest targetLocals same (closed_right closed) fuel deadline checked.2)
  | @call locals active offset name args time gadget actions children item fresh found exprs
      body named starts finishes exactOps fits storage memory bound physical returns child =>
      intro targetLocals same closed fuel deadline checked
      cases fuel with
      | zero => cases checked
      | succ fuel =>
          obtain ⟨spanClosed, bodyChecked⟩ := call_body fresh found checked
          simp only [Bool.and_eq_true] at exprs
          have scope := arguments_extend global same gadget exprs.1.2
          have startSame := start_equal (offset := offset) same exprs.2
          have spanSame := span_equal global same gadget exprs.1.2 spanClosed
          have childrenClosed := groups_closed body
          have childLayout := child (SourceCompletion.arguments targetGlobals targetLocals
            gadget args) scope childrenClosed fuel _ bodyChecked
          have itemClosed := closed item List.mem_cons_self
          let original : CallContractAssembly.LocalProof timing (envOf globals) fields name
              (SourceCompletion.start globals locals offset time)
              (SourceCompletion.start globals locals offset time +
                SourceCompletion.span globals locals gadget args) item.ops actions :=
            ⟨storage, memory, bound, physical, returns⟩
          let ops := images (envOf globals) (envOf targetGlobals) item.ops itemClosed
          let acts := action_images (envOf globals) (envOf targetGlobals) actions
            (actions_closed body)
          let moved := original.rebind OperandNormalization.identity ops acts
          have summary : memorySummary moved.storage moved.memory =
              memorySummary storage memory := by
            exact (memorySummary_image OperandNormalization.identity (envOf globals)
              (envOf targetGlobals) ops acts storage memory).trans (summary_identity _)
          have transported : ∃ proof : CallContractAssembly.LocalProof timing
              (envOf targetGlobals) fields name
              (SourceCompletion.start targetGlobals targetLocals offset time)
              (SourceCompletion.start targetGlobals targetLocals offset time +
                SourceCompletion.span targetGlobals targetLocals gadget args) item.ops actions,
              memorySummary proof.storage proof.memory = memorySummary storage memory := by
            rw [← startSame, ← spanSame]
            exact ⟨moved, summary⟩
          obtain ⟨proof, sameSummary⟩ := transported
          rw [← sameSummary]
          refine Layout.call (group := group (toGlobals := targetGlobals) item itemClosed)
            (children := groups children childrenClosed)
            fresh found ?_ ?_ named (starts.trans startSame) ?_ ?_ ?_
            proof.storage proof.memory proof.memoryBound proof.physicalBound proof.returns
          · simp only [Bool.and_eq_true]
            exact ⟨⟨exprs.1.1, List.all_eq_true.mpr (fun arg member ↦
              BindingExtension.closed same (List.all_eq_true.mp exprs.1.2 arg member))⟩,
              BindingExtension.closed same exprs.2⟩
          · simpa only [startSame] using childLayout
          · change item.reservation.finishNs = _
            rw [← startSame, ← spanSame]
            exact finishes
          · change item.ops = _
            rw [groups_ops]
            exact exactOps
          · change parentFits (groups children childrenClosed) item.reservation = true
            rw [parent_fit]
            exact fits

/-- The registry's internal actions must also be materialized before its typed data is reused. -/
noncomputable def block
    (saved : Block timing gadgets globals fields (VerifiedResources.factoryDemand factories)
      locals active offset program)
    (global : Extends globals targetGlobals) (targetLocals : Bindings)
    (same : Extends (locals ++ globals) (targetLocals ++ targetGlobals))
    (inside : registryClosed saved.registry = true) (fuel deadline : Nat)
    (checked : SourceCompletion.check timing gadgets globals fields fuel locals active offset
      program deadline = true) :
    Block timing gadgets targetGlobals fields (VerifiedResources.factoryDemand factories)
      targetLocals active offset program where
  groups := SourceEnvironmentGroups.groups saved.groups (groups_closed saved.layout)
  actions := saved.actions
  layout := layout saved.layout global targetLocals same (groups_closed saved.layout)
    fuel deadline checked
  registry := SourceEnvironmentGroups.registry saved.registry (groups_closed saved.layout) inside

#verify_clean expanded_closed
#verify_clean groups_closed
#verify_clean actions_closed
#verify_clean layout
#verify_clean block

end FormalRV.QParamSpecSys.SourceEnvironmentLayout
