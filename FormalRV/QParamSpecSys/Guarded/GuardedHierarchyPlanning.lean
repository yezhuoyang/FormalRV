import FormalRV.QParamSpecSys.Guarded.GuardedBoundaryHierarchy

/-! Refine an existing structural boundary plan using already-proved recursive call families.
The source walker, scalar closure checks and loop substitutions remain the existing planner's.
The proof follows a chosen source derivation structurally; it neither enumerates Boolean paths
nor reopens a registered callee's body. Admission of the enclosing scope remains a local proof.
-/
namespace FormalRV.QParamSpecSys.GuardedHierarchyPlanning
open FormalRV.System.SysProg FormalRV.QEC.Parametric Materialize
open SystemInstrumentPaths SystemInstrumentTrace GuardedBoundaryAssembly
open GuardedBoundaryHierarchy
set_option autoImplicit false

abbrev Leaves (timing : SysParams) (gadgets : List SysGadget) (globals : Bindings)
    (specs : ParametricCallAssembly.Specifications) (extra : MachineContract.Axis → SysOp → Nat)
    (fuel : Nat) : Prop :=
  ∀ (locals : Bindings) (offset : Nat) (name : String) (args : List IdxExpr) (time : Time),
    (time.value :: args).all (exprClosed (locals ++ globals)) = true →
    Callee timing (envOf globals) extra
      (GuardedNamedBoundary.callLanguages gadgets globals fuel name
        (args.map (fun arg ↦ arg.eval (envOf (locals ++ globals))))
        (offset + time.toNs (envOf (locals ++ globals)))) →
    GuardedBoundaryHierarchy.Contract timing gadgets globals specs extra (fuel + 1)
      locals offset (.call name args time)

variable {timing : SysParams} {gadgets : List SysGadget} {globals locals : Bindings}
  {specs : ParametricCallAssembly.Specifications} {extra : MachineContract.Axis → SysOp → Nat}
  {fuel offset : Nat} {program : SysProg}

/-- Supply recursive proofs only at call leaves; the existing structural plan determines
every primitive, guard, sequence, and loop scope of the complete caller proof. -/
theorem from_plan (leaves : Leaves timing gadgets globals specs extra fuel)
    (plan : GuardedBoundarySource.Plan timing (envOf globals) extra
      (GuardedNamedBoundary.callLanguages gadgets globals fuel)
      (locals ++ globals) offset program) :
    GuardedBoundaryHierarchy.Contract timing gadgets globals specs extra (fuel + 1)
      locals offset program := by
  induction program generalizing locals offset with
  | skip =>
      intro trace permitted
      change trace = [] at permitted
      subst trace
      exact ⟨[], .skip⟩
  | op op =>
      cases plan with
      | primitive closed =>
          intro trace permitted
          change trace = _ at permitted
          subst trace
          exact ⟨_, .primitive closed⟩
  | seq a b first second =>
      cases plan with
      | sequence left right =>
          rintro trace ⟨a, b, permittedA, permittedB, rfl⟩
          obtain ⟨leftEntries, leftSource⟩ := first left a permittedA
          obtain ⟨rightEntries, rightSource⟩ := second right b permittedB
          exact ⟨_, .sequence leftSource rightSource⟩
  | guard bands body ih =>
      cases plan with
      | guarded closed child =>
          rintro trace (rfl | taken)
          · exact ⟨[], .skipped closed⟩
          · obtain ⟨entries, source⟩ := ih child trace taken
            exact ⟨entries, .taken closed source⟩
  | forRange binder lo hi period body ih =>
      cases plan with
      | loop closed children =>
          let first := lo.eval (envOf (locals ++ globals))
          let step := period.toNs (envOf (locals ++ globals))
          let indices := List.range (hi.eval (envOf (locals ++ globals)) - first)
          have collect (selected : List Nat) (subset : selected ⊆ indices) :
              ∀ events, trips (fun j ↦ SystemExecutionPaths.language gadgets globals (fuel + 1)
                (envOf (((binder, first + j) :: locals) ++ globals)) (offset + j * step) body)
                selected events → ∃ entries,
                  GuardedBoundaryHierarchy.Trips timing gadgets globals specs extra (fuel + 1)
                    locals offset binder first step body selected events entries := by
            induction selected with
            | nil => rintro events rfl; exact ⟨[], .nil⟩
            | cons j rest tail =>
                rintro events ⟨head, remaining, headAllowed, restAllowed, rfl⟩
                obtain ⟨headEntries, headSource⟩ := ih
                  (locals := (binder, first + j) :: locals) (offset := offset + j * step)
                  (children j (subset (by simp))) head headAllowed
                obtain ⟨tailEntries, tailSource⟩ := tail
                  (fun _ member ↦ subset (by simp [member])) remaining restAllowed
                exact ⟨_, .cons headSource tailSource⟩
          intro trace permitted
          have translated : trips (fun j ↦ SystemExecutionPaths.language gadgets globals (fuel + 1)
              (envOf (((binder, first + j) :: locals) ++ globals)) (offset + j * step) body)
              indices trace := by
            simpa only [GuardedNamedBoundary.source_table, paths,
              PotentialInventoryAssembly.bind_environment, List.cons_append, first, step, indices]
              using permitted
          obtain ⟨entries, source⟩ := collect indices (fun _ h ↦ h) trace translated
          exact ⟨entries, .loop closed source⟩
  | call name args time =>
      cases plan with
      | call closed localProof => exact leaves locals offset name args time closed localProof

#verify_clean from_plan
end FormalRV.QParamSpecSys.GuardedHierarchyPlanning
