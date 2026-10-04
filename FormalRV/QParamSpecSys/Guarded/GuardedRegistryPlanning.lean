import FormalRV.QParamSpecSys.Guarded.GuardedBoundaryHierarchy
import FormalRV.QParamSpecSys.Instrument.SystemInstrumentAudit

/-! Restrict recursive call obligations to instances accepted by the existing source audit.
Guards are traversed once, and loops use their actual bound environments and offsets. The
structural boundary plan supplies closure evidence; registered call proofs supply descendants.
-/
namespace FormalRV.QParamSpecSys.GuardedRegistryPlanning
open FormalRV.System.SysProg FormalRV.QEC.Parametric Materialize
open SystemInstrumentPaths SystemInstrumentTrace GuardedBoundaryAssembly
set_option autoImplicit false

abbrev CallProofs (timing : SysParams) (gadgets : List SysGadget) (globals : Bindings)
    (specs : ParametricCallAssembly.Specifications) (extra : MachineContract.Axis → SysOp → Nat)
    (fuel : Nat) (accepts : String → List Nat → Nat → Bool) : Prop :=
  ∀ (locals : Bindings) (offset : Nat) (name : String) (args : List IdxExpr) (time : Time),
    (time.value :: args).all (exprClosed (locals ++ globals)) = true →
    accepts name (args.map (fun arg ↦ arg.eval (envOf (locals ++ globals))))
      (offset + time.toNs (envOf (locals ++ globals))) = true →
    GuardedBoundaryHierarchy.Contract timing gadgets globals specs extra (fuel + 1)
      locals offset (.call name args time)

variable {timing : SysParams} {gadgets : List SysGadget} {globals locals : Bindings}
  {specs : ParametricCallAssembly.Specifications} {extra : MachineContract.Axis → SysOp → Nat}
  {fuel offset : Nat} {program : SysProg} {accepts : String → List Nat → Nat → Bool}

theorem assemble (proofs : CallProofs timing gadgets globals specs extra fuel accepts)
    (plan : GuardedBoundarySource.Plan timing (envOf globals) extra
      (GuardedNamedBoundary.callLanguages gadgets globals fuel)
      (locals ++ globals) offset program)
    (checked : SystemInstrumentAudit.check (fun _ _ _ ↦ true) accepts
      (envOf (locals ++ globals)) offset program = true) :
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
          simp only [SystemInstrumentAudit.check, Bool.and_eq_true] at checked
          rintro trace ⟨a, b, permittedA, permittedB, rfl⟩
          obtain ⟨leftEntries, leftSource⟩ := first left checked.1 a permittedA
          obtain ⟨rightEntries, rightSource⟩ := second right checked.2 b permittedB
          exact ⟨_, .sequence leftSource rightSource⟩
  | guard bands body ih =>
      cases plan with
      | guarded closed child =>
          rintro trace (rfl | taken)
          · exact ⟨[], .skipped closed⟩
          · obtain ⟨entries, source⟩ := ih child checked trace taken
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
                have selected := List.all_eq_true.mp checked j (subset (by simp))
                have atChild : SystemInstrumentAudit.check (fun _ _ _ ↦ true) accepts
                    (envOf (((binder, first + j) :: locals) ++ globals))
                    (offset + j * step) body = true := by
                  simpa only [PotentialInventoryAssembly.bind_environment, List.cons_append]
                    using selected
                obtain ⟨headEntries, headSource⟩ := ih
                  (locals := (binder, first + j) :: locals) (offset := offset + j * step)
                  (children j (subset (by simp))) atChild head headAllowed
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
      | call closed localProof => exact proofs locals offset name args time closed checked

#verify_clean assemble
end FormalRV.QParamSpecSys.GuardedRegistryPlanning
