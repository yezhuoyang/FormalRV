import FormalRV.Audit.CompilationApproximation_2026_09_05.LocalResourceContext
import FormalRV.QParamSpecPPM.AccessCapacity

/-! Definite assignment and explicit namespace admission for the actual saved Cain/Xu
readout and its actual scoped semantic stage. Negative regressions exercise skipped writes,
namespace confusion, descending order, and insufficient reservations. -/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ReadBeforeWrite

open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.Shor.Program.GateLang (GExpr VarEnv ArrEnv)
open GeneratedGuardedReadout AccessSummary

theorem saved_assignment (w nm base rec cb : Nat) :
    AccessSummary.Verified cain_target.body (parameters w nm base rec cb) [] := by
  refine ⟨rfl, rfl, ?_⟩
  change (Summary.fold ((List.range _).map _)).required = []
  apply Summary.fold_closed
  intro s hs
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hs
  simp [analyze, leaf, Summary.then, Summary.write,
    ancillaReads, classicalHandle, parameters, nexpr_eval]

theorem scoped_assignment (w nm base rec cb : Nat) :
    AccessSummary.Verified LocalResourceContext.actualStage.out
      (parameters w nm base rec cb) [] := by
  refine ⟨rfl, rfl, ?_⟩
  qppm_reduce_resource_syntax
  change (Summary.fold ((List.range _).map _)).required = []
  apply Summary.fold_closed
  intro s hs
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hs
  simp [analyze, leaf, Summary.then, Summary.write,
    ancillaReads, classicalHandle, parameters, nexpr_eval]

/-- Symbolic capacities are stated explicitly in each separate VM namespace. -/
def capacity (w nm : Nat) : SSAReservation.Register → Nat
  | .anc => 3*(nm*w)
  | .m => 6*(nm*w)
  | .c => nm*w

theorem saved_admission (w nm base rec : Nat) :
    AccessCapacity.Admitted cain_target.body (parameters w nm base rec 0) [] (capacity w nm) := by
  refine ⟨zero_origin_ssa w nm base rec, saved_assignment w nm base rec 0, ?_⟩
  intro r
  have hw := namespace_widths w nm base rec 0
  cases r
  · exact hw.1.le
  · exact hw.2.1.le
  · exact hw.2.2.le

theorem saved_execution (w nm base rec : Nat) (choose : List Nat → Bool) :
    Safe [] (trace choose (parameters w nm base rec 0) [] cain_target.body) ∧
      (∀ r, (AccessCapacity.creations r
        (trace choose (parameters w nm base rec 0) [] cain_target.body)).Nodup) ∧
      ∀ event ∈ trace choose (parameters w nm base rec 0) [] cain_target.body,
        (AccessCapacity.handleOf event).2 < capacity w nm (AccessCapacity.handleOf event).1 :=
  (saved_admission w nm base rec).execution choose

def placedCapacity (w nm cb : Nat) : SSAReservation.Register → Nat
  | .c => cb + nm*w
  | r => capacity w nm r

theorem placed_admission (w nm base rec cb : Nat) :
    AccessCapacity.AdmittedAt cain_target.body (parameters w nm base rec cb) []
      (namespaceBase cb) (placedCapacity w nm cb) := by
  refine ⟨saved_assignment w nm base rec cb, ssa_conditions w nm base rec cb, ?_⟩
  intro r
  have hw := namespace_widths w nm base rec cb
  cases r <;> simp_all [placedCapacity, namespaceBase, capacity]

theorem joint_admission : (generated 31 6 2).draft.conditions (parameters 1 2 0 2 4) ∧
    AccessCapacity.AdmittedAt cain_target.body (parameters 1 2 0 2 4) []
      (namespaceBase 4) (placedCapacity 1 2 4) := ⟨nonvacuous, placed_admission 1 2 0 2 4⟩

/-- The existing positive semantic instance also has no uncreated reads. Its classical
namespace starts at cb=4; zero-origin capacity admission above is a distinct valuation. -/
theorem semantic_instance : (generated 31 6 2).draft.conditions (parameters 1 2 0 2 4) ∧
    AccessSummary.Verified (generated 31 6 2).target.out (parameters 1 2 0 2 4) [] :=
  ⟨nonvacuous, scoped_assignment 1 2 0 2 4⟩

def m0 : CSite := ⟨.lit 0, .m⟩
def frame : QParamPPMAST := .frameP [⟨.lit 0, .x, .q⟩]

theorem missing_guard_rejected : ¬ AccessSummary.Verified (.cond m0 frame) [] [] := by
  simp [AccessSummary.Verified, analyze, m0, classicalHandle, nexpr_eval]

theorem wrong_namespace_rejected :
    ¬ AccessSummary.Verified (.app (.meas (.lit 0) (.lit 0)) (.cond m0 frame)) [] [] := by
  simp [AccessSummary.Verified, analyze, leaf, Summary.then, Summary.write, m0,
    classicalHandle, nexpr_eval]

theorem skipped_write_rejected :
    ¬ AccessSummary.Verified
      (.app (.meas (.lit 0) (.lit 0))
        (.app (.cond ⟨.lit 0, .c⟩ (.measP [] m0)) (.cond m0 frame))) [] [] := by
  simp [AccessSummary.Verified, analyze, leaf, Summary.then, Summary.write, m0,
    classicalHandle, ancillaReads, nexpr_eval]

theorem repeated_read_allowed :
    AccessSummary.Verified
      (.app (.measP [] m0) (.app (.cond m0 frame) (.cond m0 frame))) [] [] := by
  simp [AccessSummary.Verified, ResourceUsage.supported, analyze, leaf, Summary.then,
    m0, frame, classicalHandle, ancillaReads, nexpr_eval, parameterOnly, FormalRV.Symbolic.NExpr.arrSyms]

theorem implicit_record_read_rejected :
    ¬ AccessSummary.Verified
      (.ite (.isZero (.recBand (.lit 0) (.lit 1) (.lit 1))) .nop .nop) [] [] := by
  unfold AccessSummary.Verified
  decide

theorem reserved_record_array_rejected :
    ¬ AccessSummary.Verified (.meas (.idx "#regs" (.lit 0)) (.lit 0)) [] [] := by
  unfold AccessSummary.Verified
  decide

def ascendingDependency : QParamPPMAST :=
  .app (.measP [] m0)
    (.forRange "i" (.lit 0) (.lit 2)
      (.app (.cond ⟨.var "i", .m⟩ frame) (.measP [] ⟨.add (.var "i") (.lit 1), .m⟩)))

theorem ascending_dependency_allowed : AccessSummary.Verified ascendingDependency [] [] := by
  unfold AccessSummary.Verified
  decide

def descendingDependency : QParamPPMAST :=
  .app (.measP [] m0)
    (.forRangeDown "i" (.lit 2)
      (.app (.cond ⟨.var "i", .m⟩ frame) (.measP [] ⟨.add (.var "i") (.lit 1), .m⟩)))

theorem descending_dependency_rejected :
    ¬ AccessSummary.Verified descendingDependency [] [] := by
  unfold AccessSummary.Verified
  decide

theorem insufficient_capacity_rejected (w nm base rec : Nat) (hn : 0 < nm*w) :
    ¬ AccessCapacity.Admitted cain_target.body (parameters w nm base rec 0) []
      (fun r ↦ if r = .m then 6*(nm*w)-1 else capacity w nm r) := by
  intro h
  have hm := h.2.2 .m
  rw [(namespace_widths w nm base rec 0).2.1] at hm
  simp only [ite_true] at hm
  omega

#verify_clean saved_assignment
#verify_clean scoped_assignment
#verify_clean saved_admission
#verify_clean saved_execution
#verify_clean placed_admission
#verify_clean joint_admission
#verify_clean semantic_instance
#verify_clean missing_guard_rejected
#verify_clean wrong_namespace_rejected
#verify_clean skipped_write_rejected
#verify_clean repeated_read_allowed
#verify_clean implicit_record_read_rejected
#verify_clean reserved_record_array_rejected
#verify_clean ascending_dependency_allowed
#verify_clean descending_dependency_rejected
#verify_clean insufficient_capacity_rejected

end FormalRV.Audit.CompilationApproximation_2026_09_05.ReadBeforeWrite
