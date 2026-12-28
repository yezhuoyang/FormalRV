import FormalRV.Compile.NativePlan.NativePlanRecords
import FormalRV.Compile.Index.IndexSumBounds

/-!
# Allocation intervals in native plans

This module checks allocation intervals in actual native plans: `leCheck`, `interval` and `monotone`
with soundness `le_sound`, `interval_sound` and `monotone_sound`, and the plan checks `localCheck`,
`check` and `checkFile`. Natural-index inequalities are checked without choosing a witness. Data
containment (`data_contained`) uses an explicit source in-range assumption; it does not reprove QPPM
well-formedness. Loop bounds reuse the certified native pitches (`loop_intervals`), and
`old_new_separated` shows that previously allocated blocks cannot alias a newly rebased loop
allocation.
-/

namespace FormalRV.Compile.NativePlanAllocation
open NativeLoweringPlan NativePlanReservations TranslationValidation
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)

def literalFloor : IdxExpr → Nat
  | .lit n => n
  | .add a b => literalFloor a + literalFloor b
  | _ => 0

theorem literalFloor_bound (e : IdxExpr) (env : Environment) :
    literalFloor e ≤ env.eval e := by
  induction e <;> simp_all [literalFloor, Environment.eval, nexpr_eval]; omega

def foldResidual (e : IdxExpr) : IdxExpr := match e with
  | .sub (.lit n) b => if n ≤ literalFloor b then .lit 0 else e
  | _ => e

theorem foldResidual_eval (e : IdxExpr) (env : Environment) :
    env.eval (foldResidual e) = env.eval e := by
  unfold foldResidual
  split
  · rename_i n b
    split
    · have h := literalFloor_bound b env
      simp only [Environment.eval, nexpr_eval] at *
      omega
    · rfl
  · rfl

def residual (a b : IdxExpr) : IdxExpr :=
  let a := NativePlanOperands.normal a
  let b := NativePlanOperands.normal b
  let pair := NativeParentCount.cancel (NativeParentCount.addDepth a +
    NativeParentCount.addDepth b + 1) a b
  foldResidual (ArtifactSurface.foldIndex (.sub (NativePlanOperands.normal pair.1)
    (NativePlanOperands.normal pair.2)))

theorem residual_eval (a b : IdxExpr) (env : Environment) :
    env.eval (residual a b) = env.eval a - env.eval b := by
  unfold residual
  rw [foldResidual_eval]
  simp only [Environment.eval, ArtifactSurface.foldIndex_correct, nexpr_eval,
    NativePlanOperands.normal_eval]
  have h := (NativeParentCount.cancel_eval
    (NativeParentCount.addDepth (NativePlanOperands.normal a) +
      NativeParentCount.addDepth (NativePlanOperands.normal b) + 1)
    (NativePlanOperands.normal a) (NativePlanOperands.normal b) env).1
  simpa only [Environment.eval, NativePlanOperands.normal_eval] using h

def leCheck (a b : IdxExpr) : Bool :=
  residual a b == .lit 0 ||
    IndexSumBounds.check (NativePlanOperands.normal a) (NativePlanOperands.normal b)

theorem le_sound (accepted : leCheck a b = true) (env : Environment) :
    env.eval a ≤ env.eval b := by
  simp only [leCheck, Bool.or_eq_true] at accepted
  rcases accepted with old | sums
  · have zero : residual a b = .lit 0 := by simpa using old
    have h := residual_eval a b env
    rw [zero] at h
    change 0 = env.eval a - env.eval b at h
    omega
  · have bound := IndexSumBounds.check_sound sums (fun n ↦ (env.vars.lookup n).getD 0)
      env.arrays
    simpa only [Environment.eval, NativePlanOperands.normal_eval] using bound

def interval (start stop : IdxExpr) (band : Band) : Bool :=
  leCheck start band.lo && leCheck band.lo band.hi && leCheck band.hi stop

theorem interval_sound (accepted : interval start stop band = true) (env : Environment) :
    env.eval start ≤ env.eval band.lo ∧ env.eval band.lo ≤ env.eval band.hi ∧
      env.eval band.hi ≤ env.eval stop := by
  simp only [interval, Bool.and_eq_true] at accepted
  exact ⟨le_sound accepted.1.1 env, le_sound accepted.1.2 env, le_sound accepted.2 env⟩

def monotone (start stop : Resources) : Bool :=
  leCheck start.physical stop.physical && leCheck start.logical stop.logical &&
    leCheck start.syndrome stop.syndrome && leCheck start.records stop.records

theorem monotone_sound (accepted : monotone start stop = true) (env : Environment) :
    env.eval start.physical ≤ env.eval stop.physical ∧
    env.eval start.logical ≤ env.eval stop.logical ∧
    env.eval start.syndrome ≤ env.eval stop.syndrome ∧
    env.eval start.records ≤ env.eval stop.records := by
  simp only [monotone, Bool.and_eq_true] at accepted
  exact ⟨le_sound accepted.1.1.1 env, le_sound accepted.1.1.2 env,
    le_sound accepted.1.2 env, le_sound accepted.2 env⟩

def localCheck (p : Plan) : Bool :=
  let s := p.step
  monotone s.before.resources s.after.resources && match s.target with
  | .stmt (.ppmRot r) =>
    interval s.before.resources.physical s.after.resources.physical r.ranc &&
      interval s.before.resources.records s.after.resources.records r.rbits
  | _ => true

noncomputable def check (p : Plan) : Bool := (NativePlanCoverage.nodes p).all localCheck

noncomputable def checkFile (source : SourceFile) (target : File)
    (roots : List (Option String × Plan)) : Bool :=
  NativePlanRecords.checkFile source target roots && roots.all (fun entry ↦ check entry.2)

theorem every_node (accepted : check root = true) (member : p ∈ NativePlanCoverage.nodes root) :
    localCheck p = true := List.all_eq_true.mp accepted p member

/-- Source validity and declared capacity imply the compiled quotient/remainder fits. -/
theorem data_contained (positive : 0 < k)
    (accepted : NativePlanOperands.sameFactor actual
      ⟨family, .div wire (.lit k), .mod wire (.lit k), axis, 0⟩ = true)
    (env : Environment) (sourceBound : env.eval wire < env.eval width)
    (capacity : env.eval width ≤ env.eval blocks * k) :
    env.eval actual.patch < env.eval blocks ∧ env.eval actual.logical < k := by
  obtain ⟨_, _, _, patch, _⟩ := NativePlanOperands.factor_values accepted env
  change env.eval actual.patch = env.eval wire / k at patch
  rw [patch]
  exact ⟨(Nat.div_lt_iff_lt_mul positive).mpr (sourceBound.trans_le capacity),
    (NativePlanOperands.data_address positive accepted env).2.1⟩

/-- An actual accepted native loop pitch bounds every trip's demand and separates trips. -/
theorem loop_intervals (accepted : pitchCheck v lo hi demand pitch = true)
    (env : String → Nat) (arrays : FormalRV.Core.Symbolic.ArrEnv) (base i j : Nat)
    (inside : i < hi.eval env arrays - lo.eval env arrays)
    (other : j < hi.eval env arrays - lo.eval env arrays) (different : i ≠ j) :
    let span n := (0, demand.eval (Core.Symbolic.Env.update env v (lo.eval env arrays + n)) arrays)
    (ResourcePitch.band base (pitch.eval env arrays) i (span i)).2 ≤
      base + (hi.eval env arrays - lo.eval env arrays) * pitch.eval env arrays ∧
    disjoint (ResourcePitch.band base (pitch.eval env arrays) i (span i))
      (ResourcePitch.band base (pitch.eval env arrays) j (span j)) := by
  exact ⟨reservation accepted env arrays i base inside,
    ResourcePitch.different_trips different
      (pitch_bound accepted env arrays _ (by omega) (by omega))
      (pitch_bound accepted env arrays _ (by omega) (by omega))⟩

/-- Previously allocated blocks cannot alias a newly rebased loop allocation. -/
theorem old_new_separated (old base trip pitch fresh : Nat) (reserved : old < base) :
    old ≠ (ResourcePitch.band base pitch trip (fresh, fresh + 1)).1 := by
  dsimp [ResourcePitch.band]
  omega

#verify_clean literalFloor_bound
#verify_clean foldResidual_eval
#verify_clean residual_eval
#verify_clean le_sound
#verify_clean interval_sound
#verify_clean monotone_sound
#verify_clean every_node
#verify_clean data_contained
#verify_clean loop_intervals
#verify_clean old_new_separated
end FormalRV.Compile.NativePlanAllocation
