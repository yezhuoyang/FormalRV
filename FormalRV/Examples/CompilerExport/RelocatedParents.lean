import FormalRV.Examples.CompilerExport.ScopedLoopParents
import FormalRV.Compile.Lowering.Resources.LogicalRelocation

/-! The saved compiler export instantiates whole-list relocation for every index valuation.
Additional controls distinguish required region separation from an invalid blanket claim that
relocation preserves parent aliases at arbitrary bases. -/
namespace FormalRV.CompilerExportTests.RelocatedParents

open FormalRV.Compile FormalRV.QParamQEC.Syntax
open TranslationValidation
open ScopedParentCount (logical)
open ScopedLoopParents (protocol code)

def temporary : LTarget := [logical 0 (.lit 0), logical 1 (.lit 0)]

theorem actual_target : protocol.target =
    LogicalRelocation.target (.add (.lit 1) (.var "i")) 0 temporary := rfl

theorem regions (env : Environment) : LogicalRelocation.Regions env 0 temporary := by
  simp [LogicalRelocation.Regions, temporary, logical]

theorem imported (env : Environment) :
    LogicalRelocation.ImportsBelow env 0 (.lit 1) temporary := by
  simp [LogicalRelocation.ImportsBelow, temporary, logical, Environment.eval,
    nexpr_eval]

/-- The exported operand list has two parents for every parameter valuation, including the
symbolic loop index. The theorem is stronger than evaluation only at the fixture's one trip. -/
theorem all_indices (env : Environment) : (parents env protocol.target).length = 2 := by
  rw [actual_target]
  have old : LogicalRelocation.ImportsBelow env 0 (.add (.lit 1) (.var "i")) temporary := by
    intro f hf logical before
    have bound := imported env f hf logical before
    change env.eval f.patch < 1 + env.eval (.var "i")
    change env.eval f.patch < 1 at bound
    omega
  have shifted := LogicalRelocation.exact_parents env 0 (.add (.lit 1) (.var "i"))
    temporary (regions env) old
  exact shifted.symm.trans (by
    simp [temporary, ScopedParentCount.count, ScopedParentCount.first,
      ScopedParentCount.origin, logical, Environment.eval, nexpr_eval])

theorem width_all_indices (env : Environment) :
    env.eval (LogicalRelocation.width code temporary) = 36 := by
  simp [LogicalRelocation.width, temporary, ScopedParentCount.count, ScopedParentCount.first,
    ScopedParentCount.origin, logical, ScopedLoopParents.code,
    ScopedLoopParentsFixture.target, Environment.eval, nexpr_eval]

/-- Both emitted extraction bands have the exact derived parent footprint at every index. -/
theorem footprints_all_indices (env : Environment) :
    env.eval protocol.extraction.edst.hi = env.eval protocol.extraction.edst.lo +
      (parents env protocol.target).length * code.d * code.stabs.length ∧
    (protocol.extraction.eanc.map (fun b ↦ env.eval b.hi - env.eval b.lo)) =
      some ((parents env protocol.target).length * code.d * code.stabs.length) := by
  rw [all_indices]
  change env.eval (.var "i") * 36 + 36 = env.eval (.var "i") * 36 + 2 * 3 * 6 ∧
    some ((env.eval (.var "i") * 43 + 43) - (env.eval (.var "i") * 43 + 7)) =
      some (2 * 3 * 6)
  constructor
  · rfl
  · congr 1; omega
/-- A missing reservation violates alias reflection even though the two scopes differ. -/
theorem missing_reservation :
    ({} : Environment).eval (ScopedParentCount.count [] temporary) = 2 ∧
    (parents {} (LogicalRelocation.target (.lit 0) 0 temporary)).length = 1 := by
  decide +kernel

/-- Two already positioned nested depths must be disjoint within the region being shifted. -/
theorem missing_region_separation :
    ¬ LogicalRelocation.Regions {} 0 [logical 1 (.lit 0), logical 2 (.lit 0)] := by
  intro valid
  have impossible := valid (logical 1 (.lit 0)) (by simp) (logical 2 (.lit 0)) (by simp)
    rfl rfl (by decide) rfl
  contradiction

/-- Two imported depths, two inner depths and duplicate operands in the inner region. -/
def nested : LTarget :=
  [logical 0 (.lit 0), logical 1 (.lit 2), logical 2 (.lit 0), logical 3 (.lit 2),
    logical 3 (.lit 2), ⟨"LogicData", .lit 0, .lit 0, .z, 0⟩,
    ⟨"LogicData", .lit 0, .lit 1, .x, 8⟩]

def nestedBands (depth : Nat) : Nat × Nat :=
  if depth = 0 ∨ depth = 2 then (0, 1) else if depth = 1 ∨ depth = 3 then (2, 3) else (0, 0)

theorem nested_regions (env : Environment) : LogicalRelocation.Regions env 1 nested := by
  apply LogicalRelocation.regions_of_bands env 1 nested nestedBands
  · simp [nested, logical, nestedBands, Environment.eval, nexpr_eval]
  · intro a b different same
    simp only [nestedBands, disjoint]
    split_ifs <;> omega

theorem nested_parents (env : Environment) (trip : FormalRV.QEC.Parametric.IdxExpr) :
    (parents env (LogicalRelocation.target (.add (.lit 4) (.mul trip (.lit 4))) 1 nested)).length =
      5 := by
  have imports : LogicalRelocation.ImportsBelow env 1 (.lit 4) nested := by
    simp [LogicalRelocation.ImportsBelow, nested, logical, Environment.eval,
      nexpr_eval]
  have proof := LogicalRelocation.slot_parents env 1 (.lit 4) (.lit 4) trip nested
    (nested_regions env) imports
  exact proof.symm.trans (by
    simp [nested, ScopedParentCount.count, ScopedParentCount.first, ScopedParentCount.origin,
      ParentCount.equalIndex, logical, Environment.eval, nexpr_eval])
def unresolved : LTarget := [logical 0 (.lit 0), logical 1 (.lit 0), logical 2 (.lit 0)]

/-- The inner loop has not positioned its outer loop's allocation yet. Erasing origins at
this intermediate point would count only two parents, although three are required. -/
theorem intermediate_origins :
    ({} : Environment).eval (ScopedParentCount.count []
      (LogicalRelocation.stages [(.lit 1, 1)] unresolved)) = 3 ∧
    (parents {} (LogicalRelocation.stages [(.lit 1, 1)] unresolved)).length = 2 := by
  decide +kernel

/-- Actual nested-loop shape: the inner stage positions depth two, then the outer stage
positions depths one and two together. Both offsets may be symbolic. -/
theorem two_levels (env : Environment) (inner outer : FormalRV.QEC.Parametric.IdxExpr)
    (innerPositive : 0 < env.eval inner) (outerPositive : 0 < env.eval outer) :
    (parents env (LogicalRelocation.target outer 0
      (LogicalRelocation.stages [(inner, 1)] unresolved))).length = 3 := by
  have regions : LogicalRelocation.Regions env 0
      (LogicalRelocation.stages [(inner, 1)] unresolved) := by
    simp [LogicalRelocation.Regions, LogicalRelocation.stages, LogicalRelocation.target,
      LogicalRelocation.factor, unresolved, logical, Environment.eval,
      nexpr_eval]
    all_goals change 0 < inner.eval (fun name ↦ (env.vars.lookup name).getD 0) env.arrays
      at innerPositive; omega
  have imports : LogicalRelocation.ImportsBelow env 0 outer
      (LogicalRelocation.stages [(inner, 1)] unresolved) := by
    simpa [LogicalRelocation.ImportsBelow, LogicalRelocation.stages, LogicalRelocation.target,
      LogicalRelocation.factor, unresolved, logical, Environment.eval,
      nexpr_eval] using! outerPositive
  have proof := LogicalRelocation.staged_parents env [(inner, 1)] 0 outer unresolved
    regions imports
  exact proof.trans (by
    simp [unresolved, ScopedParentCount.count, ScopedParentCount.first, ScopedParentCount.origin,
      logical, Environment.eval, nexpr_eval])
#verify_clean actual_target
#verify_clean regions
#verify_clean imported
#verify_clean all_indices
#verify_clean width_all_indices
#verify_clean footprints_all_indices
#verify_clean missing_reservation
#verify_clean missing_region_separation
#verify_clean nested_regions
#verify_clean nested_parents
#verify_clean intermediate_origins
#verify_clean two_levels

end FormalRV.CompilerExportTests.RelocatedParents
