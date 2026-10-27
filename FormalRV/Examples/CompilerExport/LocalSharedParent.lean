import FormalRV.Compile.Lowering.Walk.Local.LocalLoweringScope
import FormalRV.Examples.CompilerExport.SharedParentCorrect

/-! Allocation construction for an actual custom [[4,2,2]] source. Shared and distinct parents
exercise nonzero syndrome demand, which the distance-one preparation fixture cannot cover. -/
namespace FormalRV.CompilerExportTests.LocalSharedParent

open FormalRV.Compile FormalRV.QParamPPM
open TranslationValidation LocalLowering SharedParentFixture
open SharedParentCorrect (environment)
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def cfg : Config := { code := target.codes[0] }
def body := source.progBody.getD .nop
def lowering := lower cfg {} body
theorem accepted : lowering.toOption.isSome = true := by decide +kernel
def result : Result := lowering.toOption.get accepted

theorem lowers : lower cfg {} body = .ok result := by
  have good := accepted
  cases hl : lower cfg {} body with
  | error error => simp [lowering, hl, Except.toOption] at good
  | ok output => simp [result, lowering, hl, Except.toOption]

theorem windows (i j : Nat) : ReservationTraversal.Windows (bases (environment i j) {})
    (bases (environment i j) result.after) (result.bands cfg (environment i j)) :=
  resource_windows cfg (environment i j) {} body result lowers

def actualBands (i j : Nat) := (GuardedTargetExecution.expand target.gadgets 8 1
  (CheckedExecution.targetContext (environment i j)) target.body.spine).map
    (fun tree ↦ DynamicFileScope.collect (GuardedTargetExecution.atoms tree))

theorem shared_bands : actualBands 0 0 = .ok (result.bands cfg (environment 0 0)) := by rfl
theorem distinct_bands : actualBands 0 1 = .ok (result.bands cfg (environment 0 1)) := by rfl

theorem capacities :
    (environment 0 0).eval result.after.physical = 9 ∧
    (environment 0 0).eval result.after.syndrome = 4 ∧
    (environment 0 1).eval result.after.physical = 13 ∧
    (environment 0 1).eval result.after.syndrome = 8 := by decide +kernel

def width : FormalRV.QEC.Parametric.IdxExpr :=
  .mul (.lit 2) (.add (.add (.var "i") (.var "j")) (.lit 1))
def generated := result.file cfg source width
def tree (i j : Nat) := GuardedTargetExecution.sequence (result.actions cfg (environment i j))
def expansion (i j : Nat) := SourceExecution.expand source.gadgets 1
  (CheckedExecution.sourceContext (environment i j)) body

theorem shared_scope : DynamicFileScope.check source generated (environment 0 0)
    (expansion 0 0) (tree 0 0) = true := by decide +kernel
theorem distinct_scope : DynamicFileScope.check source generated (environment 0 1)
    (expansion 0 1) (tree 0 1) = true := by decide +kernel

/-- Four outcome bits suffice, but eight syndrome bits are required with two parents. -/
theorem undersized_syndrome : DynamicFileScope.check source
    { generated with progC := some (.lit 4) } (environment 0 1)
    (expansion 0 1) (tree 0 1) = false := by decide +kernel

#verify_clean accepted
#verify_clean lowers
#verify_clean windows
#verify_clean shared_bands
#verify_clean distinct_bands
#verify_clean capacities
#verify_clean shared_scope
#verify_clean distinct_scope
#verify_clean undersized_syndrome

end FormalRV.CompilerExportTests.LocalSharedParent
