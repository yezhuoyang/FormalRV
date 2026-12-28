import FormalRV.Compile.Lowering.Scoped.ScopedSurgeryLowering
import FormalRV.Examples.CompilerExport.RelocatedParents

/-! The actual saved imported-T/local-Y operands arise from depth-preserving source lookup.
The allocation ledger supplies the origin bounds used by the generic relocation theorem. -/
namespace FormalRV.CompilerExportTests.ScopedLoweringParents

open FormalRV.Compile FormalRV.QParamPPM
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open ScopedPortRelocation
open ScopedLoopParents (code protocol)

def factors : List PFactorS :=
  match ScopedLoopParentsFixture.source.progBody with
  | some (.app _ (.forRange _ _ _ (.app _ (.measP fs _)))) => fs
  | _ => []

def exports : List Export :=
  prepare 1 true (.lit 1) (.lit 0) 1 ++ prepare 0 true (.lit 0) (.lit 0) 1

def offset : IdxExpr := .add (.lit 1) (.var "i")

def bands (depth : Nat) : Nat × Nat := if depth = 0 then (0, 1) else (depth - 1, depth)

theorem source_factors : factors = [⟨.lit 0, .z, .anc⟩, ⟨.lit 1, .z, .anc⟩] := rfl

theorem lowered : factors.mapM (lower code "LogicData" (.lit 0) exports) =
    .ok RelocatedParents.temporary := rfl

theorem bounded (env : Environment) : Bounded env bands exports := by
  apply bounded_append
  · apply prepare_bounded <;> simp [bands, Environment.eval, nexpr_eval]
  · apply prepare_bounded <;> simp [bands, Environment.eval, nexpr_eval]

theorem separated (a b : Nat) (different : a ≠ b) (region : 0 < a ↔ 0 < b) :
    TranslationValidation.disjoint (bands a) (bands b) := by
  have positive : 0 < a ∧ 0 < b := by omega
  simp only [bands, Nat.ne_of_gt positive.1, Nat.ne_of_gt positive.2, ↓reduceIte,
    TranslationValidation.disjoint]
  omega

theorem imports (env : Environment) (depth : Nat) (old : depth ≤ 0) :
    (bands depth).2 ≤ env.eval offset := by
  have zero : depth = 0 := by omega
  simp [zero, bands, offset, Environment.eval, nexpr_eval]

theorem actual_lowered (env : Environment) :
    factors.mapM (lower code "LogicData" (.lit 0) (exports.map (move offset 0))) =
        .ok protocol.target ∧
      (TranslationValidation.parents env protocol.target).length =
        env.eval (ScopedParentCount.count [] RelocatedParents.temporary) := by
  have checked := relocation code "LogicData" (.lit 0) offset 0 env exports factors
    RelocatedParents.temporary bands (by decide) lowered (bounded env) separated (imports env)
  simpa only [RelocatedParents.actual_target, offset] using! checked

theorem helper_width (env : Environment) :
    env.eval (LogicalRelocation.width code RelocatedParents.temporary) =
      (TranslationValidation.parents env protocol.target).length *
        (code.d * code.stabs.length) := by
  rw [(actual_lowered env).2]
  rfl

theorem moved_barrier_refused :
    resolve (.lit 0) ((⟨.barrier (some (.lit 0)), 1⟩ :: exports).map (move offset 0)) =
      .error () := by
  rw [resolve_move]
  rfl

theorem newest_origin :
    resolve (.lit 0) (prepare 2 true (.lit 0) (.lit 7) 1 ++ exports) = .ok (.lit 7, 2) := rfl

theorem ccz_origins :
    resolve (.lit 2) (prepare 3 true (.lit 0) (.lit 5) 3) =
      .ok (.add (.add (.lit 5) (.lit 1)) (.lit 1), 3) := rfl

/-- Erasing origins before relocation makes the imported and new ports alias. -/
theorem erased_origins_alias :
    factors.mapM (lower code "LogicData" (.lit 0)
      ((exports.map (fun e ↦ { e with depth := 0 })).map (move offset 0))) =
        .ok [ScopedParentCount.logical 0 (.lit 0), ScopedParentCount.logical 0 (.lit 0)] := rfl

def nestedExports := prepare 2 true (.lit 2) (.lit 0) 1 ++ exports
def nestedFactors := factors ++ [({ qubit := .lit 2, kind := .z, reg := .anc } : PFactorS)]

theorem nested_lowered : nestedFactors.mapM (lower code "LogicData" (.lit 0) nestedExports) =
    .ok RelocatedParents.unresolved := rfl

theorem nested_compiled :
    nestedFactors.mapM (lower code "LogicData" (.lit 0)
      (stages [(.lit 1, 1), (.lit 1, 0)] nestedExports)) =
        .ok (LogicalRelocation.stages [(.lit 1, 1), (.lit 1, 0)] RelocatedParents.unresolved) := by
  rw [list_stages, nested_lowered]
  rfl

def compiled := (ScopedSurgeryLowering.lower code "LogicData" (.lit 0) exports factors).get
  (show (ScopedSurgeryLowering.lower code "LogicData" (.lit 0) exports factors).isSome = true
    from rfl)

theorem compiled_factors : compiled.factors = RelocatedParents.temporary := rfl

def environment (i : Nat) : Environment := { vars := [("i", i)] }

theorem compiled_checked (i : Nat) :
    (compiled.protocol offset 0 "merged2" "LogicDataMerged0"
      (.mul (.var "i") (.lit 43)) (.mul (.var "i") (.lit 36))
      (.mul (.var "i") (.lit 6))).check code ScopedLoopParentsFixture.target.mergedDecls
        (environment i) = true := by
  apply compiled.checked offset 0 (environment i) bands
  · decide
  · exact bounded _
  · exact separated
  · exact imports _
  · decide
  · decide
  · rw [compiled_factors]; decide
  · decide
  · change (TranslationValidation.groundTarget (environment i) protocol.target).Pairwise
      TranslationValidation.factorsCommute
    rw [RelocatedParents.actual_target]
    simp [TranslationValidation.groundTarget, TranslationValidation.groundFactor,
      TranslationValidation.factorsCommute, LogicalRelocation.target, LogicalRelocation.factor,
      RelocatedParents.temporary, ScopedParentCount.logical]
  · rw [compiled_factors]
    simp [RelocatedParents.temporary, ScopedParentCount.logical, Environment.eval, nexpr_eval,
      ScopedLoopParents.code, ScopedLoopParentsFixture.target]
  · simp [environment]
  · simp [environment]
  · simp [environment]

#verify_clean source_factors
#verify_clean lowered
#verify_clean bounded
#verify_clean separated
#verify_clean imports
#verify_clean actual_lowered
#verify_clean helper_width
#verify_clean moved_barrier_refused
#verify_clean newest_origin
#verify_clean ccz_origins
#verify_clean erased_origins_alias
#verify_clean nested_lowered
#verify_clean nested_compiled
#verify_clean compiled_factors
#verify_clean compiled_checked

end FormalRV.CompilerExportTests.ScopedLoweringParents
