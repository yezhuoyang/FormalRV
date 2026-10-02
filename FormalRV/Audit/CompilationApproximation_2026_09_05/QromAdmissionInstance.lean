import FormalRV.Audit.CompilationApproximation_2026_09_05.QromGeneratedAdmission
import FormalRV.QParamSpecPPM.ClosedProductionConditions
import FormalRV.Audit.CompilationApproximation_2026_09_05.QromAdmissionData

/-! A constructed non-base quantum certificate exercises the all-depth automatic admission
path on the real source and saved target. Table arrays and the ambient dimension vary. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.QromAdmissionInstance

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM ClosedQromData QromTargetParameters
open ClosedProductionFrontend
open QromAdmissionData

def parameters : Parameters :=
  ⟨.lit 1, .lit 1, .lit 0, .lit 1, .lit 2, .lit 1, .lit 1, .lit 0,
    .lit 3, .lit 0, .lit 0, .lit 4⟩

def context (dim : Nat) (ae : ArrEnv) : ProductionDraft.Context :=
  ⟨[lookup_source], [cached_compiler], cached_compilerGs, Synthesis.truncate,
    1024, ae, dim, 5, 300, .lit 5, .lit 100, .lit 300⟩

def source : Circ := .call lookup_source.name parameters.args MapExpr.idM
def target : QParamPPMAST := .call lookup_target.name parameters.args MapExpr.idM

def compiled (dim : Nat) (ae : ArrEnv) :
    ClosedProductionCompile.At (context dim ae) (.lit 0) source :=
  ⟨target, rfl, target, rfl, literal_sourceOut, literal_sourceNext, literal_sourceMap,
    by qppm_kernel_rfl⟩

def staged (dim : Nat) (ae : ArrEnv) :
    ClosedProductionCompile.Stage (context dim ae) [lookup_target] target :=
  ⟨literal_targetGs, target, literal_targetOut, literal_targetWidth,
    by qppm_kernel_rfl, rfl, by qppm_kernel_rfl⟩

noncomputable def draft (dim : Nat) (ae : ArrEnv) :
    GuardedProductionDraft.Draft (context dim ae) 32 ⟨.lit 0, []⟩ source :=
  (buildDraft (context dim ae) 32 ⟨.lit 0, []⟩ (.lit 0) source
    (some (literal_targetOut,literal_targetWidth))).get (by qppm_kernel_rfl)

noncomputable def generated (dim : Nat) (ae : ArrEnv) :
    Generated (context dim ae) 32 source [lookup_target] target :=
  ⟨compiled dim ae, staged dim ae, draft dim ae, by qppm_kernel_rfl, by qppm_kernel_rfl⟩

theorem conditions (dim : Nat) (ae : ArrEnv) (hfit : 300 < dim) :
    (generated dim ae).draft.conditions [] := by
  qppm_solve_closed [context]

theorem error (dim : Nat) (ae : ArrEnv) :
    ((generated dim ae).draft.bounds []).error = 0 :=
  (generated dim ae).draft.error_zero (by qppm_kernel_rfl) []

attribute [local irreducible] generated draft

theorem records (dim : Nat) (ae : ArrEnv) : RecordInputs (generated dim ae) [] 4 := by
  exact QromGeneratedAdmission.records (d := 1) (p := parameters)
    (generated dim ae) rfl (by change 607 ≤ 1024; decide) rfl []
    (by change 5 ≤ 100; decide) (by change 235 ≤ 300; decide)

theorem compiled_correct (dim : Nat) (ae : ArrEnv) (hfit : 300 < dim) :
    ∃ S actual : BaseCom dim, ∃ c : Circ,
      PendingCompiler.SourceAt [lookup_source] 32 ae dim [] 0 source S ∧
      ClosedBranchInterpretation.denote Synthesis.truncate [lookup_target] 1024 ae dim
        (.lit 5) (.lit 100) (.lit 300) [] target = some actual ∧
      ToCirc.toCircFresh (.lit 5) (.lit 100) (.lit 300) (generated dim ae).target.out = some c ∧
      c.toBaseCom ae dim [] 0 = some actual ∧
      (CircuitRecordSSA.writes [] ae c).Nodup ∧
      (∀ r ∈ CircuitRecordSSA.writes [] ae c, r < 300) ∧
      (∀ choose, AccessSummary.Safe []
        (AccessSummary.trace choose [] ae (generated dim ae).target.out)) ∧
      ∃ J : DensityMat dim → DensityMat dim,
        Junk.ApproxLowersUpToJunkOn
          (RegionComposition.pool 300 ((generated dim ae).draft.lo [])
            ((generated dim ae).draft.hi [])) actual S J 0 := by
  have h := (generated dim ae).correct_with_access [] (conditions dim ae hfit) 4
    (records dim ae) (QromGeneratedAdmission.access (d := 1) (p := parameters)
      (generated dim ae) rfl (by change 607 ≤ 1024; decide) [])
  simpa only [error] using h

#verify_clean generated
#verify_clean compiled
#verify_clean staged
#verify_clean draft
#verify_clean conditions
#verify_clean error
#verify_clean records
#verify_clean compiled_correct

end FormalRV.Audit.CompilationApproximation_2026_09_05.QromAdmissionInstance
