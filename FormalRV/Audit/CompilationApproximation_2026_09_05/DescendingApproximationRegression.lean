import FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedLoopDown

/-! Varying synthesis error, retained runtime guards, and noncommutative error accumulation
exercise the descending proof rule beyond constant exact bodies. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.DescendingApproximationRegression

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.ScopedProductionCore (Bounds)
open GeneratedLoopDown

def varyingSource : Circ := .forRangeDown "i" (.var "n")
  (.call "phase" [.lit 0, .add (.var "k") (.var "i")] MapExpr.idM)

def varyingTarget : QParamPPMAST := (Circ.toQParamPPMAST varyingSource).getD .nop

noncomputable def varying (dim : Nat) :
    ClosedProductionFrontend.Generated (callContext dim) 4 varyingSource [rawLeaf] varyingTarget :=
  (ClosedProductionFrontend.build (callContext dim) 4 varyingSource [rawLeaf] varyingTarget).get
    (by qppm_kernel_rfl)

theorem varying_conditions (dim n k : Nat) (hfit : 2 < dim) :
    (varying dim).draft.conditions (parameters n k) := by
  qppm_solve_closed [callContext, parameters, ScopedCheckedRunLoops.inside]

theorem varying_error (dim n k : Nat) :
    ((varying dim).draft.bounds (parameters n k)).error =
      ((List.range n).map (fun i ↦ RzTruncationPacket.error (k+i))).sum := by
  change (Bounds.down (fun i ↦ ⟨RzTruncationPacket.error (k+i), 1, 1, 1⟩) n).error = _
  rw [Bounds.down_unit]

theorem varying_correct (dim n k : Nat) (hfit : 2 < dim) :
    ∃ S actual : BaseCom dim,
      PendingCompiler.SourceAt [leaf] 4 [] dim (parameters n k) 0 varyingSource S ∧
      ClosedBranchInterpretation.denote Synthesis.truncate [rawLeaf] 64 [] dim
        (.lit 2) (.lit 2) (.lit 2) (parameters n k) varyingTarget = some actual ∧
      ∃ J : DensityMat dim → DensityMat dim,
        Junk.ApproxLowersUpToJunkOn (RegionComposition.pool 2 2 2) actual S J
          (((List.range n).map (fun i ↦ RzTruncationPacket.error (k+i))).sum) := by
  have h := ((varying dim).correct (parameters n k) (varying_conditions dim n k hfit)).2
  simpa only [varying_error] using h

theorem varying_guards (dim n k : Nat) : (varying dim).draft.guards (parameters n k) = [] := by
  change (List.range n).reverse.flatMap (fun _ ↦ []) = []
  simp

theorem varying_junk (dim n k : Nat) :
    ((varying dim).draft.bounds (parameters n k)).junkAmp = 1 := by
  change (Bounds.down (fun i ↦ ⟨RzTruncationPacket.error (k+i), 1, 1, 1⟩) n).junkAmp = 1
  rw [Bounds.down_unit]

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning

/-- Reuse the proved input specification through the existing emitter and transport theorem.
The caller supplies only source correctness and specification locality/budget conditions. -/
theorem varying_spec (dim n k : Nat) (hfit : 2 < dim)
    (de : DefEnv) (F : Nat) (sc : Ctx) (source : SpecBlock)
    (compiler : Option SExpr) (continuity : SExpr)
    (hs : ∀ S : BaseCom dim,
      PendingCompiler.SourceAt [leaf] 4 [] dim (parameters n k) 0 varyingSource S →
        SpecErrorResolved.approxSpecTriple source de F sc dim S)
    (hi : GuardedSpecTransport.Inputs de F sc dim source compiler continuity 2 []
      (RegionComposition.pool 2 2 2)
      (((List.range n).map (fun i ↦ RzTruncationPacket.error (k+i))).sum) 1) :
    ∃ S actual : BaseCom dim,
      PendingCompiler.SourceAt [leaf] 4 [] dim (parameters n k) 0 varyingSource S ∧
      ClosedBranchInterpretation.denote Synthesis.truncate [rawLeaf] 64 [] dim
        (.lit 2) (.lit 2) (.lit 2) (parameters n k) varyingTarget = some actual ∧
      SpecErrorResolved.approxSpecTriple (SpecErrorEmission.block compiler continuity source)
        de F sc dim actual := by
  apply (varying dim).approximate_source (parameters n k) (varying_conditions dim n k hfit)
    de F sc source compiler continuity hs
  simpa only [varying_error, varying_guards, varying_junk] using hi

def guardedSource : Circ :=
  .forRangeDown "i" (.var "n") (.cif (.lit 0) (.Rz (.lit 1) (.var "k")))

def guardedTarget : QParamPPMAST := (Circ.toQParamPPMAST guardedSource).getD .nop

noncomputable def guarded (dim : Nat) :
    GuardedProductionFrontend.Generated (callContext dim) 4 guardedSource [] guardedTarget :=
  (GuardedProductionFrontend.build (callContext dim) 4 guardedSource [] guardedTarget).get
    (by qppm_kernel_rfl)

theorem guarded_conditions (dim n k : Nat) (hfit : 2 < dim) :
    (guarded dim).draft.conditions (parameters n k) := by
  qppm_solve_closed [callContext, parameters, ScopedCheckedRunLoops.inside]

theorem phase_guard_write_rejected (dim : Nat) (env : VarEnv) :
    ¬ ClassicalRead.ReadOnly 0 (ScopedProductionCore.sourceCommand [] 1 [] dim env 0
      (.Rz (.lit 0) (.var "k"))) := by
  fail_if_success
    have bad : ClassicalRead.ReadOnly 0 (ScopedProductionCore.sourceCommand [] 1 [] dim env 0
      (.Rz (.lit 0) (.var "k"))) := by qppm_solve_closed_readonly
  simp [ClassicalRead.ReadOnly, ScopedProductionCore.sourceCommand, FormalRV.QParam.elabAt,
    Circ.toBaseCom, Circ.instantiate, nexpr_eval, BaseUCom.is_fresh, BaseUCom.Rz]

/-- Unequal per-step amplification makes reversing the recurrence observable. -/
def unequalBounds (i : Nat) : Bounds :=
  if i = 0 then ⟨1, 2, 3, 1⟩ else ⟨5, 7, 11, 1⟩

theorem error_order :
    (Bounds.down unequalBounds 2).error = 22 ∧ (Bounds.loop unequalBounds 2).error = 21 := by
  norm_num [Bounds.down, Bounds.loop, unequalBounds, List.range_succ, Junk.errorFoldL]

#verify_clean varying
#verify_clean varying_conditions
#verify_clean varying_error
#verify_clean varying_correct
#verify_clean varying_guards
#verify_clean varying_junk
#verify_clean varying_spec
#verify_clean guarded
#verify_clean guarded_conditions
#verify_clean phase_guard_write_rejected
#verify_clean error_order

end FormalRV.Audit.CompilationApproximation_2026_09_05.DescendingApproximationRegression
