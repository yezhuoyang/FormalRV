import FormalRV.Audit.CompilationApproximation_2026_09_05.BackwardClassicalRegression

/-! The saved single-Z PPM form uses its own proved measurement leaf. This compilation
certificate compares its actual syndrome-assisted channel with the ordinary source measure. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.BackwardPrintedClassical

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open BackwardClassicalRegression (context parameters source body qubit capacity)

def target : QParamPPMAST := DJTransport.measNorm BackwardClassicalRegression.target

noncomputable def generated (dim n : Nat) :
    ClosedProductionFrontend.Generated (context dim n) 8 source [] target :=
  (ClosedProductionFrontend.build (context dim n) 8 source [] target).get
    (by qppm_kernel_rfl)

open Lean Elab Command in
run_elab do
  let out := ((Synthesis.resolve Synthesis.truncate target).bind fun p ↦
    (ClosedBranchScoping.inlineCallsScoped [] 128 p).map Prod.fst).getD .nop
  addAndCompile (.defnDecl {
    name := (← getCurrNamespace) ++ `scopedTarget, levelParams := []
    type := mkConst ``QParamPPMAST
    value := toExpr out, hints := .abbrev, safety := .safe })

theorem output_pin (dim n : Nat) : (generated dim n).target.out = scopedTarget := by
  qppm_kernel_rfl

theorem conditions (dim n k : Nat) (hfit : 14*n < dim) :
    (generated dim n).draft.conditions (parameters n k) := by
  qppm_solve_closed [context, parameters, body, qubit]

theorem access (dim n k : Nat) :
    AccessSummary.Verified (generated dim n).target.out (parameters n k) [] := by
  apply SymbolicAccess.check_sound
  qppm_kernel_rfl

theorem ssa (dim n k : Nat) :
    SSAReservation.Verified (generated dim n).target.out (parameters n k) [] := by
  rw [output_pin dim n]
  constructor
  · qppm_kernel_rfl
  · intro r
    cases r <;> unfold parameters <;> qppm_solve_scoped_ssa

theorem records (dim n k : Nat) :
    ClosedProductionFrontend.RecordInputs (generated dim n) (parameters n k) 0 := by
  apply ClosedProductionFrontend.RecordInputs.of_output (generated dim n) scopedTarget
    (output_pin dim n) (parameters n k) 0
  · change AllocatorRecordLayout.check (.add (.lit (5*n)) (.lit 0)) scopedTarget = true
    qppm_kernel_rfl
  · change SSAReservation.conditions .c (parameters n k) [] 0 scopedTarget
    unfold parameters
    qppm_solve_scoped_ssa
  · change 0 + (SSAReservation.width .c scopedTarget).eval (parameters n k) [] ≤ 5*n
    qppm_reduce_resource_syntax
    simp [SSAReservation.width, SSAReservation.destination, ToCirc.recordPitch,
      FormalRV.QParam.ExprBounds.upperBound, FormalRV.Symbolic.NExpr.freeVars, nexpr_eval, parameters, context]
    omega
  · change 5*n + (ToCirc.mWidth scopedTarget).eval (parameters n k) [] ≤ 14*n
    qppm_reduce_resource_syntax
    simp [ToCirc.mWidth, ToCirc.recordPitch, FormalRV.QParam.ExprBounds.upperBound,
      FormalRV.Symbolic.NExpr.freeVars, nexpr_eval, parameters, context]
    omega

theorem admitted (dim n k : Nat) :
    AccessCapacity.Admitted (generated dim n).target.out (parameters n k) [] (capacity n) := by
  refine ⟨ssa dim n k, access dim n k, ?_⟩
  intro r
  rw [output_pin dim n]
  cases r <;> qppm_reduce_resource_syntax
  all_goals simp [SSAReservation.width, SSAReservation.destination, ToCirc.recordPitch,
    FormalRV.QParam.ExprBounds.upperBound, FormalRV.Symbolic.NExpr.freeVars, nexpr_eval, parameters, capacity]
  all_goals omega

attribute [local irreducible] generated

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning

/-- Source approximation and compiler error transfer to the printable measurement form,
with the same actual circuit's record admission and zero-origin VM guarantees. -/
theorem source_spec (dim n k : Nat) (hfit : 14*n < dim)
    (de : DefEnv) (F : Nat) (sc : Ctx) (input : SpecBlock)
    (compiler : Option SExpr) (continuity : SExpr)
    (hs : ∀ S : BaseCom dim, PendingCompiler.SourceAt [] 8 [] dim (parameters n k) 0 source S →
      SpecErrorResolved.approxSpecTriple input de F sc dim S)
    (hi : let g := generated dim n
      GuardedSpecTransport.Inputs de F sc dim input compiler continuity (2*n)
        (g.draft.guards (parameters n k))
        (RegionComposition.pool (14*n) (g.draft.lo (parameters n k))
          (g.draft.hi (parameters n k)))
        (g.draft.bounds (parameters n k)).error (g.draft.bounds (parameters n k)).junkAmp) :
    ∃ S actual : BaseCom dim, ∃ c : Circ,
      PendingCompiler.SourceAt [] 8 [] dim (parameters n k) 0 source S ∧
      ClosedBranchInterpretation.denote Synthesis.truncate [] 128 [] dim
        (.lit (2*n)) (.lit (5*n)) (.lit (14*n)) (parameters n k) target = some actual ∧
      ToCirc.toCircFresh (.lit (2*n)) (.lit (5*n)) (.lit (14*n))
        (generated dim n).target.out = some c ∧
      c.toBaseCom [] dim (parameters n k) 0 = some actual ∧
      (CircuitRecordSSA.writes (parameters n k) [] c).Nodup ∧
      (∀ r ∈ CircuitRecordSSA.writes (parameters n k) [] c, r < 14*n) ∧
      ClosedProductionFrontend.VMExecution (generated dim n).target.out
        (parameters n k) [] (capacity n) ∧
      SpecErrorResolved.approxSpecTriple (SpecErrorEmission.block compiler continuity input)
        de F sc dim actual := by
  exact (generated dim n).approximate_source_with_vm (parameters n k)
    (conditions dim n k hfit) (records dim n k) (capacity n) (admitted dim n k)
    de F sc input compiler continuity hs hi

#verify_clean generated
#verify_clean output_pin
#verify_clean conditions
#verify_clean access
#verify_clean ssa
#verify_clean records
#verify_clean admitted
#verify_clean source_spec

end FormalRV.Audit.CompilationApproximation_2026_09_05.BackwardPrintedClassical
