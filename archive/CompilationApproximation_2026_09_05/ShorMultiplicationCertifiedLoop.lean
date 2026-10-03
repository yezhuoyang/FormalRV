import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMulModularFamilyProvider

/-! The actual controlled multiplication loop, certified by the production frontend using
its modular-addition cache. Physical admission remains the generated conditions. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCertifiedLoop

open FormalRV.Framework FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open FormalRV.QParamSpecPPM
open ShorLocalCallees (context)
open ShorMultiplicationMasked (parameters)

theorem builds (dim D R M : Nat) :
    (CertifiedFrontend.build (context dim D R M)
      (ShorMulModularEntry.familyProvider dim D R M) 32 143
      ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ (.lit 0)
      ShorMultiplication.sourceConst.body ShorMultiplication.targetConst.body).isSome = true := by
  qppm_kernel_rfl

noncomputable def certificate (dim D R M : Nat) :
    CertifiedPacket.Certificate (context dim D R M) 32 143
      ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ (.lit 0)
      ShorMultiplication.sourceConst.body ShorMultiplication.targetConst.body :=
  (CertifiedFrontend.build (context dim D R M)
    (ShorMulModularEntry.familyProvider dim D R M) 32 143
    ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ (.lit 0)
    ShorMultiplication.sourceConst.body ShorMultiplication.targetConst.body).get
      (builds dim D R M)

attribute [local irreducible] certificate

noncomputable def scope (dim D R M : Nat) := (certificate dim D R M).scopeSummary

noncomputable def allocation (dim D R M : Nat) := (certificate dim D R M).allocationSummary

def compiled : CitedCompile.At Synthesis.truncate ShorMultiplication.sourceConst.body :=
  (CitedCompile.compile Synthesis.truncate ShorMultiplication.sourceConst.body).get
    (by qppm_kernel_rfl)

theorem resolved_pin : compiled.resolved = ShorMultiplication.targetConst.body := by
  qppm_kernel_rfl

def loopContext (dim D R M : Nat) : ProductionDraft.Context :=
  { context dim D R M with tf := 143 }

noncomputable def generated (dim D R M : Nat) :
    CertifiedCompiler.Generated (loopContext dim D R M) ShorCompileStages.rawGs 32
      ShorMultiplication.sourceConst.body where
  compiled := compiled
  library := (ShorLocalCallees.hadamardGenerated dim D R M).library
  certificate := by
    rw [resolved_pin]
    exact CertifiedContext.withDefaultFuel (certificate dim D R M) 143

attribute [local irreducible] generated

/-- The generated multiplication loop uses only exact compilation leaves. -/
theorem exact_flag (dim D R M : Nat) :
    (generated dim D R M).draft.isExact = true := by
  qppm_kernel_rfl

/-- This compiler contribution is zero; an approximate source keeps its own error. -/
theorem error_zero (dim D R M : Nat) (env : VarEnv) :
    ((generated dim D R M).draft.bounds env).error = 0 :=
  (generated dim D R M).draft.error_zero (exact_flag dim D R M) env

/-- The compiler places this root loop's record interval at the declared record base. -/
theorem lower_boundary (dim D R M : Nat) (env : VarEnv) :
    (generated dim D R M).draft.lo env = R := by
  qppm_kernel_rfl

/-- The symbolic allocator reserves one modular-addition record block per iteration. -/
theorem upper_boundary (dim D R M bits N a control scratch : Nat) :
    (generated dim D R M).draft.hi (parameters bits N a control scratch 0 0 0 0) =
      R + (2868 * bits + 189) * bits := by
  qppm_expose_compiler_syntax
  simp [parameters, nexpr_eval]
  <;> (ring_nf; simp)

/-- The complete generated record interval fits from the explicit capacity bound. -/
theorem record_interval_fits (dim D R M bits N a control scratch : Nat)
    (hstart : D ≤ R) (hrec : R + (2868 * bits + 189) * bits ≤ M) :
    D ≤ (generated dim D R M).draft.lo (parameters bits N a control scratch 0 0 0 0) ∧
      (generated dim D R M).draft.hi (parameters bits N a control scratch 0 0 0 0) ≤ M := by
  rw [lower_boundary, upper_boundary]
  exact ⟨hstart, hrec⟩

theorem raw_eq (dim D R M : Nat) :
    (generated dim D R M).compiled.raw = ShorMultiplication.targetConst.body :=
  (generated dim D R M).raw_eq (by qppm_kernel_rfl)

theorem compiler_correct (dim D R M : Nat) (env : VarEnv)
    (admitted : (generated dim D R M).draft.conditions env) :
    ∃ S actual : BaseCom dim,
      PendingCompiler.SourceAt (context dim D R M).gs 32 [] dim env 0
        ShorMultiplication.sourceConst.body S ∧
      ScopedInterpretation.denote Synthesis.truncate ShorCompileStages.rawGs 143 [] dim
        (.lit D) (.lit R) (.lit M) env ShorMultiplication.targetConst.body = some actual ∧
      ∃ J : DensityMat dim → DensityMat dim,
        Junk.ApproxLowersUpToJunkOn (RegionComposition.pool M
          ((generated dim D R M).draft.lo env) ((generated dim D R M).draft.hi env))
          actual S J ((generated dim D R M).draft.bounds env).error := by
  have h := ((generated dim D R M).correct env admitted).2
  simpa only [raw_eq] using h

#verify_clean builds
#verify_clean certificate
#verify_clean scope
#verify_clean allocation
#verify_clean compiled
#verify_clean resolved_pin
#verify_clean generated
#verify_clean exact_flag
#verify_clean error_zero
#verify_clean lower_boundary
#verify_clean upper_boundary
#verify_clean record_interval_fits
#verify_clean raw_eq
#verify_clean compiler_correct

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCertifiedLoop
