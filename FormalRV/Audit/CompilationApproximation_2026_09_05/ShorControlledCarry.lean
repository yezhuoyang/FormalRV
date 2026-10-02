import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlledSwap

/-! Shared compilation certificate for the three actual controlled carry leaves. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlledCarry

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.ProductionConditions
open FormalRV.Audit.Vanilla.CtrlDescend (shGadgetsCtl)
open ShorLocalCallees (context)

inductive Kind where
  | maj | uma | majInv

def name : Kind → String
  | .maj => "!ctl!MAJ"
  | .uma => "!ctl!UMA"
  | .majInv => "!ctl!MAJinv"

def args : List GExpr := [.var "a", .var "b", .var "cw", .var "__cw", .var "__anc"]

def source (kind : Kind) : Circ := .call (name kind) args MapExpr.idM

def target (kind : Kind) : QParamPPMAST := .call (name kind) args MapExpr.idM

noncomputable def draft (kind : Kind) (dim D R M : Nat) :
    CitedCallDraft.Draft (context dim D R M) 16 128
      ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ (.lit 0) (source kind) (target kind) :=
  (CitedCallFrontend.build (context dim D R M)
    (CitedCallFrontend.localBodies (context dim D R M)) 16 128
    ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ (.lit 0) (source kind) (target kind)).get
      (by cases kind <;> qppm_kernel_rfl)

def parameters (a b carry control scratch : Nat) : VarEnv :=
  [("a", a), ("b", b), ("cw", carry), ("__cw", control), ("__anc", scratch)]

theorem ancilla_count (kind : Kind) (dim D R M : Nat) :
    (draft kind dim D R M).after.next = .lit 103 := by
  cases kind <;> qppm_kernel_rfl

theorem record_count (kind : Kind) (dim D R M : Nat) (env : VarEnv) :
    (draft kind dim D R M).records.base.eval env [] = 309 := by
  cases kind <;> qppm_kernel_rfl

theorem conditions (kind : Kind) (dim D R M a b carry control scratch : Nat)
    (ha : a < D) (hb : b < D) (hc : carry < D) (hctrl : control < D) (hs : scratch < D)
    (hab : a ≠ b) (hac : a ≠ carry) (hbc : b ≠ carry)
    (hca : control ≠ a) (hcb : control ≠ b) (hcc : control ≠ carry)
    (hsa : scratch ≠ a) (hsb : scratch ≠ b) (hsc : scratch ≠ carry)
    (hcs : control ≠ scratch)
    (hanc : D + 103 ≤ R) (hrec : R + 309 ≤ M) (hfit : M < dim) :
    (draft kind dim D R M).conditions (parameters a b carry control scratch) := by
  cases kind <;>
    qppm_discharge_conditions [context, parameters, args, GExpr.subst,
      FormalRV.Descent.CtrlGadget.ctlCwParam, FormalRV.Descent.CtrlGadget.ctlAncParam]

theorem error_zero (kind : Kind) (dim D R M : Nat) (env : VarEnv) :
    ((draft kind dim D R M).bounds env).error = 0 :=
  (draft kind dim D R M).error_zero (by cases kind <;> qppm_kernel_rfl) env

noncomputable def generated (kind : Kind) (dim D R M : Nat) :
    CitedCallDraft.Generated (context dim D R M) ShorCompileStages.rawGs 16 (source kind) where
  compiled := (CitedCompile.compile Synthesis.truncate (source kind)).get
    (by cases kind <;> qppm_kernel_rfl)
  library := (ShorLocalCallees.hadamardGenerated dim D R M).library
  draft := draft kind dim D R M

theorem compiler_correct (kind : Kind) (dim D R M a b carry control scratch : Nat)
    (ha : a < D) (hb : b < D) (hc : carry < D) (hctrl : control < D) (hs : scratch < D)
    (hab : a ≠ b) (hac : a ≠ carry) (hbc : b ≠ carry)
    (hca : control ≠ a) (hcb : control ≠ b) (hcc : control ≠ carry)
    (hsa : scratch ≠ a) (hsb : scratch ≠ b) (hsc : scratch ≠ carry)
    (hcs : control ≠ scratch)
    (hanc : D + 103 ≤ R) (hrec : R + 309 ≤ M) (hfit : M < dim) :
    ∃ S actual : FormalRV.Framework.BaseCom dim,
      PendingCompiler.SourceAt shGadgetsCtl 16 [] dim
        (parameters a b carry control scratch) 0 (source kind) S ∧
      ScopedInterpretation.denote Synthesis.truncate ShorCompileStages.rawGs 128 [] dim
        (.lit D) (.lit R) (.lit M) (parameters a b carry control scratch)
        (generated kind dim D R M).compiled.raw = some actual ∧
      ∃ J : FormalRV.Framework.DensityMat dim → FormalRV.Framework.DensityMat dim,
        Junk.ApproxLowersUpToJunkOn
          (RegionComposition.pool M
            ((draft kind dim D R M).lo (parameters a b carry control scratch))
            ((draft kind dim D R M).hi (parameters a b carry control scratch))) actual S J 0 := by
  have h := (generated kind dim D R M).correct (parameters a b carry control scratch)
    (conditions kind dim D R M a b carry control scratch ha hb hc hctrl hs
      hab hac hbc hca hcb hcc hsa hsb hsc hcs hanc hrec hfit)
  simpa only [generated, error_zero] using h.2

#verify_clean draft
#verify_clean ancilla_count
#verify_clean record_count
#verify_clean conditions
#verify_clean error_zero
#verify_clean generated
#verify_clean compiler_correct

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlledCarry
