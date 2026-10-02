import FormalRV.Audit.CompilationApproximation_2026_09_05.QromTargetOutput
import FormalRV.QParamSpecPPM.AccessContinuation
import FormalRV.QParamSpecPPM.AccessSyntax
import FormalRV.QParamSpecPPM.ClosedIndexArrays

/-! Definite-assignment checks on the actual saved local blocks, including their software
frame updates. Child calls will compose these local results without assuming parent safety. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.QromLocalAccess

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open AccessSummary QromTargetSpine QromTargetParameters

theorem front_required (σ : List (String × GExpr)) (base : GExpr)
    (env : VarEnv) (ae : ArrEnv) :
    (analyze env ae (prefixResult σ base).1).required = [] := by
  qppm_expose_access_syntax
  simp [analyze, leaf, Summary.then, Summary.write, ancillaReads, classicalHandle]

theorem middle_required (σ : List (String × GExpr)) (base : GExpr)
    (env : VarEnv) (ae : ArrEnv) :
    (analyze env ae (middleResult σ base).1).required = [] := by
  qppm_expose_access_syntax
  simp [analyze, leaf, Summary.then, Summary.write, ancillaReads, classicalHandle]

theorem suffix_required (σ : List (String × GExpr)) (base : GExpr)
    (env : VarEnv) (ae : ArrEnv) :
    (analyze env ae (suffixResult σ base).1).required = [] := by
  qppm_expose_access_syntax
  simp [analyze, leaf, Summary.then, Summary.write, ancillaReads, classicalHandle]

theorem leaf_required (p : Parameters) (base : GExpr) (env : VarEnv) (ae : ArrEnv) :
    (analyze env ae (leafResult p base).1).required = [] := by
  qppm_expose_access_syntax
  simp [analyze]
  split <;> simp [leaf, Summary.then, Summary.write, ancillaReads, classicalHandle]

theorem index_arrays (a : Index) : a.1.arrSyms = [] := ClosedIndexArrays.closed _ a.2

theorem front_parameterOnly (p : Parameters) (base : GExpr) (hb : base.arrSyms = []) :
    parameterOnly (prefixResult p.sigma base).1 = true := by
  qppm_expose_access_syntax
  simp [parameterOnly, CSite.subst, FormalRV.Symbolic.NExpr.subst, Parameters.sigma, Parameters.args,
    ClosedQromData.lookup_target, FormalRV.Symbolic.NExpr.arrSyms, index_arrays, ClosedIndexArrays.add, hb]

theorem middle_parameterOnly (p : Parameters) (base : GExpr) (hb : base.arrSyms = []) :
    parameterOnly (middleResult p.sigma base).1 = true := by
  qppm_expose_access_syntax
  simp [parameterOnly, CSite.subst, FormalRV.Symbolic.NExpr.subst, Parameters.sigma, Parameters.args,
    ClosedQromData.lookup_target, FormalRV.Symbolic.NExpr.arrSyms, index_arrays, ClosedIndexArrays.add, hb]

theorem suffix_parameterOnly (p : Parameters) (base : GExpr) (hb : base.arrSyms = []) :
    parameterOnly (suffixResult p.sigma base).1 = true := by
  qppm_expose_access_syntax
  simp [parameterOnly, CSite.subst, FormalRV.Symbolic.NExpr.subst, Parameters.sigma, Parameters.args,
    ClosedQromData.lookup_target, FormalRV.Symbolic.NExpr.arrSyms, index_arrays, ClosedIndexArrays.add, hb]

theorem leaf_parameterOnly (p : Parameters) (base : GExpr) (hb : base.arrSyms = []) :
    parameterOnly (leafResult p base).1 = true := by
  qppm_expose_access_syntax
  simp [parameterOnly, CSite.subst, GPred.subst, FormalRV.Symbolic.NExpr.subst, Parameters.sigma,
    Parameters.args, ClosedQromData.lookup_target, GPred.arrSyms, FormalRV.Symbolic.NExpr.arrSyms,
    index_arrays, ClosedIndexArrays.add, hb, recRegsArr]

theorem front (p : Parameters) (base : GExpr) (hb : base.arrSyms = [])
    (env : VarEnv) (ae : ArrEnv) : Verified (prefixResult p.sigma base).1 env ae :=
  ⟨by qppm_kernel_rfl, front_parameterOnly p base hb, front_required p.sigma base env ae⟩

theorem middle (p : Parameters) (base : GExpr) (hb : base.arrSyms = [])
    (env : VarEnv) (ae : ArrEnv) : Verified (middleResult p.sigma base).1 env ae :=
  ⟨by qppm_kernel_rfl, middle_parameterOnly p base hb, middle_required p.sigma base env ae⟩

theorem suffix (p : Parameters) (base : GExpr) (hb : base.arrSyms = [])
    (env : VarEnv) (ae : ArrEnv) : Verified (suffixResult p.sigma base).1 env ae :=
  ⟨by qppm_kernel_rfl, suffix_parameterOnly p base hb, suffix_required p.sigma base env ae⟩

theorem leaf_body (p : Parameters) (base : GExpr) (hb : base.arrSyms = [])
    (env : VarEnv) (ae : ArrEnv) : Verified (leafResult p base).1 env ae :=
  ⟨by qppm_kernel_rfl, leaf_parameterOnly p base hb, leaf_required p base env ae⟩

theorem loop (p : Parameters) (base : GExpr) (hb : base.arrSyms = [])
    (env : VarEnv) (ae : ArrEnv) : Verified (QromTargetOutput.leafOutput p base) env ae := by
  apply AccessContinuation.forRange env ae "j" (.lit 0) p.width.1 _ rfl (index_arrays p.width)
  intro e
  apply leaf_body p _ _ e ae
  exact ClosedIndexArrays.add _ _ hb (ClosedIndexArrays.mul _ _ rfl rfl)

theorem node (p : Parameters) (base n1 n2 : GExpr)
    (hb : base.arrSyms = []) (h1 : n1.arrSyms = []) (h2 : n2.arrSyms = [])
    (ctx : QromTargetOutput.Context p.sigma base n1) (out1 out2 : QParamPPMAST)
    (env : VarEnv) (ae : ArrEnv) (c1 : Verified out1 env ae) (c2 : Verified out2 env ae) :
    Verified (ctx.fill out1 out2 n2) env ae := by
  apply AccessContinuation.splice
  · rw [← ctx.front_pin]
    exact front p base hb env ae
  · apply AccessContinuation.app c1
    apply AccessContinuation.splice
    · rw [← ctx.middle_pin]
      exact middle p n1 h1 env ae
    · exact AccessContinuation.app c2 (suffix p n2 h2 env ae)

#verify_clean front_required
#verify_clean middle_required
#verify_clean suffix_required
#verify_clean leaf_required
#verify_clean index_arrays
#verify_clean front_parameterOnly
#verify_clean middle_parameterOnly
#verify_clean suffix_parameterOnly
#verify_clean leaf_parameterOnly
#verify_clean front
#verify_clean middle
#verify_clean suffix
#verify_clean leaf_body
#verify_clean loop
#verify_clean node

end FormalRV.Audit.CompilationApproximation_2026_09_05.QromLocalAccess
