import FormalRV.Audit.CompilationApproximation_2026_09_05.BackwardProductionRegression

/-! Nested loop direction, retained calls, and selected parameter branches exercise the
same automatic backward producer with resource-allocating approximate children. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.BackwardStructureRegression

open FormalRV.Framework FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open FormalRV.QParamSpecPPM BackwardProductionRegression

def nestedSource : Circ := .forRangeDown "i" (.var "n")
  (.forRangeH "j" (.lit 0) (.lit 2) body)
def nestedTarget : QParamPPMAST := (Circ.toQParamPPMAST nestedSource).getD .nop

noncomputable def nested (dim n : Nat) :
    ClosedProductionFrontend.Generated (context dim (2*n)) 5 nestedSource [] nestedTarget :=
  (ClosedProductionFrontend.build (context dim (2*n)) 5 nestedSource [] nestedTarget).get
    (by qppm_kernel_rfl)

theorem nested_conditions (dim n k : Nat) (hfit : 2+24*n < dim) :
    (nested dim n).draft.conditions (parameters n k) := by
  qppm_solve_closed [context, parameters, body]

def leaf : GadgetDef := ⟨"mix", ["k"], body, ""⟩
def rawLeaf : PPMGadget := ⟨"mix", ["k"], (Circ.toQParamPPMAST body).getD .nop⟩
def callContext (dim n : Nat) : ProductionDraft.Context :=
  { context dim n with
    gs := [leaf]
    compilerGs := [rawLeaf]
    pgs := (Synthesis.resolveGadgets Synthesis.truncate [rawLeaf]).getD [] }
def callSource : Circ :=
  .forRangeDown "i" (.var "n") (.call "mix" [.var "k"] MapExpr.idM)
def callTarget : QParamPPMAST := (Circ.toQParamPPMAST callSource).getD .nop

noncomputable def called (dim n : Nat) :
    ClosedProductionFrontend.Generated (callContext dim n) 5 callSource [rawLeaf] callTarget :=
  (ClosedProductionFrontend.build (callContext dim n) 5 callSource [rawLeaf] callTarget).get
    (by qppm_kernel_rfl)

theorem call_conditions (dim n k : Nat) (hfit : 2+12*n < dim) :
    (called dim n).draft.conditions (parameters n k) := by
  qppm_solve_closed [callContext, context, parameters, body, leaf, rawLeaf]

def selectedSource : Circ := .forRangeDown "i" (.var "n")
  (.ite (.isZero (.lit 0)) body (.call "unreachable" [] MapExpr.idM))
def selectedTarget : QParamPPMAST := (Circ.toQParamPPMAST selectedSource).getD .nop

noncomputable def selected (dim n : Nat) :
    ClosedProductionFrontend.Generated (context dim n) 5 selectedSource [] selectedTarget :=
  (ClosedProductionFrontend.build (context dim n) 5 selectedSource [] selectedTarget).get
    (by qppm_kernel_rfl)

theorem selected_conditions (dim n k : Nat) (hfit : 2+12*n < dim) :
    (selected dim n).draft.conditions (parameters n k) := by
  qppm_solve_closed [context, parameters, body]

theorem capacity_rejected (n k : Nat) :
    ¬ (generated (2+12*n) n).draft.conditions (parameters n k) := by
  intro h
  obtain ⟨P, S, J, hp⟩ := (generated (2+12*n) n).draft.produced (parameters n k) h
  exact Nat.lt_irrefl _ hp.region.syndrome_lt

theorem changed_bound_rejected (dim n : Nat) :
    (BackwardProductionFrontend.buildDraft (context dim n) 4 ⟨.lit 0, []⟩ (.lit 0) source
      (some (.forRangeDown "i" (.add (.var "n") (.lit 1)) .nop, .lit 0))).isSome = false := by
  qppm_kernel_rfl

#verify_clean nested
#verify_clean nested_conditions
#verify_clean called
#verify_clean call_conditions
#verify_clean selected
#verify_clean selected_conditions
#verify_clean capacity_rejected
#verify_clean changed_bound_rejected

end FormalRV.Audit.CompilationApproximation_2026_09_05.BackwardStructureRegression
