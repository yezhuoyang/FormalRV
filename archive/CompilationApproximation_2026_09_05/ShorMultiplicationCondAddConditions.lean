import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCondAddAssembly

/-! Complete admission at the actual multiplication conditional-adder child boundaries. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCondAdd

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)
open ShorMultiplicationMasked (parameters)

theorem prefix_conditions (dim D R M bits N a control scratch w offset site record : Nat)
    (cmap : ToCirc.CMap) (hw : w < bits) (hdata : offset + 3 * bits + 3 ≤ D)
    (hc : offset + control < D) (hcontrol : control < 2 ∨ 3 * bits + 2 < control)
    (hanc : D + site + 21 * bits ≤ R)
    (hrec : R + record + 63 * bits ≤ M) (hfit : M < dim) :
    (prepFirst dim D R M cmap).conditions
      (parameters bits N a control scratch w offset site record) :=
  ShorMultiplicationMasked.conditions dim D R M bits N a control scratch w offset site record
    cmap hw hdata hc hcontrol hanc hrec hfit

theorem middle_conditions (dim D R M bits N a control scratch w offset site record : Nat)
    (cmap : ToCirc.CMap) (hdata : offset + 3 * bits + 3 ≤ D)
    (hc : offset + control < D) (hs : offset + scratch < D)
    (hcontrol : control < 2 ∨ 3 * bits + 2 < control)
    (hscratch : scratch < 2 ∨ 2 * bits + 2 < scratch) (hcs : control ≠ scratch)
    (hanc : D + site + 227 * bits ≤ R)
    (hrec : R + record + 681 * bits ≤ M) (hfit : M < dim) :
    (middle dim D R M cmap).conditions
      (parameters bits N a control scratch w offset site record) := by
  qppm_prepare_closed [context, parameters, args, ShorMultiplicationAdder.args,
    ShorMultiplicationCarry.args, ShorMultiplicationCarry.cell, GExpr.subst]
  all_goals intros
  all_goals simp [context, parameters, args, ShorMultiplicationAdder.args,
    ShorMultiplicationCarry.args, ShorMultiplicationCarry.cell, nexpr_eval,
    ProductionDraft.Context.cfgAt, ScopedRunIntervals.recordStart,
    ScopedRunIntervals.ancStart] at *
  all_goals omega

theorem suffix_conditions (dim D R M bits N a control scratch w offset site record : Nat)
    (cmap : ToCirc.CMap) (hw : w < bits) (hdata : offset + 3 * bits + 3 ≤ D)
    (hc : offset + control < D) (hcontrol : control < 2 ∨ 3 * bits + 2 < control)
    (hanc : D + site + 248 * bits ≤ R)
    (hrec : R + record + 744 * bits ≤ M) (hfit : M < dim) :
    (prepLast dim D R M cmap).conditions
      (parameters bits N a control scratch w offset site record) := by
  qppm_prepare_closed [context, parameters, ShorMultiplicationMasked.operands,
    ShorMaskedInstance.args, ShorMaskedInstance.cell, ShorMaskedInstance.guard,
    GExpr.subst, ScopedRunAllocation.empty_preparations]
  all_goals intros
  all_goals simp [context, parameters, ShorMultiplicationMasked.operands,
    ShorMaskedInstance.args, ShorMaskedInstance.cell, ShorMaskedInstance.guard,
    nexpr_eval, ProductionDraft.Context.cfgAt, ScopedRunIntervals.recordStart,
    ScopedRunIntervals.ancStart] at *
  all_goals omega

attribute [local irreducible] prepFirst middle prepLast

theorem conditions (dim D R M bits N a control scratch w offset site record : Nat)
    (cmap : ToCirc.CMap) (hw : w < bits) (hdata : offset + 3 * bits + 3 ≤ D)
    (hc : offset + control < D) (hs : offset + scratch < D)
    (hcontrol : control < 2 ∨ 3 * bits + 2 < control)
    (hscratch : scratch < 2 ∨ 2 * bits + 2 < scratch) (hcs : control ≠ scratch)
    (hanc : D + site + 248 * bits ≤ R)
    (hrec : R + record + 744 * bits ≤ M) (hfit : M < dim) :
    (called dim D R M cmap).conditions
      (parameters bits N a control scratch w offset site record) := by
  have hp := prefix_conditions dim D R M bits N a control scratch w
    offset site record cmap hw hdata hc hcontrol (by omega) (by omega) hfit
  have hm := middle_conditions dim D R M bits N a control scratch w offset site record cmap
    hdata hc hs hcontrol hscratch hcs (by omega) (by omega) hfit
  have ht := suffix_conditions dim D R M bits N a control scratch w offset site record cmap
    hw hdata hc hcontrol hanc hrec hfit
  refine ⟨by qppm_kernel_rfl, by qppm_kernel_rfl, by qppm_kernel_rfl,
    by qppm_kernel_rfl, by qppm_kernel_rfl, by decide, ?_⟩
  change (prepFirst dim D R M cmap).conditions _ ∧
    ((middle dim D R M cmap).conditions _ ∧ (prepLast dim D R M cmap).conditions _ ∧
      (middle dim D R M cmap).hi _ = (prepLast dim D R M cmap).lo _) ∧
    (prepFirst dim D R M cmap).hi _ = (middle dim D R M cmap).lo _
  refine ⟨hp, ⟨hm, ht, ?_⟩, ?_⟩
  all_goals clear hp hm ht
  all_goals qppm_prepare_closed [context, parameters]
  all_goals omega

#verify_clean prefix_conditions
#verify_clean middle_conditions
#verify_clean suffix_conditions
#verify_clean conditions

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCondAdd
