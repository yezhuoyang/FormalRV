import FormalRV.Compile.Injection.Canonical.CanonicalInjectionAxes
import FormalRV.Compile.Injection.Canonical.CanonicalInjectionReset
import FormalRV.Compile.Injection.ExternalQuarterExecution
import FormalRV.Descent.CoherentPPM

/-!
# Exact interpretation of the canonical quarterRot syntax

This module interprets the `quarterRot` syntax exactly with the canonical source services. The only premises
resolve source names and the actual Y carrier; no channel law is supplied. `ancilla_word`, `x_words` and
`joint_words` resolve the helper and joint source words, `append_product` and `single_product` express their
products as padded local axes, and `eval_pin` reduces the capsule's evaluation to
`ExternalQuarterExecution.run` on the resolved operators.
-/

namespace FormalRV.Compile.CanonicalQuarterExecution

open FormalRV.QParamPPM FormalRV.Framework Instrument
open FormalRV.Shor.Program.GateLang
open CanonicalSourceExecution ObservedPreparationExecution

theorem ancilla_word (dataCapacity width : Nat) (ctx : Context) (a : GExpr)
    (kind : FormalRV.PPM.Prog.PKind) (bound : dataCapacity + ctx.index a < width) :
    sourceWord dataCapacity width ctx ⟨a, kind, .anc⟩ =
      some (kind, dataCapacity + ctx.index a) := by
  simp [sourceWord, Context.site, Except.toOption, bound]

theorem joint_words (dataCapacity width : Nat) (ctx : Context) (a : GExpr)
    (axis : List PFactorS) (words : List Word)
    (resolved : sourceWords dataCapacity width ctx axis = some words)
    (bound : dataCapacity + ctx.index a < width) :
    sourceWords dataCapacity width ctx (axis ++ [⟨a, .z, .anc⟩]) =
      some (words ++ [(.z, dataCapacity + ctx.index a)]) := by
  unfold sourceWords at resolved ⊢
  simp [List.mapM_append, resolved, ancilla_word dataCapacity width ctx a .z bound]

theorem x_words (dataCapacity width : Nat) (ctx : Context) (a : GExpr)
    (bound : dataCapacity + ctx.index a < width) :
    sourceWords dataCapacity width ctx [⟨a, .x, .anc⟩] =
      some [(.x, dataCapacity + ctx.index a)] := by
  simp [sourceWords, ancilla_word dataCapacity width ctx a .x bound]

theorem append_product (width : Nat) (words : List Word) (helper : Fin width)
    (kind : FormalRV.PPM.Prog.PKind) :
    product width (words ++ [(kind, helper.val)]) = product width words *
      pad_u width (width - helper.val - 1) (CanonicalInjectionAxes.localAxis kind) := by
  simp only [product, List.map_append, List.prod_append, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, Matrix.mul_one]
  rw [CanonicalInjectionAxes.logical_word width helper kind]

theorem single_product (width : Nat) (helper : Fin width) (kind : FormalRV.PPM.Prog.PKind) :
    product width [(kind, helper.val)] =
      pad_u width (width - helper.val - 1) (CanonicalInjectionAxes.localAxis kind) := by
  simpa [product] using! append_product width [] helper kind

theorem eval_pin (dataCapacity width : Nat) (ctx : Context) (a : GExpr)
    (m0 m1 : Nat) (r : RotSym) (words : List Word)
    (resolved : sourceWords dataCapacity width ctx r.axis = some words)
    (c : LogicalCarrier (Fin (2 ^ width)) .yState)
    (carrier : CanonicalPreparation.carrier dataCapacity width .yState (ctx.index a) = some c)
    (gadgets : PPMGadgetEnv) (fuel : Nat) (state : State (Density (Fin (2 ^ width)))) :
    eval (CanonicalPreparation.sourceLeaf dataCapacity width) gadgets fuel ctx
        (quarterRot a m0 m1 r) state =
      ExternalQuarterExecution.run r.neg
        (product width words * pad_u width (width - (dataCapacity + ctx.index a) - 1) σz)
        (pad_u width (width - (dataCapacity + ctx.index a) - 1) σx)
        (product width words) (.m, m0) (.m, m1)
        { state with quantum := c.carrier.targetChannel state.quantum } := by
  have available := (CanonicalPreparation.carrier_available dataCapacity width .yState
    (ctx.index a)).mp (by rw [carrier]; rfl)
  have bound : dataCapacity + ctx.index a < width := by
    change dataCapacity + ctx.index a + 1 ≤ width at available
    omega
  let helper : Fin width := ⟨dataCapacity + ctx.index a, bound⟩
  have hj := joint_words dataCapacity width ctx a r.axis words resolved bound
  have hx := x_words dataCapacity width ctx a bound
  have hpj := append_product width words helper .z
  have hpx := single_product width helper .x
  simp only [helper, CanonicalInjectionAxes.localAxis] at hpj hpx
  have literal (n : Nat) : ctx.index (.lit n) = n := rfl
  cases fuel <;> cases hn : r.neg <;> by_cases hm : m0 = m1 <;>
    simp [eval, quarterRot, hn, QParamPPMAST.seqAll, evalBody,
      CanonicalPreparation.sourceLeaf, CanonicalSourceExecution.sourceLeaf,
      carrier, hj, hx, resolved, hpj, hpx, ExternalQuarterExecution.run,
      ExternalInjectionBranches.guard, ExternalInjectionBranches.gate,
      sourceMeasurement, sourcePlan, follow, collect, pureStep, literal, measuredState,
      State.write, hm]

#verify_clean ancilla_word
#verify_clean joint_words
#verify_clean x_words
#verify_clean append_product
#verify_clean single_product
#verify_clean eval_pin

end FormalRV.Compile.CanonicalQuarterExecution
