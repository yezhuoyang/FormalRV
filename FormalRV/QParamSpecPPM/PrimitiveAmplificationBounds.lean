import FormalRV.QParamSpecPPM.ResourceAmplificationBounds
import FormalRV.QParamSpecPPM.PrimitiveRunAmplification
import FormalRV.QParamSpecPPM.ScopedCheckedRunIntervals

/-! Explicit scalar continuity ceilings for checked primitive runs. Actual finite resource
obligations give a uniform leaf ceiling, whose product bounds the existing run factor.
The root-run wrapper derives these obligations from the ordinary two checks and four scalar
placement inequalities, including the reset used only for the approximation witness. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.PrimitiveAmplificationBounds

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.Descent
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.PrimitiveRotation
open FormalRV.QParamSpecPPM.PrimitiveRunAllocation
open FormalRV.QParamSpecPPM.PrimitiveRunAmplification
open FormalRV.QParamSpecPPM.ResourceAmplificationBounds
open FormalRV.QParamSpecPPM.ScopedCheckedRun (merged runFactor)
open FormalRV.QParamSpecPPM.ScopedRunAllocation (preparationCount)
open FormalRV.QParamSpecPPM.RegionComposition (pool)

/-- All actual primitive resource factors have a common conservative bound. The physical
bounds are taken from the existing capsule obligations, without a new semantic premise. -/
theorem leafFactor_le_576 (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (site : GExpr) (dim : Nat) (r : RotSym)
    (hr : ResourcesReady cfg st env ae site dim r) :
    leafFactor cfg st env ae site dim r ≤ 576 := by
  match hd : depth r with
  | 0 | 1 => norm_num [leafFactor, hd]
  | 2 =>
    simp only [ResourcesReady, hd] at hr
    have h := quarterFactor_le_eight dim _ _ _ _
      hr.1.a_lt hr.1.rr_lt hr.1.r0_lt hr.1.r1_lt
    exact (show leafFactor cfg st env ae site dim r ≤ 8 by
      simpa only [leafFactor, hd] using h).trans (by norm_num)
  | 3 =>
    cases hn : r.neg with
    | false =>
      simp only [ResourcesReady, hd, hn, Bool.false_eq_true, if_false] at hr
      obtain ⟨hA, hB, _, _⟩ := hr
      have h := positiveFactor_le_seventy_two dim _ _ _ _ _ _ _ _
        hA.a_lt hA.rr_lt hA.r0_lt hA.r1_lt hB.a_lt hB.rr_lt hB.r0_lt hB.r1_lt
      exact (show leafFactor cfg st env ae site dim r ≤ 72 by
        simpa only [leafFactor, hd, hn, Bool.false_eq_true, if_false] using h).trans
          (by norm_num)
    | true =>
      simp only [ResourcesReady, hd, hn, if_true] at hr
      obtain ⟨hA, hB, _, hC, _, _, _⟩ := hr
      simpa only [leafFactor, hd, hn, if_true] using
        negativeFactor_le_576 dim _ _ _ _ _ _ _ _ _ _ _ _
          hA.a_lt hA.rr_lt hA.r0_lt hA.r1_lt hB.a_lt hB.rr_lt hB.r0_lt hB.r1_lt
          hC.a_lt hC.rr_lt hC.r0_lt hC.r1_lt
  | n + 4 =>
    simpa only [leafFactor, hd] using (by norm_num : (1 : ℝ) ≤ 576)

/-- A symbolic-length product bound also permits any tighter proved uniform leaf ceiling. -/
theorem itemsFactor_le_pow (cfg : Placement) (env : VarEnv) (ae : ArrEnv)
    (dim : Nat) (is : List Item) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ i ∈ is, leafFactor cfg i.before env ae i.site dim i.rotation ≤ B) :
    itemsFactor cfg env ae dim is ≤ B^is.length := by
  induction is with
  | nil => simp [itemsFactor]
  | cons i is ih =>
    have ht := ih (fun j hj ↦ h j (List.mem_cons_of_mem i hj))
    have hh := h i List.mem_cons_self
    simpa only [itemsFactor, List.map_cons, List.prod_cons, List.length_cons, pow_succ'] using
      mul_le_mul hh ht (itemsFactor_nonneg cfg env ae dim is) hB

theorem itemsFactor_le_576_pow (cfg : Placement) (env : VarEnv) (ae : ArrEnv)
    (dim : Nat) (is : List Item)
    (h : ∀ i ∈ is, ResourcesReady cfg i.before env ae i.site dim i.rotation) :
    itemsFactor cfg env ae dim is ≤ (576 : ℝ)^is.length :=
  itemsFactor_le_pow cfg env ae dim is 576 (by norm_num)
    (fun i hi ↦ leafFactor_le_576 cfg i.before env ae i.site dim i.rotation (h i hi))

/-- The source-comparison reset remains visible as its separate scalar factor. -/
theorem itemsFactor_reset_le (cfg : Placement) (env : VarEnv) (ae : ArrEnv)
    (dim : Nat) (is : List Item) (W : List Nat)
    (h : ∀ i ∈ is, ResourcesReady cfg i.before env ae i.site dim i.rotation)
    (hW : ∀ w ∈ W, w < dim) :
    itemsFactor cfg env ae dim is * ExactChannelBounds.factor (resetChain dim W) ≤
      (576 : ℝ)^is.length * (2 : ℝ)^W.length :=
  mul_le_mul (itemsFactor_le_576_pow cfg env ae dim is h)
    (ResetAmplification.resetChain_factor_le dim W hW)
    (ExactChannelBounds.factor_nonneg _) (by positivity)

/-- Two executable run checks and the standard four placement inequalities suffice for
a completely scalar bound on the actual resource-map/reset continuity. A client need only
show this explicit quantity is below its written continuity parameter. -/
theorem checkedRun_reset_le (env : VarEnv) (ae : ArrEnv) (dim D : Nat)
    (ab mb ma : GExpr) (src : Circ)
    (hc : RunCertificateProducer.check D env ae 0 src = true)
    (hb : ScopedCheckedRunIntervals.backendCheck src = true)
    (hda : D ≤ ab.eval env ae)
    (har : ab.eval env ae + preparationCount (merged src) ≤ mb.eval env ae)
    (hrm : mb.eval env ae + 3 * preparationCount (merged src) ≤ ma.eval env ae)
    (hm : ma.eval env ae < dim) :
    runFactor ⟨ab, mb, ma, .lit 0⟩ ⟨.lit 0, []⟩ env ae dim (.lit 0) src *
        ExactChannelBounds.factor (resetChain dim (pool (ma.eval env ae) (mb.eval env ae)
          (mb.eval env ae + 3 * preparationCount (merged src)))) ≤
      (576 : ℝ)^(merged src).length *
        (2 : ℝ)^(1 + 3 * preparationCount (merged src)) := by
  have hl := ScopedCheckedRunIntervals.layout ⟨ab, mb, ma, .lit 0⟩ ⟨.lit 0, []⟩
    env ae dim D (.lit 0) src hc hb hda har hrm hm
  have hlen : (ScopedCheckedRun.items ⟨ab, mb, ma, .lit 0⟩ ⟨.lit 0, []⟩
      (.lit 0) src).length = (merged src).length := by
    simpa only [List.length_map] using congrArg List.length
      (ScopedRunAllocation.rotations_items ⟨ab, mb, ma, .lit 0⟩ (.lit 0)
        ⟨.lit 0, []⟩ (merged src))
  have h := itemsFactor_reset_le ⟨ab, mb, ma, .lit 0⟩ env ae dim
    (ScopedCheckedRun.items ⟨ab, mb, ma, .lit 0⟩ ⟨.lit 0, []⟩ (.lit 0) src)
    (pool (ma.eval env ae) (mb.eval env ae)
      (mb.eval env ae + 3 * preparationCount (merged src)))
    hl.ready.resources (RegionComposition.pool_bounds dim _ _ _ hrm hm)
  have hpool : (pool (ma.eval env ae) (mb.eval env ae)
      (mb.eval env ae + 3 * preparationCount (merged src))).length =
      1 + 3 * preparationCount (merged src) := by
    simp only [pool, List.length_cons, List.length_range']
    omega
  simpa only [runFactor, hlen, hpool] using h

#verify_clean leafFactor_le_576
#verify_clean itemsFactor_le_pow
#verify_clean itemsFactor_le_576_pow
#verify_clean itemsFactor_reset_le
#verify_clean checkedRun_reset_le

end FormalRV.QParamSpecPPM.PrimitiveAmplificationBounds
