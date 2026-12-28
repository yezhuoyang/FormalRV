import FormalRV.QParamSpecPPM.Amplification.TResourceAmplification
import FormalRV.QParamSpecPPM.PrimitiveRuns.PrimitiveRunAllocation

/-!
# Continuity summaries for emitted primitive runs

This module gives explicit continuity summaries for the resource maps of an actual emitted primitive
run; T injection's conditional branch and both signs are included. `leafFactor` with
`leaf_lipschitz` bounds one leaf, and `itemsFactor` with `fold_lipschitz` and `junk_lipschitz` the
whole run.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.PrimitiveRunAmplification

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.Descent
open FormalRV.QParamSpecPPM.ContextualAllocation FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.PrimitiveRotation
open FormalRV.QParamSpecPPM.PrimitiveRunAllocation
open FormalRV.QParamSpecPPM.ExactRunComposition
open FormalRV.QParamSpecPPM.ResourceAmplification
open FormalRV.QParamSpecPPM.TResourceAmplification
open scoped Matrix.Norms.L2Operator

noncomputable def leafFactor (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (site : GExpr) (dim : Nat) (r : RotSym) : ℝ :=
  match depth r with
  | 2 => quarterFactor dim (HCompilation.ancilla cfg env ae site 0)
    (HCompilation.record cfg st env ae 0)
      (HCompilation.record cfg st env ae 1) (HCompilation.record cfg st env ae 2)
  | 3 => if r.neg then
      negativeFactor dim (HCompilation.ancilla cfg env ae site 0)
        (HCompilation.record cfg st env ae 0)
        (HCompilation.record cfg st env ae 1) (HCompilation.record cfg st env ae 2)
        (HCompilation.ancilla cfg env ae site 1) (HCompilation.record cfg st env ae 3)
        (HCompilation.record cfg st env ae 4) (HCompilation.record cfg st env ae 5)
        (HCompilation.ancilla cfg env ae site 2) (HCompilation.record cfg st env ae 6)
        (HCompilation.record cfg st env ae 7) (HCompilation.record cfg st env ae 8)
    else positiveFactor dim (HCompilation.ancilla cfg env ae site 0)
      (HCompilation.record cfg st env ae 0)
      (HCompilation.record cfg st env ae 1) (HCompilation.record cfg st env ae 2)
      (HCompilation.ancilla cfg env ae site 1) (HCompilation.record cfg st env ae 3)
      (HCompilation.record cfg st env ae 4) (HCompilation.record cfg st env ae 5)
  | _ => 1

theorem leafFactor_nonneg (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (site : GExpr) (dim : Nat) (r : RotSym) : 0 ≤ leafFactor cfg st env ae site dim r := by
  unfold leafFactor
  split
  · exact quarterFactor_nonneg _ _ _ _ _
  · split
    · exact negativeFactor_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _
    · exact positiveFactor_nonneg _ _ _ _ _ _ _ _ _
  · exact zero_le_one

theorem leaf_lipschitz (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (site : GExpr) (dim : Nat) (r : RotSym) (σ τ : DensityMat dim) :
    ‖PrimitiveRotation.junk cfg st env ae site dim r σ -
        PrimitiveRotation.junk cfg st env ae site dim r τ‖ ≤
      leafFactor cfg st env ae site dim r * ‖σ - τ‖ := by
  match hd : depth r with
  | 0 | 1 => simp only [PrimitiveRotation.junk, leafFactor, hd, id_eq, one_mul, le_refl]
  | 2 =>
    simp only [PrimitiveRotation.junk, leafFactor, hd]
    exact quarter_lipschitz dim (HCompilation.ancilla cfg env ae site 0)
      (HCompilation.record cfg st env ae 0)
      (HCompilation.record cfg st env ae 1) (HCompilation.record cfg st env ae 2) σ τ
  | 3 =>
    cases hn : r.neg with
    | true =>
      simp only [PrimitiveRotation.junk, leafFactor, hd, hn, ite_true]
      exact negative_lipschitz dim (HCompilation.ancilla cfg env ae site 0)
        (HCompilation.record cfg st env ae 0)
        (HCompilation.record cfg st env ae 1) (HCompilation.record cfg st env ae 2)
        (HCompilation.ancilla cfg env ae site 1) (HCompilation.record cfg st env ae 3)
        (HCompilation.record cfg st env ae 4) (HCompilation.record cfg st env ae 5)
        (HCompilation.ancilla cfg env ae site 2) (HCompilation.record cfg st env ae 6)
        (HCompilation.record cfg st env ae 7) (HCompilation.record cfg st env ae 8) σ τ
    | false =>
      simp only [PrimitiveRotation.junk, leafFactor, hd, hn, Bool.false_eq_true, ite_false]
      exact positive_lipschitz dim (HCompilation.ancilla cfg env ae site 0)
        (HCompilation.record cfg st env ae 0)
        (HCompilation.record cfg st env ae 1) (HCompilation.record cfg st env ae 2)
        (HCompilation.ancilla cfg env ae site 1) (HCompilation.record cfg st env ae 3)
        (HCompilation.record cfg st env ae 4) (HCompilation.record cfg st env ae 5) σ τ
  | n + 4 => simp only [PrimitiveRotation.junk, leafFactor, hd, id_eq, one_mul, le_refl]

noncomputable def itemsFactor (cfg : Placement) (env : VarEnv) (ae : ArrEnv)
    (dim : Nat) (is : List Item) : ℝ :=
  (is.map (fun i ↦ leafFactor cfg i.before env ae i.site dim i.rotation)).prod

theorem itemsFactor_nonneg (cfg : Placement) (env : VarEnv) (ae : ArrEnv)
    (dim : Nat) (is : List Item) : 0 ≤ itemsFactor cfg env ae dim is := by
  apply List.prod_nonneg
  intro B hB
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hB
  exact leafFactor_nonneg _ _ _ _ _ _ _

theorem fold_lipschitz (cfg : Placement) (env : VarEnv) (ae : ArrEnv)
    (dim : Nat) (is : List Item) (J0 : DensityMat dim → DensityMat dim) (B0 : ℝ)
    (h0 : ∀ σ τ, ‖J0 σ - J0 τ‖ ≤ B0 * ‖σ - τ‖) (σ τ : DensityMat dim) :
    ‖junkFrom (stages cfg env ae dim is) J0 σ -
        junkFrom (stages cfg env ae dim is) J0 τ‖ ≤
      (itemsFactor cfg env ae dim is * B0) * ‖σ - τ‖ := by
  induction is generalizing J0 B0 with
  | nil => simpa only [stages, junkFrom, List.map_nil, List.foldl_nil,
      itemsFactor, List.prod_nil, one_mul] using h0 σ τ
  | cons i is ih =>
    have hb := leafFactor_nonneg cfg i.before env ae i.site dim i.rotation
    have hi := ih (PrimitiveRotation.junk cfg i.before env ae i.site dim i.rotation ∘ J0)
      (leafFactor cfg i.before env ae i.site dim i.rotation * B0)
      (comp hb h0 (leaf_lipschitz cfg i.before env ae i.site dim i.rotation))
    simpa only [stages, junkFrom, List.map_cons, List.foldl_cons,
      PrimitiveRotation.step, itemsFactor, List.prod_cons, mul_left_comm, mul_assoc] using hi

theorem junk_lipschitz (cfg : Placement) (env : VarEnv) (ae : ArrEnv)
    (dim : Nat) (is : List Item) (σ τ : DensityMat dim) :
    ‖junkFrom (stages cfg env ae dim is) id σ - junkFrom (stages cfg env ae dim is) id τ‖ ≤
      itemsFactor cfg env ae dim is * ‖σ - τ‖ := by
  simpa only [mul_one] using fold_lipschitz cfg env ae dim is id 1
    (fun σ τ ↦ (one_mul ‖σ - τ‖).symm.le) σ τ

#verify_clean leaf_lipschitz
#verify_clean junk_lipschitz

end FormalRV.QParamSpecPPM.PrimitiveRunAmplification
