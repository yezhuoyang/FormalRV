import FormalRV.QParamSpecPPM.TResourceContraction
import FormalRV.QParamSpecPPM.CliffordRunContraction

/-! Contractive resource maps for every admitted primitive run, including both signs of T.
The allocation interval separates the T control record from the correction's ancilla. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.PrimitiveRunContraction

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.Junk FormalRV.QParamSpecPPM.PrimitiveRotation
open FormalRV.QParamSpecPPM.PrimitiveRunAllocation
open FormalRV.QParamSpecPPM.ExactRunComposition
open scoped Matrix.Norms.L2Operator

theorem guard_fresh (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (site : GExpr) (r : RotSym) (hd : depth r = 3)
    (har : ancilla cfg env ae site 0 + PrimitiveInterval.preps r ≤ slot cfg st env ae 0) :
    slot cfg st env ae 1 ∉ [ancilla cfg env ae site 1,
      slot cfg st env ae 3, slot cfg st env ae 4, slot cfg st env ae 5] := by
  have hp : 2 ≤ PrimitiveInterval.preps r := by
    simp only [PrimitiveInterval.preps, hd]
    split <;> omega
  simp only [ancilla, slot, Nat.add_zero, List.mem_cons, List.not_mem_nil, or_false] at har ⊢
  omega

theorem leaf_contracts (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (site : GExpr) (dim : Nat) (r : RotSym) (hd : depth r ≤ 3)
    (hr : ResourcesReady cfg st env ae site dim r)
    (har : ancilla cfg env ae site 0 + PrimitiveInterval.preps r ≤ slot cfg st env ae 0) :
    (∀ ρ, ‖PrimitiveRotation.junk cfg st env ae site dim r ρ‖ ≤ ‖ρ‖) ∧
      (∀ σ τ, ‖PrimitiveRotation.junk cfg st env ae site dim r σ -
        PrimitiveRotation.junk cfg st env ae site dim r τ‖ ≤ ‖σ - τ‖) := by
  by_cases hs : depth r ≤ 2
  · exact ⟨CliffordRunContraction.leaf_bound cfg st env ae site dim r hs hr,
      CliffordRunContraction.leaf_lipschitz cfg st env ae site dim r hs hr⟩
  have hd3 : depth r = 3 := by omega
  have hf := guard_fresh cfg st env ae site r hd3 har
  cases hn : r.neg
  · simp only [ResourcesReady, hd3, hn, Bool.false_eq_true, if_false] at hr
    simp only [PrimitiveRotation.junk, hd3, hn, Bool.false_eq_true, if_false]
    exact ⟨TResourceContraction.positive_bound hr.1 hr.2.1 hf,
      TResourceContraction.positive_lipschitz hr.1 hr.2.1 hf⟩
  · simp only [ResourcesReady, hd3, hn, if_true] at hr
    simp only [PrimitiveRotation.junk, hd3, hn, if_true]
    exact ⟨TResourceContraction.negative_bound hr.1 hr.2.1 hr.2.2.2.1 hf,
      TResourceContraction.negative_lipschitz hr.1 hr.2.1 hr.2.2.2.1 hf⟩

theorem fold_bound (cfg : Placement) (env : VarEnv) (ae : ArrEnv) (dim : Nat)
    (is : List Item) (hd : ∀ i ∈ is, depth i.rotation ≤ 3)
    (hr : ∀ i ∈ is, ResourcesReady cfg i.before env ae i.site dim i.rotation)
    (har : ∀ i ∈ is, ancilla cfg env ae i.site 0 + PrimitiveInterval.preps i.rotation ≤
      slot cfg i.before env ae 0)
    (J : DensityMat dim → DensityMat dim) (hJ : ∀ ρ, ‖J ρ‖ ≤ ‖ρ‖) (ρ : DensityMat dim) :
    ‖junkFrom (stages cfg env ae dim is) J ρ‖ ≤ ‖ρ‖ := by
  induction is generalizing J with
  | nil => exact hJ ρ
  | cons i is ih =>
    apply ih (fun j hj ↦ hd j (by simp [hj])) (fun j hj ↦ hr j (by simp [hj]))
      (fun j hj ↦ har j (by simp [hj]))
      (PrimitiveRotation.junk cfg i.before env ae i.site dim i.rotation ∘ J)
    intro σ
    exact ((leaf_contracts cfg i.before env ae i.site dim i.rotation
      (hd i (by simp)) (hr i (by simp)) (har i (by simp))).1 _).trans (hJ σ)

theorem fold_lipschitz (cfg : Placement) (env : VarEnv) (ae : ArrEnv) (dim : Nat)
    (is : List Item) (hd : ∀ i ∈ is, depth i.rotation ≤ 3)
    (hr : ∀ i ∈ is, ResourcesReady cfg i.before env ae i.site dim i.rotation)
    (har : ∀ i ∈ is, ancilla cfg env ae i.site 0 + PrimitiveInterval.preps i.rotation ≤
      slot cfg i.before env ae 0)
    (J : DensityMat dim → DensityMat dim) (hJ : ∀ σ τ, ‖J σ - J τ‖ ≤ ‖σ - τ‖)
    (σ τ : DensityMat dim) :
    ‖junkFrom (stages cfg env ae dim is) J σ -
      junkFrom (stages cfg env ae dim is) J τ‖ ≤ ‖σ - τ‖ := by
  induction is generalizing J with
  | nil => exact hJ σ τ
  | cons i is ih =>
    apply ih (fun j hj ↦ hd j (by simp [hj])) (fun j hj ↦ hr j (by simp [hj]))
      (fun j hj ↦ har j (by simp [hj]))
      (PrimitiveRotation.junk cfg i.before env ae i.site dim i.rotation ∘ J)
    intro s t
    exact ((leaf_contracts cfg i.before env ae i.site dim i.rotation
      (hd i (by simp)) (hr i (by simp)) (har i (by simp))).2 _ _).trans (hJ s t)

#verify_clean guard_fresh
#verify_clean leaf_contracts
#verify_clean fold_bound
#verify_clean fold_lipschitz

end FormalRV.QParamSpecPPM.PrimitiveRunContraction
