import FormalRV.QParamSpecPPM.Regions.ContractiveHRegion
import FormalRV.QParamSpecPPM.ScopedPackets.ScopedProductionCore

/-!
# Unit bounds for frame and quarter rotation runs

This module gives unit bounds for the actual resource maps of runs containing only frame and quarter
rotations: `leaf_bound`, `leaf_lipschitz`, `fold_bound`, `fold_lipschitz`, `source_leaf_bound` and
`source_bound`. The depth test `check` is explicit; T injection is not admitted by this refinement.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.CliffordRunContraction

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.Junk FormalRV.QParamSpecPPM.ResourceContraction
open FormalRV.QParamSpecPPM.PrimitiveRotation FormalRV.QParamSpecPPM.PrimitiveRunAllocation
open FormalRV.QParamSpecPPM.ExactRunComposition
open scoped Matrix.Norms.L2Operator

def check (c : Circ) : Bool :=
  (ScopedCheckedRun.merged c).all (fun r ↦ decide (depth r ≤ 2))

theorem leaf_bound (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (site : GExpr) (dim : Nat) (r : RotSym) (hd : depth r ≤ 2)
    (hr : ResourcesReady cfg st env ae site dim r) (ρ : DensityMat dim) :
    ‖PrimitiveRotation.junk cfg st env ae site dim r ρ‖ ≤ ‖ρ‖ := by
  have hc : depth r = 0 ∨ depth r = 1 ∨ depth r = 2 := by omega
  rcases hc with hc | hc | hc
  · simp only [PrimitiveRotation.junk, hc, id_eq, le_refl]
  · simp only [PrimitiveRotation.junk, hc, id_eq, le_refl]
  · simp only [ResourcesReady, hc] at hr
    simpa only [PrimitiveRotation.junk, hc] using!
      ResourceContraction.quarter_bound dim _ _ _ _
        hr.1.a_lt hr.1.rr_lt hr.1.r0_lt hr.1.r1_lt hr.1.arr hr.1.ar1 ρ

theorem leaf_lipschitz (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (site : GExpr) (dim : Nat) (r : RotSym) (hd : depth r ≤ 2)
    (hr : ResourcesReady cfg st env ae site dim r) (σ τ : DensityMat dim) :
    ‖PrimitiveRotation.junk cfg st env ae site dim r σ -
      PrimitiveRotation.junk cfg st env ae site dim r τ‖ ≤ ‖σ - τ‖ := by
  have hc : depth r = 0 ∨ depth r = 1 ∨ depth r = 2 := by omega
  rcases hc with hc | hc | hc
  · simp only [PrimitiveRotation.junk, hc, id_eq, le_refl]
  · simp only [PrimitiveRotation.junk, hc, id_eq, le_refl]
  · simp only [ResourcesReady, hc] at hr
    simpa only [PrimitiveRotation.junk, hc] using!
      ResourceContraction.quarter_lipschitz dim _ _ _ _
        hr.1.a_lt hr.1.rr_lt hr.1.r0_lt hr.1.r1_lt hr.1.arr hr.1.ar1 σ τ

theorem fold_bound (cfg : Placement) (env : VarEnv) (ae : ArrEnv) (dim : Nat)
    (is : List Item) (hd : ∀ i ∈ is, depth i.rotation ≤ 2)
    (hr : ∀ i ∈ is, ResourcesReady cfg i.before env ae i.site dim i.rotation)
    (J : DensityMat dim → DensityMat dim) (hJ : ∀ ρ, ‖J ρ‖ ≤ ‖ρ‖) (ρ : DensityMat dim) :
    ‖junkFrom (stages cfg env ae dim is) J ρ‖ ≤ ‖ρ‖ := by
  induction is generalizing J with
  | nil => exact hJ ρ
  | cons i is ih =>
    apply ih (fun j hj ↦ hd j (by simp [hj])) (fun j hj ↦ hr j (by simp [hj]))
      (PrimitiveRotation.junk cfg i.before env ae i.site dim i.rotation ∘ J)
    intro σ
    exact (leaf_bound cfg i.before env ae i.site dim i.rotation
      (hd i (by simp)) (hr i (by simp)) _).trans (hJ σ)

theorem fold_lipschitz (cfg : Placement) (env : VarEnv) (ae : ArrEnv) (dim : Nat)
    (is : List Item) (hd : ∀ i ∈ is, depth i.rotation ≤ 2)
    (hr : ∀ i ∈ is, ResourcesReady cfg i.before env ae i.site dim i.rotation)
    (J : DensityMat dim → DensityMat dim) (hJ : ∀ σ τ, ‖J σ - J τ‖ ≤ ‖σ - τ‖)
    (σ τ : DensityMat dim) :
    ‖junkFrom (stages cfg env ae dim is) J σ -
      junkFrom (stages cfg env ae dim is) J τ‖ ≤ ‖σ - τ‖ := by
  induction is generalizing J with
  | nil => exact hJ σ τ
  | cons i is ih =>
    apply ih (fun j hj ↦ hd j (by simp [hj])) (fun j hj ↦ hr j (by simp [hj]))
      (PrimitiveRotation.junk cfg i.before env ae i.site dim i.rotation ∘ J)
    intro s t
    exact (leaf_lipschitz cfg i.before env ae i.site dim i.rotation
      (hd i (by simp)) (hr i (by simp)) _ _).trans (hJ s t)

theorem source_leaf_bound {dim : Nat} {env : VarEnv} {ae : ArrEnv} {off : Nat} {c : Circ}
    (h : GateDictionary.ValidRunLeaf dim env ae off c) (Cs : BaseCom dim)
    (hs : c.toBaseCom ae dim env off = some Cs) (ρ : DensityMat dim) :
    ‖c_eval Cs ρ‖ ≤ ‖ρ‖ := by
  cases h <;> simp only [Circ.toBaseCom, Option.some.injEq] at hs <;> subst Cs
  · simp [c_eval]
  all_goals apply unitary_bound
  all_goals
    simp only [FormalRV.Arithmetic.Gate.toUCom, BaseUCom.X, BaseUCom.H, BaseUCom.Rz,
      BaseUCom.CCX, BaseUCom.T, BaseUCom.TDAG, BaseUCom.controlled_Rz, BaseUCom.CNOT]
    repeat' first | (solve | omega) | constructor

theorem source_bound {dim : Nat} {env : VarEnv} {ae : ArrEnv} {off : Nat} {c : Circ}
    (h : RunCertificateProducer.Admitted dim env ae off c) (Cs : BaseCom dim)
    (hs : c.toBaseCom ae dim env off = some Cs) (ρ : DensityMat dim) :
    ‖c_eval Cs ρ‖ ≤ ‖ρ‖ := by
  induction h generalizing Cs ρ with
  | leaf h => exact source_leaf_bound h Cs hs ρ
  | @seq a b ha hb iha ihb =>
    cases hA : a.toBaseCom ae dim env off with
    | none => simp only [Circ.toBaseCom, hA, Option.bind_none] at hs; contradiction
    | some A =>
      cases hB : b.toBaseCom ae dim env off with
      | none =>
        simp only [Circ.toBaseCom, hA, hB, Option.bind_some, Option.bind_none] at hs
        contradiction
      | some B =>
        have he : Com.useq A B = Cs := by
          simpa only [Circ.toBaseCom, hA, hB, Option.bind_some, Option.some.injEq] using! hs
        subst Cs
        exact (ihb B hB _).trans (iha A hA ρ)

#verify_clean leaf_bound
#verify_clean leaf_lipschitz
#verify_clean fold_bound
#verify_clean fold_lipschitz
#verify_clean source_bound

end FormalRV.QParamSpecPPM.CliffordRunContraction
