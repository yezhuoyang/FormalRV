import FormalRV.Audit.Zhou2025.Semantic.Driver.State
import FormalRV.QParamSpec.Hoare.MarginalComposition

/-!
# One window of the driver, on the branch family

`step_HM`: on a positive state whose retained part (the earlier windows' multiplication records
`B` forgotten) is a sum of record branches, each a superposition of words, the window's
Hadamards and multiplication leave, once the window's own multiplication records `R` are
forgotten too, the same sum of branches with each word sent through the Hadamards' superposition
and the multiplication's word map.  The Hadamards avoid `B`; the multiplication's admitted words
are a cell list that ignores `B` (`MargAction.forget_comm`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.Zhou2025.Driver

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare (ComAvoids c_eval_forgetRest_comm)
open GEWordContract (Vec word PairAction MargAction Cells SetFrame setProj setProj_word clrN
  forgetRest_sum' forgetRest_smul' c_eval_posSemidef)
open GEWordContract (PairAction.on_sum MargAction.on_sum)
open Matrix
open scoped ComplexOrder

/-- A superposition of admitted words is fixed by the admitted-set projector. -/
theorem setProj_sum {dim : Nat} {ι : Type} (adm : Nat → Prop) (S : Finset ι) (β : ι → ℂ)
    (u : ι → Nat) (hu : ∀ i ∈ S, u i < 2 ^ dim ∧ adm (u i)) :
    setProj dim adm * (∑ i ∈ S, β i • word dim (u i)) = ∑ i ∈ S, β i • word dim (u i) := by
  classical
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl (fun i hi ↦ ?_)
  rw [Matrix.mul_smul, setProj_word dim adm (hu i hi).1, if_pos (hu i hi).2, one_smul]

/-- ★★ **The window's Hadamards and multiplication on the branch family.** -/
theorem step_HM {dim : Nat} (H M : BaseCom dim) (inH : Nat → Nat) (outH : Nat → Vec dim)
    (inM gM : Nat → Nat) (R B : List Nat) (L : List (Nat × Bool))
    (hHact : PairAction H inH outH) (hHB : ∀ w ∈ B, ComAvoids w H)
    (hM : MargAction M inM R gM) (hR : ∀ w ∈ R, w < dim) (hB : ∀ w ∈ B, w < dim)
    (hLB : ∀ p ∈ L, ∀ w ∈ B, p.1 ≠ w)
    (hinp : ∀ x, x < 2 ^ dim → Cells L x → inM x = x)
    (hgB : ∀ x, x < 2 ^ dim → Cells L x → ∀ w ∈ B, (gM x).testBit w = x.testBit w)
    (hgclr : ∀ x, x < 2 ^ dim → Cells L x → gM (clrN B x) = clrN B (gM x))
    (hgR : ∀ x, x < 2 ^ dim → Cells L x → ∀ w ∈ R, (gM x).testBit w = false)
    {ιr ιx ιa : Type} (Sr : Finset ιr) (S : Finset ιx) (A : Finset ιa)
    (β : ιr → ιx → ℂ) (u : ιr → ιx → Nat) (γ : ιa → ℂ) (v : ιr → ιx → ιa → Nat)
    (hu : ∀ r ∈ Sr, ∀ x ∈ S, u r x < 2 ^ dim ∧ inH (u r x) = u r x)
    (hout : ∀ r ∈ Sr, ∀ x ∈ S, outH (u r x) = ∑ a ∈ A, γ a • word dim (v r x a))
    (hv : ∀ r ∈ Sr, ∀ x ∈ S, ∀ a ∈ A, v r x a < 2 ^ dim ∧ Cells L (v r x a))
    (ρ : DensityMat dim) (hρ : ρ.PosSemidef)
    (hret : forgetRest dim B ρ = ∑ r ∈ Sr, (∑ x ∈ S, β r x • word dim (u r x)) *
      (∑ x ∈ S, β r x • word dim (u r x))ᴴ) :
    forgetRest dim (R ++ B) (c_eval M (c_eval H ρ)) =
      ∑ r ∈ Sr, (∑ y ∈ S ×ˢ A, (β r y.1 * γ y.2) • word dim (gM (v r y.1 y.2))) *
        (∑ y ∈ S ×ˢ A, (β r y.1 * γ y.2) • word dim (gM (v r y.1 y.2)))ᴴ := by
  -- the Hadamards, branch by branch
  have hsum : ∀ r ∈ Sr, (∑ x ∈ S, β r x • outH (u r x)) =
      ∑ y ∈ S ×ˢ A, (β r y.1 * γ y.2) • word dim (v r y.1 y.2) := by
    intro r hr
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl (fun x hx ↦ ?_)
    rw [hout r hr x hx, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun a _ ↦ ?_)
    rw [smul_smul]
  have hH : forgetRest dim B (c_eval H ρ) =
      ∑ r ∈ Sr, (∑ y ∈ S ×ˢ A, (β r y.1 * γ y.2) • word dim (v r y.1 y.2)) *
        (∑ y ∈ S ×ˢ A, (β r y.1 * γ y.2) • word dim (v r y.1 y.2))ᴴ := by
    rw [← c_eval_forgetRest_comm B hHB ρ, hret, c_eval_finset_sum]
    refine Finset.sum_congr rfl (fun r hr ↦ ?_)
    rw [hHact.on_sum S (β r) (u r) (hu r hr), hsum r hr]
  -- the multiplication, after the earlier records are forgotten
  have hσ := c_eval_posSemidef H hρ
  have hsat : setProj dim (Cells L) * forgetRest dim B (c_eval H ρ) *
      (setProj dim (Cells L))ᴴ = forgetRest dim B (c_eval H ρ) := by
    rw [hH, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl (fun r hr ↦ ?_)
    have hP := setProj_sum (dim := dim) (Cells L) (S ×ˢ A) (fun y ↦ β r y.1 * γ y.2)
      (fun y ↦ v r y.1 y.2) (fun y hy ↦ by
        obtain ⟨hx, ha⟩ := Finset.mem_product.mp hy
        exact hv r hr y.1 hx y.2 ha)
    rw [← Matrix.mul_assoc, hP, Matrix.mul_assoc, ← Matrix.conjTranspose_mul, hP]
  rw [FormalRV.QParamSpec.Hoare.forgetRest_append,
    hM.forget_comm B hB (Cells L) (fun w hw ↦ SetFrame.cells (fun p hp ↦ hLB p hp w hw)) hinp
      hgB hgclr _ hσ hsat, hH, c_eval_finset_sum, forgetRest_sum']
  refine Finset.sum_congr rfl (fun r hr ↦ ?_)
  exact hM.on_sum hR (S ×ˢ A) (fun y ↦ β r y.1 * γ y.2) (fun y ↦ v r y.1 y.2)
    (fun y hy ↦ by
      obtain ⟨hx, ha⟩ := Finset.mem_product.mp hy
      obtain ⟨h1, h2⟩ := hv r hr y.1 hx y.2 ha
      exact ⟨h1, hinp _ h1 h2⟩)
    (fun y hy ↦ by
      obtain ⟨hx, ha⟩ := Finset.mem_product.mp hy
      obtain ⟨h1, h2⟩ := hv r hr y.1 hx y.2 ha
      exact hgR _ h1 h2)

#verify_clean setProj_sum
#verify_clean step_HM

end FormalRV.Audit.Zhou2025.Driver
