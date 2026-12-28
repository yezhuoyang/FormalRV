import FormalRV.Audit.Semantic.Shared.Readout.Semiclassical.Recycled.Branch
import FormalRV.QParamSpec.Hoare.MarginalComposition
import FormalRV.QParam.Ex1_ParallelH
import FormalRV.Audit.Semantic.Shared.FullState.Top.Generic

/-!
# One window of a recycled-window phase estimation, on the branch family

`step_HM`: on a positive state whose retained part (earlier records `B` forgotten) is a sum of
record branches, each a superposition of words, a window's Hadamards and a measuring
multiplication leave, once the multiplication's own records `R` are forgotten too, the same sum
of branches with each word sent through the Hadamards' superposition and the multiplication's
word map.  The Hadamards avoid `B`; the multiplication's admitted words are a cell list that
ignores `B` (`MargAction.forget_comm`).

`qpe_window_step`: with the readout (`qpe_window_read`), one window maps the branch family after
`p` read bits to the family after `p + w`, for any multiplication whose word map moves the
registers (`hreg`) and leaves the earlier records alone.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Shared.Semiclassical

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare (ComAvoids c_eval_forgetRest_comm)
open FormalRV.QParam.Ex1 (hBandCom)
open FormalRV.Audit.Shared.Runway (ixSet)
open FormalRV.Audit.Shared.FullState (hadS)
open FormalRV.Audit.Shared.WordContract (Vec word PairAction MargAction Cells SetFrame setProj
  setProj_word clrN setRegN forgetRest_sum')
open FormalRV.Audit.Shared.WordContract.PairAction (on_sum)
open FormalRV.Audit.Shared.WordContract.MargAction (on_sum)
open Matrix
open scoped ComplexOrder

/-- The Hadamard band avoids every wire outside it. -/
theorem hBandCom_avoids (dim base w : Nat) :
    ∀ n, (w < base ∨ base + n ≤ w) → ComAvoids w (hBandCom dim base n)
  | 0, _ => ComAvoids.cskip
  | n + 1, h => ComAvoids.useq (hBandCom_avoids dim base w n (by omega))
      (ComAvoids.embedU _ (show w ≠ base + n by omega))

/-- A superposition of admitted words is fixed by the admitted-set projector. -/
theorem setProj_sum {dim : Nat} {ι : Type} (adm : Nat → Prop) (S : Finset ι) (β : ι → ℂ)
    (u : ι → Nat) (hu : ∀ i ∈ S, u i < 2 ^ dim ∧ adm (u i)) :
    setProj dim adm * (∑ i ∈ S, β i • word dim (u i)) = ∑ i ∈ S, β i • word dim (u i) := by
  classical
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl (fun i hi ↦ ?_)
  rw [Matrix.mul_smul, setProj_word dim adm (hu i hi).1, ite_eq_left (hu i hi).2, one_smul]

/-- **The window's Hadamards and multiplication on the branch family.** -/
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
  have hσ := FormalRV.Shor.ProgramAdapters.BaseComCPTP.c_eval_psd_preserving H _ hρ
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

section Step

variable {K p1 p2 PL xw wE R0 nE : Nat}

/-- **One window on the branch family.**  The earlier records `B` forgotten, the state is the
sum over the record words `r < 2^p` of the branches `qpePhi … p r`; after the window's
Hadamards, a measuring multiplication `M` (its records `R` forgotten too) whose word map moves the
registers (`hreg`) and leaves `B` alone, and the readout of `w` bits, it is the sum over
`r < 2^(p+w)` of the branches of the extended exponent. -/
theorem qpe_window_step {dim : Nat} (L : QPELayout p1 p2 PL xw wE R0 nE) (hK : K < 2 ^ dim)
    (h1 : p1 + PL ≤ dim) (h2' : p2 + PL ≤ dim) (hx : xw + wE ≤ dim) (hfit : R0 + nE ≤ dim)
    (M : BaseCom dim) (inM gM : Nat → Nat) (R : List Nat) (Lc : List (Nat × Bool))
    (regsF regsF' : (Nat × Nat) × Nat → Nat × Nat) (Pcm nA p w : Nat)
    (hnA : 0 < nA) (hwE : w ≤ wE) (hpn : p + w ≤ nE) (h2 : p + w ≤ 2 * nA)
    (hH : PairAction (hBandCom dim xw w) (fun z ↦ setRegN z xw w 0)
      (fun z ↦ hadS w • ∑ a ∈ Finset.range (2 ^ w), word dim (setRegN z xw w a)))
    (hM : MargAction M inM R gM) (hRlt : ∀ q ∈ R, q < dim)
    (B : List Nat) (hBlt : ∀ q ∈ B, q < dim)
    (hRB : ∀ q ∈ R ++ B, (q < xw ∨ xw + wE ≤ q) ∧ (q < R0 ∨ R0 + nE ≤ q))
    (hcells : ∀ (regs : Nat × Nat) (a r : Nat),
      Cells Lc (qpeWord K p1 p2 PL xw wE R0 nE regs a r))
    (hLB : ∀ c ∈ Lc, ∀ q ∈ B, c.1 ≠ q)
    (hinp : ∀ x, x < 2 ^ dim → Cells Lc x → inM x = x)
    (hgB : ∀ x, x < 2 ^ dim → Cells Lc x → ∀ q ∈ B, (gM x).testBit q = x.testBit q)
    (hgclr : ∀ x, x < 2 ^ dim → Cells Lc x → gM (clrN B x) = clrN B (gM x))
    (hgR : ∀ x, x < 2 ^ dim → Cells Lc x → ∀ q ∈ R, (gM x).testBit q = false)
    (hreg : ∀ x ∈ ixSet Pcm p, ∀ a < 2 ^ w, ∀ r,
      gM (qpeWord K p1 p2 PL xw wE R0 nE (regsF x) a r) =
        qpeWord K p1 p2 PL xw wE R0 nE (regsF' (x.1, x.2 + 2 ^ p * a)) a r)
    (ρ : DensityMat dim) (hρ : ρ.PosSemidef)
    (hret : forgetRest dim B ρ = ∑ r ∈ Finset.range (2 ^ p),
      qpePhi dim K p1 p2 PL xw wE R0 nE regsF Pcm nA p r *
        (qpePhi dim K p1 p2 PL xw wE R0 nE regsF Pcm nA p r)ᴴ) :
    forgetRest dim (R ++ B)
        (c_eval (qpeRead dim xw R0 nA p w) (c_eval M (c_eval (hBandCom dim xw w) ρ))) =
      ∑ r ∈ Finset.range (2 ^ (p + w)),
        qpePhi dim K p1 p2 PL xw wE R0 nE regsF' Pcm nA (p + w) r *
          (qpePhi dim K p1 p2 PL xw wE R0 nE regsF' Pcm nA (p + w) r)ᴴ := by
  have hlt : ∀ (regs : Nat × Nat) (a r : Nat), qpeWord K p1 p2 PL xw wE R0 nE regs a r < 2 ^ dim :=
    fun regs a r ↦ qpeWord_lt hK h1 h2' hx hfit regs a r
  -- the Hadamards and the multiplication
  have hHM := step_HM (FormalRV.QParam.Ex1.hBandCom dim xw w) M (fun z ↦ setRegN z xw w 0)
    (fun z ↦ hadS w • ∑ a ∈ Finset.range (2 ^ w), word dim (setRegN z xw w a)) inM gM R B Lc hH
    (fun q hq ↦ hBandCom_avoids dim xw q w (by
      have := (hRB q (List.mem_append_right _ hq)).1; omega)) hM hRlt hBlt hLB hinp hgB hgclr hgR
    (Finset.range (2 ^ p)) (ixSet Pcm p) (Finset.range (2 ^ w))
    (fun r x ↦ semiAmp Pcm nA p r x) (fun r x ↦ qpeWord K p1 p2 PL xw wE R0 nE (regsF x) 0 r)
    (fun _ ↦ hadS w) (fun r x a ↦ qpeWord K p1 p2 PL xw wE R0 nE (regsF x) a r)
    (fun r _ x _ ↦ ⟨hlt _ _ _, qpeWord_setWin L _ r w 0 hwE (Nat.two_pow_pos w)⟩)
    (fun r _ x _ ↦ by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl (fun a ha ↦ ?_)
      rw [qpeWord_setWin L _ r w a hwE (Finset.mem_range.mp ha)])
    (fun r _ x _ a _ ↦ ⟨hlt _ _ _, hcells _ a r⟩) ρ hρ hret
  -- the readout commutes with forgetting the records
  have hW : ∀ q ∈ R ++ B, ComAvoids q (qpeRead dim xw R0 nA p w) := by
    intro q hq
    have hq' := hRB q hq
    exact windowCells_avoids dim w _ _ _ _ _ q (fun i hi ↦ ⟨by omega, by omega, fun t ht ↦ by
      have ht' : t < (p + i) % nA := ht
      have := Nat.mod_le (p + i) nA
      omega⟩)
  rw [← c_eval_forgetRest_comm _ hW, hHM, c_eval_finset_sum]
  -- the readout, branch by branch
  have hbr : ∀ r ∈ Finset.range (2 ^ p),
      c_eval (qpeRead dim xw R0 nA p w)
        ((∑ y ∈ ixSet Pcm p ×ˢ Finset.range (2 ^ w), (semiAmp Pcm nA p r y.1 * hadS w) •
          word dim (gM (qpeWord K p1 p2 PL xw wE R0 nE (regsF y.1) y.2 r))) *
          (∑ y ∈ ixSet Pcm p ×ˢ Finset.range (2 ^ w), (semiAmp Pcm nA p r y.1 * hadS w) •
          word dim (gM (qpeWord K p1 p2 PL xw wE R0 nE (regsF y.1) y.2 r)))ᴴ) =
      ∑ b ∈ Finset.range (2 ^ w),
        qpePhi dim K p1 p2 PL xw wE R0 nE regsF' Pcm nA (p + w) (r + 2 ^ p * b) *
          (qpePhi dim K p1 p2 PL xw wE R0 nE regsF' Pcm nA (p + w) (r + 2 ^ p * b))ᴴ := by
    intro r hr
    have hsum : ∑ y ∈ ixSet Pcm p ×ˢ Finset.range (2 ^ w), (semiAmp Pcm nA p r y.1 * hadS w) •
        word dim (gM (qpeWord K p1 p2 PL xw wE R0 nE (regsF y.1) y.2 r)) =
        ∑ y ∈ ixSet Pcm p ×ˢ Finset.range (2 ^ w), (semiAmp Pcm nA p r y.1 * hadS w) •
          word dim (qpeWord K p1 p2 PL xw wE R0 nE (regsF' (y.1.1, y.1.2 + 2 ^ p * y.2)) y.2
          r) := by
      refine Finset.sum_congr rfl (fun y hy ↦ ?_)
      obtain ⟨hy1, hy2⟩ := Finset.mem_product.mp hy
      rw [hreg y.1 hy1 y.2 (Finset.mem_range.mp hy2) r]
    rw [hsum]
    exact qpe_window_read L regsF' Pcm nA p w r hnA hwE hpn h2 hx hfit (Finset.mem_range.mp hr)
  rw [Finset.sum_congr rfl hbr, Finset.sum_comm, pow_add,
    FormalRV.QParamSpec.BasisAdaptiveReadout.sum_range_mul_split (2 ^ p) _ (2 ^ w)]

end Step

#verify_clean hBandCom_avoids
#verify_clean setProj_sum
#verify_clean step_HM
#verify_clean qpe_window_step

end FormalRV.Audit.Shared.Semiclassical
