import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop1.Coherent.HoareLoop1CohRow

/-!
# Generic family tools for the coherent `gOnePrime` row

This module provides generic tools for the coherent `gOnePrime` row. A callee row whose `assumes` and
`ensures` are finite families `Σ p ∈ S . α(enc p) · |L p⟩` over one index set (`famCol`), with a fixed
forgotten band, moves every pair of members to the pair of output members (`family_pair`), polarized over
its amplitude table alone. The branches of the third-loop records merge with a per-branch weight
(`merge_records_signed`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

namespace FormalRV.Audit.Gidney2025.HoareOnePrimeCoherent

open scoped BigOperators ComplexOrder Classical
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)

/-- a family column, linear in the amplitude table -/
noncomputable def famCol (dim : Nat) {ι : Type} (S : Finset ι) (enc : ι → Nat)
    (L : ι → Nat → Bool) : (Nat → ℂ) →ₗ[ℂ] Matrix (Fin (2 ^ dim)) (Fin 1) ℂ where
  toFun α := ∑ p ∈ S, α (enc p) • f_to_vec dim (L p)
  map_add' α β := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r α := by
    simp only [Pi.smul_apply, smul_eq_mul, SemigroupAction.mul_smul, Finset.smul_sum,
      RingHom.id_apply]

theorem famCol_single (dim : Nat) {ι : Type} (S : Finset ι) (enc : ι → Nat)
    (henc : ∀ p ∈ S, ∀ q ∈ S, enc p = enc q → p = q) (L : ι → Nat → Bool) (p : ι)
    (hp : p ∈ S) :
    famCol dim S enc L (fun n ↦ if n = enc p then 1 else 0) = f_to_vec dim (L p) := by
  show ∑ q ∈ S, (if enc q = enc p then (1 : ℂ) else 0) • f_to_vec dim (L q) = _
  rw [Finset.sum_eq_single_of_mem p hp (fun q hq hne ↦ by
    rw [if_neg (fun h ↦ hne (henc q hq p hp h)), zero_smul]), if_pos rfl, one_smul]

/-- A family-shaped row, polarized over its amplitude table, moves every pair of input
members to the pair of output members once its forgotten band `R` is reset. -/
theorem family_pair (b : SpecBlock) (de : DefEnv) (fuel dim : Nat) (ctx : (Nat → ℂ) → Ctx)
    (C : BaseCom dim) (pre post : Assertion) (R : List Nat)
    (hA : b.assumes = some pre) (hE : b.ensures = some post)
    (hpk : Assertion.asWriter pre = none) (hqk : Assertion.asWriter post = none)
    {ι : Type} (S : Finset ι) (enc : ι → Nat) (henc : ∀ p ∈ S, ∀ q ∈ S, enc p = enc q → p = q)
    (Lin Lout : ι → Nat → Bool)
    (hin : ∀ α, Ket.toVec de fuel (ctx α) dim pre.ket = famCol dim S enc Lin α)
    (hout : ∀ α, Ket.toVec de fuel (ctx α) dim post.ket = famCol dim S enc Lout α)
    (hrest : ∀ α, restWires dim (Ket.wires de fuel (ctx α) post.ket) = R)
    (hrow : ∀ α, BlockAt b de fuel (ctx α) dim C) (p q : ι) (hp : p ∈ S) (hq : q ∈ S) :
    forgetRest dim R (c_eval C (outerOf dim (Lin p) (Lin q))) =
      forgetRest dim R (outerOf dim (Lout p) (Lout q)) := by
  have h := BlockAt.pair_of_linear_kets b de fuel dim ctx C pre post R hA hE hpk hqk
    (famCol dim S enc Lin) (famCol dim S enc Lout) hin hout hrest hrow
    (fun n ↦ if n = enc p then 1 else 0) (fun n ↦ if n = enc q then 1 else 0)
  rw [famCol_single dim S enc henc Lin p hp, famCol_single dim S enc henc Lin q hq,
    famCol_single dim S enc henc Lout p hp, famCol_single dim S enc henc Lout q hq] at h
  exact h

#verify_clean family_pair

/-! ### Merging branches of one weight modulus -/

open HoareLoop3Coherent (BrInv keyL keyBranch sum_branches)
open GEWordContract (forgetRest_sum' forgetRest_smul' forgetRest_comm forgetRest_perm)

/-- Branches that differ only on their records `W`, with a per-branch weight `κ m` of one
modulus (`2^|W| |κ m|² = 1`), merge into one retained family once `W` is forgotten. -/
theorem merge_records_signed {dim : Nat} {ι : Type} (W B : List Nat)
    (hW : ∀ w ∈ W, w < dim) (S : Finset ι) (a : ι → ℂ) (κ : Nat → ℂ)
    (hκ : ∀ m < 2 ^ W.length, (2 ^ W.length : ℂ) * (κ m * star (κ m)) = 1)
    (L : ι → Nat → Bool) (hLW : ∀ x ∈ S, ∀ w ∈ W, L x w = false)
    (lab : Nat → ι → Nat → Bool)
    (hlab : ∀ m < 2 ^ W.length, ∀ x ∈ S, ∀ w, w < dim → w ∉ W → lab m x w = L x w)
    (rho : DensityMat dim) (I : BrInv W B S (fun m x ↦ κ m * a x) lab rho) :
    forgetRest dim (W ++ B) rho = forgetRest dim (W ++ B) (superOf dim S a L) := by
  have hclean : forgetRest dim W (superOf dim S a L) = superOf dim S a L :=
    HoareLoop1Coherent.superOf_forget W S a L L (fun x hx y hy ↦
      HoareCascadeFamily.forgetRest_outerOf_clean dim W _ _ hW (hLW x hx) (hLW y hy))
  have hbranch (m : Nat) (hm : m < 2 ^ W.length) :
      forgetRest dim W (superOf dim S (fun x ↦ κ m * a x) (lab m)) =
        (κ m * star (κ m)) • superOf dim S a L := by
    rw [HoareLoop1Coherent.superOf_smul_amp, forgetRest_smul']
    congr 1
    refine HoareLoop1Coherent.superOf_forget W S a (lab m) L (fun x hx y hy ↦ ?_)
    rw [HoareUnloop3StepCells.forgetRest_outerOf_congr W hW (lab m x) (lab m y) (L x) (L y)
      (fun q hq hqW ↦ hlab m hm x hx q hq hqW) (fun q hq hqW ↦ hlab m hm y hy q hq hqW)
      (fun q hq ↦ HoareLoop1Coherent.agree_of_key W _ _
        ((I.key m hm x hx).trans (I.key m hm y hy).symm) q hq)
      (fun q hq ↦ by rw [hLW x hx q hq, hLW y hy q hq])]
    exact HoareCascadeFamily.forgetRest_outerOf_clean dim W _ _ hW (hLW x hx) (hLW y hy)
  rw [forgetRest_perm dim (List.perm_append_comm : (W ++ B).Perm (B ++ W)),
    forgetRest_perm dim (List.perm_append_comm : (W ++ B).Perm (B ++ W)),
    FormalRV.QParamSpec.Hoare.forgetRest_append, FormalRV.QParamSpec.Hoare.forgetRest_append,
    forgetRest_comm dim W B (superOf dim S a L), hclean]
  conv_lhs => rw [sum_branches W rho I.cl]
  rw [forgetRest_sum', forgetRest_sum']
  have hterm : ∀ m : Fin (2 ^ W.length),
      forgetRest dim W (forgetRest dim B (keyBranch dim W m.val rho)) =
        (1 / (2 ^ W.length : ℂ)) • forgetRest dim B (superOf dim S a L) := by
    intro m
    have hk := hκ m.val m.isLt
    have hne : (2 ^ W.length : ℂ) ≠ 0 := pow_ne_zero _ two_ne_zero
    have e : κ m.val * star (κ m.val) = 1 / (2 ^ W.length : ℂ) := by
      field_simp; linear_combination hk
    rw [I.br m.val m.isLt, forgetRest_comm, hbranch m.val m.isLt, forgetRest_smul', e]
  rw [Finset.sum_congr rfl (fun m _ ↦ hterm m), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  have hne : (2 ^ W.length : ℂ) ≠ 0 := pow_ne_zero _ two_ne_zero
  push_cast
  rw [mul_one_div_cancel hne, one_smul]

#verify_clean merge_records_signed

end FormalRV.Audit.Gidney2025.HoareOnePrimeCoherent
