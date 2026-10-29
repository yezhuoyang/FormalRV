import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Stages.OnePrimeStages

/-!
# Spectator-local stages that write or read records

This module gives the spectator-local stages that write or read records. A branching stage writes the
records `N` on its region and, at each reading `k` of them, moves every member pair by its branch rows
(`stage_local_branch`, from `stage_branch`). A keyed stage reads the invariant's records `W`: its member
labels hold the reading on `W`, and its rows hold at each reading (`stage_local_keyed`, from `stage_keyed`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.OnePrimeFramed

open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open HoareLoop3Coherent (BrInv keyL keyBranch keyL_congr)

/-- a spectator-local stage writing the records `N` on its region, from its member branch rows -/
theorem stage_local_branch {dim : Nat} {ι κ : Type} (W B R N : List Nat)
    (hW : ∀ w ∈ W, w < dim) (hB : ∀ w ∈ B, w < dim) (hR : ∀ w ∈ R, w < dim)
    (hN : ∀ w ∈ N, w < dim)
    (hWB : ∀ w ∈ B, ∀ q ∈ W, q ≠ w) (hWR : ∀ w ∈ R, ∀ q ∈ W, q ≠ w)
    (hNB : ∀ w ∈ B, ∀ q ∈ N, q ≠ w) (hNR : ∀ w ∈ R, ∀ q ∈ N, q ≠ w)
    (Reg : Nat → Prop) (hBreg : ∀ w ∈ B, ¬ Reg w) (hWreg : ∀ w ∈ W, ¬ Reg w)
    (Sx : Finset ι) (words : (Nat → Bool) → ι)
    (hwords : ∀ f f', (∀ q, q < dim → Reg q → f q = f' q) → words f = words f')
    (Lin : Nat → ι → Nat → Bool) (Lout : Nat → Nat → ι → Nat → Bool)
    (hin_sp : ∀ z x q, ¬ Reg q → Lin z x q = z.testBit q)
    (hin_reg : ∀ z z' x q, Reg q → Lin z x q = Lin z' x q)
    (hout_sp : ∀ k z x q, ¬ Reg q → Lout k z x q = z.testBit q)
    (hout_reg : ∀ k z z' x q, Reg q → Lout k z x q = Lout k z' x q)
    (hout_key : ∀ k < 2 ^ N.length, ∀ z x, keyL N (Lout k z x) = k)
    (κw : Nat → ι → ℂ) (C : BaseCom dim)
    (hcl : ∀ z, z < 2 ^ dim → ∀ x ∈ Sx, ∀ z', z' < 2 ^ dim → ∀ x' ∈ Sx,
      ClassicalOnWires dim N (c_eval C (outerOf dim (Lin z x) (Lin z' x'))))
    (hpair : ∀ k < 2 ^ N.length, ∀ z, z < 2 ^ dim → ∀ x ∈ Sx, ∀ z', z' < 2 ^ dim → ∀ x' ∈ Sx,
      forgetRest dim R (keyBranch dim N k (c_eval C (outerOf dim (Lin z x) (Lin z' x')))) =
        forgetRest dim R ((κw k x * star (κw k x')) •
          outerOf dim (Lout k z x) (Lout k z' x')))
    (T : Finset κ) (amp : Nat → κ → ℂ) (lab : Nat → κ → Nat → Bool) (rho : DensityMat dim)
    (I : BrInv W B T amp lab rho)
    (hlab : ∀ m < 2 ^ W.length, ∀ x ∈ T, words (lab m x) ∈ Sx ∧
      ∀ q, q < dim → Lin (bitWord (lab m x) dim) (words (lab m x)) q = lab m x q) :
    BrInv (W ++ N) (R ++ B) T
      (fun M x ↦ amp (M % 2 ^ W.length) x *
        κw (M / 2 ^ W.length) (words (lab (M % 2 ^ W.length) x)))
      (fun M x ↦ Lout (M / 2 ^ W.length) (bitWord (lab (M % 2 ^ W.length) x) dim)
        (words (lab (M % 2 ^ W.length) x))) (c_eval C rho) := by
  let Adm : (Nat → Bool) → Prop := fun f ↦
    words f ∈ Sx ∧ ∀ q, q < dim → Lin (bitWord f dim) (words f) q = f q
  have hAdm : ∀ f f', (∀ w, w < dim → w ∉ B → f w = f' w) → Adm f → Adm f' := by
    intro f f' hag hf
    refine ⟨words_off B Reg hBreg words hwords f f' hag ▸ hf.1, fun q hq ↦ ?_⟩
    by_cases hqB : q ∈ B
    · exact local_spect Reg words Lin hin_sp f' q hq (hBreg q hqB)
    · rw [← local_off B Reg hBreg words hwords Lin hin_sp hin_reg f f' hag q hq hqB, hf.2 q hq]
      exact hag q hq hqB
  have hcongr (f g : Nat → Bool) (hf : Adm f) (hg : Adm g) :
      outerOf dim f g = outerOf dim (Lin (bitWord f dim) (words f))
        (Lin (bitWord g dim) (words g)) :=
    HoareUnloop3Coherent.outerOf_congr (dim := dim) _ _ _ _
      (fun q hq ↦ (hf.2 q hq).symm) (fun q hq ↦ (hg.2 q hq).symm)
  exact HoareLoop3Coherent.stage_branch W B R N hW hB hR hN hWB hWR hNB hNR T amp lab rho I Adm
    hAdm hlab C (fun k f ↦ κw k (words f)) (fun k f ↦ Lout k (bitWord f dim) (words f))
    (fun k f _ w hw ↦ local_spect Reg words (Lout k) (hout_sp k) f w (hB w hw) (hBreg w hw))
    (fun k f _ w hw ↦ local_spect Reg words (Lout k) (hout_sp k) f w (hW w hw) (hWreg w hw))
    (fun k hk f _ ↦ hout_key k hk _ _)
    (fun k f f' _ _ hag w hw hwB ↦
      local_off B Reg hBreg words hwords (Lout k) (hout_sp k) (hout_reg k) f f' hag w hw hwB)
    (fun k f f' _ _ hag ↦ congrArg (κw k) (words_off B Reg hBreg words hwords f f' hag))
    (fun f g hf hg ↦ by
      rw [hcongr f g hf hg]
      exact hcl _ (bitWord_lt _ _) _ hf.1 _ (bitWord_lt _ _) _ hg.1)
    (fun k hk f g hf hg ↦ by
      show forgetRest dim (R ++ B) (keyBranch dim N k (c_eval C (outerOf dim f g))) =
        forgetRest dim (R ++ B) ((κw k (words f) * star (κw k (words g))) •
          outerOf dim (Lout k (bitWord f dim) (words f)) (Lout k (bitWord g dim) (words g)))
      rw [hcongr f g hf hg, forgetRest_append, forgetRest_append,
        hpair k hk _ (bitWord_lt _ _) _ hf.1 _ (bitWord_lt _ _) _ hg.1])

#verify_clean stage_local_branch

/-- a spectator-local stage reading the invariant's records `W`: its member labels at a
reading hold the reading on `W`, and its rows hold at each reading -/
theorem stage_local_keyed {dim : Nat} {ι κ : Type} (W B R : List Nat) (hW : ∀ w ∈ W, w < dim)
    (hB : ∀ w ∈ B, w < dim) (hR : ∀ w ∈ R, w < dim)
    (hWB : ∀ w ∈ B, ∀ q ∈ W, q ≠ w) (hWR : ∀ w ∈ R, ∀ q ∈ W, q ≠ w)
    (Reg : Nat → Prop) (hBreg : ∀ w ∈ B, ¬ Reg w) (hWreg : ∀ w ∈ W, ¬ Reg w)
    (Sx : Finset ι) (words : (Nat → Bool) → ι)
    (hwords : ∀ f f', (∀ q, q < dim → Reg q → f q = f' q) → words f = words f')
    (Lin Lout : Nat → Nat → ι → Nat → Bool)
    (hin_sp : ∀ m z x q, ¬ Reg q → q ∉ W → Lin m z x q = z.testBit q)
    (hin_reg : ∀ m z z' x q, Reg q → Lin m z x q = Lin m z' x q)
    (hin_key : ∀ m < 2 ^ W.length, ∀ z x, keyL W (Lin m z x) = m)
    (hout_sp : ∀ m z x q, ¬ Reg q → q ∉ W → Lout m z x q = z.testBit q)
    (hout_reg : ∀ m z z' x q, Reg q → Lout m z x q = Lout m z' x q)
    (hout_key : ∀ m < 2 ^ W.length, ∀ z x, keyL W (Lout m z x) = m)
    (κw : Nat → ι → ℂ) (C : BaseCom dim)
    (hpair : ∀ m < 2 ^ W.length, ∀ z, z < 2 ^ dim → ∀ x ∈ Sx, ∀ z', z' < 2 ^ dim → ∀ x' ∈ Sx,
      forgetRest dim R (c_eval C (outerOf dim (Lin m z x) (Lin m z' x'))) =
        forgetRest dim R ((κw m x * star (κw m x')) •
          outerOf dim (Lout m z x) (Lout m z' x')))
    (T : Finset κ) (amp : Nat → κ → ℂ) (lab : Nat → κ → Nat → Bool) (rho : DensityMat dim)
    (I : BrInv W B T amp lab rho)
    (hlab : ∀ m < 2 ^ W.length, ∀ x ∈ T, words (lab m x) ∈ Sx ∧
      ∀ q, q < dim → Lin m (bitWord (lab m x) dim) (words (lab m x)) q = lab m x q) :
    BrInv W (R ++ B) T (fun m x ↦ amp m x * κw m (words (lab m x)))
      (fun m x ↦ Lout m (bitWord (lab m x) dim) (words (lab m x))) (c_eval C rho) := by
  have hkeyB : ∀ f f', (∀ w, w < dim → w ∉ B → f w = f' w) → keyL W f = keyL W f' :=
    fun f f' hag ↦ keyL_congr W f f' (fun q hq ↦ hag q (hW q hq) (fun hb ↦ hWB q hb q hq rfl))
  have hkey_lt (f : Nat → Bool) : keyL W f < 2 ^ W.length := bitWord_lt _ _
  -- a member label at the label's own reading, read on the label's wires
  have hspL (L : Nat → Nat → ι → Nat → Bool)
      (hsp : ∀ m z x q, ¬ Reg q → q ∉ W → L m z x q = z.testBit q)
      (hk : ∀ m < 2 ^ W.length, ∀ z x, keyL W (L m z x) = m)
      (f : Nat → Bool) (q : Nat) (hq : q < dim) (hr : ¬ Reg q) :
      L (keyL W f) (bitWord f dim) (words f) q = f q := by
    by_cases hqW : q ∈ W
    · exact HoareLoop1Coherent.agree_of_key W _ _ (hk _ (hkey_lt f) _ _) q hqW
    · rw [hsp _ _ _ q hr hqW, testBit_bitWord _ _ _ hq]
  have hoffL (L : Nat → Nat → ι → Nat → Bool)
      (hsp : ∀ m z x q, ¬ Reg q → q ∉ W → L m z x q = z.testBit q)
      (hreg : ∀ m z z' x q, Reg q → L m z x q = L m z' x q)
      (hk : ∀ m < 2 ^ W.length, ∀ z x, keyL W (L m z x) = m)
      (f f' : Nat → Bool) (hag : ∀ w, w < dim → w ∉ B → f w = f' w) (q : Nat) (hq : q < dim)
      (hqB : q ∉ B) :
      L (keyL W f) (bitWord f dim) (words f) q = L (keyL W f') (bitWord f' dim) (words f') q := by
    rw [hkeyB f f' hag]
    by_cases hr : Reg q
    · rw [hreg _ _ (bitWord f' dim) _ q hr, words_off B Reg hBreg words hwords f f' hag]
    · by_cases hqW : q ∈ W
      · exact HoareLoop1Coherent.agree_of_key W _ _
          ((hk _ (hkey_lt f') _ _).trans (hk _ (hkey_lt f') _ _).symm) q hqW
      · rw [hsp _ _ _ q hr hqW, hsp _ _ _ q hr hqW, testBit_bitWord _ _ _ hq,
          testBit_bitWord _ _ _ hq]
        exact hag q hq hqB
  let Adm : (Nat → Bool) → Prop := fun f ↦
    words f ∈ Sx ∧ ∀ q, q < dim → Lin (keyL W f) (bitWord f dim) (words f) q = f q
  have hAdm : ∀ f f', (∀ w, w < dim → w ∉ B → f w = f' w) → Adm f → Adm f' := by
    intro f f' hag hf
    refine ⟨words_off B Reg hBreg words hwords f f' hag ▸ hf.1, fun q hq ↦ ?_⟩
    by_cases hqB : q ∈ B
    · exact hspL Lin hin_sp hin_key f' q hq (hBreg q hqB)
    · rw [← hoffL Lin hin_sp hin_reg hin_key f f' hag q hq hqB, hf.2 q hq]
      exact hag q hq hqB
  have hlab' : ∀ m < 2 ^ W.length, ∀ x ∈ T, Adm (lab m x) := by
    intro m hm x hx
    refine ⟨(hlab m hm x hx).1, fun q hq ↦ ?_⟩
    show Lin (keyL W (lab m x)) _ _ q = _
    rw [I.key m hm x hx]
    exact (hlab m hm x hx).2 q hq
  have I1 := HoareLoop1Coherent.stage_keyed W B R hW hB hR hWB hWR T amp lab rho I Adm hAdm hlab' C
    (fun f ↦ κw (keyL W f) (words f)) (fun f ↦ Lout (keyL W f) (bitWord f dim) (words f))
    (fun f _ w hw ↦ hspL Lout hout_sp hout_key f w (hB w hw) (hBreg w hw))
    (fun f _ w hw ↦ HoareLoop1Coherent.agree_of_key W _ _ (hout_key _ (hkey_lt f) _ _) w hw)
    (fun f f' _ _ hag w hw hwB ↦ hoffL Lout hout_sp hout_reg hout_key f f' hag w hw hwB)
    (fun f f' _ _ hag ↦ by
      show κw (keyL W f) (words f) = κw (keyL W f') (words f')
      rw [hkeyB f f' hag, words_off B Reg hBreg words hwords f f' hag])
    (fun m hm f g hf hg hkf hkg ↦ by
      show forgetRest dim (R ++ B) (c_eval C (outerOf dim f g)) =
        forgetRest dim (R ++ B) ((κw (keyL W f) (words f) * star (κw (keyL W g) (words g))) •
          outerOf dim (Lout (keyL W f) (bitWord f dim) (words f))
            (Lout (keyL W g) (bitWord g dim) (words g)))
      rw [show outerOf dim f g = outerOf dim (Lin (keyL W f) (bitWord f dim) (words f))
          (Lin (keyL W g) (bitWord g dim) (words g)) from
        HoareUnloop3Coherent.outerOf_congr (dim := dim) _ _ _ _ (fun q hq ↦ (hf.2 q hq).symm)
          (fun q hq ↦ (hg.2 q hq).symm), hkf, hkg, forgetRest_append, forgetRest_append,
        hpair m hm _ (bitWord_lt _ _) _ hf.1 _ (bitWord_lt _ _) _ hg.1])
  exact FormalRV.Audit.Gidney2025.HoareLoop3Coherent.brInv_congr I1 hW
    (fun m hm x hx ↦ by show amp m x * κw (keyL W (lab m x)) _ = _; rw [I.key m hm x hx])
    (fun m hm x hx q _ ↦ by show Lout (keyL W (lab m x)) _ _ q = _; rw [I.key m hm x hx])

#verify_clean stage_local_keyed

end FormalRV.Audit.Gidney2025.OnePrimeFramed
