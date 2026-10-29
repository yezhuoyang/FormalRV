import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Callees.OnePrimeCanon

/-!
# Spectator-local callee stages on the branch invariant

This module builds a callee stage on the branch invariant from its member pair rows, for a callee whose
member labels are spectator-local: off the callee's region a member label is its spectator word, on the
region it ignores the spectator word, and the callee's canonical words are read on the region. The canonical
member of a label is its own word with the region's words, so admission and the move ignore every forgotten
record off the region. `stage_local` states the stage, with a weight of the member's region words.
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
open HoareLoop3Coherent (BrInv)

section loc
variable {dim : Nat} {ι : Type} (B : List Nat) (Reg : Nat → Prop)
  (hBreg : ∀ w ∈ B, ¬ Reg w) (words : (Nat → Bool) → ι)
  (hwords : ∀ f f', (∀ q, q < dim → Reg q → f q = f' q) → words f = words f')
  (L : Nat → ι → Nat → Bool) (hsp : ∀ z x q, ¬ Reg q → L z x q = z.testBit q)
  (hreg : ∀ z z' x q, Reg q → L z x q = L z' x q)

include hBreg hwords in
theorem words_off (f f' : Nat → Bool) (hag : ∀ w, w < dim → w ∉ B → f w = f' w) :
    words f = words f' :=
  hwords f f' (fun q hq hr ↦ hag q hq (fun hm ↦ hBreg q hm hr))

include hsp in
theorem local_spect (f : Nat → Bool) (q : Nat) (hq : q < dim) (hr : ¬ Reg q) :
    L (bitWord f dim) (words f) q = f q := by
  rw [hsp _ _ q hr, testBit_bitWord _ _ _ hq]

include hBreg hwords hsp hreg in
theorem local_off (f f' : Nat → Bool) (hag : ∀ w, w < dim → w ∉ B → f w = f' w) (q : Nat)
    (hq : q < dim) (hqB : q ∉ B) :
    L (bitWord f dim) (words f) q = L (bitWord f' dim) (words f') q := by
  by_cases hr : Reg q
  · rw [hreg _ (bitWord f' dim) _ q hr, words_off B Reg hBreg words hwords f f' hag]
  · rw [local_spect Reg words L hsp f q hq hr, local_spect Reg words L hsp f' q hq hr]
    exact hag q hq hqB

end loc

/-- a spectator-local callee as a stage of the branch invariant, from its member pair rows
with a weight of the member's region words -/
theorem stage_local {dim : Nat} {ι κ : Type} (W B R : List Nat) (hW : ∀ w ∈ W, w < dim)
    (hB : ∀ w ∈ B, w < dim) (hR : ∀ w ∈ R, w < dim)
    (hWB : ∀ w ∈ B, ∀ q ∈ W, q ≠ w) (hWR : ∀ w ∈ R, ∀ q ∈ W, q ≠ w)
    (Reg : Nat → Prop) (hBreg : ∀ w ∈ B, ¬ Reg w) (hWreg : ∀ w ∈ W, ¬ Reg w)
    (Sx : Finset ι) (words : (Nat → Bool) → ι)
    (hwords : ∀ f f', (∀ q, q < dim → Reg q → f q = f' q) → words f = words f')
    (Lin Lout : Nat → ι → Nat → Bool)
    (hin_sp : ∀ z x q, ¬ Reg q → Lin z x q = z.testBit q)
    (hin_reg : ∀ z z' x q, Reg q → Lin z x q = Lin z' x q)
    (hout_sp : ∀ z x q, ¬ Reg q → Lout z x q = z.testBit q)
    (hout_reg : ∀ z z' x q, Reg q → Lout z x q = Lout z' x q)
    (κw : ι → ℂ) (C : BaseCom dim)
    (hpair : ∀ z, z < 2 ^ dim → ∀ x ∈ Sx, ∀ z', z' < 2 ^ dim → ∀ x' ∈ Sx,
      forgetRest dim R (c_eval C (outerOf dim (Lin z x) (Lin z' x'))) =
        forgetRest dim R ((κw x * star (κw x')) • outerOf dim (Lout z x) (Lout z' x')))
    (T : Finset κ) (amp : Nat → κ → ℂ) (lab : Nat → κ → Nat → Bool) (rho : DensityMat dim)
    (I : BrInv W B T amp lab rho)
    (hlab : ∀ m < 2 ^ W.length, ∀ x ∈ T, words (lab m x) ∈ Sx ∧
      ∀ q, q < dim → Lin (bitWord (lab m x) dim) (words (lab m x)) q = lab m x q) :
    BrInv W (R ++ B) T (fun m x ↦ amp m x * κw (words (lab m x)))
      (fun m x ↦ Lout (bitWord (lab m x) dim) (words (lab m x))) (c_eval C rho) := by
  let Adm : (Nat → Bool) → Prop := fun f ↦
    words f ∈ Sx ∧ ∀ q, q < dim → Lin (bitWord f dim) (words f) q = f q
  have hAdm : ∀ f f', (∀ w, w < dim → w ∉ B → f w = f' w) → Adm f → Adm f' := by
    intro f f' hag hf
    refine ⟨words_off B Reg hBreg words hwords f f' hag ▸ hf.1, fun q hq ↦ ?_⟩
    by_cases hqB : q ∈ B
    · exact local_spect Reg words Lin hin_sp f' q hq (hBreg q hqB)
    · rw [← local_off B Reg hBreg words hwords Lin hin_sp hin_reg f f' hag q hq hqB, hf.2 q hq]
      exact hag q hq hqB
  exact HoareLoop3Coherent.stage_plain W B R hW hB hR hWB hWR T amp lab rho I Adm hAdm hlab C
    (fun f ↦ κw (words f)) (fun f ↦ Lout (bitWord f dim) (words f))
    (fun f _ w hw ↦ local_spect Reg words Lout hout_sp f w (hB w hw) (hBreg w hw))
    (fun f _ w hw ↦ local_spect Reg words Lout hout_sp f w (hW w hw) (hWreg w hw))
    (fun f f' _ _ hag w hw hwB ↦
      local_off B Reg hBreg words hwords Lout hout_sp hout_reg f f' hag w hw hwB)
    (fun f f' _ _ hag ↦ congrArg κw (words_off B Reg hBreg words hwords f f' hag))
    (fun f g hf hg ↦ by
      show forgetRest dim (R ++ B) (c_eval C (outerOf dim f g)) =
        forgetRest dim (R ++ B) ((κw (words f) * star (κw (words g))) •
          outerOf dim (Lout (bitWord f dim) (words f)) (Lout (bitWord g dim) (words g)))
      rw [show outerOf dim f g = outerOf dim (Lin (bitWord f dim) (words f))
          (Lin (bitWord g dim) (words g)) from
        HoareUnloop3Coherent.outerOf_congr (dim := dim) _ _ _ _ (fun q hq ↦ (hf.2 q hq).symm)
          (fun q hq ↦ (hg.2 q hq).symm),
        forgetRest_append, forgetRest_append,
        hpair _ (bitWord_lt _ _) _ hf.1 _ (bitWord_lt _ _) _ hg.1])

#verify_clean stage_local

end FormalRV.Audit.Gidney2025.OnePrimeFramed
