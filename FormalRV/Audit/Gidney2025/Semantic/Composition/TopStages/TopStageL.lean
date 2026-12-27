import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Coherent.HoareLoop3CohBranch

/-!
# Branch-invariant stages through positive linear maps

This module states the branch-invariant stages of `HoareLoop3Coherent` through any positive linear map
in place of a lowered command: a stage writing no record (`stage_plainL`) and a stage writing records
(`stage_branchL`). The top of `gidney2025` runs its readout in a frame where the gradient register's
state is a basis label, and its stages there are such maps.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false

namespace FormalRV.Audit.Gidney2025.TopFramed

open scoped BigOperators ComplexOrder Classical
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open ReadoutGraphSupport (Supported)
open HoareLoop3Coherent (BrInv keyL keyBranch keyBranch_marginal lin_stage sum_branches
  branch_of_parts classical_of_pairs keyL_congr keyL_append keyBranch_append branchLin)

section stages
variable {dim : Nat} {ι : Type} (W B R : List Nat) (hW : ∀ w ∈ W, w < dim)
  (hB : ∀ w ∈ B, w < dim) (hR : ∀ w ∈ R, w < dim)
  (hWB : ∀ w ∈ B, ∀ q ∈ W, q ≠ w) (hWR : ∀ w ∈ R, ∀ q ∈ W, q ≠ w)
include hW hB hR hWB hWR

/-- `stage_plain` through a positive linear map -/
theorem stage_plainL (S : Finset ι) (amp : Nat → ι → ℂ) (lab : Nat → ι → Nat → Bool)
    (rho : DensityMat dim) (I : BrInv W B S amp lab rho)
    (Adm : (Nat → Bool) → Prop)
    (hAdm : ∀ f f', (∀ w, w < dim → w ∉ B → f w = f' w) → Adm f → Adm f')
    (hlab : ∀ m < 2 ^ W.length, ∀ x ∈ S, Adm (lab m x))
    (Phi : DensityMat dim →ₗ[ℂ] DensityMat dim)
    (hpsd : ∀ X : DensityMat dim, X.PosSemidef → (Phi X).PosSemidef)
    (φ : (Nat → Bool) → ℂ) (π : (Nat → Bool) → Nat → Bool)
    (hkeep : ∀ f, Adm f → ∀ w ∈ B, π f w = f w)
    (hkeepW : ∀ f, Adm f → ∀ w ∈ W, π f w = f w)
    (hpi : ∀ f f', Adm f → Adm f' → (∀ w, w < dim → w ∉ B → f w = f' w) →
      ∀ w, w < dim → w ∉ B → π f w = π f' w)
    (hφ : ∀ f f', Adm f → Adm f' → (∀ w, w < dim → w ∉ B → f w = f' w) → φ f = φ f')
    (rows : ∀ f g, Adm f → Adm g →
      forgetRest dim (R ++ B) (Phi (outerOf dim f g)) =
        forgetRest dim (R ++ B) ((φ f * star (φ g)) • outerOf dim (π f) (π g))) :
    BrInv W (R ++ B) S (fun m x ↦ amp m x * φ (lab m x)) (fun m x ↦ π (lab m x))
      (Phi rho) := by
  have hRB : ∀ w ∈ R ++ B, w < dim := by
    intro w hw
    rcases List.mem_append.mp hw with h | h
    · exact hR w h
    · exact hB w h
  have hdis : ∀ w ∈ R ++ B, ∀ q ∈ W, q ≠ w := by
    intro w hw q hq
    rcases List.mem_append.mp hw with h | h
    · exact hWR w h q hq
    · exact hWB w h q hq
  set sig : Nat → DensityMat dim := fun m ↦ keyBranch dim W m rho with hsig
  have hpos (m : Nat) : (sig m).PosSemidef := I.pos.mul_mul_conjTranspose_same _
  have hsup (m : Nat) (hm : m < 2 ^ W.length) : Supported Adm (sig m) :=
    HoareUnloop3Coherent.supported_of_family_off B hB Adm hAdm (sig m) (hpos m) S (amp m)
      (lab m) (I.br m hm) (hlab m hm)
  have st (m : Nat) (hm : m < 2 ^ W.length) :=
    lin_stage B R hB hR Adm hAdm Phi φ π hkeep hpi hφ rows (sig m) (hsup m hm) S
      (amp m) (lab m) (hlab m hm) (I.br m hm)
  have hkeyO (m : Nat) (hm : m < 2 ^ W.length) (x : ι) (hx : x ∈ S) :
      keyL W (π (lab m x)) = m := by
    rw [keyL_congr W _ _ (fun q hq ↦ hkeepW _ (hlab m hm x hx) q hq)]
    exact I.key m hm x hx
  have hY (m : Nat) (hm : m < 2 ^ W.length) (m'' : Nat) (hm'' : m'' < 2 ^ W.length) :
      keyBranch dim W m'' (Phi (sig m)) = if m'' = m then Phi (sig m) else 0 :=
    keyBranch_marginal W (R ++ B) hW hRB hdis _ (hpsd _ (hpos m)) S _ _ m
      (st m hm) (fun x hx ↦ hkeyO m hm x hx) m'' hm''
  have hsum : Phi rho = ∑ m : Fin (2 ^ W.length), Phi (sig m.val) := by
    conv_lhs => rw [sum_branches W rho I.cl]
    rw [map_sum]
  have hbr (m'' : Nat) (hm'' : m'' < 2 ^ W.length) :
      keyBranch dim W m'' (Phi rho) = Phi (sig m'') := by
    rw [hsum]
    exact branch_of_parts W B R hW hB hR hWB hWR (fun m ↦ Phi (sig m)) hY m'' hm''
  refine ⟨hpsd _ I.pos, ?_, ?_, ?_⟩
  · show Phi rho = ∑ m : Fin (2 ^ W.length), keyBranch dim W m.val (Phi rho)
    rw [hsum]
    refine Finset.sum_congr rfl (fun m _ ↦ ?_)
    rw [← hsum, hbr m.val m.isLt]
  · intro m hm
    rw [hbr m hm]
    exact st m hm
  · intro m hm x hx
    exact hkeyO m hm x hx

end stages

section branching
variable {dim : Nat} {ι : Type} (W B R N : List Nat) (hW : ∀ w ∈ W, w < dim)
  (hB : ∀ w ∈ B, w < dim) (hR : ∀ w ∈ R, w < dim) (hN : ∀ w ∈ N, w < dim)
  (hWB : ∀ w ∈ B, ∀ q ∈ W, q ≠ w) (hWR : ∀ w ∈ R, ∀ q ∈ W, q ≠ w)
  (hNB : ∀ w ∈ B, ∀ q ∈ N, q ≠ w) (hNR : ∀ w ∈ R, ∀ q ∈ N, q ≠ w)
include hW hB hR hN hWB hWR hNB hNR

/-- `stage_branch` through a positive linear map -/
theorem stage_branchL (S : Finset ι) (amp : Nat → ι → ℂ) (lab : Nat → ι → Nat → Bool)
    (rho : DensityMat dim) (I : BrInv W B S amp lab rho)
    (Adm : (Nat → Bool) → Prop)
    (hAdm : ∀ f f', (∀ w, w < dim → w ∉ B → f w = f' w) → Adm f → Adm f')
    (hlab : ∀ m < 2 ^ W.length, ∀ x ∈ S, Adm (lab m x))
    (Phi : DensityMat dim →ₗ[ℂ] DensityMat dim)
    (hpsd : ∀ X : DensityMat dim, X.PosSemidef → (Phi X).PosSemidef)
    (φ : Nat → (Nat → Bool) → ℂ) (π : Nat → (Nat → Bool) → Nat → Bool)
    (hkeep : ∀ k, ∀ f, Adm f → ∀ w ∈ B, π k f w = f w)
    (hkeepW : ∀ k, ∀ f, Adm f → ∀ w ∈ W, π k f w = f w)
    (hkeyN : ∀ k < 2 ^ N.length, ∀ f, Adm f → keyL N (π k f) = k)
    (hpi : ∀ k, ∀ f f', Adm f → Adm f' → (∀ w, w < dim → w ∉ B → f w = f' w) →
      ∀ w, w < dim → w ∉ B → π k f w = π k f' w)
    (hφ : ∀ k, ∀ f f', Adm f → Adm f' → (∀ w, w < dim → w ∉ B → f w = f' w) →
      φ k f = φ k f')
    (hcl : ∀ f g, Adm f → Adm g → ClassicalOnWires dim N (Phi (outerOf dim f g)))
    (rows : ∀ k < 2 ^ N.length, ∀ f g, Adm f → Adm g →
      forgetRest dim (R ++ B) (keyBranch dim N k (Phi (outerOf dim f g))) =
        forgetRest dim (R ++ B) ((φ k f * star (φ k g)) • outerOf dim (π k f) (π k g))) :
    BrInv (W ++ N) (R ++ B) S
      (fun M x ↦ amp (M % 2 ^ W.length) x *
        φ (M / 2 ^ W.length) (lab (M % 2 ^ W.length) x))
      (fun M x ↦ π (M / 2 ^ W.length) (lab (M % 2 ^ W.length) x)) (Phi rho) := by
  have hRB : ∀ w ∈ R ++ B, w < dim := by
    intro w hw
    rcases List.mem_append.mp hw with h | h
    · exact hR w h
    · exact hB w h
  have hdisW : ∀ w ∈ R ++ B, ∀ q ∈ W, q ≠ w := by
    intro w hw q hq
    rcases List.mem_append.mp hw with h | h
    · exact hWR w h q hq
    · exact hWB w h q hq
  set sig : Nat → DensityMat dim := fun m ↦ keyBranch dim W m rho with hsig
  have hpos (m : Nat) : (sig m).PosSemidef := I.pos.mul_mul_conjTranspose_same _
  have hsup (m : Nat) (hm : m < 2 ^ W.length) : Supported Adm (sig m) :=
    HoareUnloop3Coherent.supported_of_family_off B hB Adm hAdm (sig m) (hpos m) S (amp m)
      (lab m) (I.br m hm) (hlab m hm)
  set Y : Nat → Nat → DensityMat dim := fun m k ↦ keyBranch dim N k (Phi (sig m))
    with hYd
  have st (m : Nat) (hm : m < 2 ^ W.length) (k : Nat) (hk : k < 2 ^ N.length) :=
    lin_stage B R hB hR Adm hAdm ((branchLin dim N k).comp Phi) (φ k) (π k)
      (hkeep k) (hpi k) (hφ k) (rows k hk) (sig m) (hsup m hm) S (amp m) (lab m) (hlab m hm)
      (I.br m hm)
  have hYpos (m k : Nat) : (Y m k).PosSemidef :=
    (hpsd _ (hpos m)).mul_mul_conjTranspose_same _
  have hkW (m : Nat) (hm : m < 2 ^ W.length) (k : Nat) (x : ι) (hx : x ∈ S) :
      keyL W (π k (lab m x)) = m := by
    rw [keyL_congr W _ _ (fun q hq ↦ hkeepW k _ (hlab m hm x hx) q hq)]
    exact I.key m hm x hx
  have hYW (m : Nat) (hm : m < 2 ^ W.length) (k : Nat) (hk : k < 2 ^ N.length) (n : Nat)
      (hn : n < 2 ^ W.length) : keyBranch dim W n (Y m k) = if n = m then Y m k else 0 :=
    keyBranch_marginal W (R ++ B) hW hRB hdisW _ (hYpos m k) S _ _ m (st m hm k hk)
      (fun x hx ↦ hkW m hm k x hx) n hn
  have hCN (m : Nat) (hm : m < 2 ^ W.length) :
      Phi (sig m) = ∑ k : Fin (2 ^ N.length), Y m k.val :=
    classical_of_pairs N Adm Phi hcl (sig m) (hsup m hm)
  have hCW (m : Nat) (hm : m < 2 ^ W.length) (n : Nat) (hn : n < 2 ^ W.length) :
      keyBranch dim W n (Phi (sig m)) = if n = m then Phi (sig m) else 0 := by
    rw [hCN m hm]
    change branchLin dim W n (∑ k : Fin (2 ^ N.length), Y m k.val) = _
    rw [map_sum]
    change ∑ k : Fin (2 ^ N.length), keyBranch dim W n (Y m k.val) = _
    by_cases h : n = m
    · rw [ite_eq_left h]
      refine Finset.sum_congr rfl (fun k _ ↦ ?_)
      rw [hYW m hm k.val k.isLt n hn, ite_eq_left h]
    · rw [ite_eq_right h]
      refine Finset.sum_eq_zero (fun k _ ↦ ?_)
      rw [hYW m hm k.val k.isLt n hn, ite_eq_right h]
  have hsum : Phi rho = ∑ m : Fin (2 ^ W.length), Phi (sig m.val) := by
    conv_lhs => rw [sum_branches W rho I.cl]
    rw [map_sum]
  have hbr (n : Nat) (hn : n < 2 ^ W.length) :
      keyBranch dim W n (Phi rho) = Phi (sig n) := by
    rw [hsum]
    exact branch_of_parts W B R hW hB hR hWB hWR (fun m ↦ Phi (sig m))
      (fun m hm n' hn' ↦ hCW m hm n' hn') n hn
  have hlen : (W ++ N).length = W.length + N.length := List.length_append
  have hMlo (M : Nat) : M % 2 ^ W.length < 2 ^ W.length := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hMhi (M : Nat) (hM : M < 2 ^ (W ++ N).length) : M / 2 ^ W.length < 2 ^ N.length := by
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
    rw [hlen, pow_add] at hM
    rwa [Nat.mul_comm]
  refine ⟨hpsd _ I.pos, ?_, ?_, ?_⟩
  · apply RecordPackedSelection.classical_append dim W N hW hN
    · show Phi rho = ∑ m : Fin (2 ^ W.length), keyBranch dim W m.val (Phi rho)
      rw [hsum]
      refine Finset.sum_congr rfl (fun m _ ↦ ?_)
      rw [← hsum, hbr m.val m.isLt]
    · rw [hsum]
      apply RecordPackedSequence.classical_sum
      intro m
      exact classical_of_pairs N Adm Phi hcl (sig m.val) (hsup m.val m.isLt)
  · intro M hM
    rw [keyBranch_append W N hW hN, hbr _ (hMlo M)]
    exact st _ (hMlo M) _ (hMhi M hM)
  · intro M hM x hx
    rw [keyL_append, hkW _ (hMlo M) _ x hx, hkeyN _ (hMhi M hM) _ (hlab _ (hMlo M) x hx)]
    exact Nat.mod_add_div M (2 ^ W.length)

end branching

#verify_clean stage_plainL
#verify_clean stage_branchL

end FormalRV.Audit.Gidney2025.TopFramed
