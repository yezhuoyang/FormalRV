import FormalRV.QParamSpecPPM.Semantics.CleanLowering
import FormalRV.Descent.ApproxError

/-!
# Approximate lowering on clean inputs

This extends `CleanLowering` using the existing `BaseCom`, `c_eval`, cleanliness predicate,
and resource-junk maps. The matrix norm is the L2 operator norm. Channel amplification is
always an explicit hypothesis: quantum channels are not presumed contractive in this norm.
The loop rule composes local gadgets without expanding their measurement branches.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpecPPM.Junk

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open Matrix
open scoped Matrix.Norms.L2Operator

/-- The actual compiled channel approximates the source channel up to resource junk, on
the same clean-input domain used by `LowersUpToJunkOn`. The bound scales with the input norm. -/
def ApproxLowersUpToJunkOn {dim : Nat} (W : List Nat) (Cp Cs : BaseCom dim)
    (J : DensityMat dim → DensityMat dim) (ε : ℝ) : Prop :=
  ∀ ρ, CleanOn dim W ρ → ‖c_eval Cp ρ - J (c_eval Cs ρ)‖ ≤ ε * ‖ρ‖

/-- Approximate version of the existing local gate capsule. -/
def ApproxEncapsulatesGateOn {dim : Nat} (W : List Nat) (Cp : BaseCom dim)
    (U : BaseUCom dim) (J : DensityMat dim → DensityMat dim) (ε : ℝ) : Prop :=
  ApproxLowersUpToJunkOn W Cp (Com.embedU U) J ε

/-- Every proved exact clean-input capsule supplies a zero-error approximate capsule. -/
theorem approxLowersUpToJunkOn_of_exact {dim : Nat} {W : List Nat}
    {Cp Cs : BaseCom dim} {J : DensityMat dim → DensityMat dim}
    (h : LowersUpToJunkOn W Cp Cs J) : ApproxLowersUpToJunkOn W Cp Cs J 0 := by
  intro ρ hρ
  simp [h ρ hρ]

/-- Zero approximation error is exactly the pre-existing clean-input lowering relation. -/
theorem approxLowersUpToJunkOn_zero_iff {dim : Nat} {W : List Nat}
    {Cp Cs : BaseCom dim} {J : DensityMat dim → DensityMat dim} :
    ApproxLowersUpToJunkOn W Cp Cs J 0 ↔ LowersUpToJunkOn W Cp Cs J := by
  constructor
  · intro h ρ hρ
    have hzero : ‖c_eval Cp ρ - J (c_eval Cs ρ)‖ ≤ 0 := by simpa using! h ρ hρ
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hzero (norm_nonneg _)))
  · exact approxLowersUpToJunkOn_of_exact

/-- Enlarging the set of initially clean wires preserves a local approximation proof. -/
theorem approxLowersUpToJunkOn_mono {dim : Nat} {W W' : List Nat}
    (hsub : ∀ w ∈ W', w ∈ W) {Cp Cs : BaseCom dim}
    {J : DensityMat dim → DensityMat dim} {ε : ℝ}
    (h : ApproxLowersUpToJunkOn W' Cp Cs J ε) : ApproxLowersUpToJunkOn W Cp Cs J ε :=
  fun ρ hρ => h ρ (cleanOn_mono hsub hρ)

/-- Compose actual `BaseCom` lowerings with explicit channel amplification. The cleanliness
and junk-transparency assumptions are those of `lowersUpToJunkOn_useq`. `K₁` bounds the
compiled prefix on its clean inputs; `L₂` bounds the second ideal-with-junk channel. -/
theorem approxLowersUpToJunkOn_useq {dim : Nat} {W W₁ W₂ : List Nat}
    {Cp₁ Cp₂ Cs₁ Cs₂ : BaseCom dim} {J₁ J₂ : DensityMat dim → DensityMat dim}
    {ε₁ ε₂ K₁ L₂ : ℝ}
    (h₁ : ApproxLowersUpToJunkOn W₁ Cp₁ Cs₁ J₁ ε₁)
    (h₂ : ApproxLowersUpToJunkOn W₂ Cp₂ Cs₂ J₂ ε₂)
    (hcomm : JunkCommutesWith J₁ Cs₂)
    (hW₁ : ∀ ρ, CleanOn dim W ρ → CleanOn dim W₁ ρ)
    (hpres : ∀ ρ, CleanOn dim W ρ → CleanOn dim W₂ (c_eval Cp₁ ρ))
    (hε₂ : 0 ≤ ε₂) (hL₂ : 0 ≤ L₂)
    (hbound : ∀ ρ, CleanOn dim W ρ → ‖c_eval Cp₁ ρ‖ ≤ K₁ * ‖ρ‖)
    (hlip : ∀ σ τ, ‖J₂ (c_eval Cs₂ σ) - J₂ (c_eval Cs₂ τ)‖ ≤ L₂ * ‖σ - τ‖) :
    ApproxLowersUpToJunkOn W (Com.useq Cp₁ Cp₂) (Com.useq Cs₁ Cs₂)
      (J₂ ∘ J₁) (L₂ * ε₁ + ε₂ * K₁) := by
  intro ρ hρ
  change ‖c_eval Cp₂ (c_eval Cp₁ ρ) - J₂ (J₁ (c_eval Cs₂ (c_eval Cs₁ ρ)))‖ ≤ _
  rw [← hcomm (c_eval Cs₁ ρ)]
  calc
    _ ≤ ‖c_eval Cp₂ (c_eval Cp₁ ρ) - J₂ (c_eval Cs₂ (c_eval Cp₁ ρ))‖ +
        ‖J₂ (c_eval Cs₂ (c_eval Cp₁ ρ)) - J₂ (c_eval Cs₂ (J₁ (c_eval Cs₁ ρ)))‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ε₂ * ‖c_eval Cp₁ ρ‖ + L₂ * ‖c_eval Cp₁ ρ - J₁ (c_eval Cs₁ ρ)‖ :=
      add_le_add (h₂ _ (hpres ρ hρ)) (hlip _ _)
    _ ≤ ε₂ * (K₁ * ‖ρ‖) + L₂ * (ε₁ * ‖ρ‖) :=
      add_le_add (mul_le_mul_of_nonneg_left (hbound ρ hρ) hε₂)
        (mul_le_mul_of_nonneg_left (h₁ ρ (hW₁ ρ hρ)) hL₂)
    _ = (L₂ * ε₁ + ε₂ * K₁) * ‖ρ‖ := by ring

/-- The gate-capsule version of the approximate sequence rule. -/
theorem approxEncapsulatesGateOn_seq {dim : Nat} {W W₁ W₂ : List Nat}
    {Cp₁ Cp₂ : BaseCom dim} {U₁ U₂ : BaseUCom dim}
    {J₁ J₂ : DensityMat dim → DensityMat dim} {ε₁ ε₂ K₁ L₂ : ℝ}
    (h₁ : ApproxEncapsulatesGateOn W₁ Cp₁ U₁ J₁ ε₁)
    (h₂ : ApproxEncapsulatesGateOn W₂ Cp₂ U₂ J₂ ε₂)
    (hcomm : JunkCommutesWith J₁ (Com.embedU U₂))
    (hW₁ : ∀ ρ, CleanOn dim W ρ → CleanOn dim W₁ ρ)
    (hpres : ∀ ρ, CleanOn dim W ρ → CleanOn dim W₂ (c_eval Cp₁ ρ))
    (hε₂ : 0 ≤ ε₂) (hL₂ : 0 ≤ L₂)
    (hbound : ∀ ρ, CleanOn dim W ρ → ‖c_eval Cp₁ ρ‖ ≤ K₁ * ‖ρ‖)
    (hlip : ∀ σ τ,
      ‖J₂ (c_eval (Com.embedU U₂) σ) - J₂ (c_eval (Com.embedU U₂) τ)‖ ≤ L₂ * ‖σ - τ‖) :
    ApproxEncapsulatesGateOn W (Com.useq Cp₁ Cp₂) (UCom.seq U₁ U₂)
      (J₂ ∘ J₁) (L₂ * ε₁ + ε₂ * K₁) := by
  intro ρ hρ
  rw [c_eval_embedU_seq U₁ U₂ ρ]
  exact approxLowersUpToJunkOn_useq h₁ h₂ hcomm hW₁ hpres hε₂ hL₂ hbound hlip ρ hρ

/-- Error of a finite loop with local errors `ε`, ideal-with-junk amplification `L`, and
compiled amplification `K`; `e` and `M` describe the prefix already executed. -/
def errorFoldL (ε L K : Nat → ℝ) : List Nat → ℝ → ℝ → ℝ
  | [], e, _ => e
  | k :: ks, e, M => errorFoldL ε L K ks (L k * e + ε k * M) (K k * M)

/-- The accumulated numeric bound is nonnegative when its local budgets are nonnegative. -/
theorem errorFoldL_nonneg (ε L K : Nat → ℝ) (l : List Nat)
    (hε : ∀ k ∈ l, 0 ≤ ε k) (hL : ∀ k ∈ l, 0 ≤ L k)
    (hK : ∀ k ∈ l, 0 ≤ K k) {e M : ℝ} (he : 0 ≤ e) (hM : 0 ≤ M) :
    0 ≤ errorFoldL ε L K l e M := by
  induction l generalizing e M with
  | nil => exact he
  | cons k ks ih =>
      exact ih (fun j hj => hε j (List.mem_cons_of_mem k hj))
        (fun j hj => hL j (List.mem_cons_of_mem k hj))
        (fun j hj => hK j (List.mem_cons_of_mem k hj))
        (add_nonneg (mul_nonneg (hL k List.mem_cons_self) he)
          (mul_nonneg (hε k List.mem_cons_self) hM))
        (mul_nonneg (hK k List.mem_cons_self) hM)

/-- Approximate counterpart of `lowersUpToJunkOn_foldl`, retaining its seed, per-step clean
wire sets, freshness transport, and junk commutation. Only local error and amplification
bounds are new. Repeated parametric instances are handled by the same finite index list. -/
theorem approxLowersUpToJunkOn_foldl {dim : Nat} (F S : Nat → BaseCom dim)
    (Jf : Nat → DensityMat dim → DensityMat dim) (W : Nat → List Nat)
    (ε L K : Nat → ℝ) :
    ∀ (l : List Nat), l.Nodup →
      (∀ k ∈ l, ApproxLowersUpToJunkOn (W k) (F k) (S k) (Jf k) (ε k)) →
      (∀ k ∈ l, ∀ j ∈ l, JunkCommutesWith (Jf k) (S j)) →
      (∀ k ∈ l, ∀ j ∈ l, j ≠ k → ∀ ρ, CleanOn dim (W k) ρ → CleanOn dim (W j) ρ →
        CleanOn dim (W j) (c_eval (F k) ρ)) →
      (∀ k ∈ l, 0 ≤ ε k) → (∀ k ∈ l, 0 ≤ L k) → (∀ k ∈ l, 0 ≤ K k) →
      (∀ k ∈ l, ∀ ρ, CleanOn dim (W k) ρ → ‖c_eval (F k) ρ‖ ≤ K k * ‖ρ‖) →
      (∀ k ∈ l, ∀ σ τ,
        ‖Jf k (c_eval (S k) σ) - Jf k (c_eval (S k) τ)‖ ≤ L k * ‖σ - τ‖) →
      ∀ (A B : BaseCom dim) (J0 : DensityMat dim → DensityMat dim) (Wl : List Nat)
        (e M : ℝ), ApproxLowersUpToJunkOn Wl A B J0 e →
        (∀ j ∈ l, JunkCommutesWith J0 (S j)) →
        (∀ j ∈ l, ∀ ρ, CleanOn dim Wl ρ → CleanOn dim (W j) (c_eval A ρ)) →
        (∀ ρ, CleanOn dim Wl ρ → ‖c_eval A ρ‖ ≤ M * ‖ρ‖) →
        ApproxLowersUpToJunkOn Wl (l.foldl (fun acc k => Com.useq acc (F k)) A)
          (l.foldl (fun acc k => Com.useq acc (S k)) B) (junkFoldL Jf l J0)
          (errorFoldL ε L K l e M) := by
  intro l
  induction l with
  | nil => intro _ _ _ _ _ _ _ _ _ A B J0 Wl e M hA _ _ _; exact hA
  | cons k ks ih =>
      intro hnd hleaf htr hpres hε hL hK hnorm hlip A B J0 Wl e M hA hJ0 hdeliver hAamp
      have hnd' : ks.Nodup := (List.nodup_cons.mp hnd).2
      have hk : k ∉ ks := (List.nodup_cons.mp hnd).1
      refine ih hnd' (fun j hj => hleaf j (by simp [hj]))
        (fun a ha b hb => htr a (by simp [ha]) b (by simp [hb]))
        (fun a ha b hb hab => hpres a (by simp [ha]) b (by simp [hb]) hab)
        (fun j hj => hε j (by simp [hj])) (fun j hj => hL j (by simp [hj]))
        (fun j hj => hK j (by simp [hj])) (fun j hj => hnorm j (by simp [hj]))
        (fun j hj => hlip j (by simp [hj]))
        (Com.useq A (F k)) (Com.useq B (S k)) (Jf k ∘ J0) Wl
        (L k * e + ε k * M) (K k * M) ?_ ?_ ?_ ?_
      · exact approxLowersUpToJunkOn_useq hA (hleaf k (by simp)) (hJ0 k (by simp))
          (fun _ h => h) (hdeliver k (by simp)) (hε k (by simp)) (hL k (by simp))
          hAamp (hlip k (by simp))
      · exact fun j hj => junkCommutesWith_comp (hJ0 j (by simp [hj]))
          (htr k (by simp) j (by simp [hj]))
      · intro j hj ρ hρ
        have hjk : j ≠ k := fun h => hk (h ▸ hj)
        exact hpres k (by simp) j (by simp [hj]) hjk _
          (hdeliver k (by simp) ρ hρ) (hdeliver j (by simp [hj]) ρ hρ)
      · intro ρ hρ
        change ‖c_eval (F k) (c_eval A ρ)‖ ≤ _
        calc
          _ ≤ K k * ‖c_eval A ρ‖ := hnorm k (by simp) _ (hdeliver k (by simp) ρ hρ)
          _ ≤ K k * (M * ‖ρ‖) :=
            mul_le_mul_of_nonneg_left (hAamp ρ hρ) (hK k (by simp))
          _ = (K k * M) * ‖ρ‖ := (mul_assoc _ _ _).symm

/-- For explicitly nonamplifying maps and a norm-at-most-one prefix, errors add. -/
theorem errorFoldL_one (ε : Nat → ℝ) (l : List Nat) (e : ℝ) :
    errorFoldL ε (fun _ => 1) (fun _ => 1) l e 1 = e + (l.map ε).sum := by
  induction l generalizing e with
  | nil => simp [errorFoldL]
  | cons k ks ih =>
      simp only [errorFoldL, one_mul, mul_one, List.map_cons, List.sum_cons]
      rw [ih, add_assoc]

/-- The additive specialization requires actual proofs that the compiled maps and the
ideal-with-junk maps do not amplify this norm. It is not an implicit channel assumption. -/
theorem approxLowersUpToJunkOn_foldl_additive {dim : Nat} (F S : Nat → BaseCom dim)
    (Jf : Nat → DensityMat dim → DensityMat dim) (W : Nat → List Nat) (ε : Nat → ℝ)
    (l : List Nat) (hnd : l.Nodup)
    (hleaf : ∀ k ∈ l, ApproxLowersUpToJunkOn (W k) (F k) (S k) (Jf k) (ε k))
    (htr : ∀ k ∈ l, ∀ j ∈ l, JunkCommutesWith (Jf k) (S j))
    (hpres : ∀ k ∈ l, ∀ j ∈ l, j ≠ k → ∀ ρ, CleanOn dim (W k) ρ →
      CleanOn dim (W j) ρ → CleanOn dim (W j) (c_eval (F k) ρ))
    (hε : ∀ k ∈ l, 0 ≤ ε k)
    (hnorm : ∀ k ∈ l, ∀ ρ, CleanOn dim (W k) ρ → ‖c_eval (F k) ρ‖ ≤ ‖ρ‖)
    (hlip : ∀ k ∈ l, ∀ σ τ,
      ‖Jf k (c_eval (S k) σ) - Jf k (c_eval (S k) τ)‖ ≤ ‖σ - τ‖)
    (A B : BaseCom dim) (J0 : DensityMat dim → DensityMat dim) (Wl : List Nat) (e : ℝ)
    (hA : ApproxLowersUpToJunkOn Wl A B J0 e)
    (hJ0 : ∀ j ∈ l, JunkCommutesWith J0 (S j))
    (hdeliver : ∀ j ∈ l, ∀ ρ, CleanOn dim Wl ρ → CleanOn dim (W j) (c_eval A ρ))
    (hAamp : ∀ ρ, CleanOn dim Wl ρ → ‖c_eval A ρ‖ ≤ ‖ρ‖) :
    ApproxLowersUpToJunkOn Wl (l.foldl (fun acc k => Com.useq acc (F k)) A)
      (l.foldl (fun acc k => Com.useq acc (S k)) B) (junkFoldL Jf l J0)
      (e + (l.map ε).sum) := by
  rw [← errorFoldL_one ε l e]
  exact approxLowersUpToJunkOn_foldl F S Jf W ε (fun _ => 1) (fun _ => 1) l hnd
    hleaf htr hpres hε (fun _ _ => zero_le_one) (fun _ _ => zero_le_one)
    (by simpa only [one_mul] using! hnorm) (by simpa only [one_mul] using! hlip)
    A B J0 Wl e 1 hA hJ0 hdeliver (by simpa only [one_mul] using! hAamp)

/-- A matrix approximation controls its induced density evolution with both matrix norm
factors visible. This is the bridge from the existing unitary-product error lemmas. -/
theorem norm_conjugation_sub_le {dim : Nat} (U V ρ : DensityMat dim) {δ : ℝ}
    (hδ : ‖U - V‖ ≤ δ) :
    ‖U * ρ * Uᴴ - V * ρ * Vᴴ‖ ≤ (δ * (‖U‖ + ‖V‖)) * ‖ρ‖ := by
  have hsplit : U * ρ * Uᴴ - V * ρ * Vᴴ =
      (U - V) * ρ * Uᴴ + V * ρ * (Uᴴ - Vᴴ) := by noncomm_ring
  calc
    _ = ‖(U - V) * ρ * Uᴴ + V * ρ * (Uᴴ - Vᴴ)‖ := by rw [hsplit]
    _ ≤ ‖(U - V) * ρ * Uᴴ‖ + ‖V * ρ * (Uᴴ - Vᴴ)‖ := norm_add_le _ _
    _ ≤ (‖U - V‖ * ‖ρ‖) * ‖Uᴴ‖ + (‖V‖ * ‖ρ‖) * ‖Uᴴ - Vᴴ‖ :=
      add_le_add ((norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)))
        ((norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)))
    _ = (‖U - V‖ * (‖U‖ + ‖V‖)) * ‖ρ‖ := by
      rw [← Matrix.conjTranspose_sub, Matrix.l2_opNorm_conjTranspose,
        Matrix.l2_opNorm_conjTranspose]
      ring
    _ ≤ (δ * (‖U‖ + ‖V‖)) * ‖ρ‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hδ (add_nonneg (norm_nonneg _) (norm_nonneg _)))
        (norm_nonneg _)

/-- Reuse an exact local capsule for an implemented unitary and an independently proved
unitary approximation. Only its already-discharged local junk can amplify the error. -/
theorem approxEncapsulatesGateOn_of_unitary_error {dim : Nat} {W : List Nat}
    {Cp : BaseCom dim} {U V : BaseUCom dim} {J : DensityMat dim → DensityMat dim}
    {δ L : ℝ} (hcap : EncapsulatesGateOn W Cp U J)
    (hδ : ‖uc_eval U - uc_eval V‖ ≤ δ) (hL : 0 ≤ L)
    (hJ : ∀ σ τ, ‖J σ - J τ‖ ≤ L * ‖σ - τ‖) :
    ApproxEncapsulatesGateOn W Cp V J
      (L * (δ * (‖uc_eval U‖ + ‖uc_eval V‖))) := by
  intro ρ hρ
  rw [hcap ρ hρ]
  calc
    _ ≤ L * ‖c_eval (Com.embedU U) ρ - c_eval (Com.embedU V) ρ‖ := hJ _ _
    _ ≤ L * ((δ * (‖uc_eval U‖ + ‖uc_eval V‖)) * ‖ρ‖) :=
      mul_le_mul_of_nonneg_left (norm_conjugation_sub_le _ _ ρ hδ) hL
    _ = _ := (mul_assoc _ _ _).symm

/-- Existing product-level gate-replacement bounds feed a real compiled capsule directly.
`hU` and `hV` pin the actual implemented and ideal unitary matrices to those products. -/
theorem approxEncapsulatesGateOn_of_product_error {dim : Nat} {W : List Nat}
    {Cp : BaseCom dim} {U V : BaseUCom dim} {J : DensityMat dim → DensityMat dim}
    (Us Vs : List (DensityMat dim)) {δ L : ℝ}
    (hcap : EncapsulatesGateOn W Cp U J)
    (hU : uc_eval U = Us.prod) (hV : uc_eval V = Vs.prod)
    (hone : ‖(1 : DensityMat dim)‖ ≤ 1) (hlen : Us.length = Vs.length)
    (hUs : ∀ M ∈ Us, ‖M‖ ≤ 1) (hVs : ∀ M ∈ Vs, ‖M‖ ≤ 1)
    (hsum : ((Us.zip Vs).map (fun p => ‖p.1 - p.2‖)).sum ≤ δ)
    (hL : 0 ≤ L) (hJ : ∀ σ τ, ‖J σ - J τ‖ ≤ L * ‖σ - τ‖) :
    ApproxEncapsulatesGateOn W Cp V J
      (L * (δ * (‖uc_eval U‖ + ‖uc_eval V‖))) := by
  apply approxEncapsulatesGateOn_of_unitary_error hcap _ hL hJ
  rw [hU, hV]
  exact FormalRV.Descent.Approx.prod_dist_le_of_bound hone Us Vs δ hlen hUs hVs hsum

end FormalRV.QParamSpecPPM.Junk
