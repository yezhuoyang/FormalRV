/-
  FormalRV.Shor.ShiftBaseCom — the wire-shift of a physical `BaseCom` circuit and the KRON
  TRANSPORT THEOREM: shifting every wire of a base-0 physical circuit by `+m` makes its
  density-matrix channel act as `identity ⊗ (original channel)` on the split
  `Fin (2^(m+dim)) ≃ Fin (2^m) × Fin (2^dim)` (wires `[0,m)` = LEFT/high factor, matching
  `kron_vec` / `f_to_vec_kron_split`).  This is the reusable simulation theorem that lets every
  base-0 physical circuit run at any offset.

  Contents:
  • `kronSq A B` — the canonical `Square a → Square b → Square (a+b)` Kronecker product,
    reindexed along `kronEquiv` (the SAME index-combine convention `j·2^b + k` as `kron_vec`),
    with its algebra (`kronSq_mul`, `kronSq_conjTranspose`, `kronSq_add_right`, `kronSq_one`)
    and its vector action `kronSq_mul_kron_vec : kronSq A B * kron_vec ψ φ = kron_vec (A ψ) (B φ)`.
  • ★ `pad_u_shift` — the load-bearing pad shift: `pad_u (m+dim) (m+n) M = kronSq 1 (pad_u dim n M)`
    (proved ENTRYWISE via an explicit `pad_u` entry formula), plus the hypothesis-FREE version
    `pad_u_shift'` (ill-typed case: both sides are 0), `proj_shift`, and `pad_ctrl_shift`.
  • `shiftUCom` / `uc_eval_shiftUCom` — the `+m` relabel of a unitary circuit and its semantics
    (hypothesis-free: ill-typed gates give 0 on both sides).
  • `shiftCom` / `c_eval_shiftCom_kron` — THE TRANSPORT: for arbitrary Squares (no density
    positivity needed) `c_eval (shiftCom m C) (kronSq ρL ρH) = kronSq ρL (c_eval C ρH)`.
  • `c_eval_shiftCom_outer` — the basis-outer-product corollary the routed stage consumes.

  No `sorry`, no `native_decide`, no axioms beyond the prelude (`#verify_clean`).
-/
import FormalRV.Core.QuantumLib
import FormalRV.Core.DensitySem
import FormalRV.Core.ShiftBaseComCore
import FormalRV.Verifier

namespace FormalRV.Shor.ShiftBaseCom

open FormalRV.Framework
open Matrix Complex
open scoped Kronecker

/-! ## §1. `kronSq` — the canonical Square-kron at the wire split -/

/-- Kronecker product of two `Square` matrices, reindexed to `Square (a+b)` along the SAME
    index-combine convention as `kron_vec` / `kronEquiv` (`combine j k = j·2^b + k`, i.e. the
    first `a` wires are the HIGH bits). -/
noncomputable def kronSq {a b : Nat} (A : Square a) (B : Square b) : Square (a + b) :=
  Matrix.reindex (kronEquiv a b) (kronEquiv a b) (A ⊗ₖ B)

/-- Entry formula: `kronSq A B i j = A (high i) (high j) * B (low i) (low j)`. -/
theorem kronSq_apply {a b : Nat} (A : Square a) (B : Square b) (i j : Fin (2^(a+b))) :
    kronSq A B i j
      = A (kron_vec_high i) (kron_vec_high j) * B (kron_vec_low i) (kron_vec_low j) := rfl

/-- `kronSq` respects matrix multiplication: `(A ⊗ B)(C ⊗ D) = (AC) ⊗ (BD)`. -/
theorem kronSq_mul {a b : Nat} (A C : Square a) (B D : Square b) :
    kronSq A B * kronSq C D = kronSq (A * C) (B * D) := by
  simp only [kronSq, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
  congr 1
  rw [← Matrix.mul_kronecker_mul]

/-- `kronSq` respects conjugate transpose. -/
theorem kronSq_conjTranspose {a b : Nat} (A : Square a) (B : Square b) :
    (kronSq A B)ᴴ = kronSq Aᴴ Bᴴ := by
  ext i j
  simp only [Matrix.conjTranspose_apply, kronSq_apply, star_mul']

/-- `kronSq` distributes over addition in the right factor (needed for the meas-branch sum). -/
theorem kronSq_add_right {a b : Nat} (A : Square a) (B C : Square b) :
    kronSq A (B + C) = kronSq A B + kronSq A C := by
  ext i j
  simp only [kronSq_apply, Matrix.add_apply, mul_add]

/-- `kronSq 1 1 = 1`. -/
theorem kronSq_one (a b : Nat) : kronSq (1 : Square a) (1 : Square b) = 1 := by
  unfold kronSq
  rw [Matrix.one_kronecker_one]
  simp [Matrix.reindex_apply, Matrix.submatrix_one_equiv]

/-- `kronSq A 0 = 0` (the ill-typed absorber). -/
theorem kronSq_zero_right {a b : Nat} (A : Square a) :
    kronSq A (0 : Square b) = 0 := by
  ext i j
  simp only [kronSq_apply, Matrix.zero_apply, mul_zero]

/-! ## §2. The entrywise `pad_u` formula

    `pad_u dim n M` is a reindexed `(Iₙ (2^n) ⊗ₖ M) ⊗ₖ Iₙ (2^(dim-n-1))`.  We compute the
    reindexing equiv's inverse explicitly (it is `rfl`-transparent: all pieces are structure
    literals built from `divNat`/`modNat`) and obtain the explicit entry formula. -/

/-- The bit `x % 2` as a `Fin 2`. -/
def bitAt (x : Nat) : Fin 2 := ⟨x % 2, Nat.mod_lt x (by norm_num)⟩

/-- High component of the `pad_u` index split: `x / 2^(dim-n-1) / 2`, bounded by `2^n`. -/
private def padHi {dim n : Nat} (h : n < dim) (x : Fin (2^dim)) : Fin (2^n) :=
  ⟨x.val / 2^(dim-n-1) / 2, by
    rw [Nat.div_div_eq_div_mul]
    apply Nat.div_lt_of_lt_mul
    calc (x : Nat) < 2^dim := x.isLt
      _ = 2^(dim-n-1) * 2 * 2^n := by rw [← two_pow_split dim n h]; ring⟩

/-- The inverse of `pad_u`'s internal reindexing equiv, computed explicitly: it splits a
    composite index into (high `2^n` part, middle bit, low `2^(dim-n-1)` part).  The equiv is a
    chain of structure literals (`finProdFinEquiv`, `prodCongr`, `castOrderIso`), so both sides
    reduce definitionally — the proof is `rfl`. -/
private theorem padEquiv_symm_eq {dim n : Nat} (h : n < dim) (x : Fin (2^dim)) :
    ((((finProdFinEquiv.prodCongr (Equiv.refl (Fin (2^(dim-n-1))))).trans finProdFinEquiv).trans
        (Fin.castOrderIso (two_pow_split dim n h)).toEquiv).symm x)
      = ((padHi h x, bitAt (x.val / 2^(dim-n-1))),
         ⟨x.val % 2^(dim-n-1), Nat.mod_lt _ (Nat.two_pow_pos _)⟩) := rfl

/-- **Entrywise formula for `pad_u`** (`n < dim`): with `W := 2^(dim-n-1)`,
    `pad_u dim n M i j = [i/W/2 = j/W/2] · M (bit (i/W)) (bit (j/W)) · [i%W = j%W]`. -/
theorem pad_u_apply {dim n : Nat} (h : n < dim) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (i j : Fin (2^dim)) :
    pad_u dim n M i j
      = (if (i : Nat) / 2^(dim-n-1) / 2 = (j : Nat) / 2^(dim-n-1) / 2 then (1:ℂ) else 0)
        * M (bitAt ((i : Nat) / 2^(dim-n-1))) (bitAt ((j : Nat) / 2^(dim-n-1)))
        * (if (i : Nat) % 2^(dim-n-1) = (j : Nat) % 2^(dim-n-1) then (1:ℂ) else 0) := by
  unfold pad_u
  rw [dif_pos h]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, padEquiv_symm_eq h,
    Matrix.kroneckerMap_apply, Iₙ, Matrix.one_apply, padHi, Fin.mk.injEq]

/-! ## §3. ★ The load-bearing pad shift lemma -/

/-- Indicator split: `[x = y] = [x/c = y/c] · [x%c = y%c]` (as `ℂ`-valued indicators). -/
private theorem if_eq_split (x y c : Nat) :
    (if x = y then (1:ℂ) else 0)
      = (if x / c = y / c then (1:ℂ) else 0) * (if x % c = y % c then (1:ℂ) else 0) := by
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [if_neg hxy]
    by_cases h1 : x / c = y / c
    · have h2 : ¬ x % c = y % c := by
        intro h2
        exact hxy (by rw [← Nat.div_add_mod x c, ← Nat.div_add_mod y c, h1, h2])
      rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

/-- **★ THE PAD SHIFT LEMMA**: shifting the wire of a padded 1-qubit gate by `+m` is the
    Kronecker product with the identity on the `m` new (high) wires. -/
theorem pad_u_shift (m dim n : Nat) (hn : n < dim) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    pad_u (m + dim) (m + n) M = kronSq (1 : Square m) (pad_u dim n M) := by
  have hmn : m + n < m + dim := Nat.add_lt_add_left hn m
  have hexp : m + dim - (m + n) - 1 = dim - n - 1 := by omega
  have hD : (2^dim : Nat) = 2^(dim-n-1) * 2^(n+1) := by
    rw [← pow_add]; congr 1; omega
  have hD2 : (2^dim : Nat) = 2^(dim-n-1) * 2 * 2^n := by
    rw [← two_pow_split dim n hn]; ring
  have hD3 : (2^dim : Nat) = 2^(dim-n-1) * (2 * 2^n) := by rw [hD2]; ring
  -- (a) the middle bit survives the `% 2^dim` restriction
  have hbit : ∀ x : Nat, x % 2^dim / 2^(dim-n-1) % 2 = x / 2^(dim-n-1) % 2 := by
    intro x
    rw [hD, Nat.mod_mul_right_div_self,
        Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (Nat.succ_ne_zero n))]
  have hbitAt : ∀ x : Nat, bitAt (x % 2^dim / 2^(dim-n-1)) = bitAt (x / 2^(dim-n-1)) :=
    fun x => Fin.ext (hbit x)
  -- (b) the low part survives the `% 2^dim` restriction
  have hmod : ∀ x : Nat, x % 2^dim % 2^(dim-n-1) = x % 2^(dim-n-1) := fun x =>
    Nat.mod_mod_of_dvd x ⟨2^(n+1), hD⟩
  -- (c) the restricted high part is the unrestricted one mod `2^n`
  have hdd : ∀ x : Nat, x % 2^dim / 2^(dim-n-1) / 2 = x / 2^(dim-n-1) / 2 % 2^n := by
    intro x
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, hD2, Nat.mod_mul_right_div_self]
  -- (d) the `m`-block index is the top of the unrestricted high part
  have hdiv : ∀ x : Nat, x / 2^dim = x / 2^(dim-n-1) / 2 / 2^n := by
    intro x
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, hD3]
  ext i j
  rw [kronSq_apply, pad_u_apply hmn M i j,
      pad_u_apply hn M (kron_vec_low i) (kron_vec_low j), Matrix.one_apply]
  simp only [hexp, kron_vec_high, kron_vec_low, Fin.mk.injEq, hbitAt, hmod, hdd, hdiv]
  rw [if_eq_split ((i : Nat) / 2^(dim-n-1) / 2) ((j : Nat) / 2^(dim-n-1) / 2) (2^n)]
  ring

/-- Hypothesis-FREE pad shift: in the ill-typed case (`n ≥ dim`) both sides are `0`. -/
theorem pad_u_shift' (m dim n : Nat) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    pad_u (m + dim) (m + n) M = kronSq (1 : Square m) (pad_u dim n M) := by
  by_cases hn : n < dim
  · exact pad_u_shift m dim n hn M
  · rw [pad_u_ill_typed M (Nat.add_le_add_left (Nat.not_lt.mp hn) m),
        pad_u_ill_typed M (Nat.not_lt.mp hn), kronSq_zero_right]

/-- Corollary: the measurement projector shifts the same way (`proj` IS a `pad_u`). -/
theorem proj_shift (m dim q : Nat) (b : Bool) :
    BaseUCom.proj (m + q) (m + dim) b = kronSq (1 : Square m) (BaseUCom.proj q dim b) :=
  pad_u_shift' m dim q (BaseUCom.bool_to_matrix b)

/-- The controlled pad (`pad_ctrl`, the CNOT pad) shifts the same way — it is built from
    `pad_u` sums/products, so this is `pad_u_shift'` + the `kronSq` algebra. -/
theorem pad_ctrl_shift (m dim a b : Nat) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    pad_ctrl (m + dim) (m + a) (m + b) M = kronSq (1 : Square m) (pad_ctrl dim a b M) := by
  unfold pad_ctrl
  rw [pad_u_shift' m dim a proj0, pad_u_shift' m dim a proj1, pad_u_shift' m dim b M,
      kronSq_mul, one_mul, ← kronSq_add_right]

/-! ## §4. The shifted `UCom`'s unitary semantics

    (The `shiftUCom` DEF now lives in `FormalRV.Core.ShiftBaseComCore` — Core-safe, re-exported
    here under the same `FormalRV.Shor.ShiftBaseCom` namespace.) -/

/-- **Unitary transport**: the shifted circuit's matrix is `1 ⊗ (original matrix)`.
    Hypothesis-FREE: ill-typed gates evaluate to `0` on both sides (`kronSq 1 0 = 0`). -/
theorem uc_eval_shiftUCom (m : Nat) {dim : Nat} (U : Framework.BaseUCom dim) :
    uc_eval (shiftUCom m U) = kronSq (1 : Square m) (uc_eval U) := by
  induction U with
  | seq c₁ c₂ ih₁ ih₂ =>
      show uc_eval (shiftUCom m c₂) * uc_eval (shiftUCom m c₁) = _
      rw [ih₁, ih₂, kronSq_mul, one_mul]
      rfl
  | app1 u q =>
      cases u with
      | R θ ϕ lam =>
          show pad_u (m + dim) (m + q) (rotation θ ϕ lam) = _
          exact pad_u_shift' m dim q _
  | app2 u a b =>
      show pad_ctrl (m + dim) (m + a) (m + b) σx = _
      exact pad_ctrl_shift m dim a b σx
  | app3 u a b c =>
      show (0 : Square (m + dim)) = kronSq (1 : Square m) 0
      rw [kronSq_zero_right]

/-! ## §5. THE KRON TRANSPORT for the shifted `Com`

    (The `shiftCom` DEF now lives in `FormalRV.Core.ShiftBaseComCore` — Core-safe, re-exported
    here under the same `FormalRV.Shor.ShiftBaseCom` namespace.) -/

/-- Conjugation by `1 ⊗ P` factorizes: `(1⊗P) (ρL⊗ρH) (1⊗P)ᴴ = ρL ⊗ (P ρH Pᴴ)`. -/
private theorem kronSq_one_conj {a b : Nat} (P : Square b) (ρL : Square a) (ρH : Square b) :
    kronSq (1 : Square a) P * kronSq ρL ρH * (kronSq (1 : Square a) P)ᴴ
      = kronSq ρL (P * ρH * Pᴴ) := by
  rw [kronSq_conjTranspose, Matrix.conjTranspose_one, kronSq_mul, kronSq_mul, one_mul, mul_one]

/-- **★ THE KRON TRANSPORT THEOREM**: the `+m`-shifted program's density channel acts as
    `identity ⊗ (original channel)`.  Stated for ARBITRARY `Square`s (purely linear-algebraic;
    no density positivity/normalization needed), hypothesis-FREE (no well-typedness needed:
    ill-typed pads are `0` on both sides). -/
theorem c_eval_shiftCom_kron (m : Nat) {dim : Nat} (C : Framework.BaseCom dim)
    (ρL : Square m) (ρH : Square dim) :
    BaseCom.c_eval (shiftCom m C) (kronSq ρL ρH) = kronSq ρL (BaseCom.c_eval C ρH) := by
  induction C generalizing ρH with
  | cskip => rfl
  | useq c₁ c₂ ih₁ ih₂ =>
      show BaseCom.c_eval (shiftCom m c₂) (BaseCom.c_eval (shiftCom m c₁) (kronSq ρL ρH)) = _
      rw [ih₁, ih₂]
      rfl
  | embedU u =>
      show uc_eval (shiftUCom m u) * kronSq ρL ρH * (uc_eval (shiftUCom m u))ᴴ = _
      rw [uc_eval_shiftUCom, kronSq_one_conj]
      rfl
  | meas q c₁ c₂ ih₁ ih₂ =>
      show BaseCom.c_eval (shiftCom m c₁)
            (BaseUCom.proj (m + q) (m + dim) true * kronSq ρL ρH
              * (BaseUCom.proj (m + q) (m + dim) true)ᴴ)
          + BaseCom.c_eval (shiftCom m c₂)
            (BaseUCom.proj (m + q) (m + dim) false * kronSq ρL ρH
              * (BaseUCom.proj (m + q) (m + dim) false)ᴴ) = _
      rw [proj_shift, proj_shift, kronSq_one_conj, kronSq_one_conj, ih₁, ih₂,
          ← kronSq_add_right]
      rfl

/-! ## §6. Vector action, outer products, and the basis-outer corollary -/

/-- Vector action of `kronSq`: `(A ⊗ B)(ψ ⊗ φ) = (Aψ) ⊗ (Bφ)` — the compatibility of `kronSq`
    with `kron_vec` along the shared index-combine convention. -/
theorem kronSq_mul_kron_vec {a b : Nat} (A : Square a) (B : Square b)
    (ψ : Matrix (Fin (2^a)) (Fin 1) ℂ) (φ : Matrix (Fin (2^b)) (Fin 1) ℂ) :
    kronSq A B * kron_vec ψ φ = kron_vec (A * ψ) (B * φ) := by
  ext i k
  rw [Matrix.mul_apply, kron_vec_apply, Matrix.mul_apply, Matrix.mul_apply]
  have reindex : ∑ x : Fin (2^(a+b)), kronSq A B i x * kron_vec ψ φ x k
      = ∑ p : Fin (2^a) × Fin (2^b),
          kronSq A B i (kron_vec_combine p.1 p.2)
            * kron_vec ψ φ (kron_vec_combine p.1 p.2) k :=
    (Fintype.sum_equiv (kronEquiv a b) _ _ (fun _ => rfl)).symm
  rw [reindex]
  simp_rw [kronSq_apply, kron_vec_apply, kron_vec_high_combine, kron_vec_low_combine,
    mul_mul_mul_comm]
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]

/-- Outer-of-kron factorization: `(u ⊗ᵥ v)(x ⊗ᵥ y)ᴴ = (u xᴴ) ⊗ (v yᴴ)` — the bridge between
    outer products of tensor states and `kronSq` of the component outer products. -/
theorem kron_vec_outer_mul_conjTranspose {a b : Nat}
    (u x : Matrix (Fin (2^a)) (Fin 1) ℂ) (v y : Matrix (Fin (2^b)) (Fin 1) ℂ) :
    kron_vec u v * (kron_vec x y)ᴴ = kronSq (u * xᴴ) (v * yᴴ) := by
  ext i j
  simp only [Matrix.mul_apply, kronSq_apply, Matrix.conjTranspose_apply, Fin.sum_univ_one,
    kron_vec_apply, star_mul']
  ring

/-- `f_to_vec n` only depends on the first `n` bits. -/
private theorem f_to_vec_low_congr (n : Nat) (f g : Nat → Bool)
    (h : ∀ i, i < n → f i = g i) : f_to_vec n f = f_to_vec n g := by
  unfold f_to_vec
  rw [funbool_to_nat_congr n f g h]

/-- Splitting the GLUED bit-function `(if q < m then F q else g (q - m))`: low `m` bits are `F`,
    high `dim` bits are `g`. -/
private theorem f_to_vec_glue_split (m dim : Nat) (F g : Nat → Bool) :
    f_to_vec (m + dim) (fun q => if q < m then F q else g (q - m))
      = kron_vec (f_to_vec m F) (f_to_vec dim g) := by
  rw [f_to_vec_kron_split m dim]
  congr 1
  · exact f_to_vec_low_congr m _ F (fun i hi => if_pos hi)
  · refine congrArg (f_to_vec dim) (funext fun j => ?_)
    show (if m + j < m then F (m + j) else g (m + j - m)) = g j
    rw [if_neg (by omega), Nat.add_sub_cancel_left]

/-- **Basis-outer corollary** (the form the routed stage consumes): if the base-0 circuit maps
    the basis outer product of the high-bit restrictions `F₁(m+·), F₂(m+·)` to that of `g₁, g₂`,
    then the `+m`-shifted circuit maps `|F₁⟩⟨F₂|` to the glued outer product — the low `m` wires
    ride along untouched. -/
theorem c_eval_shiftCom_outer (m : Nat) {dim : Nat} (C : Framework.BaseCom dim)
    (F₁ F₂ g₁ g₂ : Nat → Bool)
    (hC : BaseCom.c_eval C
        (f_to_vec dim (fun j => F₁ (m + j)) * (f_to_vec dim (fun j => F₂ (m + j)))ᴴ)
      = f_to_vec dim g₁ * (f_to_vec dim g₂)ᴴ) :
    BaseCom.c_eval (shiftCom m C) (f_to_vec (m + dim) F₁ * (f_to_vec (m + dim) F₂)ᴴ)
      = f_to_vec (m + dim) (fun q => if q < m then F₁ q else g₁ (q - m))
        * (f_to_vec (m + dim) (fun q => if q < m then F₂ q else g₂ (q - m)))ᴴ := by
  rw [f_to_vec_kron_split m dim F₁, f_to_vec_kron_split m dim F₂,
      kron_vec_outer_mul_conjTranspose, c_eval_shiftCom_kron, hC,
      f_to_vec_glue_split m dim F₁ g₁, f_to_vec_glue_split m dim F₂ g₂,
      kron_vec_outer_mul_conjTranspose]

/-! ## §7. Verifier gate -/

#verify_clean FormalRV.Shor.ShiftBaseCom.kronSq_mul
#verify_clean FormalRV.Shor.ShiftBaseCom.kronSq_conjTranspose
#verify_clean FormalRV.Shor.ShiftBaseCom.pad_u_shift
#verify_clean FormalRV.Shor.ShiftBaseCom.pad_u_shift'
#verify_clean FormalRV.Shor.ShiftBaseCom.proj_shift
#verify_clean FormalRV.Shor.ShiftBaseCom.pad_ctrl_shift
#verify_clean FormalRV.Shor.ShiftBaseCom.uc_eval_shiftUCom
#verify_clean FormalRV.Shor.ShiftBaseCom.c_eval_shiftCom_kron
#verify_clean FormalRV.Shor.ShiftBaseCom.kronSq_mul_kron_vec
#verify_clean FormalRV.Shor.ShiftBaseCom.kron_vec_outer_mul_conjTranspose
#verify_clean FormalRV.Shor.ShiftBaseCom.c_eval_shiftCom_outer

end FormalRV.Shor.ShiftBaseCom
