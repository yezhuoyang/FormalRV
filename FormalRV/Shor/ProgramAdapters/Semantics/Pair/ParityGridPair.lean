import FormalRV.Shor.ProgramAdapters.Semantics.Pair.CircPairRail
import FormalRV.QParamSpec.Basis.CZBasis

set_option autoImplicit false

/-!
# A record-parity grid of `CZ`s on basis pairs

A grid cell `(i, j)` applies `CZ(pl + i, ph + j)` once for every record `cb + k` (`k < W`) that the
mask selects and that reads `1`: the lowering of `when ⊕ k < W . (c[cb + k] ∧ msk k i j): CZ(…)`
(`Circ.cifPar`, a fold of `Com.meas` on the record wires). On a basis pair whose records agree, the
grid multiplies each label by the sign of its count (`mpp_pair`).

Moved from `GidneyEkera2021/Semantic/FullState/Lookup/MaskedPhase.lean` §3 (2026-10-09), where it was
proved for GE2021's `maskedPhaseParity`, so that Gidney2025's inline phaseup grids use the same
lemmas instead of a copy.
-/

namespace FormalRV.Shor.ProgramAdapters.ParityGridPair

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.BasisAsc (ascCom ascCom_succ ascCom_zero)
open FormalRV.QParamSpec.BasisCZ (czCom czUCom f_to_vec_cz)
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf cif_pair_channel cifKappa cifSem)
open Matrix

/-- one parity cell: on record `r` reading `1`, `CZ(a, b)` -/
noncomputable def parCell (dim : Nat) (m : Bool) (r a b : Nat) : BaseCom dim :=
  if m then Com.meas r (czCom dim a b) Com.cskip else Com.cskip

/-- the lowered grid: cell `(i, j)` is the parity chain over the `W` records -/
noncomputable def mppCom (dim : Nat) (msk : Nat → Nat → Nat → Bool) (pl ph cb W nL nH : Nat) :
    BaseCom dim :=
  ascCom dim (fun i ↦ ascCom dim (fun j ↦ ascCom dim (fun k ↦
    parCell dim (msk k i j) (cb + k) (pl + i) (ph + j)) W) nH) nL

/-- a Boolean as a count -/
def ind (b : Bool) : Nat := if b then 1 else 0

theorem ite_sign (b : Bool) : (if b then (-1 : ℂ) else 1) = (-1 : ℂ) ^ ind b := by
  cases b <;> simp [ind]

theorem czCom_pair (dim x y : Nat) (hx : x < dim) (hy : y < dim) (hxy : x ≠ y)
    (a b : Nat → Bool) :
    c_eval (czCom dim x y) (outerOf dim a b) =
      ((-1 : ℂ) ^ ind (a x && a y) * (-1 : ℂ) ^ ind (b x && b y)) • outerOf dim a b := by
  show uc_eval (czUCom dim x y) * (f_to_vec dim a * (f_to_vec dim b)ᴴ) *
    (uc_eval (czUCom dim x y))ᴴ = _
  rw [show uc_eval (czUCom dim x y) * (f_to_vec dim a * (f_to_vec dim b)ᴴ) *
      (uc_eval (czUCom dim x y))ᴴ = (uc_eval (czUCom dim x y) * f_to_vec dim a) *
      (uc_eval (czUCom dim x y) * f_to_vec dim b)ᴴ by
    rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc],
    f_to_vec_cz dim x y hx hy hxy a, f_to_vec_cz dim x y hx hy hxy b,
    Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ite_sign, ite_sign]
  congr 1
  simp [ind]
  split_ifs <;> simp

/-- ★ one parity cell on a pair whose record agrees -/
theorem parCell_pair (dim : Nat) (m : Bool) (r x y : Nat) (hr : r < dim) (hx : x < dim)
    (hy : y < dim) (hxy : x ≠ y) (a b : Nat → Bool) (hab : a r = b r) :
    c_eval (parCell dim m r x y) (outerOf dim a b) =
      ((-1 : ℂ) ^ ind (m && a r && a x && a y) * (-1 : ℂ) ^ ind (m && b r && b x && b y)) •
        outerOf dim a b := by
  cases m with
  | false => simp [parCell, ind]
  | true =>
    rw [parCell, if_pos rfl, cif_pair_channel dim r hr (czCom dim x y) id
      (fun a b ↦ (-1 : ℂ) ^ ind (a x && a y) * (-1 : ℂ) ^ ind (b x && b y))
      (fun a b ↦ czCom_pair dim x y hx hy hxy a b) a b]
    simp only [cifKappa, cifSem, hab, if_true, id]
    cases hb : b r <;> simp [ind]

/-- ★ an ascending fold of cells that each sign a pair signs it by the sum -/
theorem ascCom_sign (dim : Nat) (cell : Nat → BaseCom dim)
    (D : (Nat → Bool) → (Nat → Bool) → Prop) (e : Nat → (Nat → Bool) → Nat) :
    ∀ n, (∀ k, k < n → ∀ a b, D a b → c_eval (cell k) (outerOf dim a b) =
      ((-1 : ℂ) ^ e k a * (-1 : ℂ) ^ e k b) • outerOf dim a b) →
    ∀ a b, D a b → c_eval (ascCom dim cell n) (outerOf dim a b) =
      ((-1 : ℂ) ^ (∑ k ∈ Finset.range n, e k a) * (-1 : ℂ) ^ (∑ k ∈ Finset.range n, e k b)) •
        outerOf dim a b := by
  intro n
  induction n with
  | zero => intro _ a b _; simp [ascCom_zero]
  | succ n ih =>
    intro h a b hab
    rw [ascCom_succ, c_eval_useq, ih (fun k hk ↦ h k (by omega)) a b hab, c_eval_smul,
      h n (by omega) a b hab, smul_smul, Finset.sum_range_succ, Finset.sum_range_succ, pow_add,
      pow_add]
    congr 1
    ring

/-- the grid's sign count on a basis label -/
def mppCount (msk : Nat → Nat → Nat → Bool) (pl ph cb W nL nH : Nat) (a : Nat → Bool) : Nat :=
  ∑ i ∈ Finset.range nL, ∑ j ∈ Finset.range nH, ∑ k ∈ Finset.range W,
    ind (msk k i j && a (cb + k) && a (pl + i) && a (ph + j))

/-- ★★ **the grid on a pair whose records agree**: each label keeps its value and gains its sign -/
theorem mpp_pair (dim : Nat) (msk : Nat → Nat → Nat → Bool) (pl ph cb W nL nH : Nat)
    (hlh : pl + nL ≤ ph) (hhc : ph + nH ≤ cb) (hcd : cb + W ≤ dim)
    (a b : Nat → Bool) (hab : ∀ k, k < W → a (cb + k) = b (cb + k)) :
    c_eval (mppCom dim msk pl ph cb W nL nH) (outerOf dim a b) =
      ((-1 : ℂ) ^ mppCount msk pl ph cb W nL nH a * (-1 : ℂ) ^ mppCount msk pl ph cb W nL nH b) •
        outerOf dim a b := by
  have hk : ∀ i, i < nL → ∀ j, j < nH → ∀ k, k < W → ∀ a b : Nat → Bool,
      (∀ k, k < W → a (cb + k) = b (cb + k)) →
      c_eval (parCell dim (msk k i j) (cb + k) (pl + i) (ph + j)) (outerOf dim a b) =
        ((-1 : ℂ) ^ ind (msk k i j && a (cb + k) && a (pl + i) && a (ph + j)) *
          (-1 : ℂ) ^ ind (msk k i j && b (cb + k) && b (pl + i) && b (ph + j))) •
          outerOf dim a b :=
    fun i hi j hj k hk a b hab ↦ parCell_pair dim _ _ _ _ (by omega) (by omega) (by omega)
      (by omega) a b (hab k hk)
  have hj : ∀ i, i < nL → ∀ j, j < nH → ∀ a b : Nat → Bool,
      (∀ k, k < W → a (cb + k) = b (cb + k)) →
      c_eval (ascCom dim (fun k ↦ parCell dim (msk k i j) (cb + k) (pl + i) (ph + j)) W)
        (outerOf dim a b) =
        ((-1 : ℂ) ^ (∑ k ∈ Finset.range W,
            ind (msk k i j && a (cb + k) && a (pl + i) && a (ph + j))) *
          (-1 : ℂ) ^ (∑ k ∈ Finset.range W,
            ind (msk k i j && b (cb + k) && b (pl + i) && b (ph + j)))) • outerOf dim a b :=
    fun i hi j hj ↦ ascCom_sign dim _ (fun a b ↦ ∀ k, k < W → a (cb + k) = b (cb + k))
      (fun k a ↦ ind (msk k i j && a (cb + k) && a (pl + i) && a (ph + j))) W
      (fun k hk' ↦ hk i hi j hj k hk')
  have hi : ∀ i, i < nL → ∀ a b : Nat → Bool,
      (∀ k, k < W → a (cb + k) = b (cb + k)) →
      c_eval (ascCom dim (fun j ↦ ascCom dim (fun k ↦
          parCell dim (msk k i j) (cb + k) (pl + i) (ph + j)) W) nH) (outerOf dim a b) =
        ((-1 : ℂ) ^ (∑ j ∈ Finset.range nH, ∑ k ∈ Finset.range W,
            ind (msk k i j && a (cb + k) && a (pl + i) && a (ph + j))) *
          (-1 : ℂ) ^ (∑ j ∈ Finset.range nH, ∑ k ∈ Finset.range W,
            ind (msk k i j && b (cb + k) && b (pl + i) && b (ph + j)))) • outerOf dim a b :=
    fun i hi ↦ ascCom_sign dim _ (fun a b ↦ ∀ k, k < W → a (cb + k) = b (cb + k))
      (fun j a ↦ ∑ k ∈ Finset.range W, ind (msk k i j && a (cb + k) && a (pl + i) && a (ph + j)))
      nH (fun j hj' ↦ hj i hi j hj')
  unfold mppCom mppCount
  exact ascCom_sign dim _ (fun a b ↦ ∀ k, k < W → a (cb + k) = b (cb + k))
    (fun i a ↦ ∑ j ∈ Finset.range nH, ∑ k ∈ Finset.range W,
      ind (msk k i j && a (cb + k) && a (pl + i) && a (ph + j))) nL hi a b hab

/-! ## On any pair: the coefficient of every selected cell's record

A disagreeing record that a cell selects annihilates the pair (`cif_kills_disagreeing_guards`); a
record no cell selects is never measured, so a pair may disagree on it and keep its coefficient. -/

/-- the pair coefficient of one `CZ(x, y)` -/
noncomputable def czKappa (x y : Nat) (a b : Nat → Bool) : ℂ :=
  (-1 : ℂ) ^ ind (a x && a y) * (-1 : ℂ) ^ ind (b x && b y)

/-- ★ one parity cell on ANY pair: the record's `cifKappa` when the cell is selected -/
theorem parCell_pair_any (dim : Nat) (m : Bool) (r x y : Nat) (hr : r < dim) (hx : x < dim)
    (hy : y < dim) (hxy : x ≠ y) (a b : Nat → Bool) :
    c_eval (parCell dim m r x y) (outerOf dim a b) =
      (if m then cifKappa r (czKappa x y) a b else 1) • outerOf dim a b := by
  cases m with
  | false => simp [parCell]
  | true =>
    rw [parCell, if_pos rfl, cif_pair_channel dim r hr (czCom dim x y) id (czKappa x y)
      (fun a b ↦ czCom_pair dim x y hx hy hxy a b) a b]
    simp [cifSem]

/-- ★ an ascending fold of cells that each scale a pair scales it by the product -/
theorem ascCom_scale (dim : Nat) (cell : Nat → BaseCom dim)
    (κ : Nat → (Nat → Bool) → (Nat → Bool) → ℂ) :
    ∀ n, (∀ k, k < n → ∀ a b, c_eval (cell k) (outerOf dim a b) = κ k a b • outerOf dim a b) →
    ∀ a b, c_eval (ascCom dim cell n) (outerOf dim a b) =
      (∏ k ∈ Finset.range n, κ k a b) • outerOf dim a b := by
  intro n
  induction n with
  | zero => intro _ a b; simp [ascCom_zero]
  | succ n ih =>
    intro h a b
    rw [ascCom_succ, c_eval_useq, ih (fun k hk ↦ h k (by omega)) a b, c_eval_smul,
      h n (by omega) a b, smul_smul, Finset.prod_range_succ]

/-- the grid's coefficient on a pair: every selected cell's record `cifKappa` -/
noncomputable def mppKappa (msk : Nat → Nat → Nat → Bool) (pl ph cb W nL nH : Nat)
    (a b : Nat → Bool) : ℂ :=
  ∏ i ∈ Finset.range nL, ∏ j ∈ Finset.range nH, ∏ k ∈ Finset.range W,
    (if msk k i j then cifKappa (cb + k) (czKappa (pl + i) (ph + j)) a b else 1)

/-- ★★ **the grid on any pair** -/
theorem mpp_pair_any (dim : Nat) (msk : Nat → Nat → Nat → Bool) (pl ph cb W nL nH : Nat)
    (hlh : pl + nL ≤ ph) (hhc : ph + nH ≤ cb) (hcd : cb + W ≤ dim) (a b : Nat → Bool) :
    c_eval (mppCom dim msk pl ph cb W nL nH) (outerOf dim a b) =
      mppKappa msk pl ph cb W nL nH a b • outerOf dim a b := by
  unfold mppCom mppKappa
  refine ascCom_scale dim _ (fun i a b ↦ ∏ j ∈ Finset.range nH, ∏ k ∈ Finset.range W,
    (if msk k i j then cifKappa (cb + k) (czKappa (pl + i) (ph + j)) a b else 1)) nL ?_ a b
  intro i hi a b
  refine ascCom_scale dim _ (fun j a b ↦ ∏ k ∈ Finset.range W,
    (if msk k i j then cifKappa (cb + k) (czKappa (pl + i) (ph + j)) a b else 1)) nH ?_ a b
  intro j hj a b
  refine ascCom_scale dim _ (fun k a b ↦
    (if msk k i j then cifKappa (cb + k) (czKappa (pl + i) (ph + j)) a b else 1)) W ?_ a b
  intro k hk a b
  exact parCell_pair_any dim _ _ _ _ (by omega) (by omega) (by omega) (by omega) a b

#verify_clean parCell_pair_any
#verify_clean ascCom_scale
#verify_clean mpp_pair_any

end FormalRV.Shor.ProgramAdapters.ParityGridPair
