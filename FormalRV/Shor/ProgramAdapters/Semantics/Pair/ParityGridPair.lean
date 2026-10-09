import FormalRV.Shor.ProgramAdapters.Semantics.Pair.CircPairRail
import FormalRV.Shor.ProgramAdapters.Semantics.BaseCom.CircBaseComBridge
import FormalRV.QParamSpec.Basis.CZBasis
import FormalRV.QParam.Elab

set_option autoImplicit false

/-!
# A record-parity grid of `CZ`s on basis pairs

A grid cell `(i, j)` applies `CZ(pl + i, ph + j)` once for every record `cb + k` (`k < W`) that the
mask selects and that reads `1`: the lowering of `when ⊕ k < W . (c[cb + k] ∧ msk k i j): CZ(…)`
(`Circ.cifPar`, a fold of `Com.meas` on the record wires). On a basis pair whose records agree, the
grid multiplies each label by the sign of its count (`mpp_pair`); on any pair, by the product of
its selected cells' record coefficients (`mpp_pair_any`). An elaborated grid, at any argument
expressions, lowers to `mppCom` (`mppCom_lower`).

Moved from `GidneyEkera2021/Semantic/FullState/Lookup/MaskedPhase.lean` §3 (2026-10-09), where it was
proved for GE2021's `maskedPhaseParity`, so that Gidney2025's inline phaseup grids use the same
lemmas instead of a copy.
-/

namespace FormalRV.Shor.ProgramAdapters.ParityGridPair

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.BasisAsc (ascCom ascCom_succ ascCom_zero)
open FormalRV.QParamSpec.BasisCZ (czCom czUCom f_to_vec_cz)
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf cif_pair_channel cifKappa cifSem superOf)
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

/-- ★★ **the grid on a superposition whose records are fixed**: each branch gains its sign -/
theorem mpp_super (dim : Nat) (msk : Nat → Nat → Nat → Bool) (pl ph cb W nL nH : Nat)
    (hlh : pl + nL ≤ ph) (hhc : ph + nH ≤ cb) (hcd : cb + W ≤ dim)
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (lab : ι → Nat → Bool) (record : Nat → Bool)
    (hrec : ∀ x ∈ S, ∀ k, k < W → lab x (cb + k) = record k) :
    c_eval (mppCom dim msk pl ph cb W nL nH) (superOf dim S α lab) =
      superOf dim S (fun x ↦ α x * (-1 : ℂ) ^ mppCount msk pl ph cb W nL nH (lab x)) lab := by
  unfold superOf
  rw [c_eval_finset_sum]
  refine Finset.sum_congr rfl (fun x hx ↦ ?_)
  rw [c_eval_finset_sum]
  refine Finset.sum_congr rfl (fun y hy ↦ ?_)
  rw [c_eval_smul, mpp_pair dim msk pl ph cb W nL nH hlh hhc hcd (lab x) (lab y)
    (fun k hk ↦ (hrec x hx k hk).trans (hrec y hy k hk).symm), smul_smul]
  congr 1
  simp only [star_mul', star_pow, star_neg, star_one]
  ring

/-- ★ with its records fixed, the grid's sign is the product, over the records that read `1`, of
    each record's own grid of selected cells -/
theorem mppCount_sign (msk : Nat → Nat → Nat → Bool) (pl ph cb W nL nH : Nat) (a : Nat → Bool)
    (record : Nat → Bool) (hrec : ∀ k, k < W → a (cb + k) = record k) :
    (-1 : ℂ) ^ mppCount msk pl ph cb W nL nH a =
      ∏ k ∈ Finset.range W, if record k then
        (-1 : ℂ) ^ (∑ i ∈ Finset.range nL, ∑ j ∈ Finset.range nH,
          ind (msk k i j && a (pl + i) && a (ph + j))) else 1 := by
  have hsw : mppCount msk pl ph cb W nL nH a =
      ∑ k ∈ Finset.range W, ∑ i ∈ Finset.range nL, ∑ j ∈ Finset.range nH,
        ind (msk k i j && a (cb + k) && a (pl + i) && a (ph + j)) := by
    unfold mppCount
    refine (Finset.sum_congr rfl (fun i _ ↦ Finset.sum_comm)).trans ?_
    exact Finset.sum_comm
  rw [hsw, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl (fun k hk ↦ ?_)
  rw [hrec k (Finset.mem_range.mp hk)]
  cases record k <;> simp [ind]

/-- ★★ the grid on a superposition whose records are fixed, each branch's sign split over the
    records that read `1` -/
theorem mpp_super_sign (dim : Nat) (msk : Nat → Nat → Nat → Bool) (pl ph cb W nL nH : Nat)
    (hlh : pl + nL ≤ ph) (hhc : ph + nH ≤ cb) (hcd : cb + W ≤ dim)
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (lab : ι → Nat → Bool) (record : Nat → Bool)
    (hrec : ∀ x ∈ S, ∀ k, k < W → lab x (cb + k) = record k) :
    c_eval (mppCom dim msk pl ph cb W nL nH) (superOf dim S α lab) =
      superOf dim S (fun x ↦ α x * ∏ k ∈ Finset.range W, if record k then
        (-1 : ℂ) ^ (∑ i ∈ Finset.range nL, ∑ j ∈ Finset.range nH,
          ind (msk k i j && lab x (pl + i) && lab x (ph + j))) else 1) lab := by
  rw [mpp_super dim msk pl ph cb W nL nH hlh hhc hcd S α lab record hrec]
  unfold superOf
  refine Finset.sum_congr rfl (fun x hx ↦ Finset.sum_congr rfl (fun y hy ↦ ?_))
  beta_reduce
  rw [mppCount_sign msk pl ph cb W nL nH (lab x) record (hrec x hx),
    mppCount_sign msk pl ph cb W nL nH (lab y) record (hrec y hy)]

/-- a label whose records all read `0` has no sign -/
theorem mppCount_clean (msk : Nat → Nat → Nat → Bool) (pl ph cb W nL nH : Nat) (a : Nat → Bool)
    (ha : ∀ k, k < W → a (cb + k) = false) : mppCount msk pl ph cb W nL nH a = 0 := by
  unfold mppCount
  refine Finset.sum_eq_zero (fun i _ ↦ Finset.sum_eq_zero (fun j _ ↦
    Finset.sum_eq_zero (fun k hk ↦ ?_)))
  rw [ha k (Finset.mem_range.mp hk)]
  simp [ind]

/-- ★ on a pair whose records all read `0`, the grid does nothing -/
theorem mpp_pair_clean (dim : Nat) (msk : Nat → Nat → Nat → Bool) (pl ph cb W nL nH : Nat)
    (hlh : pl + nL ≤ ph) (hhc : ph + nH ≤ cb) (hcd : cb + W ≤ dim) (a b : Nat → Bool)
    (ha : ∀ k, k < W → a (cb + k) = false) (hb : ∀ k, k < W → b (cb + k) = false) :
    c_eval (mppCom dim msk pl ph cb W nL nH) (outerOf dim a b) = outerOf dim a b := by
  rw [mpp_pair dim msk pl ph cb W nL nH hlh hhc hcd a b
      (fun k hk ↦ (ha k hk).trans (hb k hk).symm),
    mppCount_clean msk pl ph cb W nL nH a ha, mppCount_clean msk pl ph cb W nL nH b hb]
  simp

/-- ★ the grid fixes every basis state: its sign appears on both sides -/
theorem mpp_diag (dim : Nat) (msk : Nat → Nat → Nat → Bool) (pl ph cb W nL nH : Nat)
    (hlh : pl + nL ≤ ph) (hhc : ph + nH ≤ cb) (hcd : cb + W ≤ dim) (a : Nat → Bool) :
    c_eval (mppCom dim msk pl ph cb W nL nH) (outerOf dim a a) = outerOf dim a a := by
  rw [mpp_pair dim msk pl ph cb W nL nH hlh hhc hcd a a (fun _ _ ↦ rfl), ← mul_pow, neg_one_mul,
    neg_neg, one_pow, one_smul]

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

/-! ## The lowering: an elaborated grid is `mppCom` -/

open FormalRV.Shor.Program.GateLang in
open FormalRV.QParam (elabAt) in
set_option maxHeartbeats 4000000 in
/-- ★ the grid `for mL < nL: for mH < nH: when ⊕ i < W . (c[rec(i)] ∧ q): CZ(lo, hi)`, elaborated
    at any argument expressions whose values are as stated, lowers to `mppCom`. The inline
    phaseups of Gidney2025 and GE2021's `maskedPhaseParity` body are instances. -/
theorem mppCom_lower (genv : GadgetEnv) (dim g : Nat) (aenv : ArrEnv) (eenv venv : VarEnv)
    (bLE bHE nE recE loE hiE : GExpr) (q : GPred) (msk : Nat → Nat → Nat → Bool)
    (pl ph cb W nL nH : Nat)
    (hbL : bLE.eval eenv aenv = nL)
    (hbH : ∀ i, bHE.eval (("mL", 0 + i) :: eenv) aenv = nH)
    (hW : ∀ i j, nE.eval (("mH", 0 + j) :: ("mL", 0 + i) :: eenv) aenv = W)
    (hrec : ∀ i j k,
      recE.eval (("i", k) :: ("mH", 0 + j) :: ("mL", 0 + i) :: eenv) aenv = cb + k)
    (hq : ∀ i j k, q.eval (("i", k) :: ("mH", 0 + j) :: ("mL", 0 + i) :: eenv) aenv = msk k i j)
    (hlo : ∀ i j, loE.eval (("mH", 0 + j) :: ("mL", 0 + i) :: eenv) aenv = pl + i)
    (hhi : ∀ i j, hiE.eval (("mH", 0 + j) :: ("mL", 0 + i) :: eenv) aenv = ph + j)
    (hkeep : FormalRV.QParam.parKeeps "i" (Circ.ctrl loE (Circ.Rz hiE (.lit 0))) = true) :
    (elabAt genv aenv (g + 5) eenv
        (Circ.forRange "mL" (.lit 0) bLE
          (Circ.forRange "mH" (.lit 0) bHE
            (Circ.cifPar "i" nE recE q (Circ.ctrl loE (Circ.Rz hiE (.lit 0))))))).toBaseCom
        aenv dim venv 0
      = some (mppCom dim msk pl ph cb W nL nH) := by
  rw [show g + 5 = (g + 4) + 1 from rfl, FormalRV.QParam.elab_forRange]
  have hl0 : (GExpr.lit 0).eval eenv aenv = 0 := rfl
  rw [hl0, show bLE.eval eenv aenv - 0 = nL by rw [hbL, Nat.sub_zero], mppCom]
  refine FormalRV.QParamSpec.BasisAsc.toBaseCom_unrollAsc_asc aenv venv 0 _ _ (fun i ↦ ?_) _
  rw [show g + 4 = (g + 3) + 1 from rfl, FormalRV.QParam.elab_forRange]
  have hl1 : (GExpr.lit 0).eval (("mL", 0 + i) :: eenv) aenv = 0 := rfl
  rw [hl1, show bHE.eval (("mL", 0 + i) :: eenv) aenv - 0 = nH by rw [hbH i, Nat.sub_zero]]
  refine FormalRV.QParamSpec.BasisAsc.toBaseCom_unrollAsc_asc aenv venv 0 _ _ (fun j ↦ ?_) _
  rw [show g + 3 = (g + 2) + 1 from rfl,
    FormalRV.QParam.elab_cifPar_keep (genv := genv) (aenv := aenv) (f := g + 2)
      (env := ("mH", 0 + j) :: ("mL", 0 + i) :: eenv) hkeep]
  have hbody : elabAt genv aenv (g + 2) (("mH", 0 + j) :: ("mL", 0 + i) :: eenv)
      (Circ.ctrl loE (Circ.Rz hiE (.lit 0))) =
      Circ.ctrl (GExpr.lit (pl + i)) (Circ.Rz (GExpr.lit (ph + j)) (GExpr.lit 0)) := by
    show Circ.ctrl (GExpr.lit (loE.eval (("mH", 0 + j) :: ("mL", 0 + i) :: eenv) aenv))
        (Circ.Rz (GExpr.lit (hiE.eval (("mH", 0 + j) :: ("mL", 0 + i) :: eenv) aenv))
          (GExpr.lit 0)) = _
    rw [hlo, hhi]
  rw [hbody, FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_cifPar_foldl dim aenv venv 0
    "i" _ _ _ _ rfl (fun _ ↦ czCom dim (pl + i) (ph + j))
    (fun k ↦ FormalRV.QParamSpec.BasisCZ.toBaseCom_cz dim (pl + i) (ph + j) aenv _),
    FormalRV.QParamSpec.BasisAsc.ascCom_eq_foldl]
  congr 1
  have hWl : (GExpr.lit (nE.eval (("mH", 0 + j) :: ("mL", 0 + i) :: eenv) aenv)).eval venv aenv
      = W := hW i j
  rw [hWl]
  refine List.foldl_ext _ _ _ (fun a k hk ↦ ?_)
  have hk' : k < W := List.mem_range.mp hk
  simp only [hW i j] at *
  rw [FormalRV.QParam.parSel_read "i" _ hk', FormalRV.QParam.parTable_read "i" _ hk', hrec i j k,
    hq i j k, parCell]

/-- ★ on a pair whose records agree, the coefficient is the two labels' signs -/
theorem mppKappa_agree (msk : Nat → Nat → Nat → Bool) (pl ph cb W nL nH : Nat)
    (a b : Nat → Bool) (hab : ∀ k, k < W → a (cb + k) = b (cb + k)) :
    mppKappa msk pl ph cb W nL nH a b =
      (-1 : ℂ) ^ mppCount msk pl ph cb W nL nH a *
        star ((-1 : ℂ) ^ mppCount msk pl ph cb W nL nH b) := by
  rw [star_pow, star_neg, star_one]
  unfold mppKappa mppCount
  simp only [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ ↦ Finset.prod_congr rfl (fun j _ ↦
    Finset.prod_congr rfl (fun k hk ↦ ?_)))
  have e := hab k (Finset.mem_range.mp hk)
  unfold cifKappa czKappa
  rw [if_pos e, ← e]
  cases msk k i j <;> cases a (cb + k) <;> simp [ind]

/-- ★ the coefficient reads the two labels only on the grid's wires and its records -/
theorem mppKappa_congr (msk : Nat → Nat → Nat → Bool) (pl ph cb W nL nH : Nat)
    (a b a' b' : Nat → Bool)
    (hl : ∀ i, i < nL → a (pl + i) = a' (pl + i) ∧ b (pl + i) = b' (pl + i))
    (hh : ∀ j, j < nH → a (ph + j) = a' (ph + j) ∧ b (ph + j) = b' (ph + j))
    (hc : ∀ k, k < W → a (cb + k) = a' (cb + k) ∧ b (cb + k) = b' (cb + k)) :
    mppKappa msk pl ph cb W nL nH a b = mppKappa msk pl ph cb W nL nH a' b' := by
  unfold mppKappa
  refine Finset.prod_congr rfl (fun i hi ↦ Finset.prod_congr rfl (fun j hj ↦
    Finset.prod_congr rfl (fun k hk ↦ ?_)))
  obtain ⟨h1, h2⟩ := hl i (Finset.mem_range.mp hi)
  obtain ⟨h3, h4⟩ := hh j (Finset.mem_range.mp hj)
  obtain ⟨h5, h6⟩ := hc k (Finset.mem_range.mp hk)
  simp only [cifKappa, czKappa, h1, h2, h3, h4, h5, h6]

#verify_clean parCell_pair_any
#verify_clean ascCom_scale
#verify_clean mpp_pair_any
#verify_clean mpp_super
#verify_clean mppCount_sign
#verify_clean mpp_super_sign
#verify_clean mppCount_clean
#verify_clean mpp_pair_clean
#verify_clean mpp_diag
#verify_clean mppKappa_agree
#verify_clean mppKappa_congr
#verify_clean mppCom_lower

end FormalRV.Shor.ProgramAdapters.ParityGridPair
