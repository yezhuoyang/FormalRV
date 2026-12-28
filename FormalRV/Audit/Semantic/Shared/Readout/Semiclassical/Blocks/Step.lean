import FormalRV.Audit.Semantic.Shared.Readout.Semiclassical.Recycled.Branch
import FormalRV.Audit.Semantic.Shared.FullState.Top.Generic
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Preparation.Hadamards
import FormalRV.QParamSpec.Hoare.KrausForm

/-!
# One window of a recycled-window phase estimation, for any measuring window

`Recycled/Step` takes a window whose action on words is a word map once its records are forgotten.
A window that is exact only on some inputs (an approximate oracle) leaves a mixed state on the
others, so no word map describes it.  Here the window is any command, read through its Kraus
operators (`QParamSpec/Hoare/KrausForm`), and the state is carried as a sum of pure branches.

A branch is `blkVec a r u`: amplitude `u z` on the word `z` with the exponent wires holding `a` and
the readout's records holding `r` (`blkWord`, a `qpeWord` with no register).  A Kraus operator `K`
of the window acts on the exponent value `a` by a block `Λ a` when
`K · blkVec a r u = blkVec a r (Λ a u)`: it reads the exponent wires as controls and does not touch
the readout's records.

* `c_eval_kraus_pure`: a command sends a pure state to the sum of its Kraus branches.
* `blk_hadamard`: the window's Hadamards on a branch with clear exponent wires.
* `blk_read`: the readout of `w` bits on the branches of the exponent values, one branch per
  outcome word `b`, the amplitudes multiplied by the stages' factors (`windowCells_superOf`).
* `blk_window_step`: the Hadamards, the window and the readout send the branch of the records `r`
  to one branch per Kraus operator and outcome word, `blkNext`.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Shared.Semiclassical

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec.Hoare (krausList krausApply c_eval_eq_krausApply)
open FormalRV.QParam.Ex1 (hBandCom)
open FormalRV.Audit.Shared.FullState (hadS)
open FormalRV.Audit.SharedGadgets.FullState (had_pairAction)
open FormalRV.Audit.Shared.WordContract (Vec word PairAction setRegN)
open FormalRV.Audit.Shared.WordContract (PairAction.on_sum)
open FormalRV.Shor.ProgramAdapters.CircPairRail
open Matrix

/-! ## Branches -/

/-- The word `z` with the exponent wires `[xw, xw + wE)` holding `a` and the readout's records
`[R0, R0 + nE)` holding `r`. -/
def blkWord (xw wE R0 nE a r z : Nat) : Nat := qpeWord z 0 0 0 xw wE R0 nE (0, 0) a r

/-- The branch with amplitude `u z` on the word `z`, exponent value `a`, records `r`. -/
noncomputable def blkVec (dim xw wE R0 nE a r : Nat) (u : Nat → ℂ) : Vec dim :=
  ∑ z ∈ Finset.range (2 ^ dim), u z • word dim (blkWord xw wE R0 nE a r z)

/-- The layout of `blkWord`: no register, the two bands apart. -/
theorem blkLayout {xw wE R0 nE : Nat} (hdis : xw + wE ≤ R0 ∨ R0 + nE ≤ xw) :
    QPELayout 0 0 0 xw wE R0 nE :=
  ⟨Or.inl (Nat.le_refl _), Or.inl (Nat.zero_le _), Or.inl (Nat.zero_le _), Or.inl (Nat.zero_le _),
    Or.inl (Nat.zero_le _), hdis⟩

theorem blkWord_lt {dim xw wE R0 nE : Nat} (hx : xw + wE ≤ dim) (hfit : R0 + nE ≤ dim)
    (a r : Nat) {z : Nat} (hz : z < 2 ^ dim) : blkWord xw wE R0 nE a r z < 2 ^ dim :=
  qpeWord_lt hz (Nat.zero_le _) (Nat.zero_le _) hx hfit (0, 0) a r

/-! ## Commands on pure states -/

/-- **A command sends a pure state to the sum of its Kraus branches.** -/
theorem c_eval_kraus_pure {dim : Nat} (C : BaseCom dim) (v : Vec dim) :
    c_eval C (v * vᴴ) = ((krausList C).map fun K ↦ (K * v) * (K * v)ᴴ).sum := by
  rw [c_eval_eq_krausApply]
  unfold krausApply
  congr 1
  refine List.map_congr_left fun K _ ↦ ?_
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- A command on a sum over a list. -/
theorem c_eval_list_sum {dim : Nat} {ι : Type} (C : BaseCom dim) (L : List ι)
    (f : ι → DensityMat dim) :
    c_eval C ((L.map f).sum) = (L.map fun x ↦ c_eval C (f x)).sum := by
  induction L with
  | nil => simp [c_eval_zero]
  | cons x L ih => simp only [List.map_cons, List.sum_cons, c_eval_add, ih]

section Step

variable {dim xw wE R0 nE : Nat}

/-- **The window's Hadamards on a branch**: the uniform superposition of the exponent values. -/
theorem blk_hadamard (hx : xw + wE ≤ dim) (hfit : R0 + nE ≤ dim)
    (hdis : xw + wE ≤ R0 ∨ R0 + nE ≤ xw) (w r : Nat) (hw : w ≤ wE) (u : Nat → ℂ) :
    c_eval (hBandCom dim xw w)
        (blkVec dim xw wE R0 nE 0 r u * (blkVec dim xw wE R0 nE 0 r u)ᴴ) =
      (∑ a ∈ Finset.range (2 ^ w), hadS w • blkVec dim xw wE R0 nE a r u) *
        (∑ a ∈ Finset.range (2 ^ w), hadS w • blkVec dim xw wE R0 nE a r u)ᴴ := by
  have L := blkLayout (nE := nE) hdis
  have hP := had_pairAction dim xw w (by omega)
  have h := hP.on_sum (Finset.range (2 ^ dim)) u (fun z ↦ blkWord xw wE R0 nE 0 r z)
    (fun z hz ↦ ⟨blkWord_lt hx hfit 0 r (Finset.mem_range.mp hz),
      qpeWord_setWin L (0, 0) r w 0 hw (Nat.two_pow_pos w)⟩)
  have hvec : ∑ z ∈ Finset.range (2 ^ dim), u z •
        (hadS w • ∑ a ∈ Finset.range (2 ^ w),
          word dim (setRegN (blkWord xw wE R0 nE 0 r z) xw w a)) =
      ∑ a ∈ Finset.range (2 ^ w), hadS w • blkVec dim xw wE R0 nE a r u := by
    unfold blkVec
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun z _ ↦ ?_
    rw [show setRegN (blkWord xw wE R0 nE 0 r z) xw w a = blkWord xw wE R0 nE a r z from
      qpeWord_setWin L (0, 0) r w a hw (Finset.mem_range.mp ha), mul_comm]
  unfold blkVec at h ⊢
  rw [h]
  unfold blkVec at hvec
  rw [hvec]

/-- The stages' factor of the window at read position `p` on the exponent value `a`, for the
outcome word `b` on the branch of the records `r`. -/
noncomputable def blkFactor (nA p w r b a : Nat) : ℂ :=
  hadS w * windowFactor w (fun i ↦ (p + i) % nA) (fun _ ↦ qpeAngle) (qpeGuard p r) b
    (fun i ↦ a.testBit i)

/-- **The readout on the branches of the exponent values**: one branch per outcome word `b`,
with the exponent wires clear and the records `r + 2^p·b`. -/
theorem blk_read (hx : xw + wE ≤ dim) (hfit : R0 + nE ≤ dim)
    (hdis : xw + wE ≤ R0 ∨ R0 + nE ≤ xw) (nA p w r : Nat) (hwE : w ≤ wE) (hpn : p + w ≤ nE)
    (hr : r < 2 ^ p) (ua : Nat → Nat → ℂ) :
    c_eval (qpeRead dim xw R0 nA p w)
        ((∑ a ∈ Finset.range (2 ^ w), hadS w • blkVec dim xw wE R0 nE a r (ua a)) *
          (∑ a ∈ Finset.range (2 ^ w), hadS w • blkVec dim xw wE R0 nE a r (ua a))ᴴ) =
      ∑ b ∈ Finset.range (2 ^ w),
        blkVec dim xw wE R0 nE 0 (r + 2 ^ p * b)
            (fun z ↦ ∑ a ∈ Finset.range (2 ^ w), blkFactor nA p w r b a * ua a z) *
          (blkVec dim xw wE R0 nE 0 (r + 2 ^ p * b)
            (fun z ↦ ∑ a ∈ Finset.range (2 ^ w), blkFactor nA p w r b a * ua a z))ᴴ := by
  have L := blkLayout (nE := nE) hdis
  set S := Finset.range (2 ^ w) ×ˢ Finset.range (2 ^ dim) with hS
  set α : Nat × Nat → ℂ := fun x ↦ hadS w * ua x.1 x.2 with hα
  set F : Nat × Nat → Nat → Bool := fun x ↦ (blkWord xw wE R0 nE x.1 r x.2).testBit with hF
  have hmem : ∀ x ∈ S, x.1 < 2 ^ w := fun x hx' ↦ by
    simp only [hS, Finset.mem_product, Finset.mem_range] at hx'
    exact hx'.1
  have hvec : ∑ a ∈ Finset.range (2 ^ w), hadS w • blkVec dim xw wE R0 nE a r (ua a) =
      ∑ x ∈ S, α x • f_to_vec dim (F x) := by
    rw [hS, Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    unfold blkVec
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [smul_smul]
    rfl
  rw [hvec, ← superOf_eq_outer, qpeRead,
    windowCells_superOf dim _ _ _ _ _ (fun i b t ↦ qpeGuard p r i b t) S α F w
      (fun i hi ↦ by omega) (fun i hi ↦ by omega) (fun i hi ↦ by omega)
      (fun i hi t ht ↦ by omega)
      (fun i hi b x _ ↦ qpe_read_fresh L (0, 0) w p x.1 r b i hi hwE hr hpn)
      (fun i hi b x _ t ht ↦ by
        have ht' : t < (p + i) % nA := ht
        have := Nat.mod_le (p + i) nA
        show _ = qpeGuard p r i b t
        rw [show R0 + p + i - (1 + t) = R0 + (p + i - 1 - t) by omega]
        show windowOut (fun j ↦ xw + j) (fun j ↦ R0 + p + j) i b
          (qpeWord x.2 0 0 0 xw wE R0 nE (0, 0) x.1 r).testBit (R0 + (p + i - 1 - t)) = _
        rw [qpe_read_guard L (0, 0) w p x.1 r b i (p + i - 1 - t) hi hwE hr hpn (by omega),
          qpeGuard, ite_eq_left (by omega)])
      (fun i hi b b' hbb ↦ by
        funext t
        show qpeGuard p r i b t = qpeGuard p r i b' t
        unfold qpeGuard
        by_cases ht : t < p + i
        · rw [ite_eq_left ht, ite_eq_left ht, FormalRV.QParamSpec.QftInv.tb_band r b p _ hr,
            FormalRV.QParamSpec.QftInv.tb_band r b' p _ hr]
          split_ifs with h
          · rfl
          · exact hbb _ (by omega)
        · rw [ite_eq_right ht, ite_eq_right ht])]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have hb' := Finset.mem_range.mp hb
  rw [superOf_eq_outer]
  have hv : ∑ x ∈ S, (α x * windowFactor w (fun i ↦ (p + i) % nA) (fun _ ↦ qpeAngle)
        (fun i b t ↦ qpeGuard p r i b t) b
        (fun i ↦ windowOut (fun i ↦ xw + i) (fun i ↦ R0 + p + i) i b (F x) (xw + i))) •
        f_to_vec dim (windowOut (fun i ↦ xw + i) (fun i ↦ R0 + p + i) w b (F x)) =
      blkVec dim xw wE R0 nE 0 (r + 2 ^ p * b)
        (fun z ↦ ∑ a ∈ Finset.range (2 ^ w), blkFactor nA p w r b a * ua a z) := by
    unfold blkVec
    rw [hS, Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ha' := Finset.mem_range.mp ha
    have hlab : windowOut (fun i ↦ xw + i) (fun i ↦ R0 + p + i) w b (F (a, z)) =
        (blkWord xw wE R0 nE 0 (r + 2 ^ p * b) z).testBit :=
      qpeWord_readOut L (0, 0) w p a r b hwE ha' hr hb' hpn
    have hfac : windowFactor w (fun i ↦ (p + i) % nA) (fun _ ↦ qpeAngle)
        (fun i b t ↦ qpeGuard p r i b t) b
        (fun i ↦ windowOut (fun i ↦ xw + i) (fun i ↦ R0 + p + i) i b (F (a, z)) (xw + i)) =
        windowFactor w (fun i ↦ (p + i) % nA) (fun _ ↦ qpeAngle) (qpeGuard p r) b
          (fun i ↦ a.testBit i) := by
      unfold windowFactor
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      beta_reduce
      rw [hF]
      beta_reduce
      show stageFactor _ _ _ _ (windowOut (fun j ↦ xw + j) (fun j ↦ R0 + p + j) i b
        (qpeWord z 0 0 0 xw wE R0 nE (0, 0) a r).testBit (xw + i)) = _
      rw [qpe_read_data L (0, 0) w p a r b i (Finset.mem_range.mp hi) hwE hpn]
    rw [hfac, hlab, hα]
    unfold blkFactor
    congr 1
    ring
  rw [hv]

/-- The amplitudes after one window, on the branch of the Kraus operator with blocks `Λ` and the
outcome word `b`: the exponent values' blocks, weighted by the stages' factors. -/
noncomputable def blkNext (Λ : Nat → (Nat → ℂ) → Nat → ℂ) (nA p w r b : Nat) (u : Nat → ℂ) :
    Nat → ℂ :=
  fun z ↦ ∑ a ∈ Finset.range (2 ^ w), blkFactor nA p w r b a * Λ a u z

/-- **One window on a branch.**  The Hadamards, a window whose Kraus operators act on the
exponent values by the blocks `Λ K`, and the readout of `w` bits send the branch of the records
`r < 2^p` to one branch per Kraus operator and outcome word. -/
theorem blk_window_step (hx : xw + wE ≤ dim) (hfit : R0 + nE ≤ dim)
    (hdis : xw + wE ≤ R0 ∨ R0 + nE ≤ xw) (M : BaseCom dim)
    (Λ : Square dim → Nat → (Nat → ℂ) → Nat → ℂ) (nA p w r : Nat) (hwE : w ≤ wE)
    (hpn : p + w ≤ nE) (hr : r < 2 ^ p) (u : Nat → ℂ)
    (hΛ : ∀ K ∈ krausList M, ∀ a < 2 ^ w,
      K * blkVec dim xw wE R0 nE a r u = blkVec dim xw wE R0 nE a r (Λ K a u)) :
    c_eval (qpeRead dim xw R0 nA p w) (c_eval M (c_eval (hBandCom dim xw w)
        (blkVec dim xw wE R0 nE 0 r u * (blkVec dim xw wE R0 nE 0 r u)ᴴ))) =
      ((krausList M).map fun K ↦ ∑ b ∈ Finset.range (2 ^ w),
        blkVec dim xw wE R0 nE 0 (r + 2 ^ p * b) (blkNext (Λ K) nA p w r b u) *
          (blkVec dim xw wE R0 nE 0 (r + 2 ^ p * b) (blkNext (Λ K) nA p w r b u))ᴴ).sum := by
  rw [blk_hadamard hx hfit hdis w r hwE u, c_eval_kraus_pure, c_eval_list_sum]
  congr 1
  refine List.map_congr_left fun K hK ↦ ?_
  have hKv : K * ∑ a ∈ Finset.range (2 ^ w), hadS w • blkVec dim xw wE R0 nE a r u =
      ∑ a ∈ Finset.range (2 ^ w), hadS w • blkVec dim xw wE R0 nE a r (Λ K a u) := by
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Matrix.mul_smul, hΛ K hK a (Finset.mem_range.mp ha)]
  rw [hKv]
  exact blk_read hx hfit hdis nA p w r hwE hpn hr (fun a ↦ Λ K a u)

end Step

#verify_clean c_eval_kraus_pure
#verify_clean c_eval_list_sum
#verify_clean blk_hadamard
#verify_clean blk_read
#verify_clean blk_window_step

end FormalRV.Audit.Shared.Semiclassical
