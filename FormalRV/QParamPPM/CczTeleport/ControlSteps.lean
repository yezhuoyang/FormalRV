import FormalRV.QParamPPM.CczTeleport.Block

/-!
# The template's classically controlled steps on branch sums

* `Within S K`: `K` commutes on every wire outside `S`; closed under the operations the template
  uses (`Within.mul`, `.add`, `.smul`, `.one`, `.pad`, `.projHalf`, `.ite`, `.eigP`, `.eigM`).
* `cond_one`: a record-controlled command on one branch of definite record.
* `frame_step`, `block_step`, `nested_step`: a frame, a `CZ` block and a doubly controlled frame
  on a branch sum.
* `flip_supp_self`, `flip_supp_other`: a written record.
-/

set_option autoImplicit false

namespace FormalRV.QParamPPM.CczTeleport

open Matrix
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamPPM.MeasureResetCore FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.QParamPPM.GenericQuarterChannel
open FormalRV.QParamPPM.GenericTChannel (projHalf_eq_halfProj)
open FormalRV.Compile.Passes.Fusion
open FormalRV.PauliRotation (projHalf)

variable {dim : Nat}

/-! ## Operators on a set of wires -/

theorem CommutesAt.add' {r : Nat} {A B : Square dim} (hA : CommutesAt A r) (hB : CommutesAt B r) :
    CommutesAt (A + B) r := fun V ↦ by rw [Matrix.add_mul, Matrix.mul_add, hA V, hB V]

theorem CommutesAt.smul' {r : Nat} {A : Square dim} (c : ℂ) (hA : CommutesAt A r) :
    CommutesAt (c • A) r := fun V ↦ by rw [Matrix.smul_mul, Matrix.mul_smul, hA V]

theorem CommutesAt.one' (r : Nat) : CommutesAt (1 : Square dim) r := fun V ↦ by simp

/-- `K` commutes on every wire outside `S`. -/
def Within (S : List Nat) (K : Square dim) : Prop := ∀ w, w ∉ S → CommutesAt K w

namespace Within

variable {S : List Nat}

theorem one : Within (dim := dim) S 1 := fun w _ ↦ CommutesAt.one' w

theorem mul {A B : Square dim} (hA : Within S A) (hB : Within S B) : Within S (A * B) :=
  fun w hw ↦ CommutesAt.mul (hA w hw) (hB w hw)

theorem add {A B : Square dim} (hA : Within S A) (hB : Within S B) : Within S (A + B) :=
  fun w hw ↦ CommutesAt.add' (hA w hw) (hB w hw)

theorem smul {A : Square dim} (c : ℂ) (hA : Within S A) : Within S (c • A) :=
  fun w hw ↦ CommutesAt.smul' c (hA w hw)

theorem pad {q : Nat} (hq : q ∈ S) (V : Matrix (Fin 2) (Fin 2) ℂ) : Within (dim := dim) S (pad_u dim q V) :=
  fun w hw ↦ pad_commutesAt (fun h ↦ hw (by subst h; exact hq)) V

theorem projHalf' {A : Square dim} (hA : Within S A) (b : Bool) : Within S (projHalf A b) := by
  intro w hw
  rw [projHalf_eq_halfProj]
  exact (hA w hw).halfProj _

theorem ite {p : Prop} [Decidable p] {A : Square dim} (hA : Within S A) :
    Within S (if p then A else 1) := by
  split_ifs
  · exact hA
  · exact one

theorem eigP' {A : Square dim} (hA : Within S A) : Within S (eigP A) := by
  unfold eigP; exact smul _ (add one hA)

theorem eigM' {A : Square dim} (hA : Within S A) : Within S (eigM A) := by
  unfold eigM
  rw [sub_eq_add_neg, ← neg_one_smul ℂ A]
  exact smul _ (add one (smul _ hA))

theorem proj {S : List Nat} {q : Nat} (hq : q ∈ S) (b : Bool) :
    Within (dim := dim) S (BaseUCom.proj q dim b) := pad hq _

theorem diag3' {A B C : Square dim} (hA : Within S A) (hB : Within S B) (hC : Within S C)
    (f : Bool → Bool → Bool → ℂ) : Within S (diag3 A B C f) := by
  intro w hw
  unfold diag3
  have hsum : ∀ (s : Finset Bool) (g : Bool → Square dim), (∀ i ∈ s, CommutesAt (g i) w) →
      CommutesAt (∑ i ∈ s, g i) w := by
    intro s g hg
    classical
    induction s using Finset.induction_on with
    | empty => intro V; simp
    | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact CommutesAt.add' (hg a (Finset.mem_insert_self a s))
          (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
  refine hsum _ _ fun p _ ↦ hsum _ _ fun q _ ↦ hsum _ _ fun r _ ↦ ?_
  have he : ∀ (P : Square dim) (b : Bool), Within S P → Within S (eproj P b) := by
    intro P b hP; cases b
    · exact eigP' hP
    · exact eigM' hP
  exact ((he A p hA).mul (he B q hB) |>.mul (he C r hC) |> smul (f p q r)) w hw

end Within

/-! ## Records -/

theorem flip_supp_self {r : Nat} (hr : r < dim) (b : Bool) {σ : DensityMat dim}
    (h : SuppAt dim r false σ) : SuppAt dim r b (flip r b σ) := by
  cases b
  · exact h
  · simpa only [flip, if_true, conjBy, pad_u_conjTranspose, σx_conjTranspose] using
      suppAt_flip_ft hr h

theorem flip_supp_other {r w : Nat} (hrw : r ≠ w) (b b' : Bool) {σ : DensityMat dim}
    (h : SuppAt dim w b' σ) : SuppAt dim w b' (flip r b σ) := by
  cases b
  · exact h
  · simpa only [flip, if_true, conjBy, pad_u_conjTranspose, σx_conjTranspose] using
      suppAt_X_other hrw h

/-! ## One branch -/

theorem cond_one (r : Nat) (Q : BaseCom dim) (b : Bool) {S : DensityMat dim}
    (h : SuppAt dim r b S) :
    c_eval (Com.meas r Q Com.cskip) S = if b then c_eval Q S else S := by
  rw [c_eval_meas, c_eval_skip_rw]
  simp only [BaseUCom.proj_conjTranspose]
  have hk := suppAt_kill h
  cases b
  · simp only [Bool.not_false] at hk
    rw [hk, c_eval_zero', zero_add, suppAt_keep h]
    rfl
  · simp only [Bool.not_true] at hk
    rw [hk, add_zero, suppAt_keep h]
    rfl

/-! ## The steps -/

section steps

variable {ι : Type*} [Fintype ι]

/-- A frame `D` when the record `r` is set. -/
theorem frame_step (r : Nat) (F : BaseCom dim) (D : Square dim)
    (hF : ∀ σ, c_eval F σ = conjBy D σ) (WJ : List Nat) (hDJ : ∀ w ∈ WJ, CommutesAt D w)
    (G : ι → DensityMat dim → DensityMat dim) (hG : ∀ i, LocalJ WJ (G i)) (hrJ : r ∉ WJ)
    (K : ι → Square dim) (hK : ∀ i, CommutesAt (K i) r) (T : ι → DensityMat dim)
    (sel : ι → Bool) (hT : ∀ i, SuppAt dim r (sel i) (T i)) :
    c_eval (Com.meas r F Com.cskip) (∑ i, G i (conjBy (K i) (T i))) =
      ∑ i, G i (conjBy ((if sel i then D else 1) * K i) (T i)) := by
  refine cond_step r F _ _ sel (fun i ↦ (hG i).supp hrJ _
    (suppAt_conjBy _ ((hK i).proj _) (hT i))) (fun i hi ↦ ?_) (fun i hi ↦ ?_)
  · rw [hF, (hG i).conj hDJ, hi, if_pos rfl, conjBy_mul]
  · simp only [hi, Bool.false_eq_true, if_false, Matrix.one_mul]

/-- A gadget block, `C` and then its junk `J`, when the record `r` is set. -/
theorem block_step (r : Nat) (B : BaseCom dim) (C : Square dim) (J : DensityMat dim → DensityMat dim)
    (WB : List Nat) (hB : ∀ σ, CleanOn dim WB σ → c_eval B σ = J (conjBy C σ))
    (WJ : List Nat) (hCJ : ∀ w ∈ WJ, CommutesAt C w)
    (G : ι → DensityMat dim → DensityMat dim) (hG : ∀ i, LocalJ WJ (G i)) (hrJ : r ∉ WJ)
    (hWBJ : ∀ w ∈ WB, w ∉ WJ)
    (K : ι → Square dim) (hK : ∀ i, CommutesAt (K i) r) (hKB : ∀ i, ∀ w ∈ WB, CommutesAt (K i) w)
    (T : ι → DensityMat dim) (sel : ι → Bool) (hT : ∀ i, SuppAt dim r (sel i) (T i))
    (hTB : ∀ i, CleanOn dim WB (T i)) :
    c_eval (Com.meas r B Com.cskip) (∑ i, G i (conjBy (K i) (T i))) =
      ∑ i, (if sel i then J ∘ G i else G i) (conjBy ((if sel i then C else 1) * K i) (T i)) := by
  refine cond_step r B _ _ sel (fun i ↦ (hG i).supp hrJ _
    (suppAt_conjBy _ ((hK i).proj _) (hT i))) (fun i hi ↦ ?_) (fun i hi ↦ ?_)
  · have hc : CleanOn dim WB (G i (conjBy (K i) (T i))) := fun w hw ↦
      (hG i).supp (hWBJ w hw) false (suppAt_conjBy _ ((hKB i w hw).proj false) (hTB i w hw))
    rw [hB _ hc, (hG i).conj hCJ, hi, if_pos rfl, if_pos rfl, conjBy_mul]
    rfl
  · simp only [hi, Bool.false_eq_true, if_false, Matrix.one_mul]

/-- A frame `D` when both records `r₁` and `r₂` are set. -/
theorem nested_step (r₁ r₂ : Nat) (F : BaseCom dim) (D : Square dim)
    (hF : ∀ σ, c_eval F σ = conjBy D σ) (WJ : List Nat) (hDJ : ∀ w ∈ WJ, CommutesAt D w)
    (G : ι → DensityMat dim → DensityMat dim) (hG : ∀ i, LocalJ WJ (G i))
    (hr₁J : r₁ ∉ WJ) (hr₂J : r₂ ∉ WJ)
    (K : ι → Square dim) (hK₁ : ∀ i, CommutesAt (K i) r₁) (hK₂ : ∀ i, CommutesAt (K i) r₂)
    (T : ι → DensityMat dim) (sel₁ sel₂ : ι → Bool) (hT₁ : ∀ i, SuppAt dim r₁ (sel₁ i) (T i))
    (hT₂ : ∀ i, SuppAt dim r₂ (sel₂ i) (T i)) :
    c_eval (Com.meas r₁ (Com.meas r₂ F Com.cskip) Com.cskip) (∑ i, G i (conjBy (K i) (T i))) =
      ∑ i, G i (conjBy ((if sel₁ i && sel₂ i then D else 1) * K i) (T i)) := by
  refine cond_step r₁ _ _ _ sel₁ (fun i ↦ (hG i).supp hr₁J _
    (suppAt_conjBy _ ((hK₁ i).proj _) (hT₁ i))) (fun i hi ↦ ?_) (fun i hi ↦ ?_)
  · rw [cond_one r₂ F (sel₂ i) ((hG i).supp hr₂J _ (suppAt_conjBy _ ((hK₂ i).proj _) (hT₂ i))),
      hi, Bool.true_and]
    cases sel₂ i
    · simp only [Bool.false_eq_true, if_false, Matrix.one_mul]
    · simp only [if_true]
      rw [hF, (hG i).conj hDJ, conjBy_mul]
  · simp only [hi, Bool.false_and, Bool.false_eq_true, if_false, Matrix.one_mul]

end steps

end FormalRV.QParamPPM.CczTeleport
