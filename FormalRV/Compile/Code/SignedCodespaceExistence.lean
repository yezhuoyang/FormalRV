import FormalRV.Compile.Code.CodeRankQuantum
import FormalRV.Compile.Code.PauliTrace
import FormalRV.Compile.Code.FastEncodingCompleteness
import Mathlib.Data.List.Sublists
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Existence of signed stabilizer code vectors from the declaration

This module proves the existence of signed stabilizer code vectors at the declaration level, without an
encoder receipt. The ordered projector expansion (`projector_eq_prod`) retains redundant checks and all
signed dependencies, and its trace is positive (`projector_trace_positive`, `projector_ne_zero`).
`nonzero_codespace` shows signed consistency suffices for a nonzero checked codespace, and
`signed_consistent_iff` that it is also necessary.
-/

namespace FormalRV.Compile.SignedCodespaceExistence

open FormalRV.QParamQEC.Syntax FormalRV.Framework.PauliSem FormalRV.Framework.PPMUpdate
open CodeInterpretation CodeRankCertificate SignedPauliMatrix EncodingCompleteness
open scoped BigOperators

private theorem expand {A R : Type*} [Semiring R] (f : A → R) (xs : List A) :
    (xs.map (fun a ↦ 1 + f a)).prod =
      (xs.sublists'.map (fun ys ↦ (ys.map f).prod)).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
      simp only [List.map_cons, List.prod_cons, List.sublists'_cons, List.map_append,
        List.sum_append, List.map_map, Function.comp_def]
      simp only [List.sum_map_mul_left]
      rw [← ih, add_mul, one_mul]

private theorem filter_sublist {A : Type*} [DecidableEq A] {ys xs : List A}
    (h : ys.Sublist xs) (hn : xs.Nodup) : xs.filter (fun a ↦ decide (a ∈ ys)) = ys := by
  induction h with
  | slnil => simp
  | @cons ys xs a h ih =>
      have ha : a ∉ ys := fun hm ↦ (List.nodup_cons.mp hn).1 (h.subset hm)
      simp [ha, ih (List.nodup_cons.mp hn).2]
  | @cons_cons ys xs a h ih =>
      have ha := (List.nodup_cons.mp hn).1
      rw [List.filter_cons_of_pos (by simp)]
      congr 1
      calc
        _ = xs.filter (fun b ↦ decide (b ∈ ys)) := by
          apply List.filter_congr
          intro b hb
          have hba : b ≠ a := fun he ↦ ha (he ▸ hb)
          simp [hba]
        _ = ys := ih (List.nodup_cons.mp hn).2

private theorem word_width (n : Nat) (words : List PauliString)
    (hw : ∀ p ∈ words, p.ops.length = n) (initial : PauliString)
    (hi : initial.ops.length = n) :
    (words.foldl PauliString.mul initial).ops.length = n := by
  induction words generalizing initial with
  | nil => exact hi
  | cons p ps ih =>
      exact ih (fun q hq ↦ hw q (by simp [hq])) _
        (mul_length_eq initial p n hi (hw p (by simp)))

private theorem subword_trace (code : CodeBlock) (hs : SignedConsistent code)
    (ys : List (Fin code.stabs.length)) (hy : ys.Sublist (List.finRange code.stabs.length)) :
    Matrix.trace ((ys.map fun i ↦ signedMatrix code.n
      (denseOper code.n code.stabs[i.val])).prod) =
        if (selectedProduct code (fun i ↦ decide (i ∈ ys))).ops =
          List.replicate code.n .I then (2 : ℂ) ^ code.n else 0 := by
  have hf := filter_sublist hy (List.nodup_finRange _)
  have hp : selectedProduct code (fun i ↦ decide (i ∈ ys)) =
      (ys.map fun i ↦ denseOper code.n code.stabs[i.val]).foldl PauliString.mul
        (PauliString.identity code.n) := by
    simp only [selectedProduct, hf, List.foldl_map]
    rfl
  have hw : ∀ p ∈ ys.map (fun i ↦ denseOper code.n code.stabs[i.val]),
      p.ops.length = code.n := by
    intro p hm
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm
    simp [denseOper]
  have hm := PauliWordMatrix.signedMatrix_product code.n _ hw
  rw [← hp] at hm
  simp only [List.map_map, Function.comp_def] at hm
  rw [← hm, PauliTrace.signed_trace code.n _ (by
    rw [hp]
    exact word_width code.n _ hw _ (by simp [PauliString.identity]))]
  split
  · rename_i hi
    rw [hs _ hi]
    simp [phaseScalar]
  · rfl

theorem projector_eq_prod (n : Nat) (ops : List CodeOper) :
    projectorSum n ops = (ops.map (fun op ↦ 1 + signedMatrix n (denseOper n op))).prod := by
  induction ops with
  | nil => rfl
  | cons op ops ih => simp only [projectorSum, List.map_cons, List.prod_cons, ih]

/-- At least the empty selected word contributes the strictly positive identity trace.
Every other contribution is zero or the same positive trace, even for redundant rows. -/
theorem projector_trace_positive (code : CodeBlock) (hs : SignedConsistent code) :
    0 < (Matrix.trace (projectorSum code.n code.stabs)).re := by
  classical
  let is := List.finRange code.stabs.length
  let f := fun i : Fin code.stabs.length ↦ signedMatrix code.n
    (denseOper code.n code.stabs[i.val])
  have he : projectorSum code.n code.stabs =
      (is.sublists'.map (fun ys ↦ (ys.map f).prod)).sum := by
    rw [projector_eq_prod]
    have hmap : is.map (fun i ↦ 1 + f i) =
        code.stabs.map (fun op ↦ 1 + signedMatrix code.n (denseOper code.n op)) := by
      simpa only [is, f, List.map_map, Function.comp_def] using!
        congrArg (List.map (fun op ↦ 1 + signedMatrix code.n (denseOper code.n op)))
          (List.map_getElem_finRange code.stabs)
    rw [← hmap, expand]
  let terms := is.sublists'.map (fun ys ↦ (Matrix.trace (ys.map f).prod).re)
  have hpow : ((2 : ℂ) ^ code.n).re = (2 : ℝ) ^ code.n := by
    change (Complex.ofReal 2 ^ code.n).re = _
    rw [← Complex.ofReal_pow]
    rfl
  have htrace : (Matrix.trace (projectorSum code.n code.stabs)).re = terms.sum := by
    rw [he, Matrix.trace_list_sum]
    change Complex.reAddGroupHom _ = _
    rw [map_list_sum]
    simp only [List.map_map, Function.comp_def, terms]
    rfl
  have hn : ∀ x ∈ terms, 0 ≤ x := by
    intro x hx
    obtain ⟨ys, hy, rfl⟩ := List.mem_map.mp hx
    have ht := subword_trace code hs ys (List.mem_sublists'.mp hy)
    change 0 ≤ (Matrix.trace (ys.map f).prod).re
    rw [show Matrix.trace (ys.map f).prod = _ from ht]
    split
    · rw [hpow]
      positivity
    · exact le_rfl
  have hi : (2 : ℝ) ^ code.n ∈ terms := by
    apply List.mem_map.mpr
    refine ⟨[], List.mem_sublists'.mpr (List.nil_sublist _), ?_⟩
    simpa using! hpow
  rw [htrace]
  exact lt_of_lt_of_le (by positivity) (List.single_le_sum hn _ hi)

theorem projector_ne_zero (code : CodeBlock) (hs : SignedConsistent code) :
    projectorSum code.n code.stabs ≠ 0 := by
  intro hz
  have hp := projector_trace_positive code hs
  rw [hz, Matrix.trace_zero, Complex.zero_re] at hp
  exact (lt_irrefl 0) hp

/-- Some computational seed produces a nonzero column in the actual exact sparse projector. -/
theorem sparse_seed_exists (code : CodeBlock) (hs : SignedConsistent code) :
    ∃ seed, FastEncodingCompleteness.values
      (FastEncodingCompleteness.projector code.n code.stabs seed) ≠ 0 := by
  by_contra h
  apply projector_ne_zero code hs
  have hz : exactProjectorSum code.n code.stabs = 0 := by
    funext i j
    have hj := not_exists.mp h j
    simp only [not_not, FastEncodingCompleteness.values_projector,
      Matrix.mulVec_single_one] at hj
    exact congrFun hj i
  rw [← exactProjectorSum_correct, hz, map_zero]

theorem projector_left_fixed (n : Nat) (ops : List CodeOper)
    (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (hself : A * A = 1)
    (ha : ∃ op ∈ ops, signedMatrix n (denseOper n op) = A)
    (hc : ∀ op ∈ ops, A * signedMatrix n (denseOper n op) =
      signedMatrix n (denseOper n op) * A) : A * projectorSum n ops = projectorSum n ops := by
  induction ops with
  | nil => simp at ha
  | cons op ops ih =>
      obtain ⟨g, hg, he⟩ := ha
      rcases List.mem_cons.mp hg with rfl | hg
      · rw [projectorSum, he, ← mul_assoc, mul_add, mul_one, hself, add_comm A 1]
      · have hcomm : A * (1 + signedMatrix n (denseOper n op)) =
            (1 + signedMatrix n (denseOper n op)) * A := by
          rw [mul_add, add_mul, mul_one, one_mul, hc op (by simp)]
        rw [projectorSum, ← mul_assoc, hcomm, mul_assoc,
          ih ⟨g, hg, he⟩ (fun p hp ↦ hc p (by simp [hp]))]

/-- The declaration check makes every column of the projector a common fixed vector. -/
theorem checked_projector_fixed (code : CodeBlock) (hc : checkCode code = true)
    (op : CodeOper) (ho : op ∈ code.stabs) :
    signedMatrix code.n (denseOper code.n op) * projectorSum code.n code.stabs =
      projectorSum code.n code.stabs := by
  obtain ⟨c, hi, _, _⟩ := checkCode_sound code hc
  have hm : ∀ p ∈ code.stabs, denseOper code.n p ∈ c.checks := by
    intro p hp
    rw [interpreted_checks code c hi]
    exact List.mem_map.mpr ⟨p, hp, rfl⟩
  have hp := checked_parents_quantum code hc c hi _ (hm op ho)
  exact projector_left_fixed code.n code.stabs _ hp.2.1 ⟨op, ho, rfl⟩
    (fun p hmem ↦ hp.2.2 _ (hm p hmem))

/-- Signed consistency is sufficient, as well as necessary, for a nonzero checked codespace.
This conclusion uses only declaration properties, never an accepted encoding witness. -/
theorem nonzero_codespace (code : CodeBlock) (hc : checkCode code = true)
    (hs : SignedConsistent code) : ∃ v, v ≠ 0 ∧ Codespace code v := by
  classical
  have hm := projector_ne_zero code hs
  obtain ⟨j, hj⟩ : ∃ j, (fun i ↦ projectorSum code.n code.stabs i j) ≠ 0 := by
    by_contra h
    apply hm
    funext i j
    exact congrFun (not_not.mp (not_exists.mp h j)) i
  refine ⟨_, hj, ?_⟩
  intro op hop
  funext i
  exact congrFun (congrFun (checked_projector_fixed code hc op hop) i) j

theorem signed_consistent_iff (code : CodeBlock) (hc : checkCode code = true) :
    SignedConsistent code ↔ ∃ v, v ≠ 0 ∧ Codespace code v := by
  refine ⟨nonzero_codespace code hc, ?_⟩
  rintro ⟨v, hv, hf⟩
  exact CodeRankQuantum.signed_consistent_of_nonzero_fixed code v hv
    (fun i ↦ hf _ (List.getElem_mem i.isLt))

#verify_clean subword_trace
#verify_clean projector_eq_prod
#verify_clean projector_trace_positive
#verify_clean projector_ne_zero
#verify_clean sparse_seed_exists
#verify_clean projector_left_fixed
#verify_clean checked_projector_fixed
#verify_clean nonzero_codespace
#verify_clean signed_consistent_iff

end FormalRV.Compile.SignedCodespaceExistence
