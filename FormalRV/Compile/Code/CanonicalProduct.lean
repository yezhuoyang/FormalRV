import FormalRV.QEC.LatticeSurgery.XSurgeryBuilder
import FormalRV.QEC.LDPCWeight
import FormalRV.Verifier.ProofGate

/-!
# The code constructed by a canonical product measurement

The OCaml `canonical_product` descriptor retains each distinct operand block once and adds
one surgery data qubit. Its two new checks are `P * X[a]` and `X[a]`. This module proves the
CSS specialization of that construction for arbitrary input matrices and logical support,
and bounds the row and column weights of the merged code by those of the input (`merged_is_qldpc`).
It does not assume a surface layout, enumerate code sizes, or assert a merged distance.

The input `q` is the direct sum of the distinct physical blocks, not one copy per Pauli factor.
Mixed Pauli targets have the operator semantics in `QEC.Semantics.CanonicalSurgery`; they need
a general stabilizer representation rather than an X/Z check-matrix pair.
-/

namespace FormalRV.Compile.CanonicalProduct

open FormalRV.Framework FormalRV.Framework.LDPC FormalRV.QEC

private theorem hcat_single_zero (rows : BoolMat) :
    hcat rows (List.replicate rows.length [false]) = rows.map (· ++ [false]) := by
  induction rows with
  | nil => rfl
  | cons r rs ih => simpa [hcat, List.replicate_succ] using ih

/-- Every retained X stabilizer acts trivially on the new data ancilla. -/
theorem merged_hx (q : QECCode) (p : BoolVec) (rounds bound : Nat) :
    (canonicalXSurgery q p rounds bound).merged_hx =
      q.hx.map (· ++ [false]) ++ [p ++ [true], zero_vec q.n ++ [true]] := by
  rfl

/-- Every retained Z stabilizer acts trivially on the new data ancilla. -/
theorem merged_hz (q : QECCode) (p : BoolVec) (rounds bound : Nat) :
    (canonicalXSurgery q p rounds bound).merged_hz = q.hz.map (· ++ [false]) := by
  simpa [canonicalXSurgery, SurgeryGadget.merged_hz, vcat] using hcat_single_zero q.hz

/-- The surgery data qubit is part of the merged code's physical dimension. -/
theorem merged_n (q : QECCode) (p : BoolVec) (rounds bound : Nat) :
    (canonicalXSurgery q p rounds bound).merged_n = q.n + 1 := rfl

private theorem dot_append_false (a b : BoolVec) (x : Bool)
    (h : a.length = b.length) :
    dotBit (a ++ [x]) (b ++ [false]) = dotBit a b := by
  simp [dotBit, List.zip_append h, List.countP_append]

private theorem dot_zero (n : Nat) (b : BoolVec) : dotBit (zero_vec n) b = false := by
  have hc : ((zero_vec n).zip b).countP (fun p ↦ p.1 && p.2) = 0 := by
    apply List.countP_eq_zero.mpr
    intro p hp
    have hz : p.1 = false := List.eq_of_mem_replicate (List.of_mem_zip hp).1
    simp [hz]
  simp [dotBit, hc]

/-- The canonical merged code has commuting X/Z checks whenever the input code is CSS and
the requested X operator commutes with all input Z checks. This is parametric in the code. -/
theorem merged_is_css (q : QECCode) (p : BoolVec) (rounds bound : Nat)
    (hx : matrix_has_n_cols q.hx q.n = true)
    (hz : matrix_has_n_cols q.hz q.n = true)
    (hp : p.length = q.n)
    (hcss : orthogonal q.hx q.hz = true)
    (hlogical : ∀ z ∈ q.hz, dotBit p z = false) :
    (canonicalXSurgery q p rounds bound).merged_is_css = true := by
  rw [SurgeryGadget.merged_is_css, merged_hx, merged_hz, orthogonal_iff]
  have hxlen : ∀ x ∈ q.hx, x.length = q.n := by
    simpa [matrix_has_n_cols] using hx
  have hzlen : ∀ z ∈ q.hz, z.length = q.n := by
    simpa [matrix_has_n_cols] using hz
  intro x hxm z hzm
  obtain ⟨z, hzmem, rfl⟩ := List.mem_map.mp hzm
  rcases List.mem_append.mp hxm with hold | hnew
  · obtain ⟨x, hxmem, rfl⟩ := List.mem_map.mp hold
    rw [dot_append_false x z false ((hxlen x hxmem).trans (hzlen z hzmem).symm)]
    exact (orthogonal_iff _ _).mp hcss x hxmem z hzmem
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hnew
    rcases hnew with rfl | rfl
    · rw [dot_append_false p z true (hp.trans (hzlen z hzmem).symm)]
      exact hlogical z hzmem
    · rw [dot_append_false (zero_vec q.n) z true (by simp [zero_vec, hzlen z hzmem])]
      exact dot_zero q.n z

/-- The canonical merged code is qLDPC with bound `bound` when the rows of the input code, the
measured support with its ancilla entry, and every input column with one more entry are within the
bound. The two new checks put two entries in the ancilla column, so the bound is at least 2. -/
theorem merged_is_qldpc (q : QECCode) (p : BoolVec) (rounds bound : Nat)
    (hx : matrix_has_n_cols q.hx q.n = true)
    (hz : matrix_has_n_cols q.hz q.n = true)
    (hp : p.length = q.n)
    (hrx : ∀ row ∈ q.hx, (row.filter id).length ≤ bound)
    (hrz : ∀ row ∈ q.hz, (row.filter id).length ≤ bound)
    (hrp : (p.filter id).length + 1 ≤ bound)
    (hcx : ∀ j < q.n, columnWeight q.hx j + 1 ≤ bound)
    (hcz : ∀ j < q.n, columnWeight q.hz j ≤ bound)
    (hb : 2 ≤ bound) :
    (canonicalXSurgery q p rounds bound).merged_is_qldpc = true := by
  have hxlen : ∀ x ∈ q.hx, x.length = q.n := by simpa [matrix_has_n_cols] using hx
  have hzlen : ∀ z ∈ q.hz, z.length = q.n := by simpa [matrix_has_n_cols] using hz
  rw [SurgeryGadget.merged_is_qldpc, Bool.and_eq_true, merged_hx, merged_hz, merged_n]
  show is_qldpc _ (q.n + 1) bound = true ∧ is_qldpc _ (q.n + 1) bound = true
  rw [is_qldpc_iff, is_qldpc_iff]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro row hrow
    rcases List.mem_append.mp hrow with hold | hnew
    · obtain ⟨x, hxm, rfl⟩ := List.mem_map.mp hold
      rw [weight_snoc_false]
      exact hrx x hxm
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hnew
      rcases hnew with rfl | rfl
      · rw [weight_snoc_true]
        exact hrp
      · rw [weight_snoc_true, weight_zero_vec]
        omega
  · intro j hj
    rw [columnWeight_append]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · rw [columnWeight_map_snoc q.hx q.n false hxlen hlt]
      have h2 : columnWeight [p ++ [true], zero_vec q.n ++ [true]] j ≤ 1 := by
        have h0 : columnWeight [zero_vec q.n ++ [true]] j = 0 := by
          simp [columnWeight, zero_vec_append_getElem? q.n [true] hlt]
        have h1 : columnWeight [p ++ [true]] j ≤ 1 := List.countP_le_length
        have h := columnWeight_append [p ++ [true]] [zero_vec q.n ++ [true]] j
        simp only [List.cons_append, List.nil_append] at h
        omega
      have := hcx j hlt
      omega
    · rw [columnWeight_map_snoc_false q.hx q.n hxlen]
      have h2 : columnWeight [p ++ [true], zero_vec q.n ++ [true]] q.n = 2 := by
        simp only [columnWeight, List.countP_cons, List.countP_nil, zero_vec_snoc_getElem?]
        rw [← hp]
        simp
      omega
  · intro row hrow
    obtain ⟨z, hzm, rfl⟩ := List.mem_map.mp hrow
    rw [weight_snoc_false]
    exact hrz z hzm
  · intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · rw [columnWeight_map_snoc q.hz q.n false hzlen hlt]
      exact hcz j hlt
    · rw [columnWeight_map_snoc_false q.hz q.n hzlen]
      exact Nat.zero_le _

private theorem skip_old_checks (rows tail : BoolMat) (sel : BoolVec) :
    row_combination (zero_vec rows.length ++ sel) (rows ++ tail) =
      row_combination sel tail := by
  induction rows with
  | nil => rfl
  | cons r rs ih => simpa [zero_vec, row_combination, List.replicate_succ] using ih

private theorem cancel_ancilla (p : BoolVec) :
    vec_xor (p ++ [true]) (zero_vec p.length ++ [true]) = p ++ [false] := by
  induction p with
  | nil => rfl
  | cons b bs ih =>
      cases b <;> simpa [vec_xor, zero_vec, List.replicate_succ] using ih

/-- The two new outcomes decode to the requested data operator; the ancilla cancels.
This proves the actual builder's row-span witness for every support, rather than test sizes. -/
theorem targets_logical_correctly (q : QECCode) (p : BoolVec) (rounds bound : Nat)
    (hp : p.length = q.n) :
    (canonicalXSurgery q p rounds bound).targets_logical_correctly = true := by
  apply decide_eq_true
  change row_combination (zero_vec q.hx.length ++ [true, true])
    (canonicalXSurgery q p rounds bound).merged_hx = p ++ [false]
  rw [merged_hx]
  have hskip := skip_old_checks (q.hx.map (· ++ [false]))
    [p ++ [true], zero_vec q.n ++ [true]] [true, true]
  simp only [List.length_map] at hskip
  rw [hskip]
  simp only [row_combination]
  rw [← hp]
  simpa using cancel_ancilla p

/-- The emitted matrices have the advertised width, including the surgery data ancilla. -/
theorem merged_widths (q : QECCode) (p : BoolVec) (rounds bound : Nat)
    (hx : matrix_has_n_cols q.hx q.n = true)
    (hz : matrix_has_n_cols q.hz q.n = true) (hp : p.length = q.n) :
    matrix_has_n_cols (canonicalXSurgery q p rounds bound).merged_hx (q.n + 1) = true ∧
    matrix_has_n_cols (canonicalXSurgery q p rounds bound).merged_hz (q.n + 1) = true := by
  rw [merged_hx, merged_hz]
  simpa [matrix_has_n_cols, hp, zero_vec] using And.intro hx hz

/-- Every field of the actual builder has the dimensions required by the surgery verifier. -/
theorem dimensions_consistent (q : QECCode) (p : BoolVec) (rounds bound : Nat)
    (hx : matrix_has_n_cols q.hx q.n = true)
    (hz : matrix_has_n_cols q.hz q.n = true) (hp : p.length = q.n) :
    (canonicalXSurgery q p rounds bound).dimensions_consistent = true := by
  simp only [SurgeryGadget.dimensions_consistent, canonicalXSurgery, hx, hz, Bool.true_and]
  simp [SurgeryGadget.merged_n, matrix_has_n_cols, zero_vec, hp]

/-- Structural acceptance for any CSS input satisfying the explicit round and degree bounds.
Neither a lower bound on merged distance nor circuit-level fault tolerance follows from this. -/
theorem verified (q : QECCode) (p : BoolVec) (rounds bound : Nat)
    (hx : matrix_has_n_cols q.hx q.n = true)
    (hz : matrix_has_n_cols q.hz q.n = true)
    (hp : p.length = q.n) (hcss : orthogonal q.hx q.hz = true)
    (hlogical : ∀ z ∈ q.hz, dotBit p z = false)
    (htime : 2 * q.d ≤ 3 * rounds)
    (hdegree : (canonicalXSurgery q p rounds bound).merged_is_qldpc = true) :
    (canonicalXSurgery q p rounds bound).verify_surgery_gadget = true := by
  simp only [SurgeryGadget.verify_surgery_gadget, Bool.and_eq_true]
  exact ⟨⟨⟨⟨dimensions_consistent q p rounds bound hx hz hp,
    by simpa [SurgeryGadget.tau_s_sufficient, canonicalXSurgery] using htime⟩, hdegree⟩,
    merged_is_css q p rounds bound hx hz hp hcss hlogical⟩,
    targets_logical_correctly q p rounds bound hp⟩

#verify_clean merged_is_css
#verify_clean merged_is_qldpc
#verify_clean targets_logical_correctly
#verify_clean merged_widths
#verify_clean dimensions_consistent
#verify_clean verified

end FormalRV.Compile.CanonicalProduct
