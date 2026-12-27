import FormalRV.QParamSpec.Basis.BandProjBasis
import FormalRV.QParamSpec.Basis.Rail
import FormalRV.Verifier.ProofGate

/-!
# Parsed record-event probabilities as diagonal sums

This module shows that the existing parsed record-event probability is a selected computational-basis
diagonal sum: band projectors are diagonal (`bandProj_eq_diagonal`, `bandReadsProb_eq_diagonal_sum`,
`window_pattern_iff`), and `eventProbAtWidth_eq_diagonal_sum`, `eventProbAtWidth_eq_diagonal_reading` and
`eventProb_re_eq_selected_sum` give the parsed event probability as a selected diagonal event. Physical
wire values are decoded with the framework's `nat_to_funbool`; record values retain the specification's
little-endian `Nat.testBit` convention (`bitWord_eq_foldl`, `evalF_bandRead_eq_bitWord`, `bitWord_congr`,
`bitWord_subwindow`).
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.Hoare

open FormalRV.QParamSpec.BasisRail (bitWord bitWord_succ)

/-- `bitWord` depends only on the bits below its declared width. -/
theorem bitWord_congr (b b' : Nat → Bool) :
    ∀ n, (∀ j < n, b j = b' j) → bitWord b n = bitWord b' n
  | 0, _ => rfl
  | n + 1, h => by
    rw [bitWord_succ, bitWord_succ, bitWord_congr b b' n (fun j hj => h j (by omega)),
      h n (by omega)]

end FormalRV.QParamSpec.Hoare

namespace FormalRV.QParamSpec.BasisReadoutEvent

open scoped BigOperators Classical
open FormalRV.Framework
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisBandProj
open FormalRV.QParamSpec.BasisRail (bitWord bitWord_lt testBit_bitWord)

/-- The maintained band-projector basis action determines its actual diagonal matrix. -/
theorem bandProj_eq_diagonal (dim : Nat) (ws : List Nat) (bitAt : Nat → Bool)
    (hw : ∀ w ∈ ws, w < dim) :
    bandProj dim ws bitAt = Matrix.diagonal (fun i : Fin (2 ^ dim) ↦
      if ∀ p ∈ ws.zipIdx, nat_to_funbool dim i.val p.1 = bitAt p.2 then 1 else 0) := by
  classical
  ext i j
  have h := bandProj_mul_f_to_vec dim ws bitAt (nat_to_funbool dim j.val) hw
  rw [← basis_vector_eq_f_to_vec_nat dim j.val j.isLt] at h
  have he := congrArg (fun M ↦ M i 0) h
  dsimp only at he
  rw [mul_basis_vector_apply _ j.val j.isLt i] at he
  by_cases hij : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq]
    split_ifs at he ⊢ <;> simpa only [basis_vector_apply, ite_eq_left rfl,
      Matrix.zero_apply] using! he
  · have hn : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
    rw [Matrix.diagonal_apply_ne _ hij]
    split_ifs at he <;> simpa only [basis_vector_apply, ite_eq_right hn,
      Matrix.zero_apply] using! he

/-- A band reading sums the diagonal entries of exactly the compatible basis assignments. -/
theorem bandReadsProb_eq_diagonal_sum (dim : Nat) (ws : List Nat) (v : Nat)
    (ρ : DensityMat dim) (hw : ∀ w ∈ ws, w < dim) :
    bandReadsProb dim ws v ρ = ∑ i : Fin (2 ^ dim),
      if ∀ p ∈ ws.zipIdx, nat_to_funbool dim i.val p.1 = Nat.testBit v p.2
      then ρ i i else 0 := by
  classical
  rw [bandReadsProb, bandProj_eq_diagonal dim ws _ hw]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp

/-- A contiguous band projector reads the same consecutive bits as its word decoder. -/
theorem window_pattern_iff (base w : Nat) (f : Nat → Bool) (v : Nat) :
    (∀ p ∈ ((List.range w).map (fun j ↦ base + j)).zipIdx,
      f p.1 = Nat.testBit v p.2) ↔ ∀ j, j < w → f (base + j) = Nat.testBit v j := by
  constructor
  · intro h j hj
    apply h (base + j, j)
    rw [List.mk_mem_zipIdx_iff_getElem?]
    simp [List.getElem?_map, List.getElem?_range hj]
  · intro h p hp
    have hj : p.2 < w := by
      have hh := List.snd_lt_of_mem_zipIdx hp
      simpa using! hh
    have hv := List.fst_eq_of_mem_zipIdx hp
    simp only [Nat.sub_zero, List.getElem_map, List.getElem_range] at hv
    rw [hv]
    exact h _ hj

private theorem window_pattern_unique (base w : Nat) (f : Nat → Bool) (v u : Nat)
    (hv : v < 2 ^ w) (hu : u < 2 ^ w)
    (hpv : ∀ j, j < w → f (base + j) = Nat.testBit v j)
    (hpu : ∀ j, j < w → f (base + j) = Nat.testBit u j) : v = u := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < w
  · exact (hpv j hj).symm.trans (hpu j hj)
  · have hwj : 2 ^ w ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow (hv.trans_le hwj),
      Nat.testBit_lt_two_pow (hu.trans_le hwj)]

private theorem selected_band_sum (dim base w : Nat) (ρ : DensityMat dim)
    (P : Nat → Prop) (hw : base + w ≤ dim) :
    (∑ v ∈ Finset.range (2 ^ w), if P v then
      bandReadsProb dim ((List.range w).map (fun j ↦ base + j)) v ρ else 0) =
      ∑ i : Fin (2 ^ dim),
      if ∃ v, v < 2 ^ w ∧ P v ∧
          ∀ j, j < w → nat_to_funbool dim i.val (base + j) = Nat.testBit v j
      then ρ i i else 0 := by
  classical
  have hws : ∀ q ∈ (List.range w).map (fun j ↦ base + j), q < dim := by
    intro q hq
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
    have := List.mem_range.mp hj
    omega
  simp_rw [bandReadsProb_eq_diagonal_sum dim _ _ ρ hws, window_pattern_iff]
  have hi (p : Prop) [Decidable p] (f : Fin (2 ^ dim) → ℂ) :
      (if p then ∑ i, f i else 0) = ∑ i, if p then f i else 0 := by
    split_ifs <;> simp
  simp_rw [hi]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases he : ∃ v, v < 2 ^ w ∧ P v ∧
      ∀ j, j < w → nat_to_funbool dim i.val (base + j) = Nat.testBit v j
  · obtain ⟨v, hv, hpr, hp⟩ := he
    rw [ite_eq_left ⟨v, hv, hpr, hp⟩]
    rw [Finset.sum_eq_single v]
    · rw [ite_eq_left hpr, ite_eq_left hp]
    · intro u hu huv
      by_cases hpu : ∀ j, j < w →
          nat_to_funbool dim i.val (base + j) = Nat.testBit u j
      · exact False.elim (huv (window_pattern_unique _ _ _ u v
          (Finset.mem_range.mp hu) hv hpu hp))
      · simp [hpu]
    · exact fun h ↦ False.elim (h (Finset.mem_range.mpr hv))
  · rw [ite_eq_right he]
    apply Finset.sum_eq_zero
    intro v hv
    by_cases hpr : P v
    · have hp : ¬ ∀ j, j < w →
          nat_to_funbool dim i.val (base + j) = Nat.testBit v j :=
        fun hp ↦ he ⟨v, Finset.mem_range.mp hv, hpr, hp⟩
      rw [ite_eq_left hpr, ite_eq_right hp]
    · rw [ite_eq_right hpr]

/-- Each on-device basis state contributes once exactly when its full record-window reading
satisfies the existing parsed predicate. The existential is a unique bounded reading. -/
theorem eventProbAtWidth_eq_diagonal_sum (de : DefEnv) (fuel : Nat) (c : Ctx)
    (dim w : Nat) (ρ : DensityMat dim) (pr : SProp') (hw : c.recBase + w ≤ dim) :
    eventProbAtWidth de fuel c dim ρ pr w = ∑ i : Fin (2 ^ dim),
      if ∃ v, v < 2 ^ w ∧
          SProp'.holds de fuel { c with regs := fun k ↦ Nat.testBit v k } pr ∧
          ∀ j, j < w → nat_to_funbool dim i.val (c.recBase + j) = Nat.testBit v j
      then ρ i i else 0 := by
  unfold eventProbAtWidth
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  exact selected_band_sum dim c.recBase w ρ _ hw

/-- A selected subband reading has the same diagonal description. This permits discarding
an ignored prefix by proving equality of the actual predicates on physical basis assignments. -/
theorem selected_band_eq_diagonal_reading (dim base w : Nat) (ρ : DensityMat dim)
    (P : Nat → Prop) (hw : base + w ≤ dim) :
    (∑ v ∈ Finset.range (2 ^ w), if P v then
      bandReadsProb dim ((List.range w).map (fun j ↦ base + j)) v ρ else 0) =
      ∑ i : Fin (2 ^ dim),
        if P (bitWord (fun j ↦ nat_to_funbool dim i.val (base + j)) w)
        then ρ i i else 0 := by
  rw [selected_band_sum dim base w ρ P hw]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply propext
  constructor
  · rintro ⟨v, hv, hpr, hp⟩
    have he : v = bitWord (fun j ↦ nat_to_funbool dim i.val (base + j)) w :=
      window_pattern_unique base w _ v _ hv (bitWord_lt _ w) hp
        (fun j hj ↦ (testBit_bitWord
          (fun t ↦ nat_to_funbool dim i.val (base + t)) w j hj).symm)
    simpa only [he] using! hpr
  · intro hpr
    exact ⟨_, bitWord_lt _ w, hpr, fun j hj ↦ (testBit_bitWord
      (fun t ↦ nat_to_funbool dim i.val (base + t)) w j hj).symm⟩

/-- The unique record reading is the existing `bitWord` of the physical record-window bits.
This removes the auxiliary reading witness without assuming locality of the predicate. -/
theorem eventProbAtWidth_eq_diagonal_reading (de : DefEnv) (fuel : Nat) (c : Ctx)
    (dim w : Nat) (ρ : DensityMat dim) (pr : SProp') (hw : c.recBase + w ≤ dim) :
    eventProbAtWidth de fuel c dim ρ pr w = ∑ i : Fin (2 ^ dim),
      if SProp'.holds de fuel { c with
          regs := Nat.testBit (bitWord (fun j ↦ nat_to_funbool dim i.val (c.recBase + j)) w) } pr
      then ρ i i else 0 := by
  rw [eventProbAtWidth_eq_diagonal_sum de fuel c dim w ρ pr hw]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply propext
  constructor
  · rintro ⟨v, hv, hpr, hp⟩
    have he : v = bitWord (fun j ↦ nat_to_funbool dim i.val (c.recBase + j)) w :=
      window_pattern_unique c.recBase w _ v _ hv (bitWord_lt _ w) hp
        (fun j hj ↦ (testBit_bitWord
          (fun t ↦ nat_to_funbool dim i.val (c.recBase + t)) w j hj).symm)
    simpa only [he] using! hpr
  · intro hpr
    exact ⟨_, bitWord_lt _ w, hpr, fun j hj ↦ (testBit_bitWord
      (fun t ↦ nat_to_funbool dim i.val (c.recBase + t)) w j hj).symm⟩

/-- The real part used by parsed outcome comparisons is exactly a selected diagonal event.
The selection evaluates the actual predicate on the actual physical record-window reading. -/
theorem eventProb_re_eq_selected_sum (de : DefEnv) (fuel : Nat) (c : Ctx)
    (dim : Nat) (ρ : DensityMat dim) (pr : SProp')
    (hw : c.recBase + eventWidth de fuel c pr ≤ dim) :
    (eventProb de fuel c dim ρ pr).re =
      ∑ i ∈ (Finset.univ : Finset (Fin (2 ^ dim))).filter (fun i ↦
        SProp'.holds de fuel { c with
          regs := Nat.testBit (bitWord (fun j ↦ nat_to_funbool dim i.val (c.recBase + j))
            (eventWidth de fuel c pr)) } pr), (ρ i i).re := by
  rw [eventProb, eventProbAtWidth_eq_diagonal_reading de fuel c dim _ ρ pr hw]
  simp only [Complex.re_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> rfl

/-- The existing little-endian word is the fold used by the specification's band reader.
Extracted from the general lemma previously owned by Cain--Xu's QCLA proof. -/
theorem bitWord_eq_foldl (b : Nat → Bool) (w : Nat) :
    bitWord b w =
      (List.range w).foldl (fun acc j ↦ acc + (if b j then 2 ^ j else 0)) 0 := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [List.range_succ, List.foldl_append, ← ih, FormalRV.QParamSpec.BasisRail.bitWord_succ]
    rfl

/-- A contiguous parsed band read denotes the existing little-endian word of its records. -/
theorem evalF_bandRead_eq_bitWord (de : DefEnv) (fuel : Nat) (c : Ctx)
    (sp : Space) (lo hi : SExpr) (base w : Nat)
    (hlo : SExpr.evalF de fuel c lo = (base : ℂ))
    (hhi : SExpr.evalF de fuel c hi = ((base + w : Nat) : ℂ)) :
    SExpr.evalF de fuel c (.bandRead sp lo hi (.lit 1)) =
      (bitWord (fun j ↦ c.regs (base + j)) w : ℂ) := by
  conv_lhs => rw [SExpr.evalF]
  simp only [hlo, hhi, evalF_lit_any, toN_natCast,
    Nat.add_sub_cancel_left, Nat.add_sub_cancel, Nat.div_one, Nat.reduceBEq,
    Bool.false_eq_true, ite_false, Nat.one_mul]
  rw [← bitWord_eq_foldl]

/-- Reading an in-range subband after packing the full record window preserves its bits. -/
theorem bitWord_subwindow (b : Nat → Bool) (full base w : Nat) (hw : base + w ≤ full) :
    bitWord (fun j ↦ Nat.testBit (bitWord b full) (base + j)) w =
      bitWord (fun j ↦ b (base + j)) w := by
  apply Hoare.bitWord_congr
  intro j hj
  exact testBit_bitWord b full (base + j) (by omega)

#verify_clean bandProj_eq_diagonal
#verify_clean window_pattern_iff
#verify_clean bandReadsProb_eq_diagonal_sum
#verify_clean eventProbAtWidth_eq_diagonal_sum
#verify_clean eventProbAtWidth_eq_diagonal_reading
#verify_clean eventProb_re_eq_selected_sum
#verify_clean selected_band_eq_diagonal_reading
#verify_clean bitWord_eq_foldl
#verify_clean evalF_bandRead_eq_bitWord
#verify_clean FormalRV.QParamSpec.Hoare.bitWord_congr
#verify_clean bitWord_subwindow

end FormalRV.QParamSpec.BasisReadoutEvent
