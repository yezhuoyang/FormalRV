import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Lookup.Positions
import FormalRV.QParamSpec.Basis.Readout.ReadoutRecordFrame
import FormalRV.QParamSpec.Basis.RecordStateValidity
import FormalRV.QParamSpec.Hoare.Frame.ResetFrame

/-!
# Fair records and the trace of a superposition of words

This module proves that a record list's `mix` reads each record wire with either value at half the
mixture's trace (`bandReadsProb_mix_mem`), and that the trace of a superposition of words depends
only on which amplitudes share a word (`trace_wordKet_congr`). It also proves that a measuring row
whose output map is injective on its admitted words, and which keeps a wire it does not record,
keeps that wire's Born weight (`MargAction.bornWeight`).
-/

set_option autoImplicit false

/-! ## Fair records and the trace of a superposition of words

A record list's `mix` holds an `X`-flipped copy of every branch on each record wire, so each
record wire reads either value with half the mixture's trace (`bandReadsProb_mix_mem`). The
trace of a superposition of words depends only on which amplitudes share a word, so two word
maps with the same fibres give the same trace (`trace_wordKet_congr`). A measuring row whose
output map is injective on its admitted words, and keeps a wire it does not record, keeps that
wire's Born weight (`MargAction.bornWeight`). -/

namespace FormalRV.Audit.GidneyEkera2021.WordContract

open FormalRV.Audit.Shared.WordContract
open scoped ComplexOrder
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.SeqBasisWriter (labelOf)
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf)
open FormalRV.QParamSpec.Basis (mix mix_cons mix_add mix_smul)
open FormalRV.QParamSpec.Basis (xConj)
open Matrix

/-! ### One record wire in a mixture -/

theorem bandReadsProb_single (dim q v : Nat) (ρ : DensityMat dim) :
    bandReadsProb dim [q] v ρ = Matrix.trace (BaseUCom.proj q dim (v.testBit 0) * ρ) := by
  show Matrix.trace ((1 * BaseUCom.proj q dim (Nat.testBit v 0)) * ρ) = _
  rw [Matrix.one_mul]

theorem proj_xConj_flip (dim q : Nat) (b : Bool) :
    pad_u dim q σx * BaseUCom.proj q dim b * pad_u dim q σx = BaseUCom.proj q dim (!b) := by
  unfold BaseUCom.proj
  rw [pad_u_mul_pad_u, pad_u_mul_pad_u]
  cases b
  · rw [Bool.not_false, BaseUCom.bool_to_matrix_false, BaseUCom.bool_to_matrix_true,
      σx_proj0_σx]
  · rw [Bool.not_true, BaseUCom.bool_to_matrix_false, BaseUCom.bool_to_matrix_true,
      σx_proj1_σx]

theorem trace_proj_xConj (dim q : Nat) (b : Bool) (ρ : DensityMat dim) :
    Matrix.trace (BaseUCom.proj q dim b * xConj dim q ρ) =
      Matrix.trace (BaseUCom.proj q dim (!b) * ρ) := by
  unfold xConj
  calc Matrix.trace (BaseUCom.proj q dim b * (pad_u dim q σx * ρ * pad_u dim q σx))
      = Matrix.trace ((BaseUCom.proj q dim b * pad_u dim q σx * ρ) * pad_u dim q σx) := by
        simp only [Matrix.mul_assoc]
    _ = Matrix.trace (pad_u dim q σx * (BaseUCom.proj q dim b * pad_u dim q σx * ρ)) :=
        Matrix.trace_mul_comm _ _
    _ = Matrix.trace ((pad_u dim q σx * BaseUCom.proj q dim b * pad_u dim q σx) * ρ) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [proj_xConj_flip]

theorem trace_proj_compl (dim q : Nat) (hq : q < dim) (b : Bool) (ρ : DensityMat dim) :
    Matrix.trace (BaseUCom.proj q dim b * ρ) + Matrix.trace (BaseUCom.proj q dim (!b) * ρ) =
      Matrix.trace ρ := by
  rw [← Matrix.trace_add, ← Matrix.add_mul]
  cases b
  · rw [Bool.not_false, add_comm, BaseUCom.proj_true_add_proj_false q dim hq, Matrix.one_mul]
  · rw [Bool.not_true, BaseUCom.proj_true_add_proj_false q dim hq, Matrix.one_mul]

/-- a record wire of a mixture reads each value with half the mixture's trace -/
theorem bandReadsProb_mix_mem (dim q v : Nat) (hq : q < dim) : ∀ (records : List Nat),
    records.Nodup → q ∈ records → (∀ w ∈ records, w < dim) → ∀ ρ : DensityMat dim,
      bandReadsProb dim [q] v (mix dim records ρ) =
        (2 : ℂ) ^ (records.length - 1) * Matrix.trace ρ
  | [], _, hm, _, _ => absurd hm List.not_mem_nil
  | w :: t, hnd, hm, hr, ρ => by
      have hadd (A B : DensityMat dim) :
          bandReadsProb dim [q] v (A + B) =
            bandReadsProb dim [q] v A + bandReadsProb dim [q] v B := by
        simp only [bandReadsProb, Matrix.mul_add, Matrix.trace_add]
      have hrt : ∀ x ∈ t, x < dim := fun x hx ↦ hr x (List.mem_cons_of_mem _ hx)
      rw [mix_cons, hadd, List.length_cons, Nat.add_sub_cancel]
      by_cases hqw : q = w
      · subst hqw
        rw [bandReadsProb_single, bandReadsProb_single, trace_proj_xConj,
          trace_proj_compl dim q hq,
          FormalRV.QParamSpec.BasisRecordStateValidity.trace_mix dim t hrt]
      · have hqt : q ∈ t := by
          rcases List.mem_cons.mp hm with h | h
          · exact absurd h hqw
          · exact h
        rw [FormalRV.QParamSpec.BasisReadoutRecordFrame.bandReadsProb_xConj_eq dim [q] v w
            (hr w List.mem_cons_self) (fun x hx ↦ by
              rw [List.mem_singleton] at hx
              rw [hx]; exact hqw),
          bandReadsProb_mix_mem dim q v hq t (List.nodup_cons.mp hnd).2 hqt hrt ρ]
        cases t with
        | nil => exact absurd hqt List.not_mem_nil
        | cons x t' =>
          rw [List.length_cons, Nat.add_sub_cancel, pow_succ]
          ring

theorem mix_zero (dim : Nat) (records : List Nat) : mix dim records 0 = 0 := by
  have h := mix_smul dim records 0 0
  rwa [zero_smul, zero_smul] at h

theorem mix_finset_sum {ι : Type} (dim : Nat) (records : List Nat) (s : Finset ι)
    (f : ι → DensityMat dim) : mix dim records (∑ i ∈ s, f i) = ∑ i ∈ s, mix dim records (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, mix_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mix_add, ih]

/-! ### Superpositions of words -/

theorem trace_word_pair (dim : Nat) {x y : Nat} (hx : x < 2 ^ dim) (hy : y < 2 ^ dim) :
    Matrix.trace (word dim x * (word dim y)ᴴ) = if x = y then 1 else 0 := by
  rw [Matrix.trace_mul_comm, word_inner dim hy hx]
  by_cases h : x = y
  · subst h; simp
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h]; simp

theorem wordKet_outer_sum (dim : Nat) (u : Nat → Nat) (β : Nat → ℂ) :
    wordKet dim u β * (wordKet dim u β)ᴴ =
      ∑ z ∈ Finset.range (2 ^ dim), ∑ z' ∈ Finset.range (2 ^ dim),
        (β z * star (β z')) • (word dim (u z) * (word dim (u z'))ᴴ) := by
  show (∑ z ∈ Finset.range (2 ^ dim), β z • word dim (u z)) *
      (∑ z ∈ Finset.range (2 ^ dim), β z • word dim (u z))ᴴ = _
  rw [Matrix.conjTranspose_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl (fun z _ ↦ ?_)
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl (fun z' _ ↦ ?_)
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

theorem trace_wordKet (dim : Nat) (u : Nat → Nat) (β : Nat → ℂ)
    (hu : ∀ z, z < 2 ^ dim → u z < 2 ^ dim) :
    Matrix.trace (wordKet dim u β * (wordKet dim u β)ᴴ) =
      ∑ z ∈ Finset.range (2 ^ dim), ∑ z' ∈ Finset.range (2 ^ dim),
        β z * star (β z') * (if u z = u z' then 1 else 0) := by
  rw [wordKet_outer_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl (fun z hz ↦ ?_)
  rw [Matrix.trace_sum]
  refine Finset.sum_congr rfl (fun z' hz' ↦ ?_)
  rw [Matrix.trace_smul, smul_eq_mul,
    trace_word_pair dim (hu z (Finset.mem_range.mp hz)) (hu z' (Finset.mem_range.mp hz'))]

/-- word maps with the same fibres give superpositions of the same trace -/
theorem trace_wordKet_congr (dim : Nat) (u v : Nat → Nat) (β : Nat → ℂ)
    (hu : ∀ z, z < 2 ^ dim → u z < 2 ^ dim) (hv : ∀ z, z < 2 ^ dim → v z < 2 ^ dim)
    (h : ∀ z z', z < 2 ^ dim → z' < 2 ^ dim → (u z = u z' ↔ v z = v z')) :
    Matrix.trace (wordKet dim u β * (wordKet dim u β)ᴴ) =
      Matrix.trace (wordKet dim v β * (wordKet dim v β)ᴴ) := by
  rw [trace_wordKet dim u β hu, trace_wordKet dim v β hv]
  refine Finset.sum_congr rfl (fun z hz ↦ Finset.sum_congr rfl (fun z' hz' ↦ ?_))
  have hzz := h z z' (Finset.mem_range.mp hz) (Finset.mem_range.mp hz')
  by_cases hc : u z = u z'
  · rw [ite_eq_left hc, ite_eq_left (hzz.mp hc)]
  · rw [ite_eq_right hc, ite_eq_right (fun h' ↦ hc (hzz.mpr h'))]

/-- a command's action on a superposition, from its action on word pairs -/
theorem c_eval_wordKet_of_pairs {dim : Nat} (C : BaseCom dim) (p o : Nat → Nat)
    (Φ : DensityMat dim → DensityMat dim) (hΦadd : ∀ A B, Φ (A + B) = Φ A + Φ B)
    (hΦsmul : ∀ (k : ℂ) A, Φ (k • A) = k • Φ A)
    (h : ∀ z z', z < 2 ^ dim → z' < 2 ^ dim →
      c_eval C (word dim (p z) * (word dim (p z'))ᴴ) = Φ (word dim (o z) * (word dim (o z'))ᴴ))
    (β : Nat → ℂ) :
    c_eval C (wordKet dim p β * (wordKet dim p β)ᴴ) = Φ (wordKet dim o β * (wordKet dim o β)ᴴ) := by
  classical
  have hΦ0 : Φ 0 = 0 := by
    have := hΦsmul 0 0
    rwa [zero_smul, zero_smul] at this
  have hΦsum : ∀ {ι : Type} (s : Finset ι) (f : ι → DensityMat dim),
      Φ (∑ i ∈ s, f i) = ∑ i ∈ s, Φ (f i) := by
    intro ι s f
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.sum_empty, hΦ0]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hΦadd, ih]
  rw [wordKet_outer_sum, wordKet_outer_sum, c_eval_finset_sum, hΦsum]
  refine Finset.sum_congr rfl (fun z hz ↦ ?_)
  rw [c_eval_finset_sum, hΦsum]
  refine Finset.sum_congr rfl (fun z' hz' ↦ ?_)
  rw [c_eval_smul, hΦsmul, h z z' (Finset.mem_range.mp hz) (Finset.mem_range.mp hz')]

/-! ### A measuring row keeps the Born weight of a wire it neither records nor changes -/

theorem trace_proj_word_pair (dim q : Nat) (hq : q < dim) (b : Bool) {x y : Nat}
    (hx : x < 2 ^ dim) (hy : y < 2 ^ dim) :
    Matrix.trace (BaseUCom.proj q dim b * (word dim x * (word dim y)ᴴ)) =
      if x = y ∧ x.testBit q = b then 1 else 0 := by
  rw [← Matrix.mul_assoc]
  show Matrix.trace (BaseUCom.proj q dim b * f_to_vec dim (Nat.testBit x) * (word dim y)ᴴ) = _
  rw [f_to_vec_proj dim q hq b, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  show (if x.testBit q = b then (1 : ℂ) else 0) * Matrix.trace (word dim x * (word dim y)ᴴ) = _
  rw [trace_word_pair dim hx hy]
  by_cases h1 : x = y
  · subst h1
    by_cases h2 : x.testBit q = b
    · simp [h2]
    · simp [h2]
  · simp [h1]

theorem eq_of_clrN {R : List Nat} {a b : Nat} (hR : ∀ w ∈ R, a.testBit w = b.testBit w)
    (h : clrN R a = clrN R b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro w
  by_cases hw : w ∈ R
  · exact hR w hw
  · have := congrArg (fun x ↦ x.testBit w) h
    simpa only [testBit_clrN, ite_eq_right hw] using this

open Classical in
/-- a measuring row whose output map is injective on its admitted words, and keeps a wire
`q` it does not record, keeps `q`'s Born weight on every state supported on those words -/
theorem _root_.FormalRV.Audit.Shared.WordContract.MargAction.bornWeight {dim : Nat}
    {C : BaseCom dim} {inp g : Nat → Nat}
    {R : List Nat} (hC : MargAction C inp R g) (hR : ∀ w ∈ R, w < dim) (adm : Nat → Prop)
    (hinp : ∀ x, x < 2 ^ dim → adm x → inp x = x)
    (hg : ∀ x, x < 2 ^ dim → adm x → g x < 2 ^ dim)
    (hinj : ∀ x x', x < 2 ^ dim → x' < 2 ^ dim → adm x → adm x' → g x = g x' → x = x')
    {q : Nat} (hqd : q < dim) (hqR : ∀ w ∈ R, q ≠ w)
    (hkeep : ∀ x, x < 2 ^ dim → adm x → (g x).testBit q = x.testBit q)
    (v : Nat) (ρ : DensityMat dim) (hs : setProj dim adm * ρ * (setProj dim adm)ᴴ = ρ) :
    bandReadsProb dim [q] v (c_eval C ρ) = bandReadsProb dim [q] v ρ := by
  rw [← bandReadsProb_forgetRest_eq [q] R hR (fun w hw q' hq' ↦ by
      rw [List.mem_singleton] at hq'
      rw [hq']; exact hqR w hw) v (c_eval C ρ),
    bandReadsProb_single, bandReadsProb_single, expand_set adm ρ hs]
  simp only [c_eval_finset_sum, c_eval_smul, forgetRest_sum', forgetRest_smul, Matrix.mul_sum,
    Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  refine Finset.sum_congr rfl (fun i _ ↦ Finset.sum_congr rfl (fun j _ ↦ ?_))
  by_cases hij : adm (bitWord (labelOf dim i) dim) ∧ adm (bitWord (labelOf dim j) dim)
  · congr 1
    rw [outer_label_word]
    have hx : bitWord (labelOf dim i) dim < 2 ^ dim := bitWord_lt _ dim
    have hx' : bitWord (labelOf dim j) dim < 2 ^ dim := bitWord_lt _ dim
    have h1 := hC _ _ hx hx'
    rw [hinp _ hx hij.1, hinp _ hx' hij.2] at h1
    rw [h1, forgetRest_word_pair dim R hR, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      trace_proj_word_pair dim q hqd _ (clrN_lt R (hg _ hx hij.1)) (clrN_lt R (hg _ hx' hij.2)),
      trace_proj_word_pair dim q hqd _ hx hx', testBit_clrN, ite_eq_right (fun h ↦ hqR q h rfl),
      hkeep _ hx hij.1]
    by_cases hxx : bitWord (labelOf dim i) dim = bitWord (labelOf dim j) dim
    · rw [← hxx]
      simp
    · have hne : ¬ (bitWord (labelOf dim i) dim = bitWord (labelOf dim j) dim ∧
          (bitWord (labelOf dim i) dim).testBit q = v.testBit 0) := fun h ↦ hxx h.1
      rw [ite_eq_right hne]
      by_cases hag : ∀ w ∈ R, (g (bitWord (labelOf dim i) dim)).testBit w =
          (g (bitWord (labelOf dim j) dim)).testBit w
      · have hne2 : ¬ (clrN R (g (bitWord (labelOf dim i) dim)) =
            clrN R (g (bitWord (labelOf dim j) dim)) ∧
            (bitWord (labelOf dim i) dim).testBit q = v.testBit 0) :=
          fun h ↦ hxx (hinj _ _ hx hx' hij.1 hij.2 (eq_of_clrN hag h.1))
        rw [ite_eq_left hag, ite_eq_right hne2, mul_zero]
      · rw [ite_eq_right hag, zero_mul]
  · have h0 : (if adm (bitWord (labelOf dim i) dim) then (1 : ℂ) else 0) *
        star (if adm (bitWord (labelOf dim j) dim) then (1 : ℂ) else 0) = 0 := by
      rcases not_and_or.mp hij with h | h
      · rw [ite_eq_right h, zero_mul]
      · rw [ite_eq_right h, star_zero, mul_zero]
    simp only [h0, mul_zero, zero_mul]

#verify_clean MargAction.bornWeight
#verify_clean bandReadsProb_mix_mem
#verify_clean mix_finset_sum
#verify_clean trace_wordKet_congr
#verify_clean c_eval_wordKet_of_pairs

end FormalRV.Audit.GidneyEkera2021.WordContract
