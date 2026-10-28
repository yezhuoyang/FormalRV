import FormalRV.QParamSpec.Hoare.KrausForm
import FormalRV.QParamSpec.Hoare.Frame.ResetFrame
import FormalRV.QParamSpec.Hoare.Frame.ResetFrameCells
import FormalRV.QParamSpec.Hoare.Measure.ExpMeasureSupport
import FormalRV.QParamSpec.Basis.Readout.ReadoutEvent
import FormalRV.QParamSpec.Basis.BandProjBasis
import FormalRV.Core.PadAction.PadActionGateEntry.EntryFormulaAndBasisAction
import FormalRV.Verifier.ProofGate

/-!
# A measuring gadget's BASIS rows determine its record marginal on ANY clean input

A measuring gadget's parsed row is a basis row: for each exponent word `e`, on the prepared input
`|e⟩_EW ⊗ |0…0⟩` it reads `e` on the record band `CB` with probability 1.  The program never
feeds it such an input — it feeds a coherent, entangled state.  This file proves the generic
lemma that makes the basis rows consumable anyway:

  `record_marginal_of_basis_rows` —
    `Pr[CB = w]` after the gadget  =  `Pr[EW = w]` before it,
  for EVERY positive input supported on clean `RB`/`CB` bands.

**The argument** (Heisenberg picture, no basis expansion of `ρ`).  Let `E := C†(P_w)` be the dual
of the record projector (`KrausForm.dualOf`).  Then `0 ≤ E ≤ 1`, and `E` commutes with every pad on
a spectator wire (locality).  The row at `e = w` says `⟨a₀ w|E|a₀ w⟩ = 1 = ⟨a₀ w|1|a₀ w⟩`, and
`1 - E ≥ 0` forces `E|a₀ w⟩ = |a₀ w⟩`; the row at `e ≠ w` (through exclusivity of the record words)
says `⟨a₀ e|E|a₀ e⟩ = 0`, and `E ≥ 0` forces `E|a₀ e⟩ = 0`.  Every clean basis label is a
spectator-flip `X_S |a₀ e⟩`, and `E` commutes with `X_S`, so `E` acts on the clean subspace exactly
as the `EW`-band projector `Q_w`: `E·Z = Q_w·Z`.  Finally `tr (E ρ) = tr (E Z ρ Z) = tr (Q_w ρ)`.

The cleanup companion `cleanup_of_basis_rows` runs the same argument on `F := C†(1 - Y_EW)` and
concludes `F·Z = 0`, hence `tr ((1 - Y_EW) · C ρ) = 0`, hence (positivity) `C ρ` is supported on
`EW = 0`.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.Hoare

open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (ComOK c_eval_trace_preserving
  c_eval_psd_preserving)
open FormalRV.QParamSpec.QParamSpec (writeBits BasisFn)
open FormalRV.QParamSpec.QParamSpec.Meaning (bandReadsProb bandProj bandProj_eq_padBand
  padBand_conjTranspose padBand_idem bool_to_matrix_idem)
open FormalRV.QParamSpec.BasisRail (strideWires bitWord bitWord_succ bitWord_lt testBit_bitWord
  testBit_bitWord_high writeBits_stride_at writeBits_range_base)
open FormalRV.QParamSpec.SeqBasisWriter (cellsProj cellsInd cellsInd_eq_one_iff
  cellsInd_eq_zero_of_ne_one cellsProj_mul_f_to_vec)
open FormalRV.QParamSpec.CallFrame (satCells)
open FormalRV.QParamSpec.BasisReadoutEvent (bandReadsProb_eq_diagonal_sum window_pattern_iff)
open FormalRV.QParamSpec.BasisBandProj (bandProj_mul_f_to_vec)
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (pureOf)
open FormalRV.Shor.ProgramAdapters.CircPairRail (f_to_vec_unit)
open Matrix
open scoped ComplexOrder

/-! ## §0  Vocabulary -/

/-- The row's prepared basis input for binder value `e`: word `e` on the `EW` band, `|0⟩` on
every other wire. -/
abbrev preparedInput (EW n e : Nat) : BasisFn :=
  writeBits (strideWires EW 1 n) e (fun _ => false)

/-- `q` is a spectator wire: on the device and outside all three bands. -/
def Spectator (dim n EW RB CB q : Nat) : Prop :=
  q < dim ∧ ∀ k < n, q ≠ EW + k ∧ q ≠ RB + k ∧ q ≠ CB + k

/-- A basis label reading `0` on every `RB` and `CB` cell. -/
def CleanRC (n RB CB : Nat) (a : BasisFn) : Prop :=
  ∀ k < n, a (RB + k) = false ∧ a (CB + k) = false

/-- The `EW` word of a basis label. -/
abbrev ewWord (EW n : Nat) (a : BasisFn) : Nat := bitWord (fun j => a (EW + j)) n

/-! ## §1  Small facts about contiguous bands, words and the prepared input -/

theorem strideWires_one_eq (a n : Nat) :
    strideWires a 1 n = (List.range n).map (fun j => a + j) := by
  simp [strideWires]

theorem mem_strideWires_one (a n q : Nat) : q ∈ strideWires a 1 n ↔ ∃ j < n, q = a + j := by
  simp only [strideWires, List.mem_map, List.mem_range, one_mul]
  constructor
  · rintro ⟨j, hj, e⟩; exact ⟨j, hj, e.symm⟩
  · rintro ⟨j, hj, e⟩; exact ⟨j, hj, e.symm⟩

theorem strideWires_one_nodup (a n : Nat) : (strideWires a 1 n).Nodup := by
  show ((List.range n).map (fun j => a + 1 * j)).Nodup
  exact List.nodup_range.map (fun x y h => by
    simp only [one_mul] at h; exact Nat.add_left_cancel h)

theorem strideWires_one_lt {dim a n : Nat} (h : a + n ≤ dim) :
    ∀ q ∈ strideWires a 1 n, q < dim := by
  intro q hq
  obtain ⟨j, hj, rfl⟩ := (mem_strideWires_one a n q).mp hq
  omega

theorem bitWord_eq_iff (b : Nat → Bool) (n w : Nat) (hw : w < 2 ^ n) :
    bitWord b n = w ↔ ∀ j < n, b j = Nat.testBit w j := by
  constructor
  · intro h j hj
    rw [← h, testBit_bitWord b n j hj]
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < n
    · rw [testBit_bitWord b n j hj, h j hj]
    · rw [testBit_bitWord_high b n j (by omega),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hw (Nat.pow_le_pow_right (by norm_num) (by omega)))]

/-- a word below `2^dim`, read as a label and packed again -/
theorem bitWord_testBit_lt {dim z : Nat} (hz : z < 2 ^ dim) :
    bitWord z.testBit dim = z :=
  (bitWord_eq_iff _ dim z hz).mpr (fun _ _ ↦ rfl)

/-- `bitWord` of a number's bits is the number modulo `2 ^ n`. -/
theorem bitWord_testBit_mod (v n : Nat) : bitWord (Nat.testBit v) n = v % 2 ^ n :=
  (bitWord_eq_iff _ n _ (Nat.mod_lt _ (Nat.two_pow_pos n))).mpr
    (fun j hj ↦ by rw [Nat.testBit_mod_two_pow]; simp [hj])

theorem preparedInput_apply (EW n e q : Nat) :
    preparedInput EW n e q
      = if EW ≤ q ∧ q < EW + n then Nat.testBit e (q - EW) else false := by
  show writeBits (strideWires EW 1 n) e (fun _ => false) q = _
  rw [writeBits_range_base]
  rfl

theorem preparedInput_band (EW n e j : Nat) (hj : j < n) :
    preparedInput EW n e (EW + j) = Nat.testBit e j := by
  rw [preparedInput_apply, if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]

theorem preparedInput_off (EW n e q : Nat) (hq : ¬ (EW ≤ q ∧ q < EW + n)) :
    preparedInput EW n e q = false := by
  rw [preparedInput_apply, if_neg hq]

/-- Two labels agreeing below `dim` give the same basis vector. -/
theorem f_to_vec_congr (dim : Nat) (a b : BasisFn) (h : ∀ q, q < dim → a q = b q) :
    f_to_vec dim a = f_to_vec dim b := by
  show basis_vector (2 ^ dim) (funbool_to_nat dim a) = basis_vector (2 ^ dim) (funbool_to_nat dim b)
  rw [funbool_to_nat_congr dim a b h]

theorem trace_pureOf (dim : Nat) (f : BasisFn) : Matrix.trace (pureOf dim f) = 1 := by
  show Matrix.trace (f_to_vec dim f * (f_to_vec dim f)ᴴ) = 1
  rw [Matrix.trace_mul_comm, f_to_vec_unit, Matrix.trace_one]
  simp

/-! ## §2  Projector algebra -/

theorem posSemidef_of_proj {N : Type} [Fintype N] {P : Matrix N N ℂ} (hH : Pᴴ = P)
    (hI : P * P = P) : P.PosSemidef := by
  have h := Matrix.posSemidef_self_mul_conjTranspose P
  rwa [hH, hI] at h

theorem one_sub_proj_conjTranspose {N : Type} [Fintype N] [DecidableEq N] {P : Matrix N N ℂ}
    (hH : Pᴴ = P) : (1 - P)ᴴ = 1 - P := by
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hH]

theorem one_sub_proj_mul_self {N : Type} [Fintype N] [DecidableEq N] {P : Matrix N N ℂ}
    (hI : P * P = P) : (1 - P) * (1 - P) = 1 - P := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hI, sub_self, sub_zero]

theorem posSemidef_one_sub_proj {N : Type} [Fintype N] [DecidableEq N] {P : Matrix N N ℂ}
    (hH : Pᴴ = P) (hI : P * P = P) : (1 - P).PosSemidef :=
  posSemidef_of_proj (one_sub_proj_conjTranspose hH) (one_sub_proj_mul_self hI)

/-- The record projector of a contiguous band is Hermitian. -/
theorem bandProj_stride_conjTranspose (dim a n w : Nat) :
    (bandProj dim (strideWires a 1 n) (fun j => Nat.testBit w j))ᴴ
      = bandProj dim (strideWires a 1 n) (fun j => Nat.testBit w j) := by
  rw [bandProj_eq_padBand]
  exact padBand_conjTranspose dim _ (strideWires_one_nodup a n) _
    (fun _ => BaseUCom.bool_to_matrix_conjTranspose _)

/-- The record projector of a contiguous band is idempotent. -/
theorem bandProj_stride_mul_self (dim a n w : Nat) :
    bandProj dim (strideWires a 1 n) (fun j => Nat.testBit w j)
        * bandProj dim (strideWires a 1 n) (fun j => Nat.testBit w j)
      = bandProj dim (strideWires a 1 n) (fun j => Nat.testBit w j) := by
  rw [bandProj_eq_padBand]
  exact padBand_idem dim _ (strideWires_one_nodup a n) _ (fun _ => bool_to_matrix_idem _)

theorem bandProj_stride_posSemidef (dim a n w : Nat) :
    (bandProj dim (strideWires a 1 n) (fun j => Nat.testBit w j)).PosSemidef :=
  posSemidef_of_proj (bandProj_stride_conjTranspose dim a n w) (bandProj_stride_mul_self dim a n w)

/-- The band projector reads the `EW` word of a basis label. -/
theorem bandProj_stride_mul_f_to_vec {dim EW n : Nat} (hEW : EW + n ≤ dim) (w : Nat)
    (hw : w < 2 ^ n) (a : BasisFn) :
    bandProj dim (strideWires EW 1 n) (fun j => Nat.testBit w j) * f_to_vec dim a
      = (if ewWord EW n a = w then (1 : ℂ) else 0) • f_to_vec dim a := by
  have hws : ∀ q ∈ (List.range n).map (fun j => EW + j), q < dim := by
    intro q hq
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
    rw [List.mem_range] at hj
    omega
  rw [strideWires_one_eq, bandProj_mul_f_to_vec dim _ _ a hws]
  by_cases h : ewWord EW n a = w
  · rw [if_pos h, if_pos ((window_pattern_iff EW n a w).mpr ((bitWord_eq_iff _ n w hw).mp h)),
      one_smul]
  · rw [if_neg h, if_neg (fun hp => h ((bitWord_eq_iff _ n w hw).mpr
      ((window_pattern_iff EW n a w).mp hp))), zero_smul]

/-- Matrices agreeing on every basis column are equal. -/
theorem ext_of_mul_basis {N : Nat} {M M' : Matrix (Fin N) (Fin N) ℂ}
    (h : ∀ j : Fin N, M * basis_vector N j.val = M' * basis_vector N j.val) : M = M' := by
  ext i j
  have hij := congrFun (congrFun (h j) i) 0
  rw [mul_basis_vector_apply M j.val j.isLt i, mul_basis_vector_apply M' j.val j.isLt i] at hij
  exact hij

/-- `tr (Y σ) = tr σ` for a state fixed by the projector `Y`. -/
theorem trace_proj_mul_of_fixed {N : Type} [Fintype N] {Y σ : Matrix N N ℂ} (hI : Y * Y = Y)
    (hs : Y * σ * Yᴴ = σ) : Matrix.trace (Y * σ) = Matrix.trace σ := by
  calc Matrix.trace (Y * σ) = Matrix.trace (Y * (Y * σ * Yᴴ)) := by conv_lhs => rw [← hs]
    _ = Matrix.trace ((Y * Y) * σ * Yᴴ) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace (Y * σ * Yᴴ) := by rw [hI]
    _ = Matrix.trace σ := by rw [hs]

/-- **A PSD state with no weight off a projector is fixed by it.** -/
theorem proj_conj_eq_self_of_trace_compl_zero {N : Nat} {Y σ : Matrix (Fin N) (Fin N) ℂ}
    (hH : Yᴴ = Y) (hI : Y * Y = Y) (hσ : σ.PosSemidef)
    (h : Matrix.trace ((1 - Y) * σ) = 0) : Y * σ * Yᴴ = σ := by
  have hRH : (1 - Y)ᴴ = 1 - Y := one_sub_proj_conjTranspose hH
  have hRR : (1 - Y) * (1 - Y) = 1 - Y := one_sub_proj_mul_self hI
  have hRσR : (1 - Y) * σ * (1 - Y) = 0 := by
    have hpsd : ((1 - Y) * σ * (1 - Y)ᴴ).PosSemidef := hσ.mul_mul_conjTranspose_same (1 - Y)
    rw [hRH] at hpsd
    apply hpsd.trace_eq_zero_iff.mp
    rw [Matrix.trace_mul_cycle, hRR]
    exact h
  have hσR : σ * (1 - Y) = 0 := by
    apply ext_of_mul_basis
    intro j
    rw [Matrix.zero_mul, Matrix.mul_assoc]
    apply mul_col_eq_zero_of_trace_eq_zero hσ ((1 - Y) * basis_vector N j.val)
    rw [Matrix.conjTranspose_mul, hRH]
    have e1 : σ * ((1 - Y) * basis_vector N j.val * ((basis_vector N j.val)ᴴ * (1 - Y)))
        = σ * ((1 - Y) * basis_vector N j.val * (basis_vector N j.val)ᴴ) * (1 - Y) := by
      simp only [Matrix.mul_assoc]
    rw [e1, Matrix.trace_mul_cycle]
    have e2 : (1 - Y) * σ * ((1 - Y) * basis_vector N j.val * (basis_vector N j.val)ᴴ)
        = ((1 - Y) * σ * (1 - Y)) * (basis_vector N j.val * (basis_vector N j.val)ᴴ) := by
      simp only [Matrix.mul_assoc]
    rw [e2, hRσR, Matrix.zero_mul, Matrix.trace_zero]
  have hσY : σ * Y = σ := by
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hσR
    exact hσR.symm
  have hYσ : Y * σ = σ := by
    have h2 := congrArg Matrix.conjTranspose hσY
    rw [Matrix.conjTranspose_mul, hH, hσ.1.eq] at h2
    exact h2
  rw [hH, Matrix.mul_assoc, hσY, hYσ]

/-! ## §3  Exclusivity of record words -/

/-- If a record band reads `e` with certainty on a unit-trace PSD state, it reads any `w ≠ e`
with probability `0`. -/
theorem bandReadsProb_eq_zero_of_other_certain {dim CB n : Nat} (hCB : CB + n ≤ dim)
    {σ : DensityMat dim} (hσ : σ.PosSemidef) (htr : Matrix.trace σ = 1)
    {e w : Nat} (he : e < 2 ^ n) (hw : w < 2 ^ n) (hne : e ≠ w)
    (h1 : bandReadsProb dim (strideWires CB 1 n) e σ = 1) :
    bandReadsProb dim (strideWires CB 1 n) w σ = 0 := by
  have hws : ∀ q ∈ (List.range n).map (fun j => CB + j), q < dim := by
    intro q hq
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
    rw [List.mem_range] at hj
    omega
  rw [strideWires_one_eq, bandReadsProb_eq_diagonal_sum dim _ e σ hws] at h1
  rw [strideWires_one_eq, bandReadsProb_eq_diagonal_sum dim _ w σ hws]
  simp only [window_pattern_iff] at h1 ⊢
  have htr' : ∑ i, σ i i = 1 := htr
  have hsum : (∑ i, if ∀ j < n, nat_to_funbool dim i.val (CB + j) = Nat.testBit e j then σ i i
        else 0)
      + (∑ i, if ∀ j < n, nat_to_funbool dim i.val (CB + j) = Nat.testBit e j then 0
        else σ i i) = 1 := by
    rw [← Finset.sum_add_distrib, ← htr']
    refine Finset.sum_congr rfl (fun i _ => ?_)
    split_ifs <;> simp
  have hzero : (∑ i, if ∀ j < n, nat_to_funbool dim i.val (CB + j) = Nat.testBit e j then 0
      else σ i i) = 0 := by
    linear_combination hsum - h1
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin (2 ^ dim))),
      0 ≤ (if ∀ j < n, nat_to_funbool dim i.val (CB + j) = Nat.testBit e j then 0 else σ i i) := by
    intro i _
    split_ifs
    · exact le_rfl
    · exact hσ.diag_nonneg
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero
  apply Finset.sum_eq_zero
  intro i _
  split_ifs with hB
  · have hA : ¬ ∀ j < n, nat_to_funbool dim i.val (CB + j) = Nat.testBit e j := by
      intro hA
      apply hne
      apply Nat.eq_of_testBit_eq
      intro j
      by_cases hj : j < n
      · rw [← hA j hj, hB j hj]
      · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le he
            (Nat.pow_le_pow_right (by norm_num) (by omega))),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hw
            (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    have hi := hall i (Finset.mem_univ i)
    rw [if_neg hA] at hi
    exact hi
  · rfl

/-! ## §4  From the prepared inputs to every clean label -/

/-- **Spectator locality extends a basis-vector action from the prepared inputs to every clean
label.**  If `E` commutes with every pad on a spectator wire and acts on each prepared input
`|a₀ e⟩` by the scalar `c e`, then it acts on every clean basis label `a` by `c (EW-word of a)`. -/
theorem mul_f_to_vec_of_clean {dim n EW RB CB : Nat} (E : Square dim) (c : Nat → ℂ)
    (hE : ∀ q, Spectator dim n EW RB CB q → PadComm dim q E)
    (hprep : ∀ e < 2 ^ n, E * f_to_vec dim (preparedInput EW n e)
      = c e • f_to_vec dim (preparedInput EW n e)) :
    ∀ a : BasisFn, CleanRC n RB CB a → E * f_to_vec dim a = c (ewWord EW n a) • f_to_vec dim a := by
  suffices key : ∀ (S : List Nat) (a : BasisFn), (∀ q ∈ S, q < dim) →
      (∀ q, Spectator dim n EW RB CB q → a q = true → q ∈ S) → CleanRC n RB CB a →
      E * f_to_vec dim a = c (ewWord EW n a) • f_to_vec dim a by
    intro a ha
    exact key (List.range dim) a (fun q hq => List.mem_range.mp hq)
      (fun q hq _ => List.mem_range.mpr hq.1) ha
  intro S
  induction S with
  | nil =>
    intro a _ hcov hclean
    have hvec : f_to_vec dim a = f_to_vec dim (preparedInput EW n (ewWord EW n a)) := by
      apply f_to_vec_congr
      intro q hq
      by_cases hEWq : EW ≤ q ∧ q < EW + n
      · obtain ⟨j, hj, rfl⟩ : ∃ j < n, q = EW + j := ⟨q - EW, by omega, by omega⟩
        rw [preparedInput_band EW n _ j hj, testBit_bitWord _ n j hj]
      · rw [preparedInput_off EW n _ q hEWq]
        by_cases hR : ∃ k < n, q = RB + k
        · obtain ⟨k, hk, rfl⟩ := hR
          exact (hclean k hk).1
        by_cases hC : ∃ k < n, q = CB + k
        · obtain ⟨k, hk, rfl⟩ := hC
          exact (hclean k hk).2
        simp only [not_exists, not_and] at hR hC
        have hsp : Spectator dim n EW RB CB q :=
          ⟨hq, fun k hk => ⟨by omega, hR k hk, hC k hk⟩⟩
        cases hqa : a q with
        | false => rfl
        | true => exact absurd (hcov q hsp hqa) (List.not_mem_nil)
    rw [hvec, hprep _ (bitWord_lt _ n)]
  | cons q S ih =>
    intro a hSdim hcov hclean
    by_cases hqa : Spectator dim n EW RB CB q ∧ a q = true
    · obtain ⟨hq, ha⟩ := hqa
      have hqdim : q < dim := hq.1
      have ha' : a = update (update a q false) q (!(update a q false) q) := by
        funext i
        by_cases hi : i = q
        · subst hi
          simp [update_eq, ha]
        · simp [update_neq _ _ _ _ hi]
      have hvec : f_to_vec dim a = pad_u dim q σx * f_to_vec dim (update a q false) := by
        rw [pad_u_σx_on_f_to_vec dim q hqdim, ← ha']
      have hword : ewWord EW n (update a q false) = ewWord EW n a := by
        apply bitWord_congr
        intro j hj
        exact update_neq _ _ _ _ (Ne.symm (hq.2 j hj).1)
      have hih := ih (update a q false)
        (fun q' hq' => hSdim q' (List.mem_cons_of_mem _ hq'))
        (by
          intro q' hq' ha'q'
          by_cases hq'q : q' = q
          · subst hq'q
            rw [update_eq] at ha'q'
            exact absurd ha'q' Bool.false_ne_true
          · rw [update_neq _ _ _ _ hq'q] at ha'q'
            rcases List.mem_cons.mp (hcov q' hq' ha'q') with h' | h'
            · exact absurd h' hq'q
            · exact h')
        (by
          intro k hk
          rw [update_neq _ _ _ _ (Ne.symm (hq.2 k hk).2.1),
            update_neq _ _ _ _ (Ne.symm (hq.2 k hk).2.2)]
          exact hclean k hk)
      rw [hword] at hih
      rw [hvec, ← Matrix.mul_assoc, hE q hq σx, Matrix.mul_assoc, hih, Matrix.mul_smul]
    · apply ih a (fun q' hq' => hSdim q' (List.mem_cons_of_mem _ hq')) _ hclean
      intro q' hq' ha'
      rcases List.mem_cons.mp (hcov q' hq' ha') with h' | h'
      · exact absurd ⟨h' ▸ hq', h' ▸ ha'⟩ hqa
      · exact h'

/-- The clean cells of the `RB`/`CB` bands. -/
abbrev cleanCells (RB CB n : Nat) : List (Nat × Bool) := zeroBandCells RB n ++ zeroBandCells CB n

theorem cleanCells_lt {dim RB CB n : Nat} (hRB : RB + n ≤ dim) (hCB : CB + n ≤ dim) :
    ∀ p ∈ cleanCells RB CB n, p.1 < dim := by
  intro p hp
  rcases List.mem_append.mp hp with h | h
  · obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp h
    show RB + k < dim
    omega
  · obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp h
    show CB + k < dim
    omega

theorem cleanRC_of_cellsInd {RB CB n : Nat} (a : BasisFn) (h : cellsInd (cleanCells RB CB n) a = 1) :
    CleanRC n RB CB a := by
  have h' := (cellsInd_eq_one_iff _ a).mp h
  intro k hk
  exact ⟨h' (RB + k, false) (List.mem_append_left _ ((mem_zeroBandCells RB n _).mpr ⟨k, hk, rfl⟩)),
    h' (CB + k, false) (List.mem_append_right _ ((mem_zeroBandCells CB n _).mpr ⟨k, hk, rfl⟩))⟩

/-- **Two matrices with the same action on every clean basis label agree after the clean
projector `Z`.** -/
theorem mul_cellsProj_eq_of_clean_action {dim n EW RB CB : Nat} (hRB : RB + n ≤ dim)
    (hCB : CB + n ≤ dim) (E Q : Square dim) (c : Nat → ℂ)
    (hE : ∀ a : BasisFn, CleanRC n RB CB a → E * f_to_vec dim a = c (ewWord EW n a) • f_to_vec dim a)
    (hQ : ∀ a : BasisFn, CleanRC n RB CB a → Q * f_to_vec dim a = c (ewWord EW n a) • f_to_vec dim a) :
    E * cellsProj dim (cleanCells RB CB n) = Q * cellsProj dim (cleanCells RB CB n) := by
  apply ext_of_mul_basis
  intro j
  rw [basis_vector_eq_f_to_vec_nat_to_funbool, Matrix.mul_assoc, Matrix.mul_assoc,
    cellsProj_mul_f_to_vec dim _ (cleanCells_lt hRB hCB)]
  by_cases h1 : cellsInd (cleanCells RB CB n) (nat_to_funbool dim j.val) = 1
  · have hcl := cleanRC_of_cellsInd _ h1
    rw [h1, one_smul, hE _ hcl, hQ _ hcl]
  · rw [cellsInd_eq_zero_of_ne_one _ _ h1, zero_smul, Matrix.mul_zero, Matrix.mul_zero]

/-! ## §5  The record marginal -/

/-- **A MEASURING GADGET'S BASIS ROWS DETERMINE ITS RECORD MARGINAL ON ANY CLEAN INPUT.**

`EW`, `RB`, `CB` are three pairwise-disjoint contiguous `n`-wire bands on the device; `C` is
well-formed, touches only those bands, and its parsed row says that on every prepared input
`|e⟩_EW ⊗ |0…0⟩` the record band `CB` reads `e` with probability `1`.  Then for EVERY positive
input `ρ` whose `RB` and `CB` bands are clean — entangled, superposed, mixed, anything —
`Pr[CB = w]` after `C` equals `Pr[EW = w]` before it. -/
theorem record_marginal_of_basis_rows {dim n EW RB CB : Nat}
    (hEW : EW + n ≤ dim) (hRB : RB + n ≤ dim) (hCB : CB + n ≤ dim)
    (hER : ∀ k < n, ∀ l < n, EW + k ≠ RB + l)
    (hEC : ∀ k < n, ∀ l < n, EW + k ≠ CB + l)
    (hRC : ∀ k < n, ∀ l < n, RB + k ≠ CB + l)
    (C : BaseCom dim) (hOK : ComOK C)
    (hloc : ∀ w, w < dim → (∀ k < n, w ≠ EW + k ∧ w ≠ RB + k ∧ w ≠ CB + k) → ComAvoids w C)
    (hrow : ∀ e < 2 ^ n, bandReadsProb dim (strideWires CB 1 n) e
      (c_eval C (pureOf dim (preparedInput EW n e))) = 1)
    (ρ : DensityMat dim) (hρ : ρ.PosSemidef)
    (hclean : satCells dim (zeroBandCells RB n ++ zeroBandCells CB n) ρ)
    (w : Nat) (hw : w < 2 ^ n) :
    bandReadsProb dim (strideWires CB 1 n) w (c_eval C ρ)
      = bandReadsProb dim (strideWires EW 1 n) w ρ := by
  have _ := hER; have _ := hEC; have _ := hRC; have _ := hρ
  -- the record projector, its dual, and the `EW` projector
  set P := bandProj dim (strideWires CB 1 n) (fun j => Nat.testBit w j) with hPdef
  set E := dualOf C P with hEdef
  set Q := bandProj dim (strideWires EW 1 n) (fun j => Nat.testBit w j) with hQdef
  set Z := cellsProj dim (cleanCells RB CB n) with hZdef
  have hPH : Pᴴ = P := bandProj_stride_conjTranspose dim CB n w
  have hPI : P * P = P := bandProj_stride_mul_self dim CB n w
  have hPpsd : P.PosSemidef := posSemidef_of_proj hPH hPI
  have hEpsd : E.PosSemidef := dualOf_posSemidef C hPpsd
  have hEcompl : (1 - E).PosSemidef := by
    have h := dualOf_posSemidef C (posSemidef_one_sub_proj hPH hPI)
    rwa [dualOf_sub, dualOf_one hOK] at h
  -- `E` on the prepared inputs
  have hprep : ∀ e < 2 ^ n, E * f_to_vec dim (preparedInput EW n e)
      = (if e = w then (1 : ℂ) else 0) • f_to_vec dim (preparedInput EW n e) := by
    intro e he
    have htrE : Matrix.trace (E * pureOf dim (preparedInput EW n e))
        = bandReadsProb dim (strideWires CB 1 n) w (c_eval C (pureOf dim (preparedInput EW n e))) := by
      rw [hEdef, ← trace_mul_c_eval]
      rfl
    by_cases hew : e = w
    · subst hew
      rw [if_pos rfl, one_smul]
      have h0 : Matrix.trace ((1 - E) * (f_to_vec dim (preparedInput EW n e)
          * (f_to_vec dim (preparedInput EW n e))ᴴ)) = 0 := by
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub]
        have h1 := htrE
        rw [hrow e he] at h1
        show Matrix.trace (pureOf dim (preparedInput EW n e))
          - Matrix.trace (E * pureOf dim (preparedInput EW n e)) = 0
        rw [h1, trace_pureOf, sub_self]
      have h2 := mul_col_eq_zero_of_trace_eq_zero hEcompl _ h0
      rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h2
      exact h2.symm
    · rw [if_neg hew, zero_smul]
      apply mul_col_eq_zero_of_trace_eq_zero hEpsd
      show Matrix.trace (E * pureOf dim (preparedInput EW n e)) = 0
      rw [htrE]
      exact bandReadsProb_eq_zero_of_other_certain hCB
        (c_eval_psd_preserving C _ (Matrix.posSemidef_self_mul_conjTranspose _))
        (by rw [c_eval_trace_preserving hOK]; exact trace_pureOf dim _) he hw hew (hrow e he)
  -- `E` commutes with every spectator pad
  have hEcomm : ∀ q, Spectator dim n EW RB CB q → PadComm dim q E := by
    intro q hq
    apply dualOf_padComm (hloc q hq.1 hq.2)
    apply PadComm.bandProj
    intro q' hq'
    obtain ⟨j, hj, rfl⟩ := (mem_strideWires_one CB n q').mp hq'
    exact Ne.symm (hq.2 j hj).2.2
  -- `E` acts on every clean label as `Q`
  have hEclean := mul_f_to_vec_of_clean (RB := RB) (CB := CB) E (fun e => if e = w then 1 else 0)
    hEcomm hprep
  have hQclean : ∀ a : BasisFn, CleanRC n RB CB a →
      Q * f_to_vec dim a = (if ewWord EW n a = w then (1 : ℂ) else 0) • f_to_vec dim a :=
    fun a _ => bandProj_stride_mul_f_to_vec hEW w hw a
  have hEZ : E * Z = Q * Z :=
    mul_cellsProj_eq_of_clean_action hRB hCB E Q (fun e => if e = w then 1 else 0) hEclean hQclean
  -- assemble
  have hclean' : Z * ρ * Zᴴ = ρ := hclean
  show Matrix.trace (P * c_eval C ρ) = Matrix.trace (Q * ρ)
  rw [trace_mul_c_eval, ← hEdef]
  calc Matrix.trace (E * ρ) = Matrix.trace (E * (Z * ρ * Zᴴ)) := by conv_lhs => rw [← hclean']
    _ = Matrix.trace (E * Z * ρ * Zᴴ) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace (Q * Z * ρ * Zᴴ) := by rw [hEZ]
    _ = Matrix.trace (Q * (Z * ρ * Zᴴ)) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace (Q * ρ) := by rw [hclean']

/-! ## §6  The cleanup companion -/

/-- **THE ROW'S `ensures` ON `EW` TRANSPORTS TO ANY CLEAN INPUT.**  If on every prepared input
the gadget leaves `EW` at `|0⟩`, it does so on every positive input with clean `RB`/`CB` bands. -/
theorem cleanup_of_basis_rows {dim n EW RB CB : Nat}
    (hEW : EW + n ≤ dim) (hRB : RB + n ≤ dim) (hCB : CB + n ≤ dim)
    (C : BaseCom dim)
    (hloc : ∀ w, w < dim → (∀ k < n, w ≠ EW + k ∧ w ≠ RB + k ∧ w ≠ CB + k) → ComAvoids w C)
    (hens : ∀ e < 2 ^ n, satCells dim (zeroBandCells EW n)
      (c_eval C (pureOf dim (preparedInput EW n e))))
    (ρ : DensityMat dim) (hρ : ρ.PosSemidef)
    (hclean : satCells dim (zeroBandCells RB n ++ zeroBandCells CB n) ρ) :
    satCells dim (zeroBandCells EW n) (c_eval C ρ) := by
  set Y := cellsProj dim (zeroBandCells EW n) with hYdef
  set Z := cellsProj dim (cleanCells RB CB n) with hZdef
  have hYH : Yᴴ = Y := cellsProj_conjTranspose dim _
  have hYI : Y * Y = Y := cellsProj_mul_self dim _
  set F := dualOf C (1 - Y) with hFdef
  have hFpsd : F.PosSemidef := dualOf_posSemidef C (posSemidef_one_sub_proj hYH hYI)
  -- `F` kills every prepared input
  have hprep : ∀ e < 2 ^ n, F * f_to_vec dim (preparedInput EW n e)
      = (fun _ => (0 : ℂ)) e • f_to_vec dim (preparedInput EW n e) := by
    intro e he
    show F * f_to_vec dim (preparedInput EW n e) = (0 : ℂ) • f_to_vec dim (preparedInput EW n e)
    rw [zero_smul]
    apply mul_col_eq_zero_of_trace_eq_zero hFpsd
    show Matrix.trace (F * pureOf dim (preparedInput EW n e)) = 0
    rw [hFdef, ← trace_mul_c_eval, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub,
      trace_proj_mul_of_fixed hYI (hens e he), sub_self]
  -- `F` commutes with every spectator pad
  have hFcomm : ∀ q, Spectator dim n EW RB CB q → PadComm dim q F := by
    intro q hq
    apply dualOf_padComm (hloc q hq.1 hq.2)
    apply PadComm.one.sub
    apply PadComm.cellsProj
    intro p hp
    obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp
    exact Ne.symm (hq.2 k hk).1
  have hFclean := mul_f_to_vec_of_clean (RB := RB) (CB := CB) F (fun _ => (0 : ℂ)) hFcomm hprep
  have hFZ : F * Z = 0 * Z :=
    mul_cellsProj_eq_of_clean_action (EW := EW) hRB hCB F 0 (fun _ => (0 : ℂ)) hFclean
      (fun a _ => by rw [Matrix.zero_mul, zero_smul])
  rw [Matrix.zero_mul] at hFZ
  -- no weight off `Y` after `C`
  have hclean' : Z * ρ * Zᴴ = ρ := hclean
  have htr : Matrix.trace ((1 - Y) * c_eval C ρ) = 0 := by
    rw [trace_mul_c_eval, ← hFdef]
    calc Matrix.trace (F * ρ) = Matrix.trace (F * (Z * ρ * Zᴴ)) := by conv_lhs => rw [← hclean']
      _ = Matrix.trace (F * Z * ρ * Zᴴ) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hFZ, Matrix.zero_mul, Matrix.zero_mul, Matrix.trace_zero]
  have _ := hEW
  exact proj_conj_eq_self_of_trace_compl_zero hYH hYI (c_eval_psd_preserving C ρ hρ) htr

#verify_clean strideWires_one_eq
#verify_clean mem_strideWires_one
#verify_clean strideWires_one_nodup
#verify_clean strideWires_one_lt
#verify_clean bitWord_eq_iff
#verify_clean preparedInput_apply
#verify_clean preparedInput_band
#verify_clean preparedInput_off
#verify_clean f_to_vec_congr
#verify_clean trace_pureOf
#verify_clean posSemidef_of_proj
#verify_clean one_sub_proj_conjTranspose
#verify_clean one_sub_proj_mul_self
#verify_clean posSemidef_one_sub_proj
#verify_clean bandProj_stride_conjTranspose
#verify_clean bandProj_stride_mul_self
#verify_clean bandProj_stride_posSemidef
#verify_clean bandProj_stride_mul_f_to_vec
#verify_clean ext_of_mul_basis
#verify_clean trace_proj_mul_of_fixed
#verify_clean proj_conj_eq_self_of_trace_compl_zero
#verify_clean bandReadsProb_eq_zero_of_other_certain
#verify_clean mul_f_to_vec_of_clean
#verify_clean cleanCells_lt
#verify_clean cleanRC_of_cellsInd
#verify_clean mul_cellsProj_eq_of_clean_action
#verify_clean record_marginal_of_basis_rows
#verify_clean cleanup_of_basis_rows

end FormalRV.QParamSpec.Hoare
