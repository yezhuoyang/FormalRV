import FormalRV.Audit.Gidney2025.Semantic.Composition.Success.TopAssumption2
import FormalRV.Audit.Gidney2025.Semantic.Composition.Success.TopQftKernel

/-!
# The readout gap: the top's two banded readouts against the exact Fourier transform (Finding S2, stage 6: theorem T7)

`TopAssumption2.ReadoutGap u` is `√(maskedIdealMass u) − readoutEta u ≤ √(wordMass u (eI u))`, with
`readoutEta u = 2π(mx + my)/2^gradBits`: reading the ideal masked state with the program's two
banded readouts instead of the exact Fourier transform loses at most `readoutEta u` in the root of
the good-outcome mass. This module proves it from the parsed `requires` (`readoutGap_of_top`).

For the top's two readout instances `Q1 u` (`mx` data bits) and `Q2 u` (`my` data bits), both on
`gradBits` gradient bits:

* `ampK_eq_kern`: the weight the program gives a member in the branch of the readout words `M` is
  its amplitude times the two adaptive kernels `kern mx (stageC (Q1 u))` and
  `kern my (stageC (Q2 u))`, at the readings `M % 2^mx` and `M / 2^mx` and at the two data words of
  the member's label.
* `top_readout_dist`: on any joint input `ψ` of the two data words, those two kernels differ from
  the two exact Fourier kernels `fourierK mx`, `fourierK my` by at most `readoutEta u` times the
  norm of `ψ`.
* Labels: the two data words of the label `L2 u y e` are `y % 2^mx` and `y / 2^mx` (`xw_Q1_mz`,
  `xw_Q2_mz`); the label after the two readouts does not read the exponent (`labK_congr`) and holds
  the accumulator word on the measured stage's records (`labK_rec`).
* `wordVec_normSq_classes`: the closed form of a branch; `wordMassOn_eq_class` and
  `maskedIdealMassOn_eq_class`: both masses as sums over the readout words and the accumulator
  words of `classAmp`, with the program's kernels and with the exact ones, on the same class inputs
  `psiW`; `psiW_sum_le`: those inputs have total squared norm one when distinct mask values give
  distinct words.
* `readoutGap_of_top`: theorem T7, by `AdaptiveReadout.sqrt_classMass_sub_le`. Of the `requires` it
  uses the layout and width conjuncts collected in `TopNum u` and the mask conjuncts
  `2^maskBits ≤ trunc ≤ 2^f`, `1 ≤ Mtrunc(modN, shT)`, `trunc = Mtrunc(modN, shT)`; no numeric side
  condition.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.TopFramed

open scoped BigOperators
open Finset
open HoareQftMeasureState (stageC two_readout_dist)
open FormalRV.QParamSpec.BasisAdaptiveReadout (kern fourierK)

theorem Q1_w (u : String → Nat) : (Q1 u).w = u "mx" := rfl
theorem Q1_g (u : String → Nat) : (Q1 u).g = u "gradBits" := rfl
theorem Q2_w (u : String → Nat) : (Q2 u).w = u "my" := rfl
theorem Q2_g (u : String → Nat) : (Q2 u).g = u "gradBits" := rfl

/-- **The program's branch weight through the two readout kernels.** -/
theorem ampK_eq_kern (u : String → Nat) (hg : 1 ≤ u "gradBits") {ι : Type} (a : ι → ℂ)
    (L : ι → Nat → Bool) (M : Nat) (x : ι) :
    ampK u a L M x =
      a x * kern (u "mx") (stageC (Q1 u)) (M % 2 ^ u "mx") (xw (Q1 u) (mzOut (vM u) (L x))) *
        kern (u "my") (stageC (Q2 u)) (M / 2 ^ u "mx")
          (xw (Q2 u) (qπ (Q1 u) (M % 2 ^ u "mx") (mzOut (vM u) (L x)))) := by
  unfold ampK
  rw [qφ_eq_kern (Q1 u) hg, qφ_eq_kern (Q2 u) hg, Q1_w, Q2_w]

/-- **Theorem T7, the readout part, at the top's two readouts.** On any joint input `ψ` of the
`mx`-bit and the `my`-bit data word, the program's two readouts differ from the two exact Fourier
transforms by at most `readoutEta u = 2π(mx + my)/2^gradBits` times the norm of `ψ`. -/
theorem top_readout_dist (u : String → Nat) (ψ : ℕ → ℕ → ℂ) :
    ∑ r1 ∈ range (2 ^ u "mx"), ∑ r2 ∈ range (2 ^ u "my"),
        Complex.normSq (∑ x1 ∈ range (2 ^ u "mx"), ∑ x2 ∈ range (2 ^ u "my"),
          (kern (u "mx") (stageC (Q1 u)) r1 x1 * kern (u "my") (stageC (Q2 u)) r2 x2 -
            fourierK (u "mx") r1 x1 * fourierK (u "my") r2 x2) * ψ x1 x2) ≤
      readoutEta u ^ 2 *
        ∑ x1 ∈ range (2 ^ u "mx"), ∑ x2 ∈ range (2 ^ u "my"), Complex.normSq (ψ x1 x2) := by
  have h := two_readout_dist (Q1 u) (Q2 u) ψ
  rw [Q1_w, Q2_w, Q1_g, Q2_g] at h
  have he : ((u "mx" : ℕ) : ℝ) * (2 * Real.pi / 2 ^ u "gradBits") +
      ((u "my" : ℕ) : ℝ) * (2 * Real.pi / 2 ^ u "gradBits") = readoutEta u := by
    unfold readoutEta
    push_cast
    ring
  rwa [he] at h

#verify_clean ampK_eq_kern
#verify_clean top_readout_dist

/-! ## The readout gap: theorem T7 -/

open HoareDlogTables (Tables)
open scoped Classical
open FormalRV.Framework
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs gTopReq)
open QftMeasureFramed (Named Qr labZ)
open HoareReadoutContracts (Geometry)
open HoareQftMeasureState (stageC)
open FormalRV.QParamSpec.BasisAdaptiveReadout (kern fourierK classAmp sum_normSq_classes
  normSq_sum_ite_of_unique sqrt_classMass_sub_le sum_range_mul_split)

/-! ### Labels -/

/-- the wires the first readout names, in the top's values -/
theorem named_Q1 (u : String → Nat) (q : Nat) : Named (Q1 u) q ↔
    (u "gradBase" ≤ q ∧ q < u "gradBase" + 3 * u "gradBits") ∨
      (u "expBase" ≤ q ∧ q < u "expBase" + u "mx") ∨
      (q1B u ≤ q ∧ q < q1B u + (u "mx" + (u "mx" - 1) * (u "gradBits" - 1))) := Iff.rfl

/-- the wires the second readout names, in the top's values -/
theorem named_Q2 (u : String → Nat) (q : Nat) : Named (Q2 u) q ↔
    (u "gradBase" ≤ q ∧ q < u "gradBase" + 3 * u "gradBits") ∨
      (u "expBase" + u "mx" ≤ q ∧ q < u "expBase" + u "mx" + u "my") ∨
      (q2B u ≤ q ∧ q < q2B u + (u "my" + (u "my" - 1) * (u "gradBits" - 1))) := Iff.rfl

/-- off the exponent band a label does not read its exponent -/
theorem L2_off_exp (u : String → Nat) (y y' e q : Nat)
    (hq : ¬ (u "expBase" ≤ q ∧ q < u "expBase" + u "m")) : L2 u y e q = L2 u y' e q := by
  unfold L2
  rw [ite_eq_right hq, ite_eq_right hq]

/-- the measured stage's output at a wire reads its input label only at that wire and through the
rail word -/
theorem mzOut_congr (v : String → Nat) (hg : Geometry v) (f f' : Nat → Bool) (q : Nat)
    (hq : q < v "dim") (hr : railW v f = railW v f') (hfq : f q = f' q) :
    mzOut v f q = mzOut v f' q := by
  by_cases h1 : ∃ k, k < v "W" ∧ q = v "base" + v "stride" * k
  · obtain ⟨k, hk, rfl⟩ := h1
    unfold mzOut
    rw [HoareMzFramedRow.lout_rail v _ _ k hk, HoareMzFramedRow.lout_rail v _ _ k hk]
  · by_cases h2 : ∃ k, k < v "W" ∧ q = v "cb" + k
    · obtain ⟨k, hk, rfl⟩ := h2
      unfold mzOut
      rw [HoareMzFramedRow.lout_rec v hg _ _ k hk, HoareMzFramedRow.lout_rec v hg _ _ k hk, hr]
    · have hoff : ∀ k < v "W", q ≠ v "base" + v "stride" * k ∧ q ≠ v "cb" + k :=
        fun k hk => ⟨fun h => h1 ⟨k, hk, h⟩, fun h => h2 ⟨k, hk, h⟩⟩
      rw [mzOut_off v f q hq hoff, mzOut_off v f' q hq hoff, hfq]

/-- A family whose labels are told apart exactly by a key below `T`: the squared norm of its vector
is the sum over the keys of the squared class sums. -/
theorem sum_normSq_fam_classes (dim : Nat) {ι : Type} (S : Finset ι) (α : ι → ℂ)
    (F : ι → Nat → Bool) (key : ι → Nat) (T : Nat) (hkey : ∀ x ∈ S, key x < T)
    (hiff : ∀ x ∈ S, ∀ x' ∈ S, (∀ q < dim, F x q = F x' q) ↔ key x = key x') :
    ∑ i, Complex.normSq ((∑ x ∈ S, α x • f_to_vec dim (F x)) i 0) =
      ∑ e0 ∈ Finset.range T, Complex.normSq (∑ x ∈ S.filter (fun x => key x = e0), α x) := by
  have hl : ∀ i : Fin (2 ^ dim), (∑ x ∈ S, α x • f_to_vec dim (F x)) i 0 =
      ∑ x ∈ S, if (⟨funbool_to_nat dim (F x), funbool_to_nat_lt _ _⟩ : Fin (2 ^ dim)) = i
        then α x else 0 := by
    intro i
    rw [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.smul_apply, f_to_vec_apply, smul_eq_mul]
    by_cases hx : (⟨funbool_to_nat dim (F x), funbool_to_nat_lt _ _⟩ : Fin (2 ^ dim)) = i
    · rw [ite_eq_left hx, ite_eq_left (congrArg Fin.val hx).symm, mul_one]
    · rw [ite_eq_right hx, ite_eq_right (fun h' => hx (Fin.ext h'.symm)), mul_zero]
  have e1 : (∑ i, Complex.normSq ((∑ x ∈ S, α x • f_to_vec dim (F x)) i 0)) =
      ∑ i, Complex.normSq (∑ x ∈ S,
        if (⟨funbool_to_nat dim (F x), funbool_to_nat_lt _ _⟩ : Fin (2 ^ dim)) = i
          then α x else 0) := Finset.sum_congr rfl fun i _ => by rw [hl i]
  have e2 : (∑ e0 ∈ Finset.range T, Complex.normSq (∑ x ∈ S.filter (fun x => key x = e0), α x)) =
      ∑ e0 ∈ Finset.range T, Complex.normSq (∑ x ∈ S, if key x = e0 then α x else 0) :=
    Finset.sum_congr rfl fun e0 _ => by rw [Finset.sum_filter]
  rw [e1, e2, sum_normSq_classes S Finset.univ _ α (fun _ _ => Finset.mem_univ _),
    sum_normSq_classes S (Finset.range T) key α (fun x hx => Finset.mem_range.mpr (hkey x hx))]
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun x' hx' => ?_
  have h := hiff x hx x' hx'
  by_cases hk : key x = key x'
  · rw [ite_eq_left hk, ite_eq_left (Fin.ext (funbool_to_nat_congr dim _ _ (h.mpr hk)))]
  · rw [ite_eq_right hk, ite_eq_right (fun hh => hk (h.mp
      (funbool_to_nat_agree dim _ _ (congrArg Fin.val hh))))]

/-- the members' amplitude by accumulator word and data words: `c0` for every mask value `s` whose
member `(x1 + 2^mx · x2, s)` holds the word `e0` -/
noncomputable def psiW (u : String → Nat) (e : Nat × Nat → Nat) (e0 x1 x2 : Nat) : ℂ :=
  ∑ s ∈ Finset.range (2 ^ u "maskBits"), if e (x1 + 2 ^ u "mx" * x2, s) = e0 then c0 u else 0

/-- a class sum of the masked state, by the two data words -/
theorem class_sum_eq (u : String → Nat) (hxy : u "mx" + u "my" = u "m") (e : Nat × Nat → Nat)
    (e0 : Nat) (K1 K2 : ℕ → ℕ → ℂ) (r1 r2 : ℕ) :
    ∑ x ∈ (PrimesFramed.SxQ u).filter (fun x => e x = e0),
        c0 u * K1 r1 (x.1 % 2 ^ u "mx") * K2 r2 (x.1 / 2 ^ u "mx") =
      ∑ x1 ∈ Finset.range (2 ^ u "mx"), ∑ x2 ∈ Finset.range (2 ^ u "my"),
        K1 r1 x1 * K2 r2 x2 * psiW u e e0 x1 x2 := by
  rw [Finset.sum_filter]
  show ∑ x ∈ Finset.range (2 ^ u "m") ×ˢ Finset.range (2 ^ u "maskBits"), _ = _
  rw [Finset.sum_product, ← hxy, pow_add, sum_range_mul_split (2 ^ u "mx") _ (2 ^ u "my"),
    Finset.sum_comm (s := Finset.range (2 ^ u "my")) (t := Finset.range (2 ^ u "mx"))]
  refine Finset.sum_congr rfl fun x1 hx1 => Finset.sum_congr rfl fun x2 _ => ?_
  have hx1' := Finset.mem_range.mp hx1
  have hm : (x1 + 2 ^ u "mx" * x2) % 2 ^ u "mx" = x1 := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx1']
  have hdv : (x1 + 2 ^ u "mx" * x2) / 2 ^ u "mx" = x2 := by
    rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hx1', zero_add]
  unfold psiW
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [hm, hdv]
  split_ifs <;> ring

/-- the two exact kernels on the two words of an exponent are `kappa` over the two norms -/
theorem fourier_pair_eq_kappa (u : String → Nat) (hxy : u "mx" + u "my" = u "m") (M y : Nat)
    (hy : y < 2 ^ u "m") :
    fourierK (u "mx") (M % 2 ^ u "mx") (y % 2 ^ u "mx") *
        fourierK (u "my") (M / 2 ^ u "mx") (y / 2 ^ u "mx") =
      kappa u y M /
        ((Real.sqrt ((2 : ℝ) ^ u "mx") : ℂ) * (Real.sqrt ((2 : ℝ) ^ u "my") : ℂ)) := by
  have hb : y / 2 ^ u "mx" % 2 ^ u "my" = y / 2 ^ u "mx" := by
    apply Nat.mod_eq_of_lt
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, Nat.add_comm (u "my") (u "mx"), hxy]
    exact hy
  unfold fourierK kappa
  rw [Nat.mod_mod, hb, div_mul_div_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

section labels
variable (u : String → Nat) (N : TopNum u)
include N

theorem q1B_eq : q1B u = mzB u + (u "f" + 1) := by
  unfold q1B mzB
  rw [cb_eq u N]
  omega

/-- the measured stage's records lie in the register -/
theorem mzB_lt_dim (k : Nat) (hk : k < u "f" + 1) : mzB u + k < u "dim" := by
  have h9 := N.recs; have h10 := N.recTop; have h11 := N.recDim
  have hq1 := q1B_eq u N
  have hq1' : q1B u = u "top" + u "cb" := rfl
  omega

/-- the first readout's data word on a label is the low exponent word -/
theorem xw_Q1_mz (y e : Nat) :
    xw (Q1 u) (mzOut (vM u) (L2 u y e)) = y % 2 ^ u "mx" := by
  have h1 := N.expDlog; have h2 := N.mxy; have h3 := N.dlogDim
  unfold xw
  rw [Q1_w]
  apply (FormalRV.QParamSpec.Hoare.bitWord_eq_iff _ _ _ (Nat.mod_lt _ (Nat.two_pow_pos _))).mpr
  intro j hj
  show mzOut (vM u) (L2 u y e) (u "expBase" + j) = (y % 2 ^ u "mx").testBit j
  rw [mzOut_low u N _ _ (by omega) (by omega), L2_exp u y e j (by omega),
    Nat.testBit_mod_two_pow]
  simp [hj]

/-- the second readout's data word, after the first readout, is the high exponent word -/
theorem xw_Q2_mz (r y e : Nat) (hy : y < 2 ^ u "m") :
    xw (Q2 u) (qπ (Q1 u) r (mzOut (vM u) (L2 u y e))) = y / 2 ^ u "mx" := by
  have h1 := N.expDlog; have h2 := N.mxy; have h3 := N.dlogDim; have h4 := N.gb
  have h5 := N.dlogAcc; have h6 := N.accRes; have h7 := res_top u N
  have hq1 : q1B u = u "top" + u "cb" := rfl
  have hlt : y / 2 ^ u "mx" < 2 ^ u "my" := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, Nat.add_comm (u "my") (u "mx"), h2]
    exact hy
  unfold xw
  rw [Q2_w]
  apply (FormalRV.QParamSpec.Hoare.bitWord_eq_iff _ _ _ hlt).mpr
  intro j hj
  show qπ (Q1 u) r (mzOut (vM u) (L2 u y e)) (u "expBase" + u "mx" + j) =
    (y / 2 ^ u "mx").testBit j
  rw [qπ_off (Q1 u) r _ _ (show u "expBase" + u "mx" + j < u "dim" by omega)
      ((named_Q1 u _).not.mpr (by omega)),
    mzOut_low u N _ _ (by omega) (by omega), Nat.add_assoc,
    L2_exp u y e (u "mx" + j) (by omega), Nat.testBit_div_two_pow, Nat.add_comm j (u "mx")]

/-- the rail word of a label does not read its exponent -/
theorem railW_L2 (y y' e : Nat) : railW (vM u) (L2 u y e) = railW (vM u) (L2 u y' e) := by
  have h1 := N.expDlog; have h5 := N.dlogAcc
  unfold railW
  congr 1
  funext k
  show L2 u y e (u "accBase" + 1 + 3 * k) = L2 u y' e (u "accBase" + 1 + 3 * k)
  exact L2_off_exp u y y' e _ (by omega)

/-- the label after the two readouts does not read the member's exponent -/
theorem labK_congr (r1 r2 y y' e q : Nat) (hq : q < u "dim") :
    qπ (Q2 u) r2 (qπ (Q1 u) r1 (mzOut (vM u) (L2 u y e))) q =
      qπ (Q2 u) r2 (qπ (Q1 u) r1 (mzOut (vM u) (L2 u y' e))) q := by
  have h2 := N.mxy
  by_cases hn2 : Named (Q2 u) q
  · unfold qπ
    rw [QftMeasureFramed.labZ_named (Qr (Q2 u) r2) _ _ _ _ _ q hn2,
      QftMeasureFramed.labZ_named (Qr (Q2 u) r2) _ _ _ _ _ q hn2]
  · rw [qπ_off (Q2 u) r2 _ q hq hn2, qπ_off (Q2 u) r2 _ q hq hn2]
    by_cases hn1 : Named (Q1 u) q
    · unfold qπ
      rw [QftMeasureFramed.labZ_named (Qr (Q1 u) r1) _ _ _ _ _ q hn1,
        QftMeasureFramed.labZ_named (Qr (Q1 u) r1) _ _ _ _ _ q hn1]
    · rw [qπ_off (Q1 u) r1 _ q hq hn1, qπ_off (Q1 u) r1 _ q hq hn1]
      refine mzOut_congr (vM u) (vM_geo u N) _ _ q hq (railW_L2 u N y y' e)
        (L2_off_exp u y y' e q ?_)
      have a1 := (named_Q1 u q).not.mp hn1
      have a2 := (named_Q2 u q).not.mp hn2
      omega

/-- the label after the two readouts holds the member's accumulator word on the measured
stage's records -/
theorem labK_rec (r1 r2 y e k : Nat) (hk : k < u "f" + 1) :
    qπ (Q2 u) r2 (qπ (Q1 u) r1 (mzOut (vM u) (L2 u y e))) (mzB u + k) = e.testBit k := by
  have h1 := N.expDlog; have h2 := N.mxy; have h4 := N.gb; have h5 := N.dlogAcc
  have h6 := N.accRes; have h7 := res_top u N; have h8 := N.gD
  have hq1 := q1B_eq u N
  have hq2 : q2B u = q1B u + u "mx" + (u "mx" - 1) * (u "gradBits" - 1) := rfl
  have hmz : u "top" ≤ mzB u := Nat.le_add_right _ _
  have hd := mzB_lt_dim u N k hk
  rw [qπ_off (Q2 u) r2 _ _ hd ((named_Q2 u _).not.mpr (by omega)),
    qπ_off (Q1 u) r1 _ _ hd ((named_Q1 u _).not.mpr (by omega))]
  show HoareMzFramedRow.lout (vM u) (railW (vM u) (L2 u y e))
    (bitWord (L2 u y e) ((vM u) "dim")) ((vM u) "cb" + k) = e.testBit k
  rw [HoareMzFramedRow.lout_rec (vM u) (vM_geo u N) _ _ k hk]
  show (bitWord (fun k => L2 u y e (u "accBase" + 1 + 3 * k)) (u "f" + 1)).testBit k = e.testBit k
  rw [testBit_bitWord _ _ k hk,
    show u "accBase" + 1 + 3 * k = u "accBase" + (3 * k + 1) by omega, L2_acc u N y e k hk]

/-- **The closed form of a branch.** For a word below `T ≤ 2^(f+1)`, the squared norm of the
branch of the readout words `M` is the sum, over the accumulator words `e0`, of the squared class
sums of the members' weights through the two readout kernels. -/
theorem wordVec_normSq_classes (e : Nat × Nat → Nat) (T : Nat) (hT : T ≤ 2 ^ (u "f" + 1))
    (he : ∀ x ∈ PrimesFramed.SxQ u, e x < T) (M : Nat) :
    ∑ i, Complex.normSq (wordVec u e M i 0) =
      ∑ e0 ∈ Finset.range T, Complex.normSq (∑ x ∈ (PrimesFramed.SxQ u).filter (fun x => e x = e0),
        c0 u * kern (u "mx") (stageC (Q1 u)) (M % 2 ^ u "mx") (x.1 % 2 ^ u "mx") *
          kern (u "my") (stageC (Q2 u)) (M / 2 ^ u "mx") (x.1 / 2 ^ u "mx")) := by
  have hiff : ∀ x ∈ PrimesFramed.SxQ u, ∀ x' ∈ PrimesFramed.SxQ u,
      (∀ q < u "dim", labK u (fun x => L2 u x.1 (e x)) M x q =
        labK u (fun x => L2 u x.1 (e x)) M x' q) ↔ e x = e x' := by
    intro x hx x' hx'
    constructor
    · intro h
      apply Nat.eq_of_testBit_eq
      intro k
      by_cases hk : k < u "f" + 1
      · have t1 : labK u (fun x => L2 u x.1 (e x)) M x (mzB u + k) = (e x).testBit k :=
          labK_rec u N _ _ x.1 (e x) k hk
        have t2 : labK u (fun x => L2 u x.1 (e x)) M x' (mzB u + k) = (e x').testBit k :=
          labK_rec u N _ _ x'.1 (e x') k hk
        exact t1.symm.trans ((h (mzB u + k) (mzB_lt_dim u N k hk)).trans t2)
      · have hp : (2 : ℕ) ^ (u "f" + 1) ≤ 2 ^ k :=
          Nat.pow_le_pow_right (by norm_num) (not_lt.mp hk)
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (lt_of_lt_of_le (he x hx) hT) hp),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (lt_of_lt_of_le (he x' hx') hT) hp)]
    · intro h q hq
      show qπ (Q2 u) (M / 2 ^ u "mx") (qπ (Q1 u) (M % 2 ^ u "mx")
          (mzOut (vM u) (L2 u x.1 (e x)))) q =
        qπ (Q2 u) (M / 2 ^ u "mx") (qπ (Q1 u) (M % 2 ^ u "mx")
          (mzOut (vM u) (L2 u x'.1 (e x')))) q
      rw [h]
      exact labK_congr u N _ _ x.1 x'.1 (e x') q hq
  have hfam := sum_normSq_fam_classes (u "dim") (PrimesFramed.SxQ u)
    (ampK u (fun _ => c0 u) (fun x => L2 u x.1 (e x)) M)
    (labK u (fun x => L2 u x.1 (e x)) M) e T he hiff
  refine hfam.trans ?_
  refine Finset.sum_congr rfl fun e0 _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun x hx => ?_
  have hy : x.1 < 2 ^ u "m" := Finset.mem_range.mp (Finset.mem_product.mp
    (show x ∈ Finset.range (2 ^ u "m") ×ˢ Finset.range (2 ^ u "maskBits") from
      (Finset.mem_filter.mp hx).1)).1
  rw [ampK_eq_kern u (by have := N.g2; omega), xw_Q1_mz u N, xw_Q2_mz u N _ _ _ hy]

/-- the mass of a word under the program's readout, by classes -/
theorem wordMassOn_eq_class (e : Nat × Nat → Nat) (T : Nat) (hT : T ≤ 2 ^ (u "f" + 1))
    (he : ∀ x ∈ PrimesFramed.SxQ u, e x < T) (good : Nat → Prop) :
    wordMassOn good u e = ∑ M ∈ Finset.range (2 ^ u "mx" * 2 ^ u "my"), if good M then
      ∑ e0 ∈ Finset.range T, Complex.normSq (classAmp (u "mx") (u "my")
        (kern (u "mx") (stageC (Q1 u))) (kern (u "my") (stageC (Q2 u))) (psiW u e) (M, e0))
      else 0 := by
  rw [wordMassOn_eq_sum, pow_add]
  refine Finset.sum_congr rfl fun M _ => ?_
  by_cases hg : good M
  · rw [ite_eq_left hg, ite_eq_left hg, wordVec_normSq_classes u N e T hT he M]
    refine Finset.sum_congr rfl fun e0 _ => ?_
    rw [class_sum_eq u N.mxy e e0]
    rfl
  · rw [ite_eq_right hg, ite_eq_right hg]

/-- the mass of the ideal masked state under the exact Fourier readout, by classes -/
theorem maskedIdealMassOn_eq_class (good : Nat → Prop) :
    maskedIdealMassOn good u = ∑ M ∈ Finset.range (2 ^ u "mx" * 2 ^ u "my"), if good M then
      ∑ e0 ∈ Finset.range (tModN u), Complex.normSq (classAmp (u "mx") (u "my")
        (fourierK (u "mx")) (fourierK (u "my")) (psiW u (eI u)) (M, e0))
      else 0 := by
  have hxy := N.mxy
  unfold maskedIdealMassOn
  rw [pow_add]
  refine Finset.sum_congr rfl fun M _ => ?_
  by_cases hg : good M
  · rw [ite_eq_left hg, ite_eq_left hg]
    refine Finset.sum_congr rfl fun e0 _ => ?_
    have hC : classAmp (u "mx") (u "my") (fourierK (u "mx")) (fourierK (u "my"))
        (psiW u (eI u)) (M, e0) =
        c0 u / ((Real.sqrt ((2 : ℝ) ^ u "mx") : ℂ) * (Real.sqrt ((2 : ℝ) ^ u "my") : ℂ)) *
          ∑ x ∈ (PrimesFramed.SxQ u).filter (fun x => eI u x = e0), kappa u x.1 M := by
      show ∑ x1 ∈ Finset.range (2 ^ u "mx"), ∑ x2 ∈ Finset.range (2 ^ u "my"),
        fourierK (u "mx") (M % 2 ^ u "mx") x1 * fourierK (u "my") (M / 2 ^ u "mx") x2 *
          psiW u (eI u) e0 x1 x2 = _
      rw [← class_sum_eq u hxy (eI u) e0 (fourierK (u "mx")) (fourierK (u "my")),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hy : x.1 < 2 ^ u "m" := Finset.mem_range.mp (Finset.mem_product.mp
        (show x ∈ Finset.range (2 ^ u "m") ×ˢ Finset.range (2 ^ u "maskBits") from
          (Finset.mem_filter.mp hx).1)).1
      rw [mul_assoc, fourier_pair_eq_kappa u hxy M x.1 hy]
      ring
    have h2m : (2 : ℝ) ^ (2 * u "m") = (2 : ℝ) ^ u "m" * (2 : ℝ) ^ u "m" := by
      rw [two_mul, pow_add]
    have hmm : (2 : ℝ) ^ u "mx" * (2 : ℝ) ^ u "my" = (2 : ℝ) ^ u "m" := by
      rw [← pow_add, hxy]
    rw [hC, Complex.normSq_mul, Complex.normSq_div, normSq_c0, Complex.normSq_mul,
      Complex.normSq_ofReal, Complex.normSq_ofReal, Real.mul_self_sqrt (by positivity),
      Real.mul_self_sqrt (by positivity), h2m, hmm, div_div, one_div_mul_eq_div]
    congr 1
    ring
  · rw [ite_eq_right hg, ite_eq_right hg]

/-- the class inputs of a word with distinct values on distinct mask values have total squared
norm one -/
theorem psiW_sum_le (e : Nat × Nat → Nat) (T : Nat) (he : ∀ y s, e (y, s) < T)
    (hinj : ∀ y s s', s < 2 ^ u "maskBits" → s' < 2 ^ u "maskBits" →
      e (y, s) = e (y, s') → s = s') :
    ∑ e0 ∈ Finset.range T, ∑ x1 ∈ Finset.range (2 ^ u "mx"), ∑ x2 ∈ Finset.range (2 ^ u "my"),
      Complex.normSq (psiW u e e0 x1 x2) ≤ 1 := by
  have hn : ∀ e0 x1 x2, Complex.normSq (psiW u e e0 x1 x2) =
      ∑ s ∈ Finset.range (2 ^ u "maskBits"),
        if e (x1 + 2 ^ u "mx" * x2, s) = e0 then Complex.normSq (c0 u) else 0 := by
    intro e0 x1 x2
    exact normSq_sum_ite_of_unique _ _ _ (fun s hs s' hs' h1 h2 =>
      hinj _ s s' (Finset.mem_range.mp hs) (Finset.mem_range.mp hs') (h1.trans h2.symm))
  have hone : ∀ x1 x2, ∑ e0 ∈ Finset.range T, Complex.normSq (psiW u e e0 x1 x2) =
      (2 : ℝ) ^ u "maskBits" * Complex.normSq (c0 u) := by
    intro x1 x2
    have hs : ∀ s ∈ Finset.range (2 ^ u "maskBits"),
        (∑ e0 ∈ Finset.range T,
          if e (x1 + 2 ^ u "mx" * x2, s) = e0 then Complex.normSq (c0 u) else 0) =
          Complex.normSq (c0 u) := by
      intro s _
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr (he _ _))]
    rw [Finset.sum_congr rfl fun e0 _ => hn e0 x1 x2, Finset.sum_comm, Finset.sum_congr rfl hs,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  refine le_of_eq ?_
  calc ∑ e0 ∈ Finset.range T, ∑ x1 ∈ Finset.range (2 ^ u "mx"),
        ∑ x2 ∈ Finset.range (2 ^ u "my"), Complex.normSq (psiW u e e0 x1 x2)
      = ∑ x1 ∈ Finset.range (2 ^ u "mx"), ∑ x2 ∈ Finset.range (2 ^ u "my"),
          ∑ e0 ∈ Finset.range T, Complex.normSq (psiW u e e0 x1 x2) := by
        rw [Finset.sum_comm (s := Finset.range T) (t := Finset.range (2 ^ u "mx"))]
        refine Finset.sum_congr rfl fun x1 _ => ?_
        exact Finset.sum_comm
    _ = ∑ x1 ∈ Finset.range (2 ^ u "mx"), ∑ x2 ∈ Finset.range (2 ^ u "my"),
          (2 : ℝ) ^ u "maskBits" * Complex.normSq (c0 u) :=
        Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x2 _ => hone x1 x2
    _ = 1 := by
        rw [Finset.sum_const, Finset.sum_const, Finset.card_range, Finset.card_range,
          nsmul_eq_mul, nsmul_eq_mul, normSq_c0, ← N.mxy, pow_add]
        simp only [Nat.cast_pow, Nat.cast_ofNat, one_div]
        rw [← mul_assoc, ← mul_assoc]
        exact mul_inv_cancel₀ (by positivity)

end labels

section gap
variable (FL : Nat) (c : Ctx) (u : String → Nat) (hu : ∀ s, c.lookupVar s = (u s : ℂ))
  (hr : SProp'.holds gDefs FL c trow.requires)
include hu hr

/-- **Theorem T7 for any event: the readout gap, from the parsed `requires`.** Reading the
ideal masked state with the program's two banded readouts instead of the exact Fourier transform
loses at most `readoutEta u = 2π(mx + my)/2^gradBits` in the root of the mass of any event on the
two readout words. Of the `requires` it uses the layout and width conjuncts collected in
`TopNum u` and the mask conjuncts `2^maskBits ≤ trunc ≤ 2^f`, `1 ≤ Mtrunc(modN, shT)`,
`trunc = Mtrunc(modN, shT)`. -/
theorem readoutGapOn_of_top (hFL : 1 ≤ FL) (good : Nat → Prop) : ReadoutGapOn good u := by
  have N := top_num FL c u hu hr
  obtain ⟨hT0, hWT, hTf⟩ := mask_fits_of_top FL c u hu hr hFL
  obtain ⟨F, hF⟩ : ∃ F, FL = F + 1 := ⟨FL - 1, by omega⟩
  have htr : u "trunc" = u "modN" / 2 ^ u "shT" :=
    HoareMaskAdmission.trunc_eq_of_top F c u hu (hF ▸ trow_requires ▸ hr)
  have htm : u "trunc" = tModN u := htr
  rw [htm] at hT0 hWT hTf
  have hTf' : tModN u ≤ 2 ^ (u "f" + 1) :=
    hTf.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _))
  have he : ∀ x, eI u x < tModN u := fun x => Nat.mod_lt _ hT0
  have hinj : ∀ y s s', s < 2 ^ u "maskBits" → s' < 2 ^ u "maskBits" →
      eI u (y, s) = eI u (y, s') → s = s' := by
    intro y s s' hs hs' h
    have h2 : (s + fExact u y / 2 ^ u "shT") % tModN u =
        (s' + fExact u y / 2 ^ u "shT") % tModN u := h
    have h3 : s ≡ s' [MOD tModN u] := Nat.ModEq.add_right_cancel' _ h2
    rwa [Nat.ModEq, Nat.mod_eq_of_lt (lt_of_lt_of_le hs hWT),
      Nat.mod_eq_of_lt (lt_of_lt_of_le hs' hWT)] at h3
  have hη : 0 ≤ readoutEta u := by unfold readoutEta; positivity
  unfold ReadoutGapOn
  rw [maskedIdealMassOn_eq_class u N,
    wordMassOn_eq_class u N (eI u) (tModN u) hTf' (fun x _ => he x)]
  exact sqrt_classMass_sub_le (u "mx") (u "my") (tModN u) _ _ _ _ (readoutEta u) hη
    (top_readout_dist u) (psiW u (eI u))
    (psiW_sum_le u N (eI u) (tModN u) (fun y s => he (y, s)) hinj) good

/-- **Theorem T7: the readout gap, from the parsed `requires`**, at the parsed `outcomes`
event: the instance `readoutGapOn_of_top … (goodM u)`. -/
theorem readoutGap_of_top (hFL : 1 ≤ FL) : ReadoutGap u :=
  (readoutGap_iff u).mpr (readoutGapOn_of_top FL c u hu hr hFL (goodM u))

end gap

#verify_clean wordVec_normSq_classes
#verify_clean maskedIdealMassOn_eq_class
#verify_clean readoutGapOn_of_top
#verify_clean readoutGap_of_top

end FormalRV.Audit.Gidney2025.TopFramed
