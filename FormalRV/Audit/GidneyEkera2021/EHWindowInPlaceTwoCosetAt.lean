/-
  FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCosetAt — Round 64: the ONE-PASS VARIABLE-WIDTH
  (partial final window) TWO-COSET STATE layer of the actual in-place gate `ehWindowInPlaceReducedAt`.

  ★ Round 63 (`EHWindowInPlaceReducedAt`) closed the per-term `Gate.applyNat (ehWindowInPlaceReducedAt …)`
  semantics only, over the variable footprint `expMulInputAccOfV`.  This file lifts it to the genuine
  `uc_eval (Gate.toUCom … (ehWindowInPlaceReducedAt …))` STATE action on a TWO-COSET input and the off-bad
  agreement with the ideal target — the variable-width analogue of `EHWindowInPlaceTwoCoset` (which it
  imports and reuses: `sub_mem_cosetWindow`, `off_bad_ge`, and all the coset/Born infrastructure).

  ★ SCOPE GUARD.  `numWin * wM = bits` remains a MULTIPLICATION-window exactness assumption (Round 63 fixed
  the EXPONENT partial windows via `w : ℕ → ℕ` / `windowV`, not the multiplication-window scan gmul ∈ {4,5,6}).

  ★ Landed here (all `#verify_clean`, axioms ⊆ {propext, Classical.choice, Quot.sound}):
    • [A] `cosetBandStateTwoAt` (two-coset EH band over `expMulInputAccOfV`, exponent length `Le`),
      `bandEmbed2At` + `_injective`, the amplitude classifier `cosetBandStateTwoAt_apply_embed2` / `_offEmbed2`,
      the data encoding `dataEnc2At`, the bad set `twoCosetDataBadYAt`.
    • [B] `ehWindowInPlaceReducedAt_on_cosetBandStateTwo` — the genuine `uc_eval` state action of the ACTUAL
      variable-width gate (ONE `uc_eval_toUCom_acts_on_basis` + `ehWindowInPlaceReducedAt_per_term`).
    • [C] the coupled-map helpers `SfwdAt`/`SinvAt`/`VoutAt`/`CoutAt`/`targetResidueAt` (via `windowV w e k`),
      the coupled-inverse bijection `twoCoset_good_output_preimageAt` (⟸) + `_forcedAt` (⟹) — reusing the
      GENERIC `sub_mem_cosetWindow`/`off_bad_ge` from `EHWindowInPlaceTwoCoset` + Round-63 residue lemmas —
      and the ONE-PASS off-bad AGREEMENT `ehWindowInPlaceReducedAt_onePass_twoCoset_offBad_univ` on the gate.

  ⚠ REMAINING (later rounds): the physical/ideal bad-MASS bounds over `jointWrapBad2` at the variable
  footprint (Deliverable D — the `cosetBandStateTwoAt` normSq factorization + unitarity total-mass equality,
  mirror `cosetBandStateTwo_jointWrapBad2_mass_le` / `…_phys_badMass_univ`); the exponent-superposition
  `DataRelabelAgreeOff` wrapper (Deliverable E); then the pmDist / QFT ≥1/8 deviation weld.

  Kernel-clean: no `sorry`, no `native_decide`, no axioms beyond the prelude.
-/
import FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceReducedAt
import FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset
import FormalRV.Core.UComUnitary
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCosetAt

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor.WindowedCircuit (expMulInputOf expMulInputOf_y writeReg writeReg_at writeReg_frame
  cuccaroAdder_augendIdx_inj encodeReg_at)
open FormalRV.Shor.WindowedArith (window)
open FormalRV.Shor.GidneyInPlace.CosetMul (runningSum)
open FormalRV.Shor.GidneyInPlace.CosetTableSum (cosetWindowConst cosetWindowConst_lt)
open FormalRV.Shor.GidneyInPlace.CosetFoldWindowed (runningSum_lt)
open FormalRV.Shor.GidneyInPlace.CosetClass (cosetWindow mem_cosetWindow)
open FormalRV.Shor.GidneyInPlace.ApproxOp (cosetState cosetState_normSq cosetState_normalized)
open FormalRV.Shor.CosetBornWeight (bornWeightOn bornWeightOn_union_le)
open FormalRV.Shor.SelectedCosetAccumulatorBridge (accTopWrapBad cosetState_bornWeightOn_accTopWrapBad_le)
open FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced (foldShift_modEq_mul)
open FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset (sub_mem_cosetWindow off_bad_ge jointWrapBad2
  bornWeightOn_univ_uc_eval_preserved)
open FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceReduced (pow_inv_pairing)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow
open FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceReducedAt

/-- Top qubit index of the variable-width footprint: ctrl + address/AND (`2·(wEmax+wM)`) + adder block
    (`2·bits+1`) + y-register (`numWin·wM`) + exponent register (`Le`). -/
def expTopIdxV (wEmax wM bits numWin Le : Nat) : Nat :=
  1 + 2 * (wEmax + wM) + (2 * bits + 1) + numWin * wM + Le

/-! ### Deliverable A / B — the two-coset band state + the genuine uc_eval action. -/

/-- **★★ The VARIABLE-WIDTH TWO-COSET EH band input.**  BOTH registers of the actual footprint
    `expMulInputAccOfV` in coset representation (accumulator residue `rAcc`, multiplicand residue `rY`, at
    fixed exponent `e`), on the `Le`-bit exponent register.  Variable-width analogue of `cosetBandStateTwo`. -/
noncomputable def cosetBandStateTwoAt (wEmax wM bits numWin Le N cm rAcc rY e : Nat) :
    Matrix (Fin (2 ^ expTopIdxV wEmax wM bits numWin Le)) (Fin 1) ℂ :=
  ∑ va ∈ cosetWindow (2 ^ bits) N cm rAcc, ∑ vy ∈ cosetWindow (2 ^ bits) N cm rY,
    ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) • ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) •
      f_to_vec (expTopIdxV wEmax wM bits numWin Le)
        (expMulInputAccOfV cuccaroAdder wEmax wM bits numWin Le (va : Nat) (vy : Nat) e)

/-- **★★★ Deliverable B — the genuine `uc_eval` STATE ACTION of the actual variable-width in-place gate on
    the TWO-COSET input.**  Each footprint carries the per-term transformed values of
    `ehWindowInPlaceReducedAt_per_term` (accumulator ← CLEARED, multiplicand ← forward output `V`, exponent
    `e` preserved).  A genuine `uc_eval` state theorem on the ACTUAL syntactic gate: ONE
    `uc_eval_toUCom_acts_on_basis` distributed over the double sum, `% 2^bits` numerators kept literal. -/
theorem ehWindowInPlaceReducedAt_on_cosetBandStateTwo
    (wEmax wM bits g_k g_kinv N numWin Le cm rAcc rY e : Nat) (w : Nat → Nat) (k : Nat)
    (hwM : 0 < wM) (hwk : w k ≤ wEmax) (hkfit : prefixW w k + w k ≤ Le)
    (hwEM : 0 < wEmax + wM) (hb1 : 1 ≤ bits) (hbits : numWin * wM = bits) :
    uc_eval (Gate.toUCom (expTopIdxV wEmax wM bits numWin Le)
        (ehWindowInPlaceReducedAt wEmax wM bits g_k g_kinv N numWin w k))
      * cosetBandStateTwoAt wEmax wM bits numWin Le N cm rAcc rY e
    = ∑ va ∈ cosetWindow (2 ^ bits) N cm rAcc, ∑ vy ∈ cosetWindow (2 ^ bits) N cm rY,
        ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) • ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) •
          f_to_vec (expTopIdxV wEmax wM bits numWin Le)
            (expMulInputAccOfV cuccaroAdder wEmax wM bits numWin Le
              (((vy : Nat) + runningSum (cosetWindowConst (N - g_kinv ^ windowV w e k % N) N wM
                  (((va : Nat) + runningSum (cosetWindowConst (g_k ^ windowV w e k % N) N wM (vy : Nat))
                      numWin) % 2 ^ bits)) numWin) % 2 ^ bits)
              (((va : Nat) + runningSum (cosetWindowConst (g_k ^ windowV w e k % N) N wM (vy : Nat)) numWin)
                % 2 ^ bits)
              e) := by
  have hwt : Gate.WellTyped (expTopIdxV wEmax wM bits numWin Le)
      (ehWindowInPlaceReducedAt wEmax wM bits g_k g_kinv N numWin w k) :=
    ehWindowInPlaceReducedAt_wellTyped wEmax wM bits g_k g_kinv N numWin Le _ w k hwEM hb1 hwk hkfit hbits
      (le_of_eq rfl)
  unfold cosetBandStateTwoAt
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl (fun va hva => ?_)
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl (fun vy hvy => ?_)
  rw [Matrix.mul_smul, Matrix.mul_smul,
      FormalRV.BQAlgo.uc_eval_toUCom_acts_on_basis _ _ hwt _,
      ehWindowInPlaceReducedAt_per_term wEmax wM bits g_k g_kinv N numWin Le (va : Nat) (vy : Nat)
        e w k hwM hwk hkfit hbits]

/-- **★★ The PAIRED embedding** of an `(accumulator, multiplicand)` value pair into a variable-footprint
    basis index (writes `p.1` into the augend band, `p.2` into the y-register band, exponent `e` fixed). -/
noncomputable def bandEmbed2At (wEmax wM bits numWin Le e : Nat)
    (p : Fin (2 ^ bits) × Fin (2 ^ bits)) : Fin (2 ^ expTopIdxV wEmax wM bits numWin Le) :=
  ⟨funbool_to_nat (expTopIdxV wEmax wM bits numWin Le)
      (expMulInputAccOfV cuccaroAdder wEmax wM bits numWin Le (p.1 : Nat) (p.2 : Nat) e),
   funbool_to_nat_lt _ _⟩

/-- **★★ The paired embedding is INJECTIVE** (given `numWin·wM = bits`).  BOTH registers recovered: augend
    band via `writeReg_at`, multiplicand band via `expMulInputOfV_y` + `encodeReg_at`. -/
theorem bandEmbed2At_injective (wEmax wM bits numWin Le e : Nat) (hbits : numWin * wM = bits) :
    Function.Injective (bandEmbed2At wEmax wM bits numWin Le e) := by
  intro p p' hpp
  have htop : expTopIdxV wEmax wM bits numWin Le
      = 1 + 2 * (wEmax + wM) + (2 * bits + 1) + numWin * wM + Le := rfl
  have hspan : cuccaroAdder.span bits = 2 * bits + 1 := rfl
  have hidx : ∀ i, cuccaroAdder.augendIdx (1 + 2 * (wEmax + wM)) i
      = 1 + 2 * (wEmax + wM) + 2 * i + 1 := fun _ => rfl
  have hinj : ∀ i j, i < bits → j < bits →
      cuccaroAdder.augendIdx (1 + 2 * (wEmax + wM)) i
        = cuccaroAdder.augendIdx (1 + 2 * (wEmax + wM)) j → i = j :=
    fun i j _ _ h => cuccaroAdder_augendIdx_inj (1 + 2 * (wEmax + wM)) i j h
  have hval := congrArg Fin.val hpp
  have hFG : ∀ q, q < expTopIdxV wEmax wM bits numWin Le →
      expMulInputAccOfV cuccaroAdder wEmax wM bits numWin Le (p.1 : Nat) (p.2 : Nat) e q
        = expMulInputAccOfV cuccaroAdder wEmax wM bits numWin Le (p'.1 : Nat) (p'.2 : Nat) e q := by
    intro q hq
    have h1 := FormalRV.Framework.funbool_to_nat_testBit (expTopIdxV wEmax wM bits numWin Le)
      (expMulInputAccOfV cuccaroAdder wEmax wM bits numWin Le (p.1 : Nat) (p.2 : Nat) e)
      (expTopIdxV wEmax wM bits numWin Le - 1 - q) (by omega)
    have h2 := FormalRV.Framework.funbool_to_nat_testBit (expTopIdxV wEmax wM bits numWin Le)
      (expMulInputAccOfV cuccaroAdder wEmax wM bits numWin Le (p'.1 : Nat) (p'.2 : Nat) e)
      (expTopIdxV wEmax wM bits numWin Le - 1 - q) (by omega)
    have harg : expTopIdxV wEmax wM bits numWin Le - 1
        - (expTopIdxV wEmax wM bits numWin Le - 1 - q) = q := by omega
    rw [harg] at h1 h2
    rw [← h1, ← h2]
    exact congrArg (fun t => t.testBit (expTopIdxV wEmax wM bits numWin Le - 1 - q)) hval
  have hfst : (p.1 : Nat) = (p'.1 : Nat) := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < bits
    · have hp : cuccaroAdder.augendIdx (1 + 2 * (wEmax + wM)) i
          < expTopIdxV wEmax wM bits numWin Le := by rw [hidx i, htop]; omega
      have h := hFG _ hp
      unfold expMulInputAccOfV at h
      rw [writeReg_at (cuccaroAdder.augendIdx (1 + 2 * (wEmax + wM))) bits _ _ hinj i hi,
          writeReg_at (cuccaroAdder.augendIdx (1 + 2 * (wEmax + wM))) bits _ _ hinj i hi] at h
      exact h
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le p.1.isLt
            (Nat.pow_le_pow_right (by norm_num) (by omega))),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le p'.1.isLt
            (Nat.pow_le_pow_right (by norm_num) (by omega)))]
  have hyreg : ∀ (z v : Nat) i, i < bits →
      expMulInputAccOfV cuccaroAdder wEmax wM bits numWin Le z v e
          (1 + 2 * (wEmax + wM) + cuccaroAdder.span bits + i) = v.testBit i := by
    intro z v i hi
    unfold expMulInputAccOfV
    rw [writeReg_frame _ _ _ _ _ (fun l _ heq => by rw [hidx l] at heq; omega),
        expMulInputOfV_y cuccaroAdder wEmax wM bits numWin Le v e _
          (by unfold ulookup_ctrl_idx; omega) (by omega)]
    exact encodeReg_at (1 + 2 * (wEmax + wM) + cuccaroAdder.span bits) (numWin * wM) v i (by omega)
  have hsnd : (p.2 : Nat) = (p'.2 : Nat) := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < bits
    · have hp : 1 + 2 * (wEmax + wM) + cuccaroAdder.span bits + i
          < expTopIdxV wEmax wM bits numWin Le := by rw [hspan, htop]; omega
      have h := hFG _ hp
      rw [hyreg (p.1 : Nat) (p.2 : Nat) i hi, hyreg (p'.1 : Nat) (p'.2 : Nat) i hi] at h
      exact h
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le p.2.isLt
            (Nat.pow_le_pow_right (by norm_num) (by omega))),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le p'.2.isLt
            (Nat.pow_le_pow_right (by norm_num) (by omega)))]
  exact Prod.ext (Fin.ext hfst) (Fin.ext hsnd)

/-- **★★ The two-coset amplitude classifier (embedded index).**  Product uniform amplitude iff both
    coordinates lie in their coset windows, `0` otherwise.  Reuses `bandEmbed2At_injective`. -/
theorem cosetBandStateTwoAt_apply_embed2 (wEmax wM bits numWin Le N cm rAcc rY e : Nat)
    (hbits : numWin * wM = bits) (za zy : Fin (2 ^ bits)) :
    cosetBandStateTwoAt wEmax wM bits numWin Le N cm rAcc rY e
        (bandEmbed2At wEmax wM bits numWin Le e (za, zy)) 0
      = (if za ∈ cosetWindow (2 ^ bits) N cm rAcc ∧ zy ∈ cosetWindow (2 ^ bits) N cm rY
          then ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) * ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) else 0) := by
  unfold cosetBandStateTwoAt
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have key : ∀ (va vy : Fin (2 ^ bits)),
      f_to_vec (expTopIdxV wEmax wM bits numWin Le)
          (expMulInputAccOfV cuccaroAdder wEmax wM bits numWin Le (va : Nat) (vy : Nat) e)
          (bandEmbed2At wEmax wM bits numWin Le e (za, zy)) 0
        = (if va = za ∧ vy = zy then (1 : ℂ) else 0) := by
    intro va vy
    unfold f_to_vec
    rw [basis_vector_apply]
    congr 1
    apply propext
    constructor
    · intro h
      have hbe : bandEmbed2At wEmax wM bits numWin Le e (za, zy)
          = bandEmbed2At wEmax wM bits numWin Le e (va, vy) := Fin.ext h
      have := bandEmbed2At_injective wEmax wM bits numWin Le e hbits hbe
      exact ⟨(Prod.ext_iff.mp this).1.symm, (Prod.ext_iff.mp this).2.symm⟩
    · rintro ⟨rfl, rfl⟩; rfl
  simp only [key, mul_ite, mul_one, mul_zero]
  by_cases hcond : za ∈ cosetWindow (2 ^ bits) N cm rAcc ∧ zy ∈ cosetWindow (2 ^ bits) N cm rY
  · obtain ⟨hza, hzy⟩ := hcond
    rw [if_pos ⟨hza, hzy⟩, Finset.sum_eq_single za]
    · rw [Finset.sum_eq_single zy]
      · rw [if_pos ⟨rfl, rfl⟩]
      · intro vy _ hvyne; rw [if_neg]; rintro ⟨_, h⟩; exact hvyne h
      · intro h; exact absurd hzy h
    · intro va _ hvane
      apply Finset.sum_eq_zero; intro vy _; rw [if_neg]; rintro ⟨h, _⟩; exact hvane h
    · intro h; exact absurd hza h
  · rw [if_neg hcond]
    apply Finset.sum_eq_zero; intro va hva
    apply Finset.sum_eq_zero; intro vy hvy
    rw [if_neg]; rintro ⟨rfl, rfl⟩; exact hcond ⟨hva, hvy⟩

/-- **★★ The two-coset band state VANISHES off the paired embedding.** -/
theorem cosetBandStateTwoAt_apply_offEmbed2 (wEmax wM bits numWin Le N cm rAcc rY e : Nat)
    (i : Fin (2 ^ expTopIdxV wEmax wM bits numWin Le))
    (hi : ∀ va vy : Fin (2 ^ bits), i ≠ bandEmbed2At wEmax wM bits numWin Le e (va, vy)) :
    cosetBandStateTwoAt wEmax wM bits numWin Le N cm rAcc rY e i 0 = 0 := by
  unfold cosetBandStateTwoAt
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply Finset.sum_eq_zero; intro va _
  apply Finset.sum_eq_zero; intro vy _
  rw [show f_to_vec (expTopIdxV wEmax wM bits numWin Le)
        (expMulInputAccOfV cuccaroAdder wEmax wM bits numWin Le (va : Nat) (vy : Nat) e) i 0 = 0 from
      basis_vector_apply_ne _ _ i 0 (fun habs => hi va vy (Fin.ext habs)), mul_zero, mul_zero]

/-! ### Deliverable C — coupled-map helpers + the coupled-inverse bijection + off-bad agreement. -/

/-- Forward window-sum on the multiplicand (variable digit `windowV w e k`). -/
def SfwdAt (wM g_k N numWin : Nat) (w : Nat → Nat) (e k vy : Nat) : Nat :=
  runningSum (cosetWindowConst (g_k ^ windowV w e k % N) N wM vy) numWin

/-- The forward output (RESULT register). -/
def VoutAt (wM bits g_k N numWin : Nat) (w : Nat → Nat) (e k va vy : Nat) : Nat :=
  (va + SfwdAt wM g_k N numWin w e k vy) % 2 ^ bits

/-- Inverse window-sum. -/
def SinvAt (wM g_kinv N numWin : Nat) (w : Nat → Nat) (e k V : Nat) : Nat :=
  runningSum (cosetWindowConst (N - g_kinv ^ windowV w e k % N) N wM V) numWin

/-- The cleared accumulator. -/
def CoutAt (wM bits g_k g_kinv N numWin : Nat) (w : Nat → Nat) (e k va vy : Nat) : Nat :=
  (vy + SinvAt wM g_kinv N numWin w e k (VoutAt wM bits g_k N numWin w e k va vy)) % 2 ^ bits

/-- The multiplicand's ideal residue `(g_k^(windowV w e k)·rY) % N`. -/
def targetResidueAt (g_k N : Nat) (w : Nat → Nat) (e k rY : Nat) : Nat := g_k ^ windowV w e k * rY % N

theorem SfwdAt_lt (wM g_k N numWin : Nat) (w : Nat → Nat) (e k vy : Nat) (hN : 0 < N) (hnw : 0 < numWin) :
    SfwdAt wM g_k N numWin w e k vy < numWin * N :=
  runningSum_lt (cosetWindowConst (g_k ^ windowV w e k % N) N wM vy) N
    (fun i => cosetWindowConst_lt _ N wM vy hN i) numWin hnw

theorem SinvAt_lt (wM g_kinv N numWin : Nat) (w : Nat → Nat) (e k V : Nat) (hN : 0 < N) (hnw : 0 < numWin) :
    SinvAt wM g_kinv N numWin w e k V < numWin * N :=
  runningSum_lt (cosetWindowConst (N - g_kinv ^ windowV w e k % N) N wM V) N
    (fun i => cosetWindowConst_lt _ N wM V hN i) numWin hnw

/-- The state action, restated in the named helper functions `CoutAt`/`VoutAt` (definitionally the RHS of
    `ehWindowInPlaceReducedAt_on_cosetBandStateTwo`). -/
theorem ehWindowInPlaceReducedAt_on_cosetBandStateTwo_helpers
    (wEmax wM bits g_k g_kinv N numWin Le cm rAcc rY e : Nat) (w : Nat → Nat) (k : Nat)
    (hwM : 0 < wM) (hwk : w k ≤ wEmax) (hkfit : prefixW w k + w k ≤ Le)
    (hwEM : 0 < wEmax + wM) (hb1 : 1 ≤ bits) (hbits : numWin * wM = bits) :
    uc_eval (Gate.toUCom (expTopIdxV wEmax wM bits numWin Le)
        (ehWindowInPlaceReducedAt wEmax wM bits g_k g_kinv N numWin w k))
      * cosetBandStateTwoAt wEmax wM bits numWin Le N cm rAcc rY e
    = ∑ va ∈ cosetWindow (2 ^ bits) N cm rAcc, ∑ vy ∈ cosetWindow (2 ^ bits) N cm rY,
        ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) • ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) •
          f_to_vec (expTopIdxV wEmax wM bits numWin Le)
            (expMulInputAccOfV cuccaroAdder wEmax wM bits numWin Le
              (CoutAt wM bits g_k g_kinv N numWin w e k (va : Nat) (vy : Nat))
              (VoutAt wM bits g_k N numWin w e k (va : Nat) (vy : Nat)) e) :=
  ehWindowInPlaceReducedAt_on_cosetBandStateTwo wEmax wM bits g_k g_kinv N numWin Le cm rAcc rY e w k
    hwM hwk hkfit hwEM hb1 hbits

/-- **★★★ The coupled-inverse EXISTENCE (⟸).**  For a GOOD output pair `(za, zy)` there IS a good input
    `(va ∈ W₀, vy ∈ W_rY)` with `CoutAt = za`, `VoutAt = zy`.  Reuses the generic `sub_mem_cosetWindow` +
    Round-63 `ehWindowInPlaceReducedAt_clearing_residue_modY` + `foldShift_modEq_mul` + `pow_inv_pairing`. -/
theorem twoCoset_good_output_preimageAt
    (wEmax wM bits g_k g_kinv N numWin cm rY e : Nat) (w : Nat → Nat) (k : Nat)
    (za zy : Fin (2 ^ bits))
    (hbits : numWin * wM = bits) (hN : 0 < N) (hnw : 0 < numWin) (hrY : rY < N)
    (hgg : g_k * g_kinv % N = 1)
    (hza : za ∈ cosetWindow (2 ^ bits) N cm 0)
    (hzy : zy ∈ cosetWindow (2 ^ bits) N cm (targetResidueAt g_k N w e k rY))
    (hzabad : za ∉ accTopWrapBad bits N cm numWin)
    (hzybad : zy ∉ accTopWrapBad bits N cm numWin) :
    ∃ va ∈ cosetWindow (2 ^ bits) N cm 0, ∃ vy ∈ cosetWindow (2 ^ bits) N cm rY,
      CoutAt wM bits g_k g_kinv N numWin w e k (va : Nat) (vy : Nat) = (za : Nat)
      ∧ VoutAt wM bits g_k N numWin w e k (va : Nat) (vy : Nat) = (zy : Nat) := by
  have htlt : targetResidueAt g_k N w e k rY < N := Nat.mod_lt _ hN
  have h2b : (2 ^ wM) ^ numWin = 2 ^ bits := by rw [← pow_mul, Nat.mul_comm wM numWin, hbits]
  have hinv := pow_inv_pairing g_k g_kinv N (windowV w e k) hgg
  have hzyres : (zy : Nat) % N = targetResidueAt g_k N w e k rY := by
    obtain ⟨j, _, hval⟩ := (mem_cosetWindow (2 ^ bits) N cm _ hN zy).mp hzy
    rw [hval, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt htlt]
  have hzyVmod : (zy : Nat) % N = g_k ^ windowV w e k % N * rY % N := by
    rw [hzyres]; unfold targetResidueAt
    exact Nat.ModEq.mul_right rY (Nat.mod_modEq _ N).symm
  have hSinvlt : SinvAt wM g_kinv N numWin w e k (zy : Nat) < numWin * N :=
    SinvAt_lt wM g_kinv N numWin w e k _ hN hnw
  have hzage : numWin * N ≤ (za : Nat) := off_bad_ge bits N cm numWin 0 za hN hN hza hzabad
  have hclear : (rY + SinvAt wM g_kinv N numWin w e k (zy : Nat)) % N = 0 :=
    ehWindowInPlaceReducedAt_clearing_residue_modY wEmax wM N g_k g_kinv numWin rY (zy : Nat) e w k hN
      (by rw [h2b]; exact zy.isLt) hzyVmod hinv
  have hvy_lt : (za : Nat) - SinvAt wM g_kinv N numWin w e k (zy : Nat) < 2 ^ bits := by
    have := za.isLt; omega
  set vy : Fin (2 ^ bits) := ⟨(za : Nat) - SinvAt wM g_kinv N numWin w e k (zy : Nat), hvy_lt⟩ with hvydef
  have hvy_mem : vy ∈ cosetWindow (2 ^ bits) N cm rY :=
    sub_mem_cosetWindow bits N cm numWin 0 rY (SinvAt wM g_kinv N numWin w e k (zy : Nat)) za vy
      hN hN hrY hza hzabad hSinvlt hclear rfl
  have hvyres : (vy : Nat) % N = rY := by
    obtain ⟨j, _, hval⟩ := (mem_cosetWindow (2 ^ bits) N cm rY hN vy).mp hvy_mem
    rw [hval, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrY]
  have hSfwdres : SfwdAt wM g_k N numWin w e k (vy : Nat) % N = targetResidueAt g_k N w e k rY := by
    have h1 : SfwdAt wM g_k N numWin w e k (vy : Nat) % N = g_k ^ windowV w e k % N * (vy : Nat) % N :=
      foldShift_modEq_mul (g_k ^ windowV w e k) N wM numWin (vy : Nat) hN (by rw [h2b]; exact vy.isLt)
    rw [h1]; unfold targetResidueAt
    have h2 : (vy : Nat) ≡ rY [MOD N] := by
      show (vy : Nat) % N = rY % N
      rw [hvyres, Nat.mod_eq_of_lt hrY]
    exact (Nat.mod_modEq (g_k ^ windowV w e k) N).mul h2
  have hSfwdlt : SfwdAt wM g_k N numWin w e k (vy : Nat) < numWin * N :=
    SfwdAt_lt wM g_k N numWin w e k _ hN hnw
  have hzyge : numWin * N ≤ (zy : Nat) := off_bad_ge bits N cm numWin _ zy hN htlt hzy hzybad
  have hva_lt : (zy : Nat) - SfwdAt wM g_k N numWin w e k (vy : Nat) < 2 ^ bits := by
    have := zy.isLt; omega
  set va : Fin (2 ^ bits) := ⟨(zy : Nat) - SfwdAt wM g_k N numWin w e k (vy : Nat), hva_lt⟩ with hvadef
  have hva_mem : va ∈ cosetWindow (2 ^ bits) N cm 0 :=
    sub_mem_cosetWindow bits N cm numWin (targetResidueAt g_k N w e k rY) 0
      (SfwdAt wM g_k N numWin w e k (vy : Nat)) zy va hN htlt hN hzy hzybad hSfwdlt
      (by rw [Nat.zero_add]; exact hSfwdres) rfl
  have hVout : VoutAt wM bits g_k N numWin w e k (va : Nat) (vy : Nat) = (zy : Nat) := by
    unfold VoutAt
    rw [show (va : Nat) + SfwdAt wM g_k N numWin w e k (vy : Nat) = (zy : Nat) by
          simp only [hvadef]; omega, Nat.mod_eq_of_lt zy.isLt]
  have hCout : CoutAt wM bits g_k g_kinv N numWin w e k (va : Nat) (vy : Nat) = (za : Nat) := by
    unfold CoutAt
    rw [hVout, show (vy : Nat) + SinvAt wM g_kinv N numWin w e k (zy : Nat) = (za : Nat) by
          simp only [hvydef]; omega, Nat.mod_eq_of_lt za.isLt]
  exact ⟨va, hva_mem, vy, hvy_mem, hCout, hVout⟩

/-- **★★★ The coupled-inverse UNIQUENESS (⟹, forward wrap analysis).**  Any input `(va ∈ W₀, vy ∈ W_rY)`
    mapping to a GOOD output `(za, zy)` FORCES the ideal windows AND the explicit inverse. -/
theorem twoCoset_good_output_preimage_forcedAt
    (wEmax wM bits g_k g_kinv N numWin cm rY e : Nat) (w : Nat → Nat) (k : Nat)
    (za zy va vy : Fin (2 ^ bits))
    (hbits : numWin * wM = bits) (hN : 0 < N) (hnw : 0 < numWin) (hrY : rY < N)
    (hfit : numWin * N ≤ 2 ^ bits) (hgg : g_k * g_kinv % N = 1)
    (hva : va ∈ cosetWindow (2 ^ bits) N cm 0) (hvy : vy ∈ cosetWindow (2 ^ bits) N cm rY)
    (hzabad : za ∉ accTopWrapBad bits N cm numWin) (hzybad : zy ∉ accTopWrapBad bits N cm numWin)
    (hCout : CoutAt wM bits g_k g_kinv N numWin w e k (va : Nat) (vy : Nat) = (za : Nat))
    (hVout : VoutAt wM bits g_k N numWin w e k (va : Nat) (vy : Nat) = (zy : Nat)) :
    za ∈ cosetWindow (2 ^ bits) N cm 0
    ∧ zy ∈ cosetWindow (2 ^ bits) N cm (targetResidueAt g_k N w e k rY)
    ∧ (vy : Nat) = (za : Nat) - SinvAt wM g_kinv N numWin w e k (zy : Nat)
    ∧ (va : Nat) = (zy : Nat) - SfwdAt wM g_k N numWin w e k (vy : Nat) := by
  have htlt : targetResidueAt g_k N w e k rY < N := Nat.mod_lt _ hN
  have h2b : (2 ^ wM) ^ numWin = 2 ^ bits := by rw [← pow_mul, Nat.mul_comm wM numWin, hbits]
  have hinv := pow_inv_pairing g_k g_kinv N (windowV w e k) hgg
  obtain ⟨ja, hja, hvaval⟩ := (mem_cosetWindow (2 ^ bits) N cm 0 hN va).mp hva
  obtain ⟨jy, hjy, hvyval⟩ := (mem_cosetWindow (2 ^ bits) N cm rY hN vy).mp hvy
  have hva0 : (va : Nat) % N = 0 := by rw [hvaval, Nat.zero_add, Nat.mul_mod_left]
  have hvyres : (vy : Nat) % N = rY := by rw [hvyval, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrY]
  have hvalt : (va : Nat) < 2 ^ cm * N := by
    rw [hvaval, Nat.zero_add]; exact mul_lt_mul_of_pos_right hja hN
  have hvylt : (vy : Nat) < 2 ^ cm * N := by
    rw [hvyval]; have h : (jy + 1) * N ≤ 2 ^ cm * N := Nat.mul_le_mul (by omega) (le_refl N)
    rw [Nat.add_mul, one_mul] at h; omega
  have hSfwdlt : SfwdAt wM g_k N numWin w e k (vy : Nat) < numWin * N :=
    SfwdAt_lt wM g_k N numWin w e k _ hN hnw
  have hSinvlt : SinvAt wM g_kinv N numWin w e k (zy : Nat) < numWin * N :=
    SinvAt_lt wM g_kinv N numWin w e k _ hN hnw
  have hSfwdres : SfwdAt wM g_k N numWin w e k (vy : Nat) % N = targetResidueAt g_k N w e k rY := by
    have h1 : SfwdAt wM g_k N numWin w e k (vy : Nat) % N = g_k ^ windowV w e k % N * (vy : Nat) % N :=
      foldShift_modEq_mul (g_k ^ windowV w e k) N wM numWin (vy : Nat) hN (by rw [h2b]; exact vy.isLt)
    rw [h1]; unfold targetResidueAt
    have h2 : (vy : Nat) ≡ rY [MOD N] := by show (vy : Nat) % N = rY % N; rw [hvyres, Nat.mod_eq_of_lt hrY]
    exact (Nat.mod_modEq (g_k ^ windowV w e k) N).mul h2
  have hVd : VoutAt wM bits g_k N numWin w e k (va : Nat) (vy : Nat)
      = ((va : Nat) + SfwdAt wM g_k N numWin w e k (vy : Nat)) % 2 ^ bits := rfl
  have hnowrapV : (va : Nat) + SfwdAt wM g_k N numWin w e k (vy : Nat) < 2 ^ bits := by
    by_contra h
    have hzysmall : (zy : Nat) < numWin * N := by
      rw [← hVout, hVd, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by have := va.isLt; omega)]
      have := va.isLt; omega
    exact hzybad (by
      rw [accTopWrapBad, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Or.inl (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hzysmall))⟩)
  have hVeq : (va : Nat) + SfwdAt wM g_k N numWin w e k (vy : Nat) = (zy : Nat) := by
    rw [hVd, Nat.mod_eq_of_lt hnowrapV] at hVout; exact hVout
  have hCval : CoutAt wM bits g_k g_kinv N numWin w e k (va : Nat) (vy : Nat)
      = ((vy : Nat) + SinvAt wM g_kinv N numWin w e k (zy : Nat)) % 2 ^ bits := by
    have hd : CoutAt wM bits g_k g_kinv N numWin w e k (va : Nat) (vy : Nat)
        = ((vy : Nat) + SinvAt wM g_kinv N numWin w e k
            (VoutAt wM bits g_k N numWin w e k (va : Nat) (vy : Nat))) % 2 ^ bits := rfl
    rw [hd, hVout]
  have hnowrapC : (vy : Nat) + SinvAt wM g_kinv N numWin w e k (zy : Nat) < 2 ^ bits := by
    by_contra h
    have hzasmall : (za : Nat) < numWin * N := by
      rw [← hCout, hCval, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by have := vy.isLt; omega)]
      have := vy.isLt; omega
    exact hzabad (by
      rw [accTopWrapBad, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Or.inl (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hzasmall))⟩)
  have hCeq : (vy : Nat) + SinvAt wM g_kinv N numWin w e k (zy : Nat) = (za : Nat) := by
    rw [← hCout, hCval, Nat.mod_eq_of_lt hnowrapC]
  have hzyres : (zy : Nat) % N = targetResidueAt g_k N w e k rY := by
    rw [← hVeq, Nat.add_mod, hva0, Nat.zero_add, Nat.mod_mod, hSfwdres]
  have hzy_mem : zy ∈ cosetWindow (2 ^ bits) N cm (targetResidueAt g_k N w e k rY) := by
    have hb : (zy : Nat) < (2 ^ cm + numWin) * N := by rw [← hVeq, Nat.add_mul]; omega
    have h1 : (zy : Nat) / N < 2 ^ cm + numWin :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hb)
    have hzydiv : (zy : Nat) / N < 2 ^ cm := by
      by_contra hge
      exact hzybad (by
        rw [accTopWrapBad, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, Or.inr ⟨Nat.not_lt.mp hge, h1⟩⟩)
    rw [mem_cosetWindow (2 ^ bits) N cm _ hN zy]
    refine ⟨(zy : Nat) / N, hzydiv, ?_⟩
    conv_lhs => rw [← Nat.div_add_mod (zy : Nat) N, hzyres]
    rw [Nat.mul_comm]; omega
  have hclear : (rY + SinvAt wM g_kinv N numWin w e k (zy : Nat)) % N = 0 := by
    have hzyVmod : (zy : Nat) % N = g_k ^ windowV w e k % N * rY % N := by
      rw [hzyres]; unfold targetResidueAt; exact Nat.ModEq.mul_right rY (Nat.mod_modEq _ N).symm
    exact ehWindowInPlaceReducedAt_clearing_residue_modY wEmax wM N g_k g_kinv numWin rY (zy : Nat) e w k hN
      (by rw [h2b]; exact zy.isLt) hzyVmod hinv
  have hzares : (za : Nat) % N = 0 := by
    have hvyme : (vy : Nat) ≡ rY [MOD N] := by
      show (vy : Nat) % N = rY % N; rw [hvyres, Nat.mod_eq_of_lt hrY]
    rw [← hCeq]
    calc ((vy : Nat) + SinvAt wM g_kinv N numWin w e k (zy : Nat)) % N
        = (rY + SinvAt wM g_kinv N numWin w e k (zy : Nat)) % N := hvyme.add_right _
      _ = 0 := hclear
  have hza_mem : za ∈ cosetWindow (2 ^ bits) N cm 0 := by
    have hb : (za : Nat) < (2 ^ cm + numWin) * N := by rw [← hCeq, Nat.add_mul]; omega
    have h1 : (za : Nat) / N < 2 ^ cm + numWin :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hb)
    have hzadiv : (za : Nat) / N < 2 ^ cm := by
      by_contra hge
      exact hzabad (by
        rw [accTopWrapBad, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, Or.inr ⟨Nat.not_lt.mp hge, h1⟩⟩)
    rw [mem_cosetWindow (2 ^ bits) N cm _ hN za]
    refine ⟨(za : Nat) / N, hzadiv, ?_⟩
    conv_lhs => rw [← Nat.div_add_mod (za : Nat) N, hzares]
    rw [Nat.mul_comm]; omega
  exact ⟨hza_mem, hzy_mem, by omega, by omega⟩

/-- **★★★ Deliverable C — THE ONE-PASS TWO-COSET OFF-BAD AGREEMENT, on the actual variable-width gate.**  OFF
    `jointWrapBad2.image (bandEmbed2At …)`, the physical post-state `uc_eval (Gate.toUCom … (ehWindowInPlaceReducedAt
    …)) * cosetBandStateTwoAt … 0 rY e` AGREES entrywise with the ideal two-coset state
    `cosetBandStateTwoAt … 0 (targetResidueAt …) e`.  Embedded good indices via the physical amplitude classifier;
    non-paired indices vanish on both sides.  This is the theorem the downstream QFT transfer consumes. -/
theorem ehWindowInPlaceReducedAt_onePass_twoCoset_offBad_univ
    (wEmax wM bits g_k g_kinv N numWin Le cm rY e : Nat) (w : Nat → Nat) (k : Nat)
    (hwM : 0 < wM) (hwk : w k ≤ wEmax) (hkfit : prefixW w k + w k ≤ Le)
    (hwEM : 0 < wEmax + wM) (hb1 : 1 ≤ bits) (hbits : numWin * wM = bits) (hN : 0 < N) (hnw : 0 < numWin)
    (hrY : rY < N) (hfit : numWin * N ≤ 2 ^ bits) (hgg : g_k * g_kinv % N = 1) :
    ∀ i, i ∉ (jointWrapBad2 bits N cm numWin).image (bandEmbed2At wEmax wM bits numWin Le e) →
      (uc_eval (Gate.toUCom (expTopIdxV wEmax wM bits numWin Le)
            (ehWindowInPlaceReducedAt wEmax wM bits g_k g_kinv N numWin w k))
          * cosetBandStateTwoAt wEmax wM bits numWin Le N cm 0 rY e) i 0
        = cosetBandStateTwoAt wEmax wM bits numWin Le N cm 0 (targetResidueAt g_k N w e k rY) e i 0 := by
  intro i hi
  by_cases hex : ∃ p : Fin (2 ^ bits) × Fin (2 ^ bits), i = bandEmbed2At wEmax wM bits numWin Le e p
  · obtain ⟨p, rfl⟩ := hex
    have hbad : p ∉ jointWrapBad2 bits N cm numWin := fun h => hi (Finset.mem_image_of_mem _ h)
    have hzabad : p.1 ∉ accTopWrapBad bits N cm numWin := fun h =>
      hbad (by rw [jointWrapBad2, Finset.mem_union]
               exact Or.inl (Finset.mem_product.mpr ⟨h, Finset.mem_univ _⟩))
    have hzybad : p.2 ∉ accTopWrapBad bits N cm numWin := fun h =>
      hbad (by rw [jointWrapBad2, Finset.mem_union]
               exact Or.inr (Finset.mem_product.mpr ⟨Finset.mem_univ _, h⟩))
    rw [cosetBandStateTwoAt_apply_embed2 wEmax wM bits numWin Le N cm 0
          (targetResidueAt g_k N w e k rY) e hbits p.1 p.2,
        ehWindowInPlaceReducedAt_on_cosetBandStateTwo_helpers wEmax wM bits g_k g_kinv N numWin Le cm 0
          rY e w k hwM hwk hkfit hwEM hb1 hbits]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have hkey : ∀ (va vy : Fin (2 ^ bits)),
        f_to_vec (expTopIdxV wEmax wM bits numWin Le)
            (expMulInputAccOfV cuccaroAdder wEmax wM bits numWin Le
              (CoutAt wM bits g_k g_kinv N numWin w e k (va : Nat) (vy : Nat))
              (VoutAt wM bits g_k N numWin w e k (va : Nat) (vy : Nat)) e)
            (bandEmbed2At wEmax wM bits numWin Le e (p.1, p.2)) 0
          = if (CoutAt wM bits g_k g_kinv N numWin w e k (va : Nat) (vy : Nat) = (p.1 : Nat)
                ∧ VoutAt wM bits g_k N numWin w e k (va : Nat) (vy : Nat) = (p.2 : Nat))
              then (1 : ℂ) else 0 := by
      intro va vy
      have hClt : CoutAt wM bits g_k g_kinv N numWin w e k (va : Nat) (vy : Nat) < 2 ^ bits :=
        Nat.mod_lt _ (by positivity)
      have hVlt : VoutAt wM bits g_k N numWin w e k (va : Nat) (vy : Nat) < 2 ^ bits :=
        Nat.mod_lt _ (by positivity)
      unfold f_to_vec
      rw [basis_vector_apply]
      congr 1
      apply propext
      constructor
      · intro h
        have hbe : bandEmbed2At wEmax wM bits numWin Le e (p.1, p.2)
            = bandEmbed2At wEmax wM bits numWin Le e (⟨_, hClt⟩, ⟨_, hVlt⟩) := Fin.ext h
        have heq := bandEmbed2At_injective wEmax wM bits numWin Le e hbits hbe
        exact ⟨(congrArg (fun q => (q.1 : Nat)) heq).symm, (congrArg (fun q => (q.2 : Nat)) heq).symm⟩
      · rintro ⟨h1, h2⟩
        show funbool_to_nat (expTopIdxV wEmax wM bits numWin Le)
            (expMulInputAccOfV cuccaroAdder wEmax wM bits numWin Le (p.1 : Nat) (p.2 : Nat) e)
          = funbool_to_nat (expTopIdxV wEmax wM bits numWin Le)
            (expMulInputAccOfV cuccaroAdder wEmax wM bits numWin Le
              (CoutAt wM bits g_k g_kinv N numWin w e k (va : Nat) (vy : Nat))
              (VoutAt wM bits g_k N numWin w e k (va : Nat) (vy : Nat)) e)
        rw [h1, h2]
    simp only [hkey, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_product']
    by_cases hc : p.1 ∈ cosetWindow (2 ^ bits) N cm 0
        ∧ p.2 ∈ cosetWindow (2 ^ bits) N cm (targetResidueAt g_k N w e k rY)
    · rw [if_pos hc]
      obtain ⟨hzaW, hzyW⟩ := hc
      obtain ⟨va₀, hva₀, vy₀, hvy₀, hC₀, hV₀⟩ := twoCoset_good_output_preimageAt wEmax wM bits g_k g_kinv N
        numWin cm rY e w k p.1 p.2 hbits hN hnw hrY hgg hzaW hzyW hzabad hzybad
      rw [Finset.sum_eq_single_of_mem (va₀, vy₀) (Finset.mem_product.mpr ⟨hva₀, hvy₀⟩)]
      · rw [if_pos ⟨hC₀, hV₀⟩]
      · rintro ⟨va, vy⟩ hmem hne
        rw [if_neg]
        rintro ⟨hC, hV⟩
        obtain ⟨hva_mem, hvy_mem⟩ := Finset.mem_product.mp hmem
        obtain ⟨_, _, hvyeq, hvaeq⟩ := twoCoset_good_output_preimage_forcedAt wEmax wM bits g_k g_kinv N numWin
          cm rY e w k p.1 p.2 va vy hbits hN hnw hrY hfit hgg hva_mem hvy_mem hzabad hzybad hC hV
        obtain ⟨_, _, hvyeq0, hvaeq0⟩ := twoCoset_good_output_preimage_forcedAt wEmax wM bits g_k g_kinv N numWin
          cm rY e w k p.1 p.2 va₀ vy₀ hbits hN hnw hrY hfit hgg hva₀ hvy₀ hzabad hzybad hC₀ hV₀
        apply hne
        have hvyeq' : (vy : Nat) = (vy₀ : Nat) := by rw [hvyeq, hvyeq0]
        have hvaeq' : (va : Nat) = (va₀ : Nat) := by rw [hvaeq, hvaeq0, hvyeq']
        exact Prod.ext (Fin.ext hvaeq') (Fin.ext hvyeq')
    · rw [if_neg hc]
      apply Finset.sum_eq_zero
      rintro ⟨va, vy⟩ hmem
      rw [if_neg]
      rintro ⟨hC, hV⟩
      obtain ⟨hva_mem, hvy_mem⟩ := Finset.mem_product.mp hmem
      obtain ⟨hza_mem, hzy_mem, _, _⟩ := twoCoset_good_output_preimage_forcedAt wEmax wM bits g_k g_kinv N numWin
        cm rY e w k p.1 p.2 va vy hbits hN hnw hrY hfit hgg hva_mem hvy_mem hzabad hzybad hC hV
      exact hc ⟨hza_mem, hzy_mem⟩
  · simp only [not_exists] at hex
    rw [cosetBandStateTwoAt_apply_offEmbed2 wEmax wM bits numWin Le N cm 0
          (targetResidueAt g_k N w e k rY) e i (fun va vy => hex (va, vy)),
        ehWindowInPlaceReducedAt_on_cosetBandStateTwo_helpers wEmax wM bits g_k g_kinv N numWin Le cm 0
          rY e w k hwM hwk hkfit hwEM hb1 hbits]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    apply Finset.sum_eq_zero; intro va _
    apply Finset.sum_eq_zero; intro vy _
    have hClt : CoutAt wM bits g_k g_kinv N numWin w e k (va : Nat) (vy : Nat) < 2 ^ bits :=
      Nat.mod_lt _ (by positivity)
    have hVlt : VoutAt wM bits g_k N numWin w e k (va : Nat) (vy : Nat) < 2 ^ bits :=
      Nat.mod_lt _ (by positivity)
    rw [show f_to_vec (expTopIdxV wEmax wM bits numWin Le)
          (expMulInputAccOfV cuccaroAdder wEmax wM bits numWin Le
            (CoutAt wM bits g_k g_kinv N numWin w e k (va : Nat) (vy : Nat))
            (VoutAt wM bits g_k N numWin w e k (va : Nat) (vy : Nat)) e) i 0 = 0 from
        basis_vector_apply_ne _ _ i 0 (fun habs => hex (⟨_, hClt⟩, ⟨_, hVlt⟩) (Fin.ext habs)),
        mul_zero, mul_zero]

/-! ### Deliverable A (data-register encoding + bad set), for the downstream QFT-marginal layer. -/

/-- The exponent BASE of the variable footprint (below the `Le`-bit exponent register). -/
def eBaseDefaultV (wEmax wM bits numWin : Nat) : Nat :=
  1 + 2 * (wEmax + wM) + (2 * bits + 1) + numWin * wM

/-- **★ The `e`-free DATA-register index for a two-coset representative pair** (variable footprint). -/
noncomputable def dataEnc2At (wEmax wM bits numWin za zy : Nat) :
    Fin (2 ^ eBaseDefaultV wEmax wM bits numWin) :=
  ⟨funbool_to_nat (eBaseDefaultV wEmax wM bits numWin)
      (expMulInputAccOfV cuccaroAdder wEmax wM bits numWin 0 za zy 0),
   funbool_to_nat_lt _ _⟩

/-- **★ The two-coset DATA-register bad set** (control-independent image of `jointWrapBad2`). -/
noncomputable def twoCosetDataBadYAt (wEmax wM bits numWin N cm : Nat) :
    Finset (Fin (2 ^ eBaseDefaultV wEmax wM bits numWin)) :=
  (jointWrapBad2 bits N cm numWin).image
    (fun p : Fin (2 ^ bits) × Fin (2 ^ bits) => dataEnc2At wEmax wM bits numWin (p.1 : Nat) (p.2 : Nat))

/-- **★★ Deliverable C — the good-output RESIDUES at coset representatives** (result `≡ (g_k^(windowV w e k)·rY) % N`,
    cleared `≡ 0`), via Round-63 `ehWindowInPlaceReducedAt_per_term_residues` + coset membership. -/
theorem ehWindowInPlaceReducedAt_twoCoset_good_output_residues
    (wEmax wM bits g_k g_kinv N numWin cm rY e : Nat) (w : Nat → Nat) (k : Nat) (va vy : Fin (2 ^ bits))
    (hbits : numWin * wM = bits) (hN : 0 < N) (hnw : 0 < numWin) (hrY : rY < N)
    (hva : va ∈ cosetWindow (2 ^ bits) N cm 0) (hvy : vy ∈ cosetWindow (2 ^ bits) N cm rY)
    (hbudgetF : (va : Nat) + numWin * N ≤ 2 ^ bits) (hbudgetI : (vy : Nat) + numWin * N ≤ 2 ^ bits)
    (hgg : g_k * g_kinv % N = 1) :
    (((va : Nat) + runningSum (cosetWindowConst (g_k ^ windowV w e k % N) N wM (vy : Nat)) numWin) % 2 ^ bits)
          % N = g_k ^ windowV w e k * rY % N
    ∧ (((vy : Nat) + runningSum (cosetWindowConst (N - g_kinv ^ windowV w e k % N) N wM
          (((va : Nat) + runningSum (cosetWindowConst (g_k ^ windowV w e k % N) N wM (vy : Nat)) numWin)
            % 2 ^ bits)) numWin) % 2 ^ bits) % N = 0 := by
  have hva0 : (va : Nat) % N = 0 := by
    obtain ⟨j, _, hval⟩ := (mem_cosetWindow (2 ^ bits) N cm 0 hN va).mp hva
    rw [hval]; simp
  have hvyR : (vy : Nat) ≡ rY [MOD N] := by
    obtain ⟨j, _, hval⟩ := (mem_cosetWindow (2 ^ bits) N cm rY hN vy).mp hvy
    show (vy : Nat) % N = rY % N
    rw [hval, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrY]
  obtain ⟨hV, hcl⟩ := ehWindowInPlaceReducedAt_per_term_residues wEmax wM bits g_k g_kinv N numWin
    (va : Nat) (vy : Nat) e w k hbits hN hnw hbudgetF hva0 hbudgetI hgg
  refine ⟨?_, hcl⟩
  rw [hV]
  exact (Nat.mod_modEq _ _).mul hvyR

/-! ### Deliverable D — the ideal + physical bad-MASS bounds over the joint wrap bad set. -/

/-- The two-coset band state's per-index Born weight FACTORS into two single-register `cosetState` weights. -/
theorem cosetBandStateTwoAt_normSq_embed2_factor (wEmax wM bits numWin Le N cm rAcc rY e : Nat)
    (hbits : numWin * wM = bits) (za zy : Fin (2 ^ bits)) :
    Complex.normSq (cosetBandStateTwoAt wEmax wM bits numWin Le N cm rAcc rY e
        (bandEmbed2At wEmax wM bits numWin Le e (za, zy)) 0)
      = Complex.normSq (cosetState (2 ^ bits) N cm rAcc za 0)
        * Complex.normSq (cosetState (2 ^ bits) N cm rY zy 0) := by
  rw [cosetBandStateTwoAt_apply_embed2 wEmax wM bits numWin Le N cm rAcc rY e hbits za zy,
      cosetState_normSq, cosetState_normSq]
  have hns : Complex.normSq ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) = 1 / 2 ^ cm := by
    rw [Complex.normSq_ofReal, div_mul_div_comm, one_mul, Real.mul_self_sqrt (by positivity)]
  by_cases h : za ∈ cosetWindow (2 ^ bits) N cm rAcc ∧ zy ∈ cosetWindow (2 ^ bits) N cm rY
  · obtain ⟨hza, hzy⟩ := h
    rw [if_pos ⟨hza, hzy⟩, if_pos hza, if_pos hzy, Complex.normSq_mul, hns]
  · rw [if_neg h, Complex.normSq_zero]
    rcases not_and_or.mp h with hza | hzy
    · rw [if_neg hza, zero_mul]
    · rw [if_neg hzy, mul_zero]

/-- The paired-image Born weight factorizes into two single-register `cosetState` sums. -/
theorem cosetBandStateTwoAt_bornWeightOn_image_factor (wEmax wM bits numWin Le N cm rAcc rY e : Nat)
    (hbits : numWin * wM = bits) (A B : Finset (Fin (2 ^ bits))) :
    bornWeightOn (cosetBandStateTwoAt wEmax wM bits numWin Le N cm rAcc rY e)
        ((A ×ˢ B).image (bandEmbed2At wEmax wM bits numWin Le e))
      = (∑ za ∈ A, Complex.normSq (cosetState (2 ^ bits) N cm rAcc za 0))
        * (∑ zy ∈ B, Complex.normSq (cosetState (2 ^ bits) N cm rY zy 0)) := by
  unfold bornWeightOn
  rw [Finset.sum_image (fun x _ y _ h => bandEmbed2At_injective wEmax wM bits numWin Le e hbits h),
      Finset.sum_congr rfl (fun p _ =>
        cosetBandStateTwoAt_normSq_embed2_factor wEmax wM bits numWin Le N cm rAcc rY e hbits p.1 p.2),
      Finset.sum_mul_sum]
  exact Finset.sum_product' (s := A) (t := B)
    (f := fun a b => Complex.normSq (cosetState (2 ^ bits) N cm rAcc a 0)
      * Complex.normSq (cosetState (2 ^ bits) N cm rY b 0))

/-- **★★ Deliverable D — the IDEAL JOINT bad-set MASS BOUND** (`≤ 2·numWin/2^cm`).  Mirror of
    `cosetBandStateTwo_jointWrapBad2_mass_le`. -/
theorem cosetBandStateTwoAt_jointWrapBad2_mass_le
    (wEmax wM bits numWin Le N cm r' e : Nat)
    (hbits : numWin * wM = bits) (hN : 0 < N) (hnw : 0 < numWin) (hr' : r' < N)
    (hfit0 : (2 ^ cm - 1) * N < 2 ^ bits) (hfitT : r' + (2 ^ cm - 1) * N < 2 ^ bits) :
    bornWeightOn (cosetBandStateTwoAt wEmax wM bits numWin Le N cm 0 r' e)
        ((jointWrapBad2 bits N cm numWin).image (bandEmbed2At wEmax wM bits numWin Le e))
      ≤ 2 * (numWin : ℝ) / 2 ^ cm := by
  have hn0 : (0 : Nat) / N ≤ numWin := by simp
  have hnT : r' / N ≤ numWin := by rw [Nat.div_eq_of_lt hr']; omega
  have hside : ∀ (A B : Finset (Fin (2 ^ bits))),
      bornWeightOn (cosetBandStateTwoAt wEmax wM bits numWin Le N cm 0 r' e)
          ((A ×ˢ B).image (bandEmbed2At wEmax wM bits numWin Le e))
        = (∑ za ∈ A, Complex.normSq (cosetState (2 ^ bits) N cm 0 za 0))
          * (∑ zy ∈ B, Complex.normSq (cosetState (2 ^ bits) N cm r' zy 0)) :=
    fun A B => cosetBandStateTwoAt_bornWeightOn_image_factor wEmax wM bits numWin Le N cm 0 r' e hbits A B
  have htot0 : (∑ za ∈ Finset.univ, Complex.normSq (cosetState (2 ^ bits) N cm 0 za 0)) = 1 :=
    cosetState_normalized (2 ^ bits) N cm 0 hN (by omega)
  have htotT : (∑ zy ∈ Finset.univ, Complex.normSq (cosetState (2 ^ bits) N cm r' zy 0)) = 1 :=
    cosetState_normalized (2 ^ bits) N cm r' hN (by omega)
  have hm0 : (∑ za ∈ accTopWrapBad bits N cm numWin,
      Complex.normSq (cosetState (2 ^ bits) N cm 0 za 0)) ≤ (numWin : ℝ) / 2 ^ cm :=
    cosetState_bornWeightOn_accTopWrapBad_le bits N cm numWin 0 hN hn0
  have hmT : (∑ zy ∈ accTopWrapBad bits N cm numWin,
      Complex.normSq (cosetState (2 ^ bits) N cm r' zy 0)) ≤ (numWin : ℝ) / 2 ^ cm :=
    cosetState_bornWeightOn_accTopWrapBad_le bits N cm numWin r' hN hnT
  rw [jointWrapBad2, Finset.image_union]
  refine le_trans (bornWeightOn_union_le _ _ _) ?_
  rw [hside (accTopWrapBad bits N cm numWin) Finset.univ,
      hside Finset.univ (accTopWrapBad bits N cm numWin), htotT, htot0]
  have : (numWin : ℝ) / 2 ^ cm + (numWin : ℝ) / 2 ^ cm = 2 * (numWin : ℝ) / 2 ^ cm := by ring
  nlinarith [hm0, hmT, htot0, htotT]

/-- **★★ Deliverable D — the two-coset state is NORMALIZED** (total Born mass `1`). -/
theorem cosetBandStateTwoAt_normalized (wEmax wM bits numWin Le N cm rAcc rY e : Nat)
    (hbits : numWin * wM = bits) (hN : 0 < N)
    (hfitA : rAcc + (2 ^ cm - 1) * N < 2 ^ bits) (hfitY : rY + (2 ^ cm - 1) * N < 2 ^ bits) :
    bornWeightOn (cosetBandStateTwoAt wEmax wM bits numWin Le N cm rAcc rY e) Finset.univ = 1 := by
  have himg : bornWeightOn (cosetBandStateTwoAt wEmax wM bits numWin Le N cm rAcc rY e) Finset.univ
      = bornWeightOn (cosetBandStateTwoAt wEmax wM bits numWin Le N cm rAcc rY e)
          ((Finset.univ ×ˢ Finset.univ).image (bandEmbed2At wEmax wM bits numWin Le e)) := by
    unfold bornWeightOn
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hni
    rw [cosetBandStateTwoAt_apply_offEmbed2 wEmax wM bits numWin Le N cm rAcc rY e i
          (fun va vy hib => hni (by rw [hib]
                                    exact Finset.mem_image_of_mem _
                                      (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩))),
        Complex.normSq_zero]
  rw [himg, cosetBandStateTwoAt_bornWeightOn_image_factor wEmax wM bits numWin Le N cm rAcc rY e hbits
        Finset.univ Finset.univ,
      show (∑ za ∈ (Finset.univ : Finset (Fin (2 ^ bits))),
              Complex.normSq (cosetState (2 ^ bits) N cm rAcc za 0)) = 1 from
        cosetState_normalized (2 ^ bits) N cm rAcc hN hfitA,
      show (∑ zy ∈ (Finset.univ : Finset (Fin (2 ^ bits))),
              Complex.normSq (cosetState (2 ^ bits) N cm rY zy 0)) = 1 from
        cosetState_normalized (2 ^ bits) N cm rY hN hfitY, mul_one]

/-- **★★ Deliverable D — physical and ideal one-pass states have EQUAL total mass** (both `1`), via
    `bornWeightOn_univ_uc_eval_preserved` (unitarity) + `cosetBandStateTwoAt_normalized`. -/
theorem ehWindowInPlaceReducedAt_onePass_twoCoset_total_mass_eq
    (wEmax wM bits g_k g_kinv N numWin Le cm rY e : Nat) (w : Nat → Nat) (k : Nat)
    (hwk : w k ≤ wEmax) (hkfit : prefixW w k + w k ≤ Le) (hwEM : 0 < wEmax + wM) (hb1 : 1 ≤ bits)
    (hbits : numWin * wM = bits) (hN : 0 < N)
    (hfit0 : (2 ^ cm - 1) * N < 2 ^ bits) (hfitY : rY + (2 ^ cm - 1) * N < 2 ^ bits)
    (hfitT : targetResidueAt g_k N w e k rY + (2 ^ cm - 1) * N < 2 ^ bits) :
    bornWeightOn (uc_eval (Gate.toUCom (expTopIdxV wEmax wM bits numWin Le)
          (ehWindowInPlaceReducedAt wEmax wM bits g_k g_kinv N numWin w k))
        * cosetBandStateTwoAt wEmax wM bits numWin Le N cm 0 rY e) Finset.univ
      = bornWeightOn (cosetBandStateTwoAt wEmax wM bits numWin Le N cm 0
          (targetResidueAt g_k N w e k rY) e) Finset.univ := by
  rw [bornWeightOn_univ_uc_eval_preserved _
        (wellTyped_toUCom_of_Gate_WellTyped _ _
          (ehWindowInPlaceReducedAt_wellTyped wEmax wM bits g_k g_kinv N numWin Le
            (expTopIdxV wEmax wM bits numWin Le) w k hwEM hb1 hwk hkfit hbits (le_of_eq rfl)))
        (cosetBandStateTwoAt wEmax wM bits numWin Le N cm 0 rY e),
      cosetBandStateTwoAt_normalized wEmax wM bits numWin Le N cm 0 rY e hbits hN (by omega) hfitY,
      cosetBandStateTwoAt_normalized wEmax wM bits numWin Le N cm 0 (targetResidueAt g_k N w e k rY) e
        hbits hN (by omega) hfitT]

/-- **★★★ Deliverable D — THE PHYSICAL-side BAD-MASS BOUND, on the actual variable-width gate** (`≤ 2·numWin/2^cm`),
    via total-mass equality + the off-bad agreement fed to `bornWeightOn_eq_of_agree_off_of_total_eq`. -/
theorem ehWindowInPlaceReducedAt_onePass_twoCoset_phys_badMass_univ
    (wEmax wM bits g_k g_kinv N numWin Le cm rY e : Nat) (w : Nat → Nat) (k : Nat)
    (hwM : 0 < wM) (hwk : w k ≤ wEmax) (hkfit : prefixW w k + w k ≤ Le) (hwEM : 0 < wEmax + wM)
    (hb1 : 1 ≤ bits) (hbits : numWin * wM = bits) (hN : 0 < N) (hnw : 0 < numWin) (hrY : rY < N)
    (hfit : numWin * N ≤ 2 ^ bits) (hgg : g_k * g_kinv % N = 1)
    (hfit0 : (2 ^ cm - 1) * N < 2 ^ bits) (hfitY : rY + (2 ^ cm - 1) * N < 2 ^ bits)
    (hfitT : targetResidueAt g_k N w e k rY + (2 ^ cm - 1) * N < 2 ^ bits) :
    bornWeightOn (uc_eval (Gate.toUCom (expTopIdxV wEmax wM bits numWin Le)
          (ehWindowInPlaceReducedAt wEmax wM bits g_k g_kinv N numWin w k))
        * cosetBandStateTwoAt wEmax wM bits numWin Le N cm 0 rY e)
        ((jointWrapBad2 bits N cm numWin).image (bandEmbed2At wEmax wM bits numWin Le e))
      ≤ 2 * (numWin : ℝ) / 2 ^ cm := by
  rw [FormalRV.Shor.GidneyInPlace.InPlaceTargetMassLeg.bornWeightOn_eq_of_agree_off_of_total_eq _
        (cosetBandStateTwoAt wEmax wM bits numWin Le N cm 0 (targetResidueAt g_k N w e k rY) e) _
        (ehWindowInPlaceReducedAt_onePass_twoCoset_offBad_univ wEmax wM bits g_k g_kinv N numWin Le cm
          rY e w k hwM hwk hkfit hwEM hb1 hbits hN hnw hrY hfit hgg)
        (ehWindowInPlaceReducedAt_onePass_twoCoset_total_mass_eq wEmax wM bits g_k g_kinv N numWin Le cm
          rY e w k hwk hkfit hwEM hb1 hbits hN hfit0 hfitY hfitT)]
  exact cosetBandStateTwoAt_jointWrapBad2_mass_le wEmax wM bits numWin Le N cm
    (targetResidueAt g_k N w e k rY) e hbits hN hnw (Nat.mod_lt _ hN) hfit0 hfitT

#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCosetAt.ehWindowInPlaceReducedAt_on_cosetBandStateTwo
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCosetAt.bandEmbed2At_injective
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCosetAt.cosetBandStateTwoAt_apply_embed2
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCosetAt.cosetBandStateTwoAt_apply_offEmbed2
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCosetAt.twoCoset_good_output_preimageAt
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCosetAt.twoCoset_good_output_preimage_forcedAt
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCosetAt.ehWindowInPlaceReducedAt_onePass_twoCoset_offBad_univ
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCosetAt.ehWindowInPlaceReducedAt_twoCoset_good_output_residues
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCosetAt.cosetBandStateTwoAt_jointWrapBad2_mass_le
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCosetAt.cosetBandStateTwoAt_normalized
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCosetAt.ehWindowInPlaceReducedAt_onePass_twoCoset_total_mass_eq
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCosetAt.ehWindowInPlaceReducedAt_onePass_twoCoset_phys_badMass_univ

end FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCosetAt
