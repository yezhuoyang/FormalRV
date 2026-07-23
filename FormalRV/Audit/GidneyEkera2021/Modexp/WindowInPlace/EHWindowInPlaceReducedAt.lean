/-
  FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceReducedAt — Round 63: the ACTUAL VARIABLE-WIDTH
  (partial final window) combined-address IN-PLACE modular multiply with REDUCED (`< N`) tables.

  ★ Round 62 (`EHPartialWindow`) closed ONLY the variable-width FORWARD reduced pass
  (`ehWindowPassReducedAt` + its well-typedness + decode branch-sum).  It did NOT establish partial-window
  semantic correctness of the oracle.  This file lifts that forward pass into the SAME in-place multiply
  object the already-built (fixed-width) success machinery understands — the variable-width analogue of
  `EHWindowInPlaceReduced.ehWindowInPlaceReduced`:

      ehWindowInPlaceReducedAt = ehWindowPassReducedAt ; accYSwap ; (inverse reduced pass)

  on the FIXED `wEmax + wM` lookup workspace, local exponent width `w k`, source offset `prefixW w k`.

  ★ Landed here (Deliverables A–D, all `#verify_clean`, axioms ⊆ {propext, Classical.choice, Quot.sound}):
    • [0] hygiene: Round 62 = forward pass only; FULL partial-window semantic correctness stays OPEN until the
      in-place two-coset off-bad / pmDist / QFT ≥1/8 chain is rebuilt at the variable-width footprint.
    • [A] the reduced canonical inverse table `expTableInvModNV` (`% 2^wk`-masked, `< N`, row decode) and the
      reduced-INVERSE pass concrete action `ehWindowInvPassReducedAt_roundTrip` (branch-sum
      `expTableInvModNV_branch_sum`, negated-inverse coset running sum).
    • [B] the variable-width in-place gate `ehWindowInPlaceReducedAt` + `ehWindowInPlaceReducedAt_wellTyped`
      (fully discharged: both passes via `lookupAddAtOf_cuccaro_wellTyped` + `wellTyped_foldl_seq_range`, the
      swap via `accYSwap_cuccaro_wellTyped`).
    • [C] the in-place gate's FULL PER-TERM action `ehWindowInPlaceReducedAt_per_term` — on the ACTUAL
      `Gate.applyNat (ehWindowInPlaceReducedAt …)`, `expMulInputAccOfV acc₀ y e ↦ expMulInputAccOfV cleared V e`,
      both values LITERAL `% 2^bits`, EXPONENT `e` PRESERVED.
    • [D] the per-term residues `ehWindowInPlaceReducedAt_per_term_residues` — RESULT register
      `V ≡ (g_k^(windowV w e k)·y) % N`, CLEARED accumulator `≡ 0 (mod N)` — given a coset-0 accumulator input,
      the base schedule inverse `g_k·g_kinv ≡ 1 (mod N)`, and the fit budgets.

  ⚠ REMAINING (later rounds, downstream): the STATE-level `uc_eval (Gate.toUCom … ehWindowInPlaceReducedAt)`
  two-coset off-bad lift + mass bound (mirror `ehWindowPassReduced_onePass_coset_offBad`); the `numExpWin`-fold
  over exponent windows `k` (→ `g^e·y mod N`); the pmDist/QFT ≥1/8−error deviation weld to the EH capstone.

  Kernel-clean: no `sorry`, no `native_decide`, no axioms beyond the prelude.
-/
import FormalRV.Audit.GidneyEkera2021.Modexp.WindowPass.EHPartialWindow
import FormalRV.Audit.GidneyEkera2021.Modexp.WindowInPlace.EHWindowInPlaceReduced
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceReducedAt

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor.WindowedCircuit (accYSwap writeReg writeReg_at writeReg_frame
  cuccaroAdder_augendIdx_inj accYSwap_apply encodeReg_at decodeReg_testBit
  decodeReg_eq_mod_of_testBit decodeAccOf encodeReg lookupAddAtOf lookupAddAtOf_cuccaro_wellTyped)
open FormalRV.BQAlgo.WindowedModNShor (accYSwap_cuccaro_wellTyped wellTyped_foldl_seq_range)
open FormalRV.Shor.WindowedArith (window window_lt tableValue address_concat)
open FormalRV.Shor.GidneyInPlace.CosetMul (runningSum)
open FormalRV.Shor.GidneyInPlace.CosetTableSum (cosetWindowConst cosetWindowConst_lt
  idealAcc_cosetWindowConst)
open FormalRV.Shor.GidneyInPlace.CosetFoldWindowed (runningSum_lt idealAcc_modEq_runningSum)
open FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced (foldShift_modEq_mul)
open FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceReduced (pow_inv_pairing)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow

/-! ### Scaffolding — the variable-width acc-input, its invariant init, and the table-generic round-trip. -/

/-- The variable-width nonzero-accumulator input: `expMulInputOfV` with `acc₀` written into the augend
    (accumulator) register — the analogue of `WindowedExpInPlaceQ.expMulInputAccOf`. -/
def expMulInputAccOfV (A : FormalRV.BQAlgo.Adder) (wEmax wM bits numWin Le acc₀ y e : Nat) : Nat → Bool :=
  writeReg (A.augendIdx (1 + 2 * (wEmax + wM))) bits acc₀
    (expMulInputOfV A wEmax wM bits numWin Le y e)

/-- **Variable-width invariant init at `acc₀`** — mirror of `expStepInv_init_acc`. -/
theorem expStepInvV_init_acc (A : FormalRV.BQAlgo.Adder) (wEmax wM bits numWin Le acc₀ y e : Nat)
    (hinj : ∀ i j, i < bits → j < bits →
      A.augendIdx (1 + 2 * (wEmax + wM)) i = A.augendIdx (1 + 2 * (wEmax + wM)) j → i = j)
    (hclean : A.ancClean (expMulInputAccOfV A wEmax wM bits numWin Le acc₀ y e) bits (1 + 2 * (wEmax + wM))) :
    ExpStepInvV A wEmax wM bits numWin Le y e acc₀
      (expMulInputAccOfV A wEmax wM bits numWin Le acc₀ y e) := by
  unfold expMulInputAccOfV
  refine ⟨?_, ?_, hclean, ?_⟩
  · intro p hp
    exact writeReg_frame _ _ _ _ _
      (fun i hi heq => hp (heq ▸ A.augendIdx_inBlock bits (1 + 2 * (wEmax + wM)) i hi))
  · intro i hi
    rw [writeReg_frame _ _ _ _ _
          (fun l hl => Ne.symm (A.augend_addend_disjoint (1 + 2 * (wEmax + wM)) l i))]
    have hblk := A.addendIdx_inBlock bits (1 + 2 * (wEmax + wM)) i hi
    unfold inBlock at hblk
    exact expMulInputOfV_low A wEmax wM bits numWin Le y e _
      (by unfold ulookup_ctrl_idx; omega) (by omega)
  · exact decodeReg_eq_mod_of_testBit _ bits acc₀ _
      (fun i hi => writeReg_at _ bits acc₀ _ hinj i hi)

/-- **★ The TABLE-GENERIC variable-width reduced-pass round-trip.**  For ANY table family `Tfam`, the actual
    syntactic `expWindowPassOfAt … Tfam …` pass maps the `acc₀`-accumulator input `expMulInputAccOfV … acc₀ y e`
    to the SAME shape at accumulator value `(acc₀ + ∑_l Tfam l (window wM y l + 2^wM·windowV w e k)) % 2^bits`
    — full function equality on all wires (off-block frame incl. multiplicand AND exponent registers; augend
    value per-bit; addend + carry ancilla clean).  Via `expWindowStepOfAt_fold_acc`; mirror of
    `EHWindowInPlaceReduced.expWindowPassOf_expMulInputAccOf_roundTrip`. -/
theorem expWindowPassOfAt_expMulInputAccOfV_roundTrip
    (wEmax wM bits numWin Le acc₀ y e : Nat) (w : Nat → Nat) (k : Nat) (Tfam : Nat → Nat → Nat)
    (hwM : 0 < wM) (hwk : w k ≤ wEmax) (hkfit : prefixW w k + w k ≤ Le) :
    Gate.applyNat
        (expWindowPassOfAt cuccaroAdder wEmax (w k) wM Tfam bits (1 + 2 * (wEmax + wM))
          (1 + 2 * (wEmax + wM) + cuccaroAdder.span bits)
          (1 + 2 * (wEmax + wM) + cuccaroAdder.span bits + numWin * wM) (prefixW w k) numWin)
        (expMulInputAccOfV cuccaroAdder wEmax wM bits numWin Le acc₀ y e)
      = expMulInputAccOfV cuccaroAdder wEmax wM bits numWin Le
          ((acc₀ + ∑ l ∈ Finset.range numWin,
              Tfam l (window wM y l + 2 ^ wM * windowV w e k)) % 2 ^ bits) y e := by
  have hspan : cuccaroAdder.span bits = 2 * bits + 1 := rfl
  have hinj : ∀ i j, i < bits → j < bits →
      cuccaroAdder.augendIdx (1 + 2 * (wEmax + wM)) i
        = cuccaroAdder.augendIdx (1 + 2 * (wEmax + wM)) j → i = j :=
    fun i j _ _ h => cuccaroAdder_augendIdx_inj (1 + 2 * (wEmax + wM)) i j h
  have hidx : ∀ i, cuccaroAdder.augendIdx (1 + 2 * (wEmax + wM)) i
      = 1 + 2 * (wEmax + wM) + 2 * i + 1 := fun _ => rfl
  have haidx : ∀ i, cuccaroAdder.addendIdx (1 + 2 * (wEmax + wM)) i
      = 1 + 2 * (wEmax + wM) + 2 * i + 2 := fun _ => rfl
  have hclean : cuccaroAdder.ancClean
      (expMulInputAccOfV cuccaroAdder wEmax wM bits numWin Le acc₀ y e)
      bits (1 + 2 * (wEmax + wM)) := by
    show expMulInputAccOfV cuccaroAdder wEmax wM bits numWin Le acc₀ y e
        (1 + 2 * (wEmax + wM)) = false
    unfold expMulInputAccOfV
    rw [writeReg_frame (cuccaroAdder.augendIdx (1 + 2 * (wEmax + wM))) bits acc₀ _ _
          (fun l hl => by rw [hidx l]; omega)]
    exact expMulInputOfV_low cuccaroAdder wEmax wM bits numWin Le y e _
      (by unfold ulookup_ctrl_idx; omega) (by omega)
  have hg0 := expStepInvV_init_acc cuccaroAdder wEmax wM bits numWin Le acc₀ y e hinj hclean
  have hfold := expWindowStepOfAt_fold_acc cuccaroAdder w wEmax wM bits numWin Le y e k acc₀
    Tfam hwM hwk hkfit _ hg0 numWin le_rfl
  obtain ⟨hF, hD, hC, hV⟩ := hfold
  funext p
  set G := Gate.applyNat (expWindowPassOfAt cuccaroAdder wEmax (w k) wM Tfam
      bits (1 + 2 * (wEmax + wM)) (1 + 2 * (wEmax + wM) + cuccaroAdder.span bits)
      (1 + 2 * (wEmax + wM) + cuccaroAdder.span bits + numWin * wM) (prefixW w k) numWin)
    (expMulInputAccOfV cuccaroAdder wEmax wM bits numWin Le acc₀ y e) with hG
  by_cases hblk : inBlock (1 + 2 * (wEmax + wM)) (cuccaroAdder.span bits) p
  · unfold inBlock at hblk
    obtain ⟨d, rfl⟩ : ∃ d, p = 1 + 2 * (wEmax + wM) + d := ⟨p - (1 + 2 * (wEmax + wM)), by omega⟩
    have hd : d < 2 * bits + 1 := by omega
    rcases Nat.even_or_odd d with ⟨t, ht⟩ | ⟨t, ht⟩
    · by_cases ht0 : t = 0
      · have hd0 : d = 0 := by omega
        subst hd0
        rw [Nat.add_zero]
        have hCq : G (1 + 2 * (wEmax + wM)) = false := hC
        rw [hCq]
        unfold expMulInputAccOfV
        rw [writeReg_frame (cuccaroAdder.augendIdx (1 + 2 * (wEmax + wM))) bits _ _ _
              (fun l hl => by rw [hidx l]; omega)]
        exact (expMulInputOfV_low cuccaroAdder wEmax wM bits numWin Le y e _
          (by unfold ulookup_ctrl_idx; omega) (by omega)).symm
      · obtain ⟨i, hdi, hib⟩ : ∃ i, d = 2 * i + 2 ∧ i < bits := ⟨t - 1, by omega⟩
        have hpa : 1 + 2 * (wEmax + wM) + d = cuccaroAdder.addendIdx (1 + 2 * (wEmax + wM)) i := by
          rw [haidx i]; omega
        rw [hpa, hD i hib]
        unfold expMulInputAccOfV
        rw [writeReg_frame (cuccaroAdder.augendIdx (1 + 2 * (wEmax + wM))) bits _ _ _
              (fun l hl => by rw [hidx l, haidx i]; omega)]
        exact (expMulInputOfV_low cuccaroAdder wEmax wM bits numWin Le y e _
          (by rw [haidx i]; unfold ulookup_ctrl_idx; omega)
          (by rw [haidx i]; omega)).symm
    · have htb : t < bits := by omega
      have hpa : 1 + 2 * (wEmax + wM) + d = cuccaroAdder.augendIdx (1 + 2 * (wEmax + wM)) t := by
        rw [hidx t]; omega
      rw [hpa, ← decodeReg_testBit (cuccaroAdder.augendIdx (1 + 2 * (wEmax + wM))) bits G t htb, hV]
      unfold expMulInputAccOfV
      rw [writeReg_at (cuccaroAdder.augendIdx (1 + 2 * (wEmax + wM))) bits _ _ hinj t htb]
  · rw [hF p hblk]
    unfold expMulInputAccOfV
    rw [writeReg_frame (cuccaroAdder.augendIdx (1 + 2 * (wEmax + wM))) bits _ _ _
          (fun l hl => by rw [hidx l]; unfold inBlock at hblk; omega)]

/-- **★ The variable-width EH layout SWAP leg (PURE register layout).**  `accYSwap cuccaroAdder (wEmax+wM) bits`
    exchanges the accumulator (augend) and multiplicand (y-register) fields bit-for-bit, mapping
    `expMulInputAccOfV … acc₀ y e ↦ expMulInputAccOfV … y acc₀ e` (EXPONENT `e` PRESERVED).  Mirror of
    `EHWindowInPlaceReduced.accYSwap_expMulInputAccOf`. -/
theorem accYSwapV_expMulInputAccOfV (wEmax wM bits numWin Le acc₀ y e : Nat)
    (hbits : numWin * wM = bits) :
    Gate.applyNat (accYSwap cuccaroAdder (wEmax + wM) bits)
        (expMulInputAccOfV cuccaroAdder wEmax wM bits numWin Le acc₀ y e)
      = expMulInputAccOfV cuccaroAdder wEmax wM bits numWin Le y acc₀ e := by
  have hinj : ∀ i j, i < bits → j < bits →
      cuccaroAdder.augendIdx (1 + 2 * (wEmax + wM)) i
        = cuccaroAdder.augendIdx (1 + 2 * (wEmax + wM)) j → i = j :=
    fun i j _ _ h => cuccaroAdder_augendIdx_inj (1 + 2 * (wEmax + wM)) i j h
  obtain ⟨hsw_acc, hsw_y, hsw_fr⟩ := accYSwap_apply cuccaroAdder (wEmax + wM) bits
    (expMulInputAccOfV cuccaroAdder wEmax wM bits numWin Le acc₀ y e) hinj
  have hacc : ∀ (z v : Nat) i, i < bits →
      expMulInputAccOfV cuccaroAdder wEmax wM bits numWin Le z v e
          (cuccaroAdder.augendIdx (1 + 2 * (wEmax + wM)) i) = z.testBit i := by
    intro z v i hi
    exact writeReg_at _ bits z _ hinj i hi
  have hyreg : ∀ (z v : Nat) i, i < bits →
      expMulInputAccOfV cuccaroAdder wEmax wM bits numWin Le z v e
          (1 + 2 * (wEmax + wM) + cuccaroAdder.span bits + i) = v.testBit i := by
    intro z v i hi
    unfold expMulInputAccOfV
    rw [writeReg_frame _ _ _ _ _ (fun k _ heq => by
          have : cuccaroAdder.augendIdx (1 + 2 * (wEmax + wM)) k = 1 + 2 * (wEmax + wM) + 2 * k + 1 := rfl
          have hsp : cuccaroAdder.span bits = 2 * bits + 1 := rfl
          omega),
        expMulInputOfV_y cuccaroAdder wEmax wM bits numWin Le v e _
          (by unfold ulookup_ctrl_idx; omega) (by omega)]
    exact encodeReg_at (1 + 2 * (wEmax + wM) + cuccaroAdder.span bits) (numWin * wM) v i (by omega)
  have hindep : ∀ (u v p : Nat),
      (∀ i, i < bits → p ≠ 1 + 2 * (wEmax + wM) + cuccaroAdder.span bits + i) →
      expMulInputOfV cuccaroAdder wEmax wM bits numWin Le u e p
        = expMulInputOfV cuccaroAdder wEmax wM bits numWin Le v e p := by
    intro u v p hp
    have hsp : cuccaroAdder.span bits = 2 * bits + 1 := rfl
    by_cases hc : p = ulookup_ctrl_idx
    · rw [hc, expMulInputOfV_ctrl, expMulInputOfV_ctrl]
    · by_cases hlow : p < 1 + 2 * (wEmax + wM) + cuccaroAdder.span bits
      · rw [expMulInputOfV_low cuccaroAdder wEmax wM bits numWin Le u e p hc hlow,
            expMulInputOfV_low cuccaroAdder wEmax wM bits numWin Le v e p hc hlow]
      · have hhigh : 1 + 2 * (wEmax + wM) + cuccaroAdder.span bits + numWin * wM ≤ p := by
          by_contra hcon
          exact hp (p - (1 + 2 * (wEmax + wM) + cuccaroAdder.span bits)) (by omega) (by omega)
        rw [expMulInputOfV_e cuccaroAdder wEmax wM bits numWin Le u e p hhigh,
            expMulInputOfV_e cuccaroAdder wEmax wM bits numWin Le v e p hhigh]
  funext p
  by_cases hA : ∃ i, i < bits ∧ p = cuccaroAdder.augendIdx (1 + 2 * (wEmax + wM)) i
  · obtain ⟨i, hi, rfl⟩ := hA
    rw [hsw_acc i hi, hyreg acc₀ y i hi, hacc y acc₀ i hi]
  · by_cases hY : ∃ i, i < bits ∧ p = 1 + 2 * (wEmax + wM) + cuccaroAdder.span bits + i
    · obtain ⟨i, hi, rfl⟩ := hY
      rw [hsw_y i hi, hacc acc₀ y i hi, hyreg y acc₀ i hi]
    · simp only [not_exists, not_and] at hA hY
      rw [hsw_fr p (fun i hi => ⟨hA i hi, hY i hi⟩)]
      show expMulInputAccOfV cuccaroAdder wEmax wM bits numWin Le acc₀ y e p
        = expMulInputAccOfV cuccaroAdder wEmax wM bits numWin Le y acc₀ e p
      unfold expMulInputAccOfV
      rw [writeReg_frame _ _ _ _ _ (fun i hi h => hA i hi h),
          writeReg_frame _ _ _ _ _ (fun i hi h => hA i hi h)]
      exact hindep y acc₀ p hY

/-! ### Deliverable A — the reduced canonical inverse table (variable width) + the inverse pass action. -/

/-- **The variable-width REDUCED canonical inverse table** (`< N`): the `% 2^wk`-masked negated inverse
    `N − g_kinv^(digit) % N`, the variable analogue of `EHWindowInPlaceReduced.expTableInvModN`. -/
def expTableInvModNV (g_kinv N wM wk : Nat) (j addr : Nat) : Nat :=
  ((N - g_kinv ^ ((addr / 2 ^ wM) % 2 ^ wk) % N) * (2 ^ wM) ^ j * (addr % 2 ^ wM)) % N

/-- Every reduced inverse-table entry is `< N`. -/
theorem expTableInvModNV_lt (g_kinv N wM wk j addr : Nat) (hN : 0 < N) :
    expTableInvModNV g_kinv N wM wk j addr < N :=
  Nat.mod_lt _ hN

/-- Reduced inverse-table row decode at a concatenated address, exponent digit masked to `% 2^wk`. -/
theorem expTableInvModNV_row (g_kinv N wM wk j v ek : Nat) (hv : v < 2 ^ wM) :
    expTableInvModNV g_kinv N wM wk j (v + 2 ^ wM * ek)
      = ((N - g_kinv ^ (ek % 2 ^ wk) % N) * (2 ^ wM) ^ j * v) % N := by
  unfold expTableInvModNV
  rw [show (v + 2 ^ wM * ek) / 2 ^ wM = ek from by
        rw [Nat.mul_comm, Nat.add_mul_div_right v ek (Nat.two_pow_pos wM), Nat.div_eq_of_lt hv,
            Nat.zero_add],
      show (v + 2 ^ wM * ek) % 2 ^ wM = v from by
        rw [Nat.mul_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]]

/-- The reduced inverse table's row at the ACTUAL variable digit `windowV w e k` decodes to the fixed-branch
    negated-inverse coset constant. -/
theorem expTableInvModNV_branch_row (g_kinv N wM j y : Nat) (w : Nat → Nat) (e k : Nat) :
    expTableInvModNV g_kinv N wM (w k) j (window wM y j + 2 ^ wM * windowV w e k)
      = cosetWindowConst (N - g_kinv ^ windowV w e k % N) N wM y j := by
  rw [expTableInvModNV_row g_kinv N wM (w k) j (window wM y j) (windowV w e k) (window_lt wM y j),
      Nat.mod_eq_of_lt (windowV_lt w e k)]
  rfl

/-- The reduced INVERSE pass's total branch addend is
    `runningSum (cosetWindowConst (N − g_kinv^(windowV w e k) % N) N wM y) numWin`. -/
theorem expTableInvModNV_branch_sum (g_kinv N wM numWin y : Nat) (w : Nat → Nat) (e k : Nat) :
    (∑ j ∈ Finset.range numWin,
        expTableInvModNV g_kinv N wM (w k) j (window wM y j + 2 ^ wM * windowV w e k))
      = runningSum (cosetWindowConst (N - g_kinv ^ windowV w e k % N) N wM y) numWin := by
  induction numWin with
  | zero => rfl
  | succ n ih =>
      rw [Finset.sum_range_succ, ih,
          show runningSum (cosetWindowConst (N - g_kinv ^ windowV w e k % N) N wM y) (n + 1)
              = runningSum (cosetWindowConst (N - g_kinv ^ windowV w e k % N) N wM y) n
                + cosetWindowConst (N - g_kinv ^ windowV w e k % N) N wM y n from rfl,
          expTableInvModNV_branch_row g_kinv N wM n y w e k]

/-- The FORWARD reduced table's row at the actual variable digit decodes to the fixed-branch coset constant. -/
theorem expTableModNV_branch_row (g_k N wM j y : Nat) (w : Nat → Nat) (e k : Nat) :
    expTableModNV g_k N wM (w k) j (window wM y j + 2 ^ wM * windowV w e k)
      = cosetWindowConst (g_k ^ windowV w e k % N) N wM y j := by
  rw [expTableModNV_row_windowV g_k N wM j (window wM y j) w e k (window_lt wM y j)]
  show (g_k ^ windowV w e k * (2 ^ wM) ^ j * window wM y j) % N
      = ((g_k ^ windowV w e k % N) * (2 ^ wM) ^ j * window wM y j) % N
  exact ((Nat.mod_modEq (g_k ^ windowV w e k) N).symm.mul_right ((2 ^ wM) ^ j)).mul_right
    (window wM y j)

/-- The FORWARD reduced pass's total branch addend is
    `runningSum (cosetWindowConst (g_k^(windowV w e k) % N) N wM y) numWin`. -/
theorem expTableModNV_branch_sum (g_k N wM numWin y : Nat) (w : Nat → Nat) (e k : Nat) :
    (∑ j ∈ Finset.range numWin,
        expTableModNV g_k N wM (w k) j (window wM y j + 2 ^ wM * windowV w e k))
      = runningSum (cosetWindowConst (g_k ^ windowV w e k % N) N wM y) numWin := by
  induction numWin with
  | zero => rfl
  | succ n ih =>
      rw [Finset.sum_range_succ, ih,
          show runningSum (cosetWindowConst (g_k ^ windowV w e k % N) N wM y) (n + 1)
              = runningSum (cosetWindowConst (g_k ^ windowV w e k % N) N wM y) n
                + cosetWindowConst (g_k ^ windowV w e k % N) N wM y n from rfl,
          expTableModNV_branch_row g_k N wM n y w e k]

/-- **★ The FORWARD reduced pass acc-round-trip** (the first leg of the in-place gate), producing the coset
    running sum.  `ehWindowPassReducedAt` unfolds to `expWindowPassOfAt … expTableModNV`; apply the generic
    round-trip + the forward branch-sum. -/
theorem ehWindowPassReducedAt_roundTrip
    (wEmax wM bits g_k N numWin Le acc₀ y e : Nat) (w : Nat → Nat) (k : Nat)
    (hwM : 0 < wM) (hwk : w k ≤ wEmax) (hkfit : prefixW w k + w k ≤ Le) :
    Gate.applyNat
        (ehWindowPassReducedAt cuccaroAdder wEmax (w k) wM g_k N bits (prefixW w k) numWin)
        (expMulInputAccOfV cuccaroAdder wEmax wM bits numWin Le acc₀ y e)
      = expMulInputAccOfV cuccaroAdder wEmax wM bits numWin Le
          ((acc₀ + runningSum (cosetWindowConst (g_k ^ windowV w e k % N) N wM y) numWin) % 2 ^ bits) y e := by
  unfold ehWindowPassReducedAt
  rw [expWindowPassOfAt_expMulInputAccOfV_roundTrip wEmax wM bits numWin Le acc₀ y e w k
        (expTableModNV g_k N wM (w k)) hwM hwk hkfit,
      expTableModNV_branch_sum g_k N wM numWin y w e k]

/-- **★★ The reduced INVERSE pass acc-round-trip** (the third leg), producing the negated-inverse coset sum
    that clears the accumulator (residue analysis is Deliverable D).  Exponent + multiplicand `y` PRESERVED. -/
theorem ehWindowInvPassReducedAt_roundTrip
    (wEmax wM bits g_kinv N numWin Le acc₀ y e : Nat) (w : Nat → Nat) (k : Nat)
    (hwM : 0 < wM) (hwk : w k ≤ wEmax) (hkfit : prefixW w k + w k ≤ Le) :
    Gate.applyNat
        (expWindowPassOfAt cuccaroAdder wEmax (w k) wM (expTableInvModNV g_kinv N wM (w k)) bits
          (1 + 2 * (wEmax + wM)) (1 + 2 * (wEmax + wM) + cuccaroAdder.span bits)
          (1 + 2 * (wEmax + wM) + cuccaroAdder.span bits + numWin * wM) (prefixW w k) numWin)
        (expMulInputAccOfV cuccaroAdder wEmax wM bits numWin Le acc₀ y e)
      = expMulInputAccOfV cuccaroAdder wEmax wM bits numWin Le
          ((acc₀ + runningSum (cosetWindowConst (N - g_kinv ^ windowV w e k % N) N wM y) numWin)
            % 2 ^ bits) y e := by
  rw [expWindowPassOfAt_expMulInputAccOfV_roundTrip wEmax wM bits numWin Le acc₀ y e w k
        (expTableInvModNV g_kinv N wM (w k)) hwM hwk hkfit,
      expTableInvModNV_branch_sum g_kinv N wM numWin y w e k]

/-! ### Deliverable B — the variable-width in-place gate + well-typedness. -/

/-- **★★ Deliverable B — the variable-width combined-address IN-PLACE modular multiply gate.**
    `forward reduced pass ; accYSwap ; inverse reduced pass` on the fixed `wEmax+wM` workspace. -/
noncomputable def ehWindowInPlaceReducedAt (wEmax wM bits g_k g_kinv N numWin : Nat)
    (w : Nat → Nat) (k : Nat) : Gate :=
  Gate.seq
    (Gate.seq
      (ehWindowPassReducedAt cuccaroAdder wEmax (w k) wM g_k N bits (prefixW w k) numWin)
      (accYSwap cuccaroAdder (wEmax + wM) bits))
    (expWindowPassOfAt cuccaroAdder wEmax (w k) wM (expTableInvModNV g_kinv N wM (w k)) bits
      (1 + 2 * (wEmax + wM))
      (1 + 2 * (wEmax + wM) + cuccaroAdder.span bits)
      (1 + 2 * (wEmax + wM) + cuccaroAdder.span bits + numWin * wM) (prefixW w k) numWin)

/-- One variable-offset step is well-typed (Cuccaro, variable layout), mirror of
    `expWindowStepOf_cuccaro_wellTyped`. -/
theorem expWindowStepOfAt_cuccaro_wellTyped (wEmax wM bits numWin Le : Nat) (w : Nat → Nat) (T : Nat → Nat)
    (k j dim : Nat) (hwEM : 0 < wEmax + wM) (hb1 : 1 ≤ bits) (hwk : w k ≤ wEmax)
    (hkfit : prefixW w k + w k ≤ Le) (hj : j < numWin)
    (hdim : 1 + 2 * (wEmax + wM) + cuccaroAdder.span bits + numWin * wM + Le ≤ dim) :
    Gate.WellTyped dim (expWindowStepOfAt cuccaroAdder wEmax (w k) wM T bits (1 + 2 * (wEmax + wM))
      (1 + 2 * (wEmax + wM) + cuccaroAdder.span bits)
      (1 + 2 * (wEmax + wM) + cuccaroAdder.span bits + numWin * wM) (prefixW w k) j) := by
  have hspan : cuccaroAdder.span bits = 2 * bits + 1 := rfl
  have hjm : (j + 1) * wM ≤ numWin * wM := Nat.mul_le_mul (by omega) (le_refl wM)
  have hje : j * wM + wM = (j + 1) * wM := by ring
  refine expWindowStepOfAt_wellTyped cuccaroAdder wEmax (w k) wM T bits (1 + 2 * (wEmax + wM))
    (1 + 2 * (wEmax + wM) + cuccaroAdder.span bits)
    (1 + 2 * (wEmax + wM) + cuccaroAdder.span bits + numWin * wM) (prefixW w k) j dim (by omega) hwk
    (fun i hi => by omega) (fun i hi => by omega)
    (fun i hi => by omega) (fun i hi => by omega) ?_
  exact lookupAddAtOf_cuccaro_wellTyped (wEmax + wM) bits T (1 + 2 * (wEmax + wM)) dim hwEM hb1
    (by omega) (by omega)

/-- One variable-offset reduced PASS is well-typed (fold over mul-windows). -/
theorem expWindowPassOfAt_cuccaro_wellTyped (wEmax wM bits numWin Le : Nat) (w : Nat → Nat)
    (Tfam : Nat → Nat → Nat) (k dim : Nat) (hwEM : 0 < wEmax + wM) (hb1 : 1 ≤ bits)
    (hwk : w k ≤ wEmax) (hkfit : prefixW w k + w k ≤ Le)
    (hdim : 1 + 2 * (wEmax + wM) + cuccaroAdder.span bits + numWin * wM + Le ≤ dim) :
    Gate.WellTyped dim (expWindowPassOfAt cuccaroAdder wEmax (w k) wM Tfam bits (1 + 2 * (wEmax + wM))
      (1 + 2 * (wEmax + wM) + cuccaroAdder.span bits)
      (1 + 2 * (wEmax + wM) + cuccaroAdder.span bits + numWin * wM) (prefixW w k) numWin) := by
  unfold expWindowPassOfAt
  exact wellTyped_foldl_seq_range _ numWin dim (by omega)
    (fun j hj => expWindowStepOfAt_cuccaro_wellTyped wEmax wM bits numWin Le w (Tfam j) k j dim
      hwEM hb1 hwk hkfit hj hdim)

/-- **★★ Deliverable B — the variable-width in-place gate is WELL-TYPED** (both reduced passes +
    the layout swap), fully discharged. -/
theorem ehWindowInPlaceReducedAt_wellTyped (wEmax wM bits g_k g_kinv N numWin Le dim : Nat)
    (w : Nat → Nat) (k : Nat) (hwEM : 0 < wEmax + wM) (hb1 : 1 ≤ bits) (hwk : w k ≤ wEmax)
    (hkfit : prefixW w k + w k ≤ Le) (hbits : numWin * wM = bits)
    (hdim : 1 + 2 * (wEmax + wM) + cuccaroAdder.span bits + numWin * wM + Le ≤ dim) :
    Gate.WellTyped dim (ehWindowInPlaceReducedAt wEmax wM bits g_k g_kinv N numWin w k) := by
  have hspan : cuccaroAdder.span bits = 2 * bits + 1 := rfl
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · unfold ehWindowPassReducedAt
    exact expWindowPassOfAt_cuccaro_wellTyped wEmax wM bits numWin Le w (expTableModNV g_k N wM (w k))
      k dim hwEM hb1 hwk hkfit hdim
  · exact accYSwap_cuccaro_wellTyped (wEmax + wM) bits dim (by omega)
  · exact expWindowPassOfAt_cuccaro_wellTyped wEmax wM bits numWin Le w (expTableInvModNV g_kinv N wM (w k))
      k dim hwEM hb1 hwk hkfit hdim

/-! ### Deliverable C — the in-place gate's full per-term action on the ACTUAL `Gate.applyNat`. -/

/-- **★★★ Deliverable C — the variable-width in-place gate's FULL PER-TERM action.**
    `Gate.applyNat (ehWindowInPlaceReducedAt …)` on `expMulInputAccOfV … acc₀ y e` produces
    `expMulInputAccOfV … cleared V e` with BOTH values LITERAL `% 2^bits` and the EXPONENT `e` PRESERVED:

      V       = (acc₀ + runningSum (cosetWindowConst (g_k^(windowV w e k) % N)         N wM y) numWin) % 2^bits
      cleared = (y    + runningSum (cosetWindowConst (N − g_kinv^(windowV w e k) % N) N wM V) numWin) % 2^bits

    Variable-width analogue of `EHWindowInPlaceReduced.ehWindowInPlaceReduced_per_term`. -/
theorem ehWindowInPlaceReducedAt_per_term
    (wEmax wM bits g_k g_kinv N numWin Le acc₀ y e : Nat) (w : Nat → Nat) (k : Nat)
    (hwM : 0 < wM) (hwk : w k ≤ wEmax) (hkfit : prefixW w k + w k ≤ Le) (hbits : numWin * wM = bits) :
    Gate.applyNat (ehWindowInPlaceReducedAt wEmax wM bits g_k g_kinv N numWin w k)
        (expMulInputAccOfV cuccaroAdder wEmax wM bits numWin Le acc₀ y e)
      = expMulInputAccOfV cuccaroAdder wEmax wM bits numWin Le
          ((y + runningSum (cosetWindowConst (N - g_kinv ^ windowV w e k % N) N wM
              ((acc₀ + runningSum (cosetWindowConst (g_k ^ windowV w e k % N) N wM y) numWin)
                % 2 ^ bits)) numWin) % 2 ^ bits)
          ((acc₀ + runningSum (cosetWindowConst (g_k ^ windowV w e k % N) N wM y) numWin) % 2 ^ bits)
          e := by
  simp only [ehWindowInPlaceReducedAt, Gate.applyNat_seq]
  rw [ehWindowPassReducedAt_roundTrip wEmax wM bits g_k N numWin Le acc₀ y e w k hwM hwk hkfit,
      accYSwapV_expMulInputAccOfV wEmax wM bits numWin Le _ y e hbits,
      ehWindowInvPassReducedAt_roundTrip wEmax wM bits g_kinv N numWin Le y _ e w k hwM hwk hkfit]

/-! ### Deliverable D — the per-term residues (result `(g_k^(windowV w e k)·y) % N`, cleared `0 mod N`). -/

/-- **★ The variable-width forward output's residue.**  Given a coset-0 accumulator input and the forward fit
    budget, the RESULT register `V ≡ (g_k^(windowV w e k) % N)·y (mod N)`.  Via `foldShift_modEq_mul`. -/
theorem ehWindowInPlaceReducedAt_forward_value_residue
    (_wEmax wM bits g_k N numWin acc₀ y e : Nat) (w : Nat → Nat) (k : Nat)
    (hN : 0 < N) (hnw : 0 < numWin) (hy : y < (2 ^ wM) ^ numWin)
    (hbudget : acc₀ + numWin * N ≤ 2 ^ bits) (hacc0 : acc₀ % N = 0) :
    ((acc₀ + runningSum (cosetWindowConst (g_k ^ windowV w e k % N) N wM y) numWin) % 2 ^ bits) % N
      = g_k ^ windowV w e k % N * y % N := by
  have hrs : runningSum (cosetWindowConst (g_k ^ windowV w e k % N) N wM y) numWin < numWin * N :=
    runningSum_lt (cosetWindowConst (g_k ^ windowV w e k % N) N wM y) N
      (fun i => cosetWindowConst_lt _ N wM y hN i) numWin hnw
  have hfit : acc₀ + runningSum (cosetWindowConst (g_k ^ windowV w e k % N) N wM y) numWin < 2 ^ bits := by
    omega
  rw [Nat.mod_eq_of_lt hfit, Nat.add_mod, hacc0, Nat.zero_add, Nat.mod_mod]
  exact foldShift_modEq_mul (g_k ^ windowV w e k) N wM numWin y hN hy

/-- **★ The variable-width clearing residue (arbitrary coset-represented `y`).**  The pass-2 accumulator
    numerator `y + runningSum (cosetWindowConst (N − g_kinv^(windowV w e k) % N) N wM V)` is `≡ 0 (mod N)`,
    given the inverse pairing and `V ≡ (g_k^(windowV w e k) % N)·y (mod N)`.  Uses only `y % N`. -/
theorem ehWindowInPlaceReducedAt_clearing_residue_modY
    (_wEmax wM N g_k g_kinv numWin y V e : Nat) (w : Nat → Nat) (k : Nat)
    (hN : 0 < N) (hV_lt : V < (2 ^ wM) ^ numWin)
    (hVmod : V % N = g_k ^ windowV w e k % N * y % N)
    (hinv : g_k ^ windowV w e k % N * (g_kinv ^ windowV w e k % N) % N = 1) :
    (y + runningSum (cosetWindowConst (N - g_kinv ^ windowV w e k % N) N wM V) numWin) % N = 0 := by
  set a := g_k ^ windowV w e k % N with ha
  set aInv := g_kinv ^ windowV w e k % N with haInv
  have hy' : y % N < N := Nat.mod_lt _ hN
  have hainv : aInv < N := Nat.mod_lt _ hN
  have hVmod' : V % N = a * (y % N) % N :=
    hVmod.trans (Nat.ModEq.mul_left _ (Nat.mod_modEq y N).symm)
  have hsum : runningSum (cosetWindowConst (N - aInv) N wM V) numWin % N = ((N - aInv) * V) % N := by
    rw [← idealAcc_modEq_runningSum N (cosetWindowConst (N - aInv) N wM V) numWin,
        idealAcc_cosetWindowConst (N - aInv) N wM numWin V hN hV_lt, Nat.mod_mod]
  have hVe : V ≡ a * (y % N) [MOD N] := hVmod'
  have hchain : (y % N + runningSum (cosetWindowConst (N - aInv) N wM V) numWin)
      ≡ (y % N + (N - aInv) * (a * (y % N) % N)) [MOD N] :=
    Nat.ModEq.add_left (y % N)
      (hsum.trans ((Nat.ModEq.mul_left _ hVe).trans
        (Nat.ModEq.mul_left _ (Nat.mod_modEq (a * (y % N)) N).symm)))
  have hcong : (y + runningSum (cosetWindowConst (N - aInv) N wM V) numWin) % N
      = (y % N + runningSum (cosetWindowConst (N - aInv) N wM V) numWin) % N :=
    Nat.ModEq.add_right _ (Nat.mod_modEq y N).symm
  have hEq : (y % N + runningSum (cosetWindowConst (N - aInv) N wM V) numWin) % N
      = (y % N + (N - aInv) * (a * (y % N) % N)) % N := hchain
  rw [hcong, hEq]
  exact mod_inv_cancel_identity a aInv N (y % N) hN hy' hainv hinv

/-- **★★★ Deliverable D — the per-term RESIDUES on the actual variable-width in-place gate output.**  The
    `ehWindowInPlaceReducedAt_per_term` output `expMulInputAccOfV … cleared V e` satisfies BOTH:
      • RESULT register `V ≡ (g_k^(windowV w e k) % N)·y (mod N)`  (the exponent-addressed modular multiply), and
      • CLEARED accumulator `≡ 0 (mod N)`  (returns to the residue-0 / runway coset),
    given a coset-0 accumulator input, the base schedule inverse `g_k·g_kinv ≡ 1`, and the fit budgets.
    Variable-width analogue of `EHWindowInPlaceReduced.ehWindowInPlaceReduced_per_term_residues`;
    the pairing is discharged from the base inverse by `pow_inv_pairing`. -/
theorem ehWindowInPlaceReducedAt_per_term_residues
    (wEmax wM bits g_k g_kinv N numWin acc₀ y e : Nat) (w : Nat → Nat) (k : Nat)
    (hbits : numWin * wM = bits) (hN : 0 < N) (hnw : 0 < numWin)
    (hbudgetF : acc₀ + numWin * N ≤ 2 ^ bits) (hacc0 : acc₀ % N = 0)
    (hbudgetI : y + numWin * N ≤ 2 ^ bits) (hgg : g_k * g_kinv % N = 1) :
    ((acc₀ + runningSum (cosetWindowConst (g_k ^ windowV w e k % N) N wM y) numWin) % 2 ^ bits) % N
        = g_k ^ windowV w e k % N * y % N
    ∧ ((y + runningSum (cosetWindowConst (N - g_kinv ^ windowV w e k % N) N wM
          ((acc₀ + runningSum (cosetWindowConst (g_k ^ windowV w e k % N) N wM y) numWin) % 2 ^ bits))
          numWin) % 2 ^ bits) % N = 0 := by
  have h2bits : (2 ^ wM) ^ numWin = 2 ^ bits := by
    rw [← pow_mul, Nat.mul_comm wM numWin, hbits]
  have hnN : 1 ≤ numWin * N := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hy : y < (2 ^ wM) ^ numWin := by rw [h2bits]; omega
  have hVres := ehWindowInPlaceReducedAt_forward_value_residue wEmax wM bits g_k N numWin acc₀ y e w k
    hN hnw hy hbudgetF hacc0
  refine ⟨hVres, ?_⟩
  set V := (acc₀ + runningSum (cosetWindowConst (g_k ^ windowV w e k % N) N wM y) numWin) % 2 ^ bits
    with hVdef
  have hV_lt : V < (2 ^ wM) ^ numWin := by rw [h2bits, hVdef]; exact Nat.mod_lt _ (by positivity)
  have hinv : g_k ^ windowV w e k % N * (g_kinv ^ windowV w e k % N) % N = 1 :=
    pow_inv_pairing g_k g_kinv N (windowV w e k) hgg
  have hclear := ehWindowInPlaceReducedAt_clearing_residue_modY wEmax wM N g_k g_kinv numWin y V e w k
    hN hV_lt hVres hinv
  have hsinv_lt :
      runningSum (cosetWindowConst (N - g_kinv ^ windowV w e k % N) N wM V) numWin < numWin * N :=
    runningSum_lt _ N (fun i => cosetWindowConst_lt _ N wM V hN i) numWin hnw
  have hifit :
      y + runningSum (cosetWindowConst (N - g_kinv ^ windowV w e k % N) N wM V) numWin < 2 ^ bits := by
    omega
  rw [Nat.mod_eq_of_lt hifit]
  exact hclear

#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceReducedAt.expStepInvV_init_acc
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceReducedAt.expWindowPassOfAt_expMulInputAccOfV_roundTrip
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceReducedAt.accYSwapV_expMulInputAccOfV
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceReducedAt.expTableInvModNV_lt
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceReducedAt.expTableInvModNV_row
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceReducedAt.expTableInvModNV_branch_sum
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceReducedAt.expTableModNV_branch_sum
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceReducedAt.ehWindowPassReducedAt_roundTrip
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceReducedAt.ehWindowInvPassReducedAt_roundTrip
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceReducedAt.ehWindowInPlaceReducedAt_wellTyped
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceReducedAt.ehWindowInPlaceReducedAt_per_term
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceReducedAt.ehWindowInPlaceReducedAt_forward_value_residue
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceReducedAt.ehWindowInPlaceReducedAt_clearing_residue_modY
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceReducedAt.ehWindowInPlaceReducedAt_per_term_residues

end FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceReducedAt
