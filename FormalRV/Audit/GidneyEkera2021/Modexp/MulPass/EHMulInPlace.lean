/-
  FormalRV.Audit.GidneyEkera2021.EHMulInPlace — the hbits-free variable-MULTIPLICATION-window
  IN-PLACE modular multiply (Deliverables D + E).

  Builds on `EHMulPass` (the variable-mul reduced forward pass) exactly as
  `EHWindowInPlaceReducedAt` builds on `EHPartialWindow`'s variable-EXPONENT-window pass — but on the
  BITS-WIDE `EHMulFootprint` store (`expMulInputAccOfVMul`, y-register width `bits`), the variable
  multiplication windows `mulWidths bits wMmax` (`mulNumWin bits wMmax` windows summing to EXACTLY `bits`),
  and the hbits-free swap `accYSwapVMul_expMulInputAccOfVMul`.  There is NO `hbits : numWin*wM = bits` in
  any theorem here.

    • [D] the reduced canonical INVERSE table `expTableInvModNMul` + row + the two round-trips
      (`expWindowPassOfAtMul_expMulInputAccOfVMul_roundTrip` on the ACC footprint; the forward reduced
      round-trip `ehWindowPassReducedAtMul_roundTrip`; the inverse reduced round-trip
      `ehWindowInvPassReducedAtMul_roundTrip`).
    • [E] the variable-width in-place gate `ehWindowInPlaceReducedAtMul = fwd ; accYSwap ; inv` +
      `ehWindowInPlaceReducedAtMul_per_term` (`Gate.applyNat` on `expMulInputAccOfVMul`, LITERAL `% 2^bits`,
      exponent preserved) + `ehWindowInPlaceReducedAtMul_per_term_residues` (RESULT register ≡
      `(g_k^(windowV w e k)·y) % N`, CLEARED accumulator ≡ 0 mod N).  The residues are discharged by the
      hbits-free `EHMulPass.mulReducedSum_residue` (NOT the fixed-width `(2^wM)^numWin = 2^bits`).

  Kernel-clean: no `sorry`, no `native_decide`, no axioms beyond the prelude.
-/
import FormalRV.Audit.GidneyEkera2021.Modexp.MulPass.EHMulPass
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHMulInPlace

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor.WindowedCircuit (accYSwap writeReg writeReg_at writeReg_frame
  cuccaroAdder_augendIdx_inj accYSwap_apply encodeReg_at decodeReg_testBit
  decodeReg_eq_mod_of_testBit decodeAccOf encodeReg)
open FormalRV.BQAlgo.WindowedModNShor (accYSwap_cuccaro_wellTyped wellTyped_foldl_seq_range)
open FormalRV.Audit.GidneyEkera2021.EHMulStep (ExpStepInvVMul)
open FormalRV.Audit.GidneyEkera2021.EHMulFootprint
  (expMulInputOfVMul expMulInputOfVMul_ctrl expMulInputOfVMul_low expMulInputOfVMul_y expMulInputOfVMul_e
   expMulInputAccOfVMul expMulInputAccOfVMul_acc expMulInputAccOfVMul_y expMulInputAccOfVMul_e
   expWindowStepOfAtMul expWindowStepOfAtMul_wellTyped accYSwapVMul_expMulInputAccOfVMul)
open FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow
  (mulWidths mulNumWin prefixW_mulWidths mulDigit_lt mulWindowedExpansion
   expTableModNMul expTableModNMul_row expTableModNMul_row_actual)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow (prefixW windowV windowV_lt)
open FormalRV.Audit.GidneyEkera2021.EHMulPass
  (expWindowPassOfAtMul expWindowStepOfAtMul_fold_acc ehWindowPassReducedAtMul
   ehWindowPassReducedAtMul_decode_branch_sum_acc constReducedSum_residue mulReducedSum_residue)

/-! ### Scaffolding — the bits-wide acc-input invariant init + the table-generic round-trip. -/

/-- **Bits-wide variable-mul invariant init at `acc₀`** (mirror of `EHWindowInPlaceReducedAt.expStepInvV_init_acc`,
    on the `EHMulFootprint` store): the `acc₀`-accumulator input `expMulInputAccOfVMul … acc₀ y e` satisfies
    `ExpStepInvVMul … acc₀`.  NO `numWin`, NO `hbits`. -/
theorem expStepInvVMul_init_acc (wEmax wMmax bits Le acc₀ y e : Nat)
    (hclean : cuccaroAdder.ancClean
      (expMulInputAccOfVMul cuccaroAdder wEmax wMmax bits Le acc₀ y e) bits (1 + 2 * (wEmax + wMmax))) :
    ExpStepInvVMul cuccaroAdder wEmax wMmax bits Le y e acc₀
      (expMulInputAccOfVMul cuccaroAdder wEmax wMmax bits Le acc₀ y e) := by
  have hinj : ∀ i j, i < bits → j < bits →
      cuccaroAdder.augendIdx (1 + 2 * (wEmax + wMmax)) i
        = cuccaroAdder.augendIdx (1 + 2 * (wEmax + wMmax)) j → i = j :=
    fun i j _ _ h => cuccaroAdder_augendIdx_inj (1 + 2 * (wEmax + wMmax)) i j h
  unfold expMulInputAccOfVMul
  refine ⟨?_, ?_, hclean, ?_⟩
  · intro p hp
    exact writeReg_frame _ _ _ _ _
      (fun i hi heq => hp (heq ▸ cuccaroAdder.augendIdx_inBlock bits (1 + 2 * (wEmax + wMmax)) i hi))
  · intro i hi
    rw [writeReg_frame _ _ _ _ _
          (fun l hl => Ne.symm (cuccaroAdder.augend_addend_disjoint (1 + 2 * (wEmax + wMmax)) l i))]
    have hblk := cuccaroAdder.addendIdx_inBlock bits (1 + 2 * (wEmax + wMmax)) i hi
    unfold inBlock at hblk
    exact expMulInputOfVMul_low cuccaroAdder wEmax wMmax bits Le y e _
      (by unfold ulookup_ctrl_idx; omega) (by omega)
  · exact decodeReg_eq_mod_of_testBit _ bits acc₀ _
      (fun i hi => writeReg_at _ bits acc₀ _ hinj i hi)

/-- **★ The TABLE-GENERIC bits-wide reduced-pass round-trip.**  For ANY table family `Tfam`, the actual
    syntactic `expWindowPassOfAtMul … Tfam …` pass maps the `acc₀`-accumulator input `expMulInputAccOfVMul …
    acc₀ y e` to the SAME shape at accumulator value `(acc₀ + ∑_l Tfam l (windowV mulWidths y l +
    2^(mulWidths l)·windowV w e k)) % 2^bits` — full function equality on all wires.  Via
    `expWindowStepOfAtMul_fold_acc`; mirror of
    `EHWindowInPlaceReducedAt.expWindowPassOfAt_expMulInputAccOfV_roundTrip`, NO `hbits`. -/
theorem expWindowPassOfAtMul_expMulInputAccOfVMul_roundTrip
    (wEmax wMmax bits Le acc₀ y e : Nat) (w : Nat → Nat) (k : Nat) (Tfam : Nat → Nat → Nat)
    (hwMmax : 0 < wMmax) (hwk : w k ≤ wEmax) (hkfit : prefixW w k + w k ≤ Le) :
    Gate.applyNat
        (expWindowPassOfAtMul cuccaroAdder wEmax wMmax (w k) bits Tfam (1 + 2 * (wEmax + wMmax))
          (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
          (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k) (mulNumWin bits wMmax))
        (expMulInputAccOfVMul cuccaroAdder wEmax wMmax bits Le acc₀ y e)
      = expMulInputAccOfVMul cuccaroAdder wEmax wMmax bits Le
          ((acc₀ + ∑ l ∈ Finset.range (mulNumWin bits wMmax),
              Tfam l (windowV (mulWidths bits wMmax) y l + 2 ^ (mulWidths bits wMmax) l * windowV w e k))
            % 2 ^ bits) y e := by
  have hspan : cuccaroAdder.span bits = 2 * bits + 1 := rfl
  have hinj : ∀ i j, i < bits → j < bits →
      cuccaroAdder.augendIdx (1 + 2 * (wEmax + wMmax)) i
        = cuccaroAdder.augendIdx (1 + 2 * (wEmax + wMmax)) j → i = j :=
    fun i j _ _ h => cuccaroAdder_augendIdx_inj (1 + 2 * (wEmax + wMmax)) i j h
  have hidx : ∀ i, cuccaroAdder.augendIdx (1 + 2 * (wEmax + wMmax)) i
      = 1 + 2 * (wEmax + wMmax) + 2 * i + 1 := fun _ => rfl
  have haidx : ∀ i, cuccaroAdder.addendIdx (1 + 2 * (wEmax + wMmax)) i
      = 1 + 2 * (wEmax + wMmax) + 2 * i + 2 := fun _ => rfl
  have hclean : cuccaroAdder.ancClean
      (expMulInputAccOfVMul cuccaroAdder wEmax wMmax bits Le acc₀ y e)
      bits (1 + 2 * (wEmax + wMmax)) := by
    show expMulInputAccOfVMul cuccaroAdder wEmax wMmax bits Le acc₀ y e
        (1 + 2 * (wEmax + wMmax)) = false
    unfold expMulInputAccOfVMul
    rw [writeReg_frame (cuccaroAdder.augendIdx (1 + 2 * (wEmax + wMmax))) bits acc₀ _ _
          (fun l hl => by rw [hidx l]; omega)]
    exact expMulInputOfVMul_low cuccaroAdder wEmax wMmax bits Le y e _
      (by unfold ulookup_ctrl_idx; omega) (by omega)
  have hg0 := expStepInvVMul_init_acc wEmax wMmax bits Le acc₀ y e hclean
  have hfold := expWindowStepOfAtMul_fold_acc cuccaroAdder w wEmax wMmax bits Le y e k acc₀
    Tfam hwMmax hwk hkfit _ hg0 (mulNumWin bits wMmax) le_rfl
  obtain ⟨hF, hD, hC, hV⟩ := hfold
  funext p
  set G := Gate.applyNat (expWindowPassOfAtMul cuccaroAdder wEmax wMmax (w k) bits Tfam
      (1 + 2 * (wEmax + wMmax)) (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k) (mulNumWin bits wMmax))
    (expMulInputAccOfVMul cuccaroAdder wEmax wMmax bits Le acc₀ y e) with hG
  by_cases hblk : inBlock (1 + 2 * (wEmax + wMmax)) (cuccaroAdder.span bits) p
  · unfold inBlock at hblk
    obtain ⟨d, rfl⟩ : ∃ d, p = 1 + 2 * (wEmax + wMmax) + d := ⟨p - (1 + 2 * (wEmax + wMmax)), by omega⟩
    have hd : d < 2 * bits + 1 := by omega
    rcases Nat.even_or_odd d with ⟨t, ht⟩ | ⟨t, ht⟩
    · by_cases ht0 : t = 0
      · have hd0 : d = 0 := by omega
        subst hd0
        rw [Nat.add_zero]
        have hCq : G (1 + 2 * (wEmax + wMmax)) = false := hC
        rw [hCq]
        unfold expMulInputAccOfVMul
        rw [writeReg_frame (cuccaroAdder.augendIdx (1 + 2 * (wEmax + wMmax))) bits _ _ _
              (fun l hl => by rw [hidx l]; omega)]
        exact (expMulInputOfVMul_low cuccaroAdder wEmax wMmax bits Le y e _
          (by unfold ulookup_ctrl_idx; omega) (by omega)).symm
      · obtain ⟨i, hdi, hib⟩ : ∃ i, d = 2 * i + 2 ∧ i < bits := ⟨t - 1, by omega⟩
        have hpa : 1 + 2 * (wEmax + wMmax) + d = cuccaroAdder.addendIdx (1 + 2 * (wEmax + wMmax)) i := by
          rw [haidx i]; omega
        rw [hpa, hD i hib]
        unfold expMulInputAccOfVMul
        rw [writeReg_frame (cuccaroAdder.augendIdx (1 + 2 * (wEmax + wMmax))) bits _ _ _
              (fun l hl => by rw [hidx l, haidx i]; omega)]
        exact (expMulInputOfVMul_low cuccaroAdder wEmax wMmax bits Le y e _
          (by rw [haidx i]; unfold ulookup_ctrl_idx; omega)
          (by rw [haidx i]; omega)).symm
    · have htb : t < bits := by omega
      have hpa : 1 + 2 * (wEmax + wMmax) + d = cuccaroAdder.augendIdx (1 + 2 * (wEmax + wMmax)) t := by
        rw [hidx t]; omega
      rw [hpa, ← decodeReg_testBit (cuccaroAdder.augendIdx (1 + 2 * (wEmax + wMmax))) bits G t htb, hV]
      unfold expMulInputAccOfVMul
      rw [writeReg_at (cuccaroAdder.augendIdx (1 + 2 * (wEmax + wMmax))) bits _ _ hinj t htb]
  · rw [hF p hblk]
    unfold expMulInputAccOfVMul
    rw [writeReg_frame (cuccaroAdder.augendIdx (1 + 2 * (wEmax + wMmax))) bits _ _ _
          (fun l hl => by rw [hidx l]; unfold inBlock at hblk; omega)]

/-! ### Deliverable D — the reduced canonical INVERSE table (variable width) + the inverse pass action. -/

/-- **The variable-MULTIPLICATION-width REDUCED canonical inverse table** (`< N`): the `% 2^wk`-masked negated
    inverse `N − g_kinv^(digit) % N`, with the VARIABLE window width `wMj` and VARIABLE offset `2^offsetj`
    (`offsetj = prefixW mulWidths j`).  Analogue of `EHWindowInPlaceReducedAt.expTableInvModNV`. -/
def expTableInvModNMul (g_kinv N wMj offsetj wk addr : Nat) : Nat :=
  ((N - g_kinv ^ ((addr / 2 ^ wMj) % 2 ^ wk) % N) * 2 ^ offsetj * (addr % 2 ^ wMj)) % N

/-- Every reduced inverse-table entry is `< N`. -/
theorem expTableInvModNMul_lt (g_kinv N wMj offsetj wk addr : Nat) (hN : 0 < N) :
    expTableInvModNMul g_kinv N wMj offsetj wk addr < N :=
  Nat.mod_lt _ hN

/-- Reduced inverse-table row decode at a concatenated address, exponent digit masked to `% 2^wk`. -/
theorem expTableInvModNMul_row (g_kinv N wMj offsetj wk v ek : Nat) (hv : v < 2 ^ wMj) :
    expTableInvModNMul g_kinv N wMj offsetj wk (v + 2 ^ wMj * ek)
      = ((N - g_kinv ^ (ek % 2 ^ wk) % N) * 2 ^ offsetj * v) % N := by
  unfold expTableInvModNMul
  rw [show (v + 2 ^ wMj * ek) / 2 ^ wMj = ek from by
        rw [Nat.mul_comm, Nat.add_mul_div_right v ek (Nat.two_pow_pos wMj), Nat.div_eq_of_lt hv,
            Nat.zero_add],
      show (v + 2 ^ wMj * ek) % 2 ^ wMj = v from by
        rw [Nat.mul_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]]

/-- The reduced inverse table's row at the ACTUAL variable digits decodes to the canonical negated-inverse
    reduced multiplicand `((N − g_kinv^(windowV w e k) % N)·2^(prefixW mulWidths j)·windowV mulWidths y j) % N`. -/
theorem expTableInvModNMul_row_actual (g_kinv N bits wMmax j : Nat) (w : Nat → Nat) (y e k : Nat) :
    expTableInvModNMul g_kinv N ((mulWidths bits wMmax) j) (prefixW (mulWidths bits wMmax) j) (w k)
        (windowV (mulWidths bits wMmax) y j + 2 ^ (mulWidths bits wMmax) j * windowV w e k)
      = ((N - g_kinv ^ windowV w e k % N) * 2 ^ prefixW (mulWidths bits wMmax) j
          * windowV (mulWidths bits wMmax) y j) % N := by
  rw [expTableInvModNMul_row g_kinv N _ _ (w k) (windowV (mulWidths bits wMmax) y j) (windowV w e k)
        (mulDigit_lt bits wMmax y j),
      Nat.mod_eq_of_lt (windowV_lt w e k)]

/-! ### Deliverable D — the forward / inverse reduced round-trips on the ACC footprint. -/

/-- **★ The FORWARD reduced pass acc-round-trip** (the first leg): `ehWindowPassReducedAtMul` maps the
    `acc₀`-accumulator input to accumulator value `(acc₀ + ∑_l (g_k^(windowV w e k)·2^(prefixW mulWidths l)·
    windowV mulWidths y l) % N) % 2^bits`.  `ehWindowPassReducedAtMul` unfolds to `expWindowPassOfAtMul …
    expTableModNMul`; apply the generic round-trip + `expTableModNMul_row_actual` per window. -/
theorem ehWindowPassReducedAtMul_roundTrip
    (wEmax wMmax bits g_k N Le acc₀ y e : Nat) (w : Nat → Nat) (k : Nat)
    (hwMmax : 0 < wMmax) (hwk : w k ≤ wEmax) (hkfit : prefixW w k + w k ≤ Le) :
    Gate.applyNat
        (ehWindowPassReducedAtMul cuccaroAdder wEmax wMmax (w k) g_k N bits (prefixW w k))
        (expMulInputAccOfVMul cuccaroAdder wEmax wMmax bits Le acc₀ y e)
      = expMulInputAccOfVMul cuccaroAdder wEmax wMmax bits Le
          ((acc₀ + ∑ l ∈ Finset.range (mulNumWin bits wMmax),
              (g_k ^ windowV w e k * 2 ^ prefixW (mulWidths bits wMmax) l
                * windowV (mulWidths bits wMmax) y l) % N) % 2 ^ bits) y e := by
  unfold ehWindowPassReducedAtMul
  rw [expWindowPassOfAtMul_expMulInputAccOfVMul_roundTrip wEmax wMmax bits Le acc₀ y e w k
        (fun j => expTableModNMul g_k N ((mulWidths bits wMmax) j) (prefixW (mulWidths bits wMmax) j) (w k))
        hwMmax hwk hkfit,
      Finset.sum_congr rfl (fun l _ => expTableModNMul_row_actual g_k N bits wMmax l w y e k)]

/-- **★★ The INVERSE reduced pass acc-round-trip** (the third leg): the inverse-table pass maps the
    `acc₀`-accumulator input to accumulator value `(acc₀ + ∑_l ((N − g_kinv^(windowV w e k) % N)·
    2^(prefixW mulWidths l)·windowV mulWidths y l) % N) % 2^bits`.  Exponent + multiplicand `y` PRESERVED. -/
theorem ehWindowInvPassReducedAtMul_roundTrip
    (wEmax wMmax bits g_kinv N Le acc₀ y e : Nat) (w : Nat → Nat) (k : Nat)
    (hwMmax : 0 < wMmax) (hwk : w k ≤ wEmax) (hkfit : prefixW w k + w k ≤ Le) :
    Gate.applyNat
        (expWindowPassOfAtMul cuccaroAdder wEmax wMmax (w k) bits
          (fun j => expTableInvModNMul g_kinv N ((mulWidths bits wMmax) j)
            (prefixW (mulWidths bits wMmax) j) (w k)) (1 + 2 * (wEmax + wMmax))
          (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
          (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k) (mulNumWin bits wMmax))
        (expMulInputAccOfVMul cuccaroAdder wEmax wMmax bits Le acc₀ y e)
      = expMulInputAccOfVMul cuccaroAdder wEmax wMmax bits Le
          ((acc₀ + ∑ l ∈ Finset.range (mulNumWin bits wMmax),
              ((N - g_kinv ^ windowV w e k % N) * 2 ^ prefixW (mulWidths bits wMmax) l
                * windowV (mulWidths bits wMmax) y l) % N) % 2 ^ bits) y e := by
  rw [expWindowPassOfAtMul_expMulInputAccOfVMul_roundTrip wEmax wMmax bits Le acc₀ y e w k
        (fun j => expTableInvModNMul g_kinv N ((mulWidths bits wMmax) j)
          (prefixW (mulWidths bits wMmax) j) (w k)) hwMmax hwk hkfit,
      Finset.sum_congr rfl (fun l _ => expTableInvModNMul_row_actual g_kinv N bits wMmax l w y e k)]

/-! ### Deliverable E — the variable-width in-place gate + per-term action + residues. -/

/-- **★★ Deliverable E — the variable-MULTIPLICATION-width combined-address IN-PLACE modular multiply gate.**
    `forward reduced pass ; accYSwap ; inverse reduced pass` on the fixed `wEmax+wMmax` workspace, bits-wide
    y/accumulator, NO `hbits`.  Analogue of `EHWindowInPlaceReducedAt.ehWindowInPlaceReducedAt`. -/
noncomputable def ehWindowInPlaceReducedAtMul (wEmax wMmax bits g_k g_kinv N : Nat)
    (w : Nat → Nat) (k : Nat) : Gate :=
  Gate.seq
    (Gate.seq
      (ehWindowPassReducedAtMul cuccaroAdder wEmax wMmax (w k) g_k N bits (prefixW w k))
      (accYSwap cuccaroAdder (wEmax + wMmax) bits))
    (expWindowPassOfAtMul cuccaroAdder wEmax wMmax (w k) bits
      (fun j => expTableInvModNMul g_kinv N ((mulWidths bits wMmax) j)
        (prefixW (mulWidths bits wMmax) j) (w k)) (1 + 2 * (wEmax + wMmax))
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k) (mulNumWin bits wMmax))

/-- **★★★ Deliverable E — the variable-mul in-place gate's FULL PER-TERM action.**  On
    `expMulInputAccOfVMul … acc₀ y e`, `Gate.applyNat (ehWindowInPlaceReducedAtMul …)` produces
    `expMulInputAccOfVMul … cleared V e` with BOTH values LITERAL `% 2^bits` and the EXPONENT `e` PRESERVED:

      V       = (acc₀ + ∑_l (g_k^(windowV w e k)·2^(prefixW mulWidths l)·windowV mulWidths y l) % N) % 2^bits
      cleared = (V'   + ∑_l ((N − g_kinv^(windowV w e k) % N)·2^(prefixW mulWidths l)·windowV mulWidths V l) % N) % 2^bits

    where `V' = y` (the swap exchanges accumulator and multiplicand).  Analogue of
    `EHWindowInPlaceReducedAt.ehWindowInPlaceReducedAt_per_term`, NO `hbits`. -/
theorem ehWindowInPlaceReducedAtMul_per_term
    (wEmax wMmax bits g_k g_kinv N Le acc₀ y e : Nat) (w : Nat → Nat) (k : Nat)
    (hwMmax : 0 < wMmax) (hwk : w k ≤ wEmax) (hkfit : prefixW w k + w k ≤ Le) :
    Gate.applyNat (ehWindowInPlaceReducedAtMul wEmax wMmax bits g_k g_kinv N w k)
        (expMulInputAccOfVMul cuccaroAdder wEmax wMmax bits Le acc₀ y e)
      = expMulInputAccOfVMul cuccaroAdder wEmax wMmax bits Le
          ((y + ∑ l ∈ Finset.range (mulNumWin bits wMmax),
              ((N - g_kinv ^ windowV w e k % N) * 2 ^ prefixW (mulWidths bits wMmax) l
                * windowV (mulWidths bits wMmax)
                    ((acc₀ + ∑ m ∈ Finset.range (mulNumWin bits wMmax),
                        (g_k ^ windowV w e k * 2 ^ prefixW (mulWidths bits wMmax) m
                          * windowV (mulWidths bits wMmax) y m) % N) % 2 ^ bits) l) % N) % 2 ^ bits)
          ((acc₀ + ∑ m ∈ Finset.range (mulNumWin bits wMmax),
              (g_k ^ windowV w e k * 2 ^ prefixW (mulWidths bits wMmax) m
                * windowV (mulWidths bits wMmax) y m) % N) % 2 ^ bits)
          e := by
  simp only [ehWindowInPlaceReducedAtMul, Gate.applyNat_seq]
  rw [ehWindowPassReducedAtMul_roundTrip wEmax wMmax bits g_k N Le acc₀ y e w k hwMmax hwk hkfit,
      accYSwapVMul_expMulInputAccOfVMul wEmax wMmax bits Le _ y e,
      ehWindowInvPassReducedAtMul_roundTrip wEmax wMmax bits g_kinv N Le y _ e w k hwMmax hwk hkfit]

/-! ### Deliverable E — the per-term residues (result `(g_k^(windowV w e k)·y) % N`, cleared `0 mod N`). -/

/-- **★ The variable-mul forward output's residue.**  Given a coset-0 accumulator input and the forward fit
    budget, the RESULT register (taken mod `2^bits` then mod `N`) is `≡ (g_k^(windowV w e k))·y (mod N)`.  Via
    the hbits-free `EHMulPass.mulReducedSum_residue`. -/
theorem ehWindowInPlaceReducedAtMul_forward_value_residue
    (bits wMmax g_k N acc₀ y e : Nat) (w : Nat → Nat) (k : Nat)
    (hwMmax : 0 < wMmax) (hy : y < 2 ^ bits) (hacc0 : acc₀ % N = 0)
    (hfit : acc₀ + ∑ l ∈ Finset.range (mulNumWin bits wMmax),
        (g_k ^ windowV w e k * 2 ^ prefixW (mulWidths bits wMmax) l
          * windowV (mulWidths bits wMmax) y l) % N < 2 ^ bits) :
    ((acc₀ + ∑ l ∈ Finset.range (mulNumWin bits wMmax),
        (g_k ^ windowV w e k * 2 ^ prefixW (mulWidths bits wMmax) l
          * windowV (mulWidths bits wMmax) y l) % N) % 2 ^ bits) % N
      = (g_k ^ windowV w e k * y) % N := by
  rw [Nat.mod_eq_of_lt hfit, Nat.add_mod, hacc0, Nat.zero_add, Nat.mod_mod,
      mulReducedSum_residue g_k N bits wMmax w y e k hwMmax hy]

/-- **★★★ Deliverable E — the per-term RESIDUES on the actual variable-mul in-place gate output.**  Given a
    coset-0 accumulator input, the base schedule inverse `g_k·g_kinv ≡ 1 (mod N)`, `y < 2^bits`, and both fit
    budgets, the in-place gate's two output values satisfy:
      • RESULT register `V ≡ (g_k^(windowV w e k))·y (mod N)`  (the exponent-addressed modular multiply), and
      • CLEARED accumulator `≡ 0 (mod N)`  (returns to the residue-0 / runway coset).
    Analogue of `EHWindowInPlaceReducedAt.ehWindowInPlaceReducedAt_per_term_residues`; the clearing collapse
    uses `mod_inv_cancel_identity` + `pow_inv_pairing`.  NO `hbits`. -/
theorem ehWindowInPlaceReducedAtMul_per_term_residues
    (bits wMmax g_k g_kinv N acc₀ y e : Nat) (w : Nat → Nat) (k : Nat)
    (hwMmax : 0 < wMmax) (hN : 0 < N) (hy : y < 2 ^ bits) (hacc0 : acc₀ % N = 0)
    (hgg : g_k * g_kinv % N = 1)
    (hfitF : acc₀ + ∑ l ∈ Finset.range (mulNumWin bits wMmax),
        (g_k ^ windowV w e k * 2 ^ prefixW (mulWidths bits wMmax) l
          * windowV (mulWidths bits wMmax) y l) % N < 2 ^ bits)
    (hfitI : y + ∑ l ∈ Finset.range (mulNumWin bits wMmax),
        ((N - g_kinv ^ windowV w e k % N) * 2 ^ prefixW (mulWidths bits wMmax) l
          * windowV (mulWidths bits wMmax)
              ((acc₀ + ∑ m ∈ Finset.range (mulNumWin bits wMmax),
                  (g_k ^ windowV w e k * 2 ^ prefixW (mulWidths bits wMmax) m
                    * windowV (mulWidths bits wMmax) y m) % N) % 2 ^ bits) l) % N < 2 ^ bits) :
    (((acc₀ + ∑ l ∈ Finset.range (mulNumWin bits wMmax),
        (g_k ^ windowV w e k * 2 ^ prefixW (mulWidths bits wMmax) l
          * windowV (mulWidths bits wMmax) y l) % N) % 2 ^ bits) % N
      = (g_k ^ windowV w e k * y) % N)
    ∧ ((y + ∑ l ∈ Finset.range (mulNumWin bits wMmax),
          ((N - g_kinv ^ windowV w e k % N) * 2 ^ prefixW (mulWidths bits wMmax) l
            * windowV (mulWidths bits wMmax)
                ((acc₀ + ∑ m ∈ Finset.range (mulNumWin bits wMmax),
                    (g_k ^ windowV w e k * 2 ^ prefixW (mulWidths bits wMmax) m
                      * windowV (mulWidths bits wMmax) y m) % N) % 2 ^ bits) l) % N) % 2 ^ bits) % N = 0 := by
  -- Forward value residue.
  have hVres := ehWindowInPlaceReducedAtMul_forward_value_residue bits wMmax g_k N acc₀ y e w k
    hwMmax hy hacc0 hfitF
  refine ⟨hVres, ?_⟩
  -- Name the swapped-in accumulator value V (the multiplicand for the inverse pass), which is < 2^bits.
  set V := (acc₀ + ∑ m ∈ Finset.range (mulNumWin bits wMmax),
      (g_k ^ windowV w e k * 2 ^ prefixW (mulWidths bits wMmax) m
        * windowV (mulWidths bits wMmax) y m) % N) % 2 ^ bits with hVdef
  have hV_lt : V < 2 ^ bits := by rw [hVdef]; exact Nat.mod_lt _ (Nat.two_pow_pos bits)
  -- The inverse pass numerator fits below 2^bits, so its outer % 2^bits is transparent.
  rw [Nat.mod_eq_of_lt hfitI]
  -- Collapse the inverse running-sum mod N to (N − aInv)·(V mod N) via mulReducedSum_residue.
  set a := g_k ^ windowV w e k % N with ha
  set aInv := g_kinv ^ windowV w e k % N with haInv
  have haInv_lt : aInv < N := Nat.mod_lt _ hN
  have hpair : a * aInv % N = 1 :=
    FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceReduced.pow_inv_pairing g_k g_kinv N (windowV w e k) hgg
  -- The inverse reduced sum, reduced mod N, equals (N − aInv)·V mod N (by mulReducedSum_residue at base N−aInv).
  have hsum_res :
      (∑ l ∈ Finset.range (mulNumWin bits wMmax),
          ((N - aInv) * 2 ^ prefixW (mulWidths bits wMmax) l
            * windowV (mulWidths bits wMmax) V l) % N) % N
        = ((N - aInv) * V) % N :=
    constReducedSum_residue (N - aInv) N bits wMmax V hwMmax hV_lt
  -- V ≡ a·(y mod N) (mod N):  V % N = (g_k^…·y) % N = (a·y) % N = (a·(y % N)) % N.
  have hVmodN : V % N = a * (y % N) % N := by
    have h1 : V % N = a * y % N := by
      rw [hVres, ha]; exact (Nat.ModEq.mul_right y (Nat.mod_modEq (g_k ^ windowV w e k) N)).symm
    rw [h1]; exact Nat.ModEq.mul_left a (Nat.mod_modEq y N).symm
  -- Assemble: (y + Σinv) % N = (y%N + (N−aInv)·(a·(y%N) % N)) % N = 0 by mod_inv_cancel_identity.
  have hy' : y % N < N := Nat.mod_lt _ hN
  -- Σinv ≡ (N−aInv)·V (mod N), and V ≡ a·(y % N) (mod N).
  have hsum_modEq : (∑ l ∈ Finset.range (mulNumWin bits wMmax),
        ((N - aInv) * 2 ^ prefixW (mulWidths bits wMmax) l
          * windowV (mulWidths bits wMmax) V l) % N) ≡ (N - aInv) * V [MOD N] := hsum_res
  have hV_modEq : V ≡ a * (y % N) [MOD N] := hVmodN
  have hchain : (y + ∑ l ∈ Finset.range (mulNumWin bits wMmax),
        ((N - aInv) * 2 ^ prefixW (mulWidths bits wMmax) l
          * windowV (mulWidths bits wMmax) V l) % N) % N
      = (y % N + (N - aInv) * (a * (y % N) % N)) % N := by
    have hstep : (y + ∑ l ∈ Finset.range (mulNumWin bits wMmax),
          ((N - aInv) * 2 ^ prefixW (mulWidths bits wMmax) l
            * windowV (mulWidths bits wMmax) V l) % N)
        ≡ (y % N + (N - aInv) * (a * (y % N) % N)) [MOD N] :=
      (Nat.ModEq.add (Nat.mod_modEq y N).symm
        (hsum_modEq.trans (Nat.ModEq.mul_left (N - aInv)
          (hV_modEq.trans (Nat.mod_modEq (a * (y % N)) N).symm))))
    exact hstep
  rw [hchain]
  exact FormalRV.BQAlgo.mod_inv_cancel_identity a aInv N (y % N)
    hN hy' haInv_lt hpair

#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulInPlace.expStepInvVMul_init_acc
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulInPlace.expWindowPassOfAtMul_expMulInputAccOfVMul_roundTrip
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulInPlace.expTableInvModNMul_lt
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulInPlace.expTableInvModNMul_row
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulInPlace.expTableInvModNMul_row_actual
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulInPlace.ehWindowPassReducedAtMul_roundTrip
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulInPlace.ehWindowInvPassReducedAtMul_roundTrip
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulInPlace.ehWindowInPlaceReducedAtMul_per_term
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulInPlace.ehWindowInPlaceReducedAtMul_forward_value_residue
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulInPlace.ehWindowInPlaceReducedAtMul_per_term_residues

end FormalRV.Audit.GidneyEkera2021.EHMulInPlace
