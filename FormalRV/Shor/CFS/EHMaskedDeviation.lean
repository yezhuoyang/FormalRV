/-
  FormalRV.Shor.CFS.EHMaskedDeviation — the VALUE-GENERIC masked-approximation deviation, and its
  instantiation at the two-register Ekerå–Håstad target `ehCfsTarget g h N x y = (g^x·h^y) % N`.

  The single-register capstone `gidney25TruncModexp_gexpN_deviation_of_modulus_dev` proves the masked
  truncated readout deviates from `g^e mod N` by `≤ A·Δ_N(L) + A·2^t` (`A = numP·bits`, `Δ_N(L) =
  modDev N L 0`).  Its proof is, at heart, GENERIC in the target value: the CRT reconstruction
  (`reconstruction_explicit`), the wraparound bound (`list_sum_mod_wrap_le_modulus_dev`), and the
  truncation deviation (`modDev_apprAccM`) are all value-generic already.  We mirror the handful of
  modexp-specialised lemmas at an ARBITRARY value `V` and obtain the same `A·Δ_N(L) + A·2^t` bound for
  the value-parametric readout — hence for the EH target, whose two-register masked oracle must
  approximate `ehCfsTarget g h N x y`.

  HONEST: the `A·Δ_N(L)` term is the mod-`L` CRT wraparound and is NOT zero even for a reduced target
  `V < N` (the raw CRT sum overshoots `L`).  It is Gidney's Assumption 1 (`Δ_N(∏P) < 2^{-f}`, main.tex
  l.346), left EXPLICIT and carried — never asserted.  No `sorry`/`admit`/`native_decide`/new axioms.

  Contents:
    • `paperAddendForValue` / `crtRawSumForValue` — value-generic addend and raw CRT sum.
    • `truncReadoutForValue_eq_apprAccM` — readout ↔ paper accumulator (value-generic).
    • `crtRawSumForValue_reconstruct` — `crtRawSumForValue V ≡ V [mod L]` (`reconstruction_explicit`).
    • `truncReadoutForValue_deviation` — `Δ_N(V, readout≪t) ≤ A·Δ_N(L) + A·2^t` for `V < N`.
    • `ehTruncReadout_deviation` / `ehTruncReadout_deviation_of_dev_bound` — the EH-target corollaries.
-/
import FormalRV.Shor.CFS.Gidney25DeviationBridge
import FormalRV.Shor.CFS.EHTruncReadout

namespace FormalRV.CFS

open FormalRV.CFS.EHCfsTarget
open scoped BigOperators

/-! ## §1. Value-generic paper addend + read-out ↔ `apprAccM`. -/

/-- The value-generic paper addend: like `paperAddend` but gated by the residue bits of an ARBITRARY
    value `V` (`(V % Pⱼ).testBit k`) instead of `modexpProd g N m e`. -/
noncomputable def paperAddendForValue (P : Nat → Nat) (numP bits V : Nat) (i : Nat) : Nat :=
  if (V % P (i / bits)).testBit (i % bits)
  then crtBasisNat P numP (i / bits) * 2 ^ (i % bits) % (∏ i : Fin numP, P i.val)
  else 0

/-- **READ-OUT ↔ PAPER ACCUMULATOR (value-generic).**  Mirror of `truncReadout_eq_apprAccM`: the
    value-parametric truncated readout equals the paper accumulator `apprAccM paperAddendForValue`. -/
theorem truncReadoutForValue_eq_apprAccM (P : Nat → Nat) (numP N bits t V : Nat) :
    truncReadoutForValue P numP N bits t V
      = apprAccM (paperAddendForValue P numP bits V) t N (numP * bits) := by
  unfold truncReadoutForValue
  rw [truncSteps_eq_range_map, apprAccM_eq_foldl_range, maskedDotVal, List.foldl_map]
  refine congrArg (fun F => (List.range (numP * bits)).foldl F 0) ?_
  funext acc i
  dsimp only
  cases hb : (V % P (i / bits)).testBit (i % bits) with
  | false => simp [hb, paperAddendForValue]
  | true =>
      simp only [hb, if_true, paperAddendForValue]
      rw [truncConst]
      exact add_mod_absorb acc _ _

/-! ## §2. Value-generic CRT reconstruction. -/

/-- Per register, the value-generic windowed contributions reconstruct `crtBasisⱼ · (V % Pⱼ)`. -/
theorem crtRegister_sum_forValue (P : Nat → Nat) (numP bits V j : Nat)
    (hrlt : V % P j < 2 ^ bits) :
    ∑ k ∈ Finset.range bits,
        (if (V % P j).testBit k then crtBasisNat P numP j * 2 ^ k else 0)
      = crtBasisNat P numP j * (V % P j) := by
  have hdist : ∀ k, (if (V % P j).testBit k then crtBasisNat P numP j * 2 ^ k else 0)
      = crtBasisNat P numP j * (if (V % P j).testBit k then 2 ^ k else 0) := by
    intro k; by_cases hb : (V % P j).testBit k <;> simp [hb]
  rw [Finset.sum_congr rfl (fun k _ => hdist k), ← Finset.mul_sum,
      sum_range_testBit (V % P j) bits hrlt]

/-- **The value-generic masked dot over `crtSteps` reconstructs `∑ⱼ (V%Pⱼ)·crtBasisⱼ`, mod `L`.**
    Mirror of `maskedDotVal_crtSteps_mod`. -/
theorem maskedDotVal_crtSteps_mod_forValue (P : Nat → Nat) (numP bits V : Nat)
    (hbits : ∀ j, j < numP → 1 < P j ∧ 2 * P j ≤ 2 ^ bits) :
    maskedDotVal (fun j k => (V % P j).testBit k)
        (∏ i : Fin numP, P i.val) 0 (crtSteps P numP bits) % (∏ i : Fin numP, P i.val)
      = (∑ j : Fin numP, (V % P j.val)
          * crtBasis (fun i : Fin numP => P i.val) j) % (∏ i : Fin numP, P i.val) := by
  set L := ∏ i : Fin numP, P i.val with hLdef
  have h1 : maskedDotVal (fun j k => (V % P j).testBit k) L 0 (crtSteps P numP bits) % L
      = (∑ j ∈ Finset.range numP, ∑ k ∈ Finset.range bits,
          (if (V % P j).testBit k then (crtBasisNat P numP j * 2 ^ k) % L else 0)) % L := by
    have hmod := foldl_mod_modeq L
      (fun t => if (V % P t.1).testBit t.2.1 then t.2.2 else 0)
      (crtSteps P numP bits) 0
    unfold maskedDotVal
    simp only [Nat.zero_add] at hmod
    rw [hmod, crtSteps_map_sum]
  rw [h1]
  have h2 : (∑ j ∈ Finset.range numP, ∑ k ∈ Finset.range bits,
          (if (V % P j).testBit k then (crtBasisNat P numP j * 2 ^ k) % L else 0)) % L
      = (∑ j ∈ Finset.range numP, crtBasisNat P numP j * (V % P j)) % L := by
    rw [Finset.sum_nat_mod]
    conv_rhs => rw [Finset.sum_nat_mod]
    refine congrArg (· % L) (Finset.sum_congr rfl (fun j hj => ?_))
    have hrlt : V % P j < 2 ^ bits :=
      lt_of_lt_of_le (Nat.mod_lt _ (by have := (hbits j (Finset.mem_range.mp hj)).1; omega))
        (by have := (hbits j (Finset.mem_range.mp hj)).2; omega)
    rw [Finset.sum_nat_mod, ← crtRegister_sum_forValue P numP bits V j hrlt]
    conv_rhs => rw [Finset.sum_nat_mod]
    refine congrArg (· % L) (Finset.sum_congr rfl (fun k _ => ?_))
    by_cases hb : (V % P j).testBit k <;> simp [hb]
  rw [h2]
  rw [← Fin.sum_univ_eq_sum_range (fun j => crtBasisNat P numP j * (V % P j)) numP]
  refine congrArg (· % L) (Finset.sum_congr rfl (fun j _ => ?_))
  rw [crtBasisNat, dif_pos j.isLt, Nat.mul_comm]

/-- The value-generic raw (unreduced) selected CRT contribution sum. -/
noncomputable def crtRawSumForValue (P : Nat → Nat) (numP bits V : Nat) : Nat :=
  ((crtSteps P numP bits).map
    (fun t => if (V % P t.1).testBit t.2.1 then t.2.2 else 0)).sum

/-- **★ VALUE-GENERIC CRT RECONSTRUCTION ★.**  `crtRawSumForValue V ≡ V [mod L]`.  Reuses
    `reconstruction_explicit` (the constructed CRT basis reconstructs any `V` mod `L`). -/
theorem crtRawSumForValue_reconstruct (P : Nat → Nat) (numP bits V : Nat)
    (hbits : ∀ j, j < numP → 1 < P j ∧ 2 * P j ≤ 2 ^ bits)
    (hco : ∀ i j : Fin numP, i ≠ j → Nat.Coprime (P i.val) (P j.val)) :
    crtRawSumForValue P numP bits V % (∏ i : Fin numP, P i.val)
      = V % (∏ i : Fin numP, P i.val) := by
  set L := ∏ i : Fin numP, P i.val with hLdef
  have hLpos : 0 < L := Finset.prod_pos (fun i _ => by have := (hbits i.val i.isLt).1; omega)
  have hmap : crtRawSumForValue P numP bits V % L
      = maskedDotVal (fun j k => (V % P j).testBit k) L 0 (crtSteps P numP bits) := by
    unfold crtRawSumForValue
    rw [maskedDotVal_eq_map_sum_mod (fun j k => (V % P j).testBit k) L hLpos (crtSteps P numP bits)]
  rw [hmap]
  have hlt := maskedDotVal_lt (fun j k => (V % P j).testBit k) L hLpos (crtSteps P numP bits) 0 hLpos
  have hmod := maskedDotVal_crtSteps_mod_forValue P numP bits V hbits
  rw [Nat.mod_eq_of_lt hlt] at hmod
  rw [hmod]
  exact reconstruction_explicit (fun i : Fin numP => P i.val)
    (fun i => (hbits i.val i.isLt).1) hco V

/-! ## §3. Value-generic exact-side bridge and wraparound bound. -/

/-- `exactAccN paperAddendForValue = mod-`N` masked dot over `crtSteps`.  Mirror of
    `exactAccN_paperAddend_eq`. -/
theorem exactAccN_paperAddendForValue_eq (P : Nat → Nat) (numP N bits V : Nat) :
    exactAccN (paperAddendForValue P numP bits V) N (numP * bits)
      = maskedDotVal (fun j k => (V % P j).testBit k) N 0 (crtSteps P numP bits) := by
  rw [crtSteps_eq_range_map, exactAccN_eq_foldl_range, maskedDotVal, List.foldl_map]
  refine congrArg (fun F => (List.range (numP * bits)).foldl F 0) ?_
  funext acc i
  dsimp only
  cases hb : (V % P (i / bits)).testBit (i % bits) with
  | false => simp [hb, paperAddendForValue]
  | true => simp [hb, paperAddendForValue]

/-- **★ WRAPAROUND BOUND (value-generic CRT raw sum) ★.**  Mirror of `crtRawSum_wrap_le_modulus_dev`:
    the mod-`L` wraparound is `≤ (numP·bits)·Δ_N(L)`. -/
theorem crtRawSumForValue_wrap_le_modulus_dev (P : Nat → Nat) (numP bits V N : Nat) (hN : 0 < N)
    (hLpos : 0 < ∏ i : Fin numP, P i.val) :
    modDev N (crtRawSumForValue P numP bits V % (∏ i : Fin numP, P i.val))
        (crtRawSumForValue P numP bits V)
      ≤ (numP * bits) * modDev N (∏ i : Fin numP, P i.val) 0 := by
  have hlen : ((crtSteps P numP bits).map
        (fun t => if (V % P t.1).testBit t.2.1 then t.2.2 else 0)).length = numP * bits := by
    rw [List.length_map, crtSteps_eq_range_map, List.length_map, List.length_range]
  have hxlt : ∀ x ∈ (crtSteps P numP bits).map
        (fun t => if (V % P t.1).testBit t.2.1 then t.2.2 else 0),
      x < ∏ i : Fin numP, P i.val := by
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    rw [crtSteps_eq_range_map, List.mem_map] at ht
    obtain ⟨i, _, rfl⟩ := ht
    by_cases hb : (V % P (i / bits)).testBit (i % bits)
    · simp only [hb, if_true]; exact Nat.mod_lt _ hLpos
    · simp only [hb]; exact hLpos
  have h := list_sum_mod_wrap_le_modulus_dev N (∏ i : Fin numP, P i.val)
    ((crtSteps P numP bits).map
      (fun t => if (V % P t.1).testBit t.2.1 then t.2.2 else 0)) hN hLpos hxlt
  rw [hlen] at h
  unfold crtRawSumForValue
  exact h

/-- **The mod-`L` wrap of `exactAccN paperAddendForValue` from a reduced target `V < N`.**  For
    `V < N ≤ L`, `Δ_N(V, exactAccN paperAddendForValue) ≤ (numP·bits)·Δ_N(L)`.  Combines the value-
    generic reconstruction (`V = crtRawSumForValue V mod L`) with the wraparound bound. -/
theorem paperAddendForValue_wrap_le (P : Nat → Nat) (numP N bits V : Nat)
    (hbits : ∀ j, j < numP → 1 < P j ∧ 2 * P j ≤ 2 ^ bits)
    (hco : ∀ i j : Fin numP, i ≠ j → Nat.Coprime (P i.val) (P j.val))
    (hN : 0 < N) (hVN : V < N) (hNL : N ≤ ∏ i : Fin numP, P i.val) :
    modDev N V (exactAccN (paperAddendForValue P numP bits V) N (numP * bits))
      ≤ (numP * bits) * modDev N (∏ i : Fin numP, P i.val) 0 := by
  set L := ∏ i : Fin numP, P i.val with hLdef
  have hLpos : 0 < L := lt_of_lt_of_le hN hNL
  have hex : exactAccN (paperAddendForValue P numP bits V) N (numP * bits)
      = crtRawSumForValue P numP bits V % N := by
    rw [exactAccN_paperAddendForValue_eq P numP N bits V]
    unfold crtRawSumForValue
    exact maskedDotVal_eq_map_sum_mod (fun j k => (V % P j).testBit k) N hN (crtSteps P numP bits)
  have hVL : V < L := lt_of_lt_of_le hVN hNL
  have hrecon : crtRawSumForValue P numP bits V % L = V :=
    (crtRawSumForValue_reconstruct P numP bits V hbits hco).trans (Nat.mod_eq_of_lt hVL)
  rw [hex]
  calc modDev N V (crtRawSumForValue P numP bits V % N)
      = modDev N (crtRawSumForValue P numP bits V % L) (crtRawSumForValue P numP bits V % N) := by
          rw [hrecon]
    _ = modDev N (crtRawSumForValue P numP bits V % L) (crtRawSumForValue P numP bits V) :=
          modDev_mod_right N _ _
    _ ≤ (numP * bits) * modDev N L 0 :=
          crtRawSumForValue_wrap_le_modulus_dev P numP bits V N hN hLpos

/-! ## §4. The value-generic capstone deviation, and the EH-target corollaries. -/

/-- **★★★ VALUE-GENERIC MASKED DEVIATION ★★★.**  For a reduced target `V < N`, the value-parametric
    truncated masked readout deviates from `V` by `≤ A·Δ_N(L) + A·2^t` (`A = numP·bits`) — the same
    faithful `O(A·Δ_N(L) + A·2^t)` bound as the single-register capstone (eq:deviated-sum-2), now at an
    arbitrary target value.  `A·Δ_N(L)` is the mod-`L` wraparound (Assumption 1, carried); `A·2^t` is
    the truncation. -/
theorem truncReadoutForValue_deviation (P : Nat → Nat) (numP N bits t V : Nat)
    (hbits : ∀ j, j < numP → 1 < P j ∧ 2 * P j ≤ 2 ^ bits)
    (hco : ∀ i j : Fin numP, i ≠ j → Nat.Coprime (P i.val) (P j.val))
    (hN : 0 < N) (h2t : 2 ^ t ≤ N) (hVN : V < N) (hNL : N ≤ ∏ i : Fin numP, P i.val) :
    modDev N V (truncReadoutForValue P numP N bits t V * 2 ^ t)
      ≤ (numP * bits) * modDev N (∏ i : Fin numP, P i.val) 0 + (numP * bits) * 2 ^ t := by
  rw [truncReadoutForValue_eq_apprAccM P numP N bits t V]
  calc modDev N V (apprAccM (paperAddendForValue P numP bits V) t N (numP * bits) * 2 ^ t)
      ≤ modDev N V (exactAccN (paperAddendForValue P numP bits V) N (numP * bits))
          + modDev N (exactAccN (paperAddendForValue P numP bits V) N (numP * bits))
              (apprAccM (paperAddendForValue P numP bits V) t N (numP * bits) * 2 ^ t) :=
        modDev_triangle N _ _ _ hN
    _ ≤ (numP * bits) * modDev N (∏ i : Fin numP, P i.val) 0 + (numP * bits) * 2 ^ t :=
        Nat.add_le_add
          (paperAddendForValue_wrap_le P numP N bits V hbits hco hN hVN hNL)
          (modDev_apprAccM (paperAddendForValue P numP bits V) N t hN h2t (numP * bits))

/-- **★ EH-TARGET MASKED DEVIATION ★.**  The two-register EH masked readout deviates from the EH
    target `ehCfsTarget g h N x y = (g^x·h^y) % N` by `≤ A·Δ_N(L) + A·2^t`.  This is the CFS
    masked/truncated-approximation guarantee for the two-register EH oracle: the input to Gidney's
    superposition masking (Assumption 2) and the reason a good measurement fibre is a clean residue
    class up to the mask.  Direct corollary of `truncReadoutForValue_deviation` at `V = ehCfsTarget`
    (which is `< N`). -/
theorem ehTruncReadout_deviation (P : Nat → Nat) (numP g h N bits t x y : Nat)
    (hbits : ∀ j, j < numP → 1 < P j ∧ 2 * P j ≤ 2 ^ bits)
    (hco : ∀ i j : Fin numP, i ≠ j → Nat.Coprime (P i.val) (P j.val))
    (hN : 0 < N) (h2t : 2 ^ t ≤ N) (hNL : N ≤ ∏ i : Fin numP, P i.val) :
    modDev N (ehCfsTarget g h N x y) (ehTruncReadout P numP g h N bits t x y * 2 ^ t)
      ≤ (numP * bits) * modDev N (∏ i : Fin numP, P i.val) 0 + (numP * bits) * 2 ^ t := by
  rw [ehTruncReadout_def]
  exact truncReadoutForValue_deviation P numP N bits t (ehCfsTarget g h N x y)
    hbits hco hN h2t (ehCfsTarget_lt g h N x y hN) hNL

/-- **Assumption-1 form.**  Given an explicit modulus-deviation bound `Δ_N(L) ≤ D` (Gidney's
    Assumption 1, main.tex l.346 — carried, never asserted), the EH masked readout deviates from
    `ehCfsTarget g h N x y` by `≤ A·D + A·2^t`. -/
theorem ehTruncReadout_deviation_of_dev_bound (P : Nat → Nat) (numP g h N bits t x y D : Nat)
    (hbits : ∀ j, j < numP → 1 < P j ∧ 2 * P j ≤ 2 ^ bits)
    (hco : ∀ i j : Fin numP, i ≠ j → Nat.Coprime (P i.val) (P j.val))
    (hN : 0 < N) (h2t : 2 ^ t ≤ N) (hNL : N ≤ ∏ i : Fin numP, P i.val)
    (hDev : modDev N (∏ i : Fin numP, P i.val) 0 ≤ D) :
    modDev N (ehCfsTarget g h N x y) (ehTruncReadout P numP g h N bits t x y * 2 ^ t)
      ≤ (numP * bits) * D + (numP * bits) * 2 ^ t :=
  le_trans (ehTruncReadout_deviation P numP g h N bits t x y hbits hco hN h2t hNL) (by gcongr)

#verify_clean truncReadoutForValue_eq_apprAccM
#verify_clean crtRawSumForValue_reconstruct
#verify_clean truncReadoutForValue_deviation
#verify_clean ehTruncReadout_deviation
#verify_clean ehTruncReadout_deviation_of_dev_bound

end FormalRV.CFS

#verify_clean FormalRV.CFS.crtRegister_sum_forValue
#verify_clean FormalRV.CFS.maskedDotVal_crtSteps_mod_forValue
#verify_clean FormalRV.CFS.exactAccN_paperAddendForValue_eq
#verify_clean FormalRV.CFS.crtRawSumForValue_wrap_le_modulus_dev
#verify_clean FormalRV.CFS.paperAddendForValue_wrap_le
