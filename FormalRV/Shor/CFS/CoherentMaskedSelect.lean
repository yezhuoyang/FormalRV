/-
  FormalRV.Shor.CFS.CoherentMaskedSelect — the (smallest non-vacuous) MASKED-STATE bridge for the
  coherent truncated SELECT oracle: the paper's T5 gap, at the fixed-decoded-exponent level.

  Gidney's masked period finding seeds the accumulator with a UNIFORM SUPERPOSITION over a contiguous
  seed window `s ∈ [0, W)`; running the (truncated) modexp maps each seed `s` to output-register value
  `s + fw` (the seed shifted by the clean readout `fw`), so the output-register support is the width-`W`
  window `[fw, fw + W)` — exactly the window underlying `MaskedAmplitude.maskedApprox`.  This file proves
  that map ON THE COHERENT `selectTruncModexp` CIRCUIT, at a FIXED decoded exponent `e₀`:
    * `selectTruncModexp_seed_readout` — on seed `s` (exponent register decoding to `e₀`), the coherent
      circuit's output register decodes to `s + fw` (`fw = truncCleanReadout`), under the explicit
      NO-WRAP hypothesis `fw + W ≤ N≫t`;
    * `selectTruncModexp_masked_support` — the target-decoded output support over the seed window
      `[0, W)` EQUALS the contiguous window `[fw, fw+W)`;
    * `selectTruncModexp_support_eq_maskedApprox` — that support IS the (`Fin.val`-image of the) support
      window `winFin` of `maskedApprox (2^(accBits+1)) 0 fw W`, under the WINDOW-FIT `fw + W ≤ 2^(accBits+1)`;
    * `selectTruncModexp_masked_uc_eval` — `uc_eval (toUCom C)` maps the uniform seed-window input
      superposition to the superposition over the shifted output basis states (linearity of the ONE
      coherent gate).

  HONEST SCOPE: this is the FIXED-`e₀` conditional (the exponent register holds a definite `e₀`, not a
  superposition over `e`) — the reviewer's fallback when the full all-`e` state is too big.  It
  establishes the output-register SUPPORT geometry (a shifted contiguous window) needed by
  `maskedApprox`; it is NOT a full partial-trace equality to `maskedApprox` (the circuit state carries
  residue/exponent ancilla content), and it does NOT prove masked-QPE success.  The deviation of `fw`
  from the ideal `g^{e₀} mod N` is the (separately proven) `selectTruncModexp_deviation` bound.
-/
import FormalRV.Shor.CFS.CoherentTruncSelectModexp
import FormalRV.Shor.CFS.MaskedAmplitude

namespace FormalRV.CFS

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo FormalRV.Arithmetic
open scoped BigOperators

/-! ## §1. Seeded `maskedDotVal`: the closed form and the seed-shift under no-wrap. -/

/-- Closed form of the SEEDED masked dot product: `maskedDotVal … acc0 … = (acc0 + rawSum) mod Q`
    (`rawSum` independent of the seed), via `foldl_mod_modeq` + `maskedDotVal_lt`. -/
theorem maskedDotVal_seed_eq (residueBit : Nat → Nat → Bool) (Q acc0 : Nat) (hQ : 0 < Q)
    (hacc0 : acc0 < Q) (steps : List (Nat × Nat × Nat)) :
    maskedDotVal residueBit Q acc0 steps
      = (acc0 + (steps.map (fun t => if residueBit t.1 t.2.1 then t.2.2 else 0)).sum) % Q := by
  have hmod : maskedDotVal residueBit Q acc0 steps % Q
      = (acc0 + (steps.map (fun t => if residueBit t.1 t.2.1 then t.2.2 else 0)).sum) % Q :=
    foldl_mod_modeq Q (fun t : Nat × Nat × Nat => if residueBit t.1 t.2.1 then t.2.2 else 0)
      steps acc0
  have hlt := maskedDotVal_lt residueBit Q hQ steps acc0 hacc0
  rw [Nat.mod_eq_of_lt hlt] at hmod
  exact hmod

/-- **Seed shift under no-wrap.**  When the seed does not overflow the accumulator
    (`acc0 + maskedDotVal … 0 … < Q`), seeding the accumulator with `acc0` SHIFTS the read-out by
    exactly `acc0`: `maskedDotVal … acc0 … = acc0 + maskedDotVal … 0 …`. -/
theorem maskedDotVal_seed_shift (residueBit : Nat → Nat → Bool) (Q : Nat) (hQ : 0 < Q)
    (steps : List (Nat × Nat × Nat)) (acc0 : Nat)
    (hnw : acc0 + maskedDotVal residueBit Q 0 steps < Q) :
    maskedDotVal residueBit Q acc0 steps = acc0 + maskedDotVal residueBit Q 0 steps := by
  have hf0 : maskedDotVal residueBit Q 0 steps < Q := maskedDotVal_lt residueBit Q hQ steps 0 hQ
  have hacc0 : acc0 < Q := by omega
  have hrs : maskedDotVal residueBit Q 0 steps
      = (steps.map (fun t => if residueBit t.1 t.2.1 then t.2.2 else 0)).sum % Q := by
    rw [maskedDotVal_seed_eq residueBit Q 0 hQ hQ steps, Nat.zero_add]
  rw [maskedDotVal_seed_eq residueBit Q acc0 hQ hacc0 steps, hrs, Nat.add_mod acc0,
      Nat.mod_eq_of_lt hacc0]
  rw [hrs] at hnw
  exact Nat.mod_eq_of_lt hnw

/-! ## §2. The exponent-encoded seed input and its register facts. -/

/-- Encoding lemma: matching every register bit forces `matchesExpB = true`. -/
theorem matchesExpB_of_bits (eBase e₀ : Nat) (f : Nat → Bool) :
    ∀ m, (∀ k, k < m → f (eBase + k) = expBit e₀ k) → matchesExpB eBase e₀ f m = true
  | 0, _ => rfl
  | (k + 1), h => by
      have hIH := matchesExpB_of_bits eBase e₀ f k (fun j hj => h j (Nat.lt_succ_of_lt hj))
      simp only [matchesExpB, hIH, Bool.true_and, beq_iff_eq]
      exact h k (Nat.lt_succ_self k)

/-- The register `[eBase, eBase+m)` holding exactly the bits of `e₀ < 2^m` decodes to `e₀`. -/
theorem decodeExp_of_expBits (eBase m e₀ : Nat) (f : Nat → Bool) (he₀ : e₀ < 2 ^ m)
    (hbits : ∀ k, k < m → f (eBase + k) = expBit e₀ k) : decodeExp eBase m f = e₀ := by
  rw [(matchesExpB_iff_decode eBase f m e₀).mp (matchesExpB_of_bits eBase e₀ f m hbits),
      Nat.mod_eq_of_lt he₀]

/-- The seed-`s` basis input for a FIXED decoded exponent `e₀`: Gidney register at seed `s`, exponent
    register `[gidney25Dim, gidney25Dim+m)` holding the bits of `e₀`, scratch (and above) clean. -/
noncomputable def selectTruncSeedInput (accBits w bits numWin numP m e₀ s : Nat) : Nat → Bool :=
  fun p =>
    if p < gidney25Dim accBits w bits numWin numP then gidney25Input accBits w bits numWin s p
    else if p < gidney25Dim accBits w bits numWin numP + m then
      expBit e₀ (p - gidney25Dim accBits w bits numWin numP)
    else false

theorem selectTruncSeedInput_agree (accBits w bits numWin numP m e₀ s : Nat) :
    ∀ p, p < gidney25Dim accBits w bits numWin numP →
      selectTruncSeedInput accBits w bits numWin numP m e₀ s p
        = gidney25Input accBits w bits numWin s p := by
  intro p hp; simp only [selectTruncSeedInput, if_pos hp]

theorem selectTruncSeedInput_scratch (accBits w bits numWin numP m e₀ s : Nat) :
    ∀ k, k < m → selectTruncSeedInput accBits w bits numWin numP m e₀ s
        (gidney25Dim accBits w bits numWin numP + m + k) = false := by
  intro k _; simp only [selectTruncSeedInput]; rw [if_neg (by omega), if_neg (by omega)]

theorem selectTruncSeedInput_decode (accBits w bits numWin numP m e₀ s : Nat) (he₀ : e₀ < 2 ^ m) :
    decodeExp (gidney25Dim accBits w bits numWin numP) m
      (selectTruncSeedInput accBits w bits numWin numP m e₀ s) = e₀ := by
  refine decodeExp_of_expBits _ m e₀ _ he₀ (fun k hk => ?_)
  simp only [selectTruncSeedInput]
  rw [if_neg (by omega), if_pos (by omega)]
  congr 1
  omega

/-! ## §3. The clean read-out `fw` and the seed→output-window map on the coherent circuit. -/

/-- The paper's CLEAN (`acc0 = 0`) truncated read-out `fw` for exponent `e₀`. -/
noncomputable def truncCleanReadout (P : Nat → Nat) (numP g N m bits t e₀ : Nat) : Nat :=
  maskedDotVal (fun j k => (modexpProd g N m e₀ % P j).testBit k) (N / 2 ^ t) 0
    (truncSteps P numP N bits t)

/-- **★ SEED → SHIFTED OUTPUT on the coherent circuit ★.**  On the seed-`s` input decoding to `e₀`,
    the coherent multiplexer's output register decodes to `s + fw` (`fw = truncCleanReadout`), under the
    NO-WRAP hypothesis `fw + W ≤ N≫t` and `s < W`. -/
theorem selectTruncModexp_seed_readout (P : Nat → Nat) (ainvss : Nat → Nat → Nat)
    (numP w bits numWin g N m accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (hQfit : N / 2 ^ t ≤ 2 ^ accBits)
    (e₀ : Nat) (he₀ : e₀ < 2 ^ m)
    (hP : ∀ j, j < numP → 1 < P j ∧ 2 * P j ≤ 2 ^ bits ∧
      ∀ k, k < m → ainvss j k < P j ∧ residueConst g N (P j) e₀ k * ainvss j k % (P j) = 1)
    (W s : Nat) (hs : s < W) (hnw : truncCleanReadout P numP g N m bits t e₀ + W ≤ N / 2 ^ t) :
    gidney_target_val (accBits + 1)
        (Gate.applyNat (selectTruncModexp P ainvss numP w bits numWin g N m accBits t)
          (selectTruncSeedInput accBits w bits numWin numP m e₀ s))
      = s + truncCleanReadout P numP g N m bits t e₀ := by
  have hQpos : 0 < N / 2 ^ t := Nat.div_pos h2t (Nat.two_pow_pos t)
  have hsQ : s < N / 2 ^ t := by
    have : truncCleanReadout P numP g N m bits t e₀ + W ≤ N / 2 ^ t := hnw
    omega
  rw [selectTruncModexp_readout_seeded P ainvss numP w bits numWin g N m accBits t hnumP hw hbits
        haccBits h2t hQfit s hsQ (selectTruncSeedInput accBits w bits numWin numP m e₀ s)
        (selectTruncSeedInput_agree accBits w bits numWin numP m e₀ s)
        (selectTruncSeedInput_scratch accBits w bits numWin numP m e₀ s) e₀ he₀
        (selectTruncSeedInput_decode accBits w bits numWin numP m e₀ s he₀) hP]
  exact maskedDotVal_seed_shift (fun j k => (modexpProd g N m e₀ % P j).testBit k) (N / 2 ^ t) hQpos
    (truncSteps P numP N bits t) s (by
      have : truncCleanReadout P numP g N m bits t e₀ + W ≤ N / 2 ^ t := hnw
      simp only [truncCleanReadout] at this ⊢; omega)

/-- **★★ COHERENT MASKED-WINDOW SUPPORT ★★.**  The set of target-decoded output values of the coherent
    circuit over the seed window `[0, W)` is EXACTLY the contiguous window `[fw, fw+W)`. -/
theorem selectTruncModexp_masked_support (P : Nat → Nat) (ainvss : Nat → Nat → Nat)
    (numP w bits numWin g N m accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (hQfit : N / 2 ^ t ≤ 2 ^ accBits)
    (e₀ : Nat) (he₀ : e₀ < 2 ^ m)
    (hP : ∀ j, j < numP → 1 < P j ∧ 2 * P j ≤ 2 ^ bits ∧
      ∀ k, k < m → ainvss j k < P j ∧ residueConst g N (P j) e₀ k * ainvss j k % (P j) = 1)
    (W : Nat) (hnw : truncCleanReadout P numP g N m bits t e₀ + W ≤ N / 2 ^ t) :
    (Finset.range W).image (fun s => gidney_target_val (accBits + 1)
        (Gate.applyNat (selectTruncModexp P ainvss numP w bits numWin g N m accBits t)
          (selectTruncSeedInput accBits w bits numWin numP m e₀ s)))
      = Finset.Ico (truncCleanReadout P numP g N m bits t e₀)
          (truncCleanReadout P numP g N m bits t e₀ + W) := by
  ext v
  simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Ico]
  constructor
  · rintro ⟨s, hs, rfl⟩
    rw [selectTruncModexp_seed_readout P ainvss numP w bits numWin g N m accBits t hnumP hw hbits
          haccBits h2t hQfit e₀ he₀ hP W s hs hnw]
    omega
  · rintro ⟨hlo, hhi⟩
    refine ⟨v - truncCleanReadout P numP g N m bits t e₀, by omega, ?_⟩
    rw [selectTruncModexp_seed_readout P ainvss numP w bits numWin g N m accBits t hnumP hw hbits
          haccBits h2t hQfit e₀ he₀ hP W (v - truncCleanReadout P numP g N m bits t e₀) (by omega) hnw]
    omega

/-- The `Fin.val`-image of a fitting window is the integer window. -/
theorem winFin_val_image (D a W : Nat) (h : a + W ≤ D) :
    (winFin D a W).image Fin.val = Finset.Ico a (a + W) := by
  ext v
  simp only [Finset.mem_image, mem_winFin, Finset.mem_Ico]
  constructor
  · rintro ⟨x, ⟨hlo, hhi⟩, rfl⟩; exact ⟨hlo, hhi⟩
  · rintro ⟨hlo, hhi⟩; exact ⟨⟨v, by omega⟩, ⟨hlo, hhi⟩, rfl⟩

/-- **★★ COHERENT SUPPORT = `maskedApprox` WINDOW ★★.**  The coherent circuit's target-decoded output
    support over the seed window IS the `Fin.val`-image of the support window `winFin` of
    `maskedApprox (2^(accBits+1)) 0 fw W` — the paper's approximate masked state, offset by the clean
    read-out `fw`.  (`maskedApprox D 0 fw W = unifSuper W (winFin D fw W)`, so `winFin D fw W` is its
    support.)  Needs the WINDOW-FIT `fw + W ≤ 2^(accBits+1)`. -/
theorem selectTruncModexp_support_eq_maskedApprox (P : Nat → Nat) (ainvss : Nat → Nat → Nat)
    (numP w bits numWin g N m accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (hQfit : N / 2 ^ t ≤ 2 ^ accBits)
    (e₀ : Nat) (he₀ : e₀ < 2 ^ m)
    (hP : ∀ j, j < numP → 1 < P j ∧ 2 * P j ≤ 2 ^ bits ∧
      ∀ k, k < m → ainvss j k < P j ∧ residueConst g N (P j) e₀ k * ainvss j k % (P j) = 1)
    (W : Nat) (hnw : truncCleanReadout P numP g N m bits t e₀ + W ≤ N / 2 ^ t)
    (hfit : truncCleanReadout P numP g N m bits t e₀ + W ≤ 2 ^ (accBits + 1)) :
    (Finset.range W).image (fun s => gidney_target_val (accBits + 1)
        (Gate.applyNat (selectTruncModexp P ainvss numP w bits numWin g N m accBits t)
          (selectTruncSeedInput accBits w bits numWin numP m e₀ s)))
      = (winFin (2 ^ (accBits + 1)) (truncCleanReadout P numP g N m bits t e₀) W).image Fin.val := by
  rw [selectTruncModexp_masked_support P ainvss numP w bits numWin g N m accBits t hnumP hw hbits
        haccBits h2t hQfit e₀ he₀ hP W hnw,
      winFin_val_image (2 ^ (accBits + 1)) (truncCleanReadout P numP g N m bits t e₀) W hfit]

/-! ## §4. Applying `uc_eval` of the ONE coherent gate to the uniform seed-window superposition. -/

/-- **★★ COHERENT MASKED-STATE PREPARATION (linearity) ★★.**  `uc_eval (toUCom C)` of the ONE coherent
    gate maps the uniform seed-window input superposition to the superposition over the shifted output
    basis states — each `s` sent to `applyNat C (seedInput s)`, whose output register decodes to
    `s + fw` (`selectTruncModexp_seed_readout`).  Pure linearity of the single unitary; the coefficients
    `c` are arbitrary (take `c s = 1/√W` for the paper's uniform mask). -/
theorem selectTruncModexp_masked_uc_eval (P : Nat → Nat) (ainvss : Nat → Nat → Nat)
    (numP w bits numWin g N m accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (e₀ W : Nat) (c : Nat → ℂ) :
    uc_eval (Gate.toUCom (selectModexpDim accBits w bits numWin numP m)
          (selectTruncModexp P ainvss numP w bits numWin g N m accBits t))
        * (∑ s ∈ Finset.range W, c s • f_to_vec (selectModexpDim accBits w bits numWin numP m)
            (selectTruncSeedInput accBits w bits numWin numP m e₀ s))
      = ∑ s ∈ Finset.range W, c s • f_to_vec (selectModexpDim accBits w bits numWin numP m)
          (Gate.applyNat (selectTruncModexp P ainvss numP w bits numWin g N m accBits t)
            (selectTruncSeedInput accBits w bits numWin numP m e₀ s)) := by
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [Matrix.mul_smul, selectTruncModexp_uc_eval P ainvss numP w bits numWin g N m accBits t
        hnumP hw hbits haccBits h2t]

/-! ## §5. The OBSERVABLE state embedding: output state = `maskedApprox` pushed through the circuit. -/

/-- **★★★ COHERENT MASKED-STATE EMBEDDING (observable) ★★★.**  Applying `uc_eval (toUCom C)` of the ONE
    coherent gate `C = selectTruncModexp …` to the UNIFORM (`1/√W`) seed-window input superposition
    produces the state `∑_v maskedApprox(v) • |out(v)⟩`, where `out(v)` is the full-register output whose
    TARGET REGISTER reads exactly `v` (`selectTruncModexp_maskedApprox_projection`).  So the output IS
    the `maskedApprox` window state pushed through the circuit's target-value embedding — the amplitude
    on the target-value-`v` branch is exactly `maskedApprox(v)`.  (Window-fit `fw + W ≤ 2^(accBits+1)`;
    reuses `selectTruncModexp_masked_uc_eval` + reindexing the seed window to the output window.) -/
theorem selectTruncModexp_maskedApprox_state_embedding (P : Nat → Nat) (ainvss : Nat → Nat → Nat)
    (numP w bits numWin g N m accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (e₀ W : Nat)
    (hfit : truncCleanReadout P numP g N m bits t e₀ + W ≤ 2 ^ (accBits + 1)) :
    uc_eval (Gate.toUCom (selectModexpDim accBits w bits numWin numP m)
          (selectTruncModexp P ainvss numP w bits numWin g N m accBits t))
        * (∑ s ∈ Finset.range W, (Real.sqrt (W : ℝ) : ℂ)⁻¹
            • f_to_vec (selectModexpDim accBits w bits numWin numP m)
                (selectTruncSeedInput accBits w bits numWin numP m e₀ s))
      = ∑ v : Fin (2 ^ (accBits + 1)),
          maskedApprox (2 ^ (accBits + 1)) 0 (truncCleanReadout P numP g N m bits t e₀) W v
            • f_to_vec (selectModexpDim accBits w bits numWin numP m)
                (Gate.applyNat (selectTruncModexp P ainvss numP w bits numWin g N m accBits t)
                  (selectTruncSeedInput accBits w bits numWin numP m e₀
                    (v.val - truncCleanReadout P numP g N m bits t e₀))) := by
  set fw := truncCleanReadout P numP g N m bits t e₀ with hfdef
  set D := 2 ^ (accBits + 1) with hDdef
  have hD : 0 < D := by rw [hDdef]; exact Nat.two_pow_pos _
  set dim := selectModexpDim accBits w bits numWin numP m with hdimdef
  set C := selectTruncModexp P ainvss numP w bits numWin g N m accBits t with hCdef
  set seed := fun (s : Nat) => selectTruncSeedInput accBits w bits numWin numP m e₀ s with hseeddef
  -- push uc_eval through the uniform seed superposition (linearity of the one gate).
  rw [selectTruncModexp_masked_uc_eval P ainvss numP w bits numWin g N m accBits t
        hnumP hw hbits haccBits h2t e₀ W (fun _ => (Real.sqrt (W : ℝ) : ℂ)⁻¹)]
  -- drop off-window (zero-amplitude) terms, evaluate maskedApprox = 1/√W on the window.
  have hzero : ∀ v ∈ (Finset.univ : Finset (Fin D)), v ∉ winFin D fw W →
      maskedApprox D 0 fw W v • f_to_vec dim (Gate.applyNat C (seed (v.val - fw))) = 0 := by
    intro v _ hv
    have : maskedApprox D 0 fw W v = 0 := by
      simp only [maskedApprox, unifSuper, Nat.zero_add]; rw [if_neg hv]
    rw [this, zero_smul]
  rw [← Finset.sum_subset (Finset.subset_univ (winFin D fw W)) hzero]
  -- reindex the seed window [0,W) to the output window winFin D fw W (folding maskedApprox = 1/√W).
  refine (Finset.sum_nbij' (fun v => v.val - fw) (fun s => ⟨(s + fw) % D, Nat.mod_lt _ hD⟩)
    (fun v hv => ?_) (fun s hs => ?_) (fun v hv => ?_) (fun s hs => ?_) (fun v hv => ?_)).symm
  · rw [mem_winFin] at hv; dsimp only; exact Finset.mem_range.mpr (by omega)
  · rw [Finset.mem_range] at hs; rw [mem_winFin]; dsimp only
    rw [Nat.mod_eq_of_lt (show s + fw < D by omega)]; omega
  · rw [mem_winFin] at hv; apply Fin.ext; dsimp only
    rw [Nat.sub_add_cancel hv.1, Nat.mod_eq_of_lt v.isLt]
  · rw [Finset.mem_range] at hs; dsimp only
    rw [Nat.mod_eq_of_lt (show s + fw < D by omega)]; omega
  · dsimp only
    have hm : maskedApprox D 0 fw W v = (Real.sqrt (W : ℝ) : ℂ)⁻¹ := by
      simp only [maskedApprox, unifSuper, Nat.zero_add]; rw [if_pos hv]
    rw [hm]

/-- **★★ TARGET-REGISTER PROJECTION of the embedding ★★.**  Each `maskedApprox` window index `v` is
    realized by an output basis state whose TARGET REGISTER decodes to exactly `v` — the "projection is
    `maskedApprox`" property that makes `selectTruncModexp_maskedApprox_state_embedding` an observable
    (measure the target register ⇒ the `maskedApprox` distribution). -/
theorem selectTruncModexp_maskedApprox_projection (P : Nat → Nat) (ainvss : Nat → Nat → Nat)
    (numP w bits numWin g N m accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (hQfit : N / 2 ^ t ≤ 2 ^ accBits)
    (e₀ : Nat) (he₀ : e₀ < 2 ^ m)
    (hP : ∀ j, j < numP → 1 < P j ∧ 2 * P j ≤ 2 ^ bits ∧
      ∀ k, k < m → ainvss j k < P j ∧ residueConst g N (P j) e₀ k * ainvss j k % (P j) = 1)
    (W : Nat) (hnw : truncCleanReadout P numP g N m bits t e₀ + W ≤ N / 2 ^ t)
    (v : Fin (2 ^ (accBits + 1)))
    (hv : v ∈ winFin (2 ^ (accBits + 1)) (truncCleanReadout P numP g N m bits t e₀) W) :
    gidney_target_val (accBits + 1)
        (Gate.applyNat (selectTruncModexp P ainvss numP w bits numWin g N m accBits t)
          (selectTruncSeedInput accBits w bits numWin numP m e₀
            (v.val - truncCleanReadout P numP g N m bits t e₀)))
      = v.val := by
  rw [mem_winFin] at hv
  rw [selectTruncModexp_seed_readout P ainvss numP w bits numWin g N m accBits t hnumP hw hbits
        haccBits h2t hQfit e₀ he₀ hP W (v.val - truncCleanReadout P numP g N m bits t e₀)
        (by omega) hnw]
  omega

/-! ## The coherent MASKED-STATE bridge theorems pass the VERIFIER gate (axiom-clean). -/

#verify_clean maskedDotVal_seed_shift
#verify_clean selectTruncModexp_seed_readout
#verify_clean selectTruncModexp_masked_support
#verify_clean selectTruncModexp_support_eq_maskedApprox
#verify_clean selectTruncModexp_masked_uc_eval
#verify_clean selectTruncModexp_maskedApprox_state_embedding
#verify_clean selectTruncModexp_maskedApprox_projection

end FormalRV.CFS

#verify_clean FormalRV.CFS.maskedDotVal_seed_eq
#verify_clean FormalRV.CFS.matchesExpB_of_bits
#verify_clean FormalRV.CFS.decodeExp_of_expBits
#verify_clean FormalRV.CFS.selectTruncSeedInput_agree
#verify_clean FormalRV.CFS.selectTruncSeedInput_scratch
#verify_clean FormalRV.CFS.selectTruncSeedInput_decode
#verify_clean FormalRV.CFS.winFin_val_image
