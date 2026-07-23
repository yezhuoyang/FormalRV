/-
  FormalRV.Audit.GidneyEkera2021.RunwayOffsetMarginal
  ════════════════════════════════════════════════════════════════════════════
  RUNWAY QUANTUM DEVIATION — ROUND 4: G1′(a) — the offset embedding + tensor input state +
  offset-register MARGINAL, DISCHARGING the reframed realization
  (output offset-marginal = input offset-marginal) via the Round-3 preservation.

  ───────────────────────────────────────────────────────────────────────────
  STEP-0 (coset template + runway placement).
  COSET TEMPLATE (to mirror): `bandEmbed2AtMul` (injective value↦footprint via `funbool_to_nat`),
  `bandEmbed2AtMul_injective` (recover the register by `funbool_to_nat_testBit`), and
  `cosetBandStateTwoAtMul_bornWeightOn_image_factor` (Born weight over the embedding image via
  `Finset.sum_image` — NO density partial trace).  RUNWAY PLACEMENT (round 3): the `gpad`-offset
  register sits DISJOINT at positions `[runwayWidthK gSep k, runwayWidthK gSep k + gpad)`, ABOVE the
  runwayAddK footprint, which `runwayAddK_fixes_above` proves fixed — so `runwayAddK` PRESERVES its
  value (`runwayAddK_preserves_offsetRegVal`).  The full state lives at `rdim = runwayWidthK + gpad`.

  WHAT THIS FILE DELIVERS (round 4 — the realization discharge, PROVEN).
    • `offsetInput` — writes an offset value `v` into the disjoint offset region (base data elsewhere);
      `offsetInput_offsetRegVal` reads it back (`= v`, via `decodeReg_eq_mod_of_testBit`).
    • `offsetEmbed` / `offsetOutEmbed` — the injective offset↦footprint embeddings of the INPUT and the
      runwayAddK OUTPUT (runway analog of `bandEmbed2AtMul`); BOTH injectivities follow from the same
      `offsetRegVal_funbool_congr` helper + the Round-3 offset preservation (output side).
    • `uniformSuperposition_image_eq_sum` — the bridge: a uniform superposition over an injective
      funbool-image equals the explicit uniform sum of `f_to_vec` basis states (so the state-lift and
      `uniformSuperposition_bornWeightOn` compose).
    • `runwayInputState` (the tensor input: uniform over offsets, fixed data) + its offset-marginal
      `runwayInputState_offsetMarginal = |B|/2^gpad` (the coset-mirror single-register factorization).
    • **★ `runway_output_offsetMarginal_eq_input`** — THE DISCHARGE: the offset-marginal of the ACTUAL
      runwayAddK output (`uc_eval · runwayInputState`) EQUALS the input offset-marginal (both `|B|/2^gpad`).
      The output marginal is read on `offsetOutEmbed`, whose offset label is `v` PRESERVED by round-3 —
      so this is genuinely "output offset-marginal = input offset-marginal", discharged via the proven
      preservation, not a re-assumption.

  WHAT REMAINS (G1′(b) — the WRAP COUPLING, next round; NOT forced here).
  The deviation itself: a deposited carry (`kRunwayOccupancy`) reaching the offset register lands the
  wrap on the all-ones offset with weight `1/2^gpad` (round-1 `runwayOffsetState_wrapBad_bornWeight`).
  This file establishes the offset-marginal is PRESERVED (no deviation from the marginal alone); the
  wrap is the separate cross-subsystem coupling, deferred to round 5.

  Kernel-clean: no `sorry`, no `native_decide`, no axioms beyond the prelude.
-/
import FormalRV.Audit.GidneyEkera2021.Modexp.Runway.RunwayOffsetPreserved
import FormalRV.Arithmetic.Windowed.WindowedCircuitCorrect
import FormalRV.Arithmetic.BitReverseVal

namespace FormalRV.Audit.GidneyEkera2021.RunwayOffsetMarginal

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor.CosetBornWeight (bornWeightOn)
open FormalRV.Shor.GidneyInPlace.UniformState (uniformSuperposition uniformSuperposition_bornWeightOn)
open FormalRV.Arithmetic.ObliviousRunwayAdder.RunwayAdderFunctional
  (runwayAddK runwayWidthK runwayAddK_wellTyped wellTyped_mono)
open FormalRV.Audit.GidneyEkera2021.RunwayOffsetPreserved
  (offsetRegVal runwayAddK_preserves_offsetRegVal runwayAddK_applyNat_injective)

/-! ## §1. Setup — the full footprint `rdim` and the state-lift at it. -/

/-- The full footprint: the runwayAddK block `[0, runwayWidthK)` plus the disjoint `gpad`-offset
    register `[runwayWidthK, runwayWidthK + gpad)`. -/
def rdim (gSep k gpad : Nat) : Nat := runwayWidthK gSep k + gpad

/-- runwayAddK is well-typed at the enlarged footprint `rdim` (via `wellTyped_mono`). -/
theorem runwayAddK_wellTyped_rdim (gSep k gpad : Nat) (hk : 0 < k) :
    Gate.WellTyped (rdim gSep k gpad) (runwayAddK gSep k) :=
  wellTyped_mono (runwayAddK_wellTyped gSep k hk) (Nat.le_add_right _ _)

/-- The state-lift at `rdim`: `uc_eval · |f⟩ = |applyNat (runwayAddK) f⟩`. -/
theorem runwayAddK_acts_on_basis_rdim (gSep k gpad : Nat) (hk : 0 < k) (f : Nat → Bool) :
    uc_eval (Gate.toUCom (rdim gSep k gpad) (runwayAddK gSep k)) * f_to_vec (rdim gSep k gpad) f
      = f_to_vec (rdim gSep k gpad) (Gate.applyNat (runwayAddK gSep k) f) :=
  uc_eval_toUCom_acts_on_basis (rdim gSep k gpad) (runwayAddK gSep k)
    (runwayAddK_wellTyped_rdim gSep k gpad hk) f

/-! ## §2. The offset write + readback. -/

/-- Write the `gpad`-bit offset value `v` into the disjoint region `[runwayWidthK, runwayWidthK+gpad)`
    (LSB-first), keeping `base` elsewhere. -/
def offsetInput (gSep k gpad : Nat) (base : Nat → Bool) (v : Fin (2 ^ gpad)) : Nat → Bool :=
  fun p => if runwayWidthK gSep k ≤ p ∧ p < runwayWidthK gSep k + gpad
           then Nat.testBit (v : Nat) (p - runwayWidthK gSep k)
           else base p

/-- **Readback:** the offset register of `offsetInput … v` decodes to `v` (via
    `decodeReg_eq_mod_of_testBit`; `v < 2^gpad`). -/
theorem offsetInput_offsetRegVal (gSep k gpad : Nat) (base : Nat → Bool) (v : Fin (2 ^ gpad)) :
    offsetRegVal gSep k gpad (offsetInput gSep k gpad base v) = (v : Nat) := by
  unfold offsetRegVal
  rw [FormalRV.Shor.WindowedCircuit.decodeReg_eq_mod_of_testBit (fun i => runwayWidthK gSep k + i)
    gpad (v : Nat) (offsetInput gSep k gpad base v) ?_]
  · exact Nat.mod_eq_of_lt v.isLt
  · intro i hi
    unfold offsetInput
    rw [if_pos ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hi (runwayWidthK gSep k)⟩,
        Nat.add_sub_cancel_left]

/-! ## §3. The injective offset↦footprint embeddings (input + runwayAddK output). -/

/-- **The offset-region value is a function of the footprint `funbool_to_nat` index.**  If two inputs
    have equal `funbool_to_nat` (same basis index), they have equal offset-register values — because the
    offset bits are recovered from the index via `funbool_to_nat_testBit`.  The shared injectivity tool. -/
theorem offsetRegVal_funbool_congr (gSep k gpad : Nat) (f f' : Nat → Bool)
    (h : funbool_to_nat (rdim gSep k gpad) f = funbool_to_nat (rdim gSep k gpad) f') :
    offsetRegVal gSep k gpad f = offsetRegVal gSep k gpad f' := by
  unfold offsetRegVal
  apply decodeReg_ext
  intro i hi
  have hpos : rdim gSep k gpad - 1 - (runwayWidthK gSep k + i) < rdim gSep k gpad := by
    unfold rdim; omega
  have hf := funbool_to_nat_testBit (rdim gSep k gpad) f
    (rdim gSep k gpad - 1 - (runwayWidthK gSep k + i)) hpos
  have hf' := funbool_to_nat_testBit (rdim gSep k gpad) f'
    (rdim gSep k gpad - 1 - (runwayWidthK gSep k + i)) hpos
  have harg : rdim gSep k gpad - 1 - (rdim gSep k gpad - 1 - (runwayWidthK gSep k + i))
      = runwayWidthK gSep k + i := by unfold rdim; omega
  rw [harg] at hf hf'
  rw [← hf, ← hf', h]

/-- The INPUT offset embedding: the offset value `v` (with `base` data) as a footprint basis index. -/
noncomputable def offsetEmbed (gSep k gpad : Nat) (base : Nat → Bool) (v : Fin (2 ^ gpad)) :
    Fin (2 ^ rdim gSep k gpad) :=
  ⟨funbool_to_nat (rdim gSep k gpad) (offsetInput gSep k gpad base v), funbool_to_nat_lt _ _⟩

/-- The runwayAddK OUTPUT offset embedding: `applyNat (runwayAddK) (offsetInput … v)` as a basis index. -/
noncomputable def offsetOutEmbed (gSep k gpad : Nat) (base : Nat → Bool) (v : Fin (2 ^ gpad)) :
    Fin (2 ^ rdim gSep k gpad) :=
  ⟨funbool_to_nat (rdim gSep k gpad) (Gate.applyNat (runwayAddK gSep k) (offsetInput gSep k gpad base v)),
   funbool_to_nat_lt _ _⟩

/-- **The input embedding is injective** — distinct offsets → distinct basis indices, since the offset
    value `v` is recovered (`offsetInput_offsetRegVal` + `offsetRegVal_funbool_congr`). -/
theorem offsetEmbed_injective (gSep k gpad : Nat) (base : Nat → Bool) :
    Function.Injective (offsetEmbed gSep k gpad base) := by
  intro v v' h
  have hc := offsetRegVal_funbool_congr gSep k gpad _ _ (congrArg Fin.val h)
  rw [offsetInput_offsetRegVal, offsetInput_offsetRegVal] at hc
  exact Fin.ext hc

/-- **The output embedding is injective** — via the Round-3 offset PRESERVATION
    (`runwayAddK_preserves_offsetRegVal`) recovering `v` from the output index. -/
theorem offsetOutEmbed_injective (gSep k gpad : Nat) (base : Nat → Bool) :
    Function.Injective (offsetOutEmbed gSep k gpad base) := by
  intro v v' h
  have hc := offsetRegVal_funbool_congr gSep k gpad _ _ (congrArg Fin.val h)
  rw [runwayAddK_preserves_offsetRegVal, runwayAddK_preserves_offsetRegVal,
      offsetInput_offsetRegVal, offsetInput_offsetRegVal] at hc
  exact Fin.ext hc

/-! ## §4. The bridge: uniform superposition over an injective funbool-image = explicit `f_to_vec` sum. -/

/-- **★ Bridge.**  A uniform superposition over the injective image `{emb x}` equals the explicit
    uniform sum `∑ x, (1/√m)·|g x⟩` of basis states (with `emb x` the index of `|g x⟩`).  This lets the
    state-lift (linear over the sum) and `uniformSuperposition_bornWeightOn` (Born weight over the image)
    compose. -/
theorem uniformSuperposition_image_eq_sum {m dim : Nat} (g : Fin m → Nat → Bool)
    (emb : Fin m → Fin (2 ^ dim)) (hemb : ∀ x, (emb x : Nat) = funbool_to_nat dim (g x))
    (hinj : Function.Injective emb) :
    uniformSuperposition (2 ^ dim) (Finset.univ.image emb)
      = ∑ x : Fin m, ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) • f_to_vec dim (g x) := by
  have hcard : (Finset.univ.image emb).card = m := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  funext i j
  rw [Matrix.sum_apply]
  -- rewrite each summand to `(1/√m) * (if emb x = i then 1 else 0)`
  have hrhs : ∀ x : Fin m,
      (((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) • f_to_vec dim (g x)) i j
        = ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) * (if emb x = i then (1 : ℂ) else 0) := by
    intro x
    rw [Matrix.smul_apply, smul_eq_mul, f_to_vec, FormalRV.Framework.basis_vector]
    by_cases hx : emb x = i
    · rw [if_pos (show (i : Nat) = funbool_to_nat dim (g x) by rw [← hemb x, hx]), if_pos hx]
    · rw [if_neg (show ¬ (i : Nat) = funbool_to_nat dim (g x) by
            rw [← hemb x]; intro hh; exact hx (Fin.ext hh.symm)), if_neg hx]
  rw [Finset.sum_congr rfl (fun x _ => hrhs x), ← Finset.mul_sum]
  -- the count sum = 1 if i ∈ image else 0
  have hsum : (∑ x : Fin m, (if emb x = i then (1 : ℂ) else 0))
      = (if i ∈ Finset.univ.image emb then (1 : ℂ) else 0) := by
    by_cases hi : i ∈ Finset.univ.image emb
    · obtain ⟨x₀, _, hx₀⟩ := Finset.mem_image.mp hi
      rw [if_pos hi, Finset.sum_eq_single x₀]
      · rw [if_pos hx₀]
      · intro b _ hb; rw [if_neg (fun hbi => hb (hinj (hbi.trans hx₀.symm)))]
      · intro hcon; exact absurd (Finset.mem_univ x₀) hcon
    · rw [if_neg hi]
      apply Finset.sum_eq_zero; intro x _
      rw [if_neg (fun hxi => hi (by rw [← hxi]; exact Finset.mem_image_of_mem emb (Finset.mem_univ x)))]
  rw [hsum, uniformSuperposition, hcard]
  by_cases hi : i ∈ Finset.univ.image emb
  · rw [if_pos hi, if_pos hi, mul_one]
  · rw [if_neg hi, if_neg hi, mul_zero]

/-! ## §5. The tensor input state + its offset-marginal (coset-mirror single-register factorization). -/

/-- The tensor INPUT state: uniform over the `gpad` offsets, fixed `base` data.  `(offset-superposition)
    ⊗ (data)` as an explicit `f_to_vec` sum. -/
noncomputable def runwayInputState (gSep k gpad : Nat) (base : Nat → Bool) :
    Matrix (Fin (2 ^ rdim gSep k gpad)) (Fin 1) ℂ :=
  ∑ v : Fin (2 ^ gpad),
    ((1 / Real.sqrt ((2 ^ gpad : ℕ) : ℝ) : ℝ) : ℂ) • f_to_vec (rdim gSep k gpad) (offsetInput gSep k gpad base v)

/-- The input state IS the uniform superposition over the input embedding image (bridge, §4). -/
theorem runwayInputState_eq_uniform (gSep k gpad : Nat) (base : Nat → Bool) :
    runwayInputState gSep k gpad base
      = uniformSuperposition (2 ^ rdim gSep k gpad) (Finset.univ.image (offsetEmbed gSep k gpad base)) := by
  rw [runwayInputState,
      uniformSuperposition_image_eq_sum (offsetInput gSep k gpad base) (offsetEmbed gSep k gpad base)
        (fun _ => rfl) (offsetEmbed_injective gSep k gpad base)]

/-- **The offset-marginal of the input over an offset-set `B` is `|B|/2^gpad`** — the coset-mirror
    single-register factorization (`bornWeightOn` over the embedding image, NO partial trace). -/
theorem runwayInputState_offsetMarginal (gSep k gpad : Nat) (base : Nat → Bool)
    (B : Finset (Fin (2 ^ gpad))) :
    bornWeightOn (runwayInputState gSep k gpad base) (B.image (offsetEmbed gSep k gpad base))
      = (B.card : ℝ) / 2 ^ gpad := by
  rw [runwayInputState_eq_uniform, uniformSuperposition_bornWeightOn]
  have hsub : B.image (offsetEmbed gSep k gpad base)
      ⊆ Finset.univ.image (offsetEmbed gSep k gpad base) :=
    Finset.image_subset_image (Finset.subset_univ B)
  rw [Finset.inter_eq_left.mpr hsub,
      Finset.card_image_of_injective _ (offsetEmbed_injective gSep k gpad base),
      Finset.card_image_of_injective _ (offsetEmbed_injective gSep k gpad base),
      Finset.card_univ, Fintype.card_fin]
  push_cast
  ring

/-! ## §6. The output state, its offset-marginal, and THE DISCHARGE. -/

/-- The ACTUAL runwayAddK output on the tensor input equals the uniform superposition over the OUTPUT
    embedding image — via the state-lift (linear over the sum) + the bridge (§4). -/
theorem runway_output_eq_uniform (gSep k gpad : Nat) (hk : 0 < k) (base : Nat → Bool) :
    uc_eval (Gate.toUCom (rdim gSep k gpad) (runwayAddK gSep k)) * runwayInputState gSep k gpad base
      = uniformSuperposition (2 ^ rdim gSep k gpad) (Finset.univ.image (offsetOutEmbed gSep k gpad base)) := by
  rw [runwayInputState, Matrix.mul_sum]
  rw [Finset.sum_congr rfl (fun v _ => by
      rw [Matrix.mul_smul, runwayAddK_acts_on_basis_rdim gSep k gpad hk (offsetInput gSep k gpad base v)])]
  rw [uniformSuperposition_image_eq_sum
    (fun v => Gate.applyNat (runwayAddK gSep k) (offsetInput gSep k gpad base v))
    (offsetOutEmbed gSep k gpad base) (fun _ => rfl) (offsetOutEmbed_injective gSep k gpad base)]

/-- **★★ ROUND-4 DISCHARGE — the output offset-marginal EQUALS the input offset-marginal.**  The
    offset-marginal of the ACTUAL runwayAddK output (read on `offsetOutEmbed`, whose offset label is `v`
    PRESERVED by round-3) equals the input offset-marginal — both `|B|/2^gpad`.  Genuinely discharges the
    reframed realization (round 3) via the proven offset preservation; the wrap coupling (b) is next round. -/
theorem runway_output_offsetMarginal_eq_input (gSep k gpad : Nat) (hk : 0 < k) (base : Nat → Bool)
    (B : Finset (Fin (2 ^ gpad))) :
    bornWeightOn (uc_eval (Gate.toUCom (rdim gSep k gpad) (runwayAddK gSep k))
        * runwayInputState gSep k gpad base) (B.image (offsetOutEmbed gSep k gpad base))
      = bornWeightOn (runwayInputState gSep k gpad base) (B.image (offsetEmbed gSep k gpad base)) := by
  rw [runway_output_eq_uniform gSep k gpad hk base, uniformSuperposition_bornWeightOn,
      runwayInputState_offsetMarginal]
  have hsub : B.image (offsetOutEmbed gSep k gpad base)
      ⊆ Finset.univ.image (offsetOutEmbed gSep k gpad base) :=
    Finset.image_subset_image (Finset.subset_univ B)
  rw [Finset.inter_eq_left.mpr hsub,
      Finset.card_image_of_injective _ (offsetOutEmbed_injective gSep k gpad base),
      Finset.card_image_of_injective _ (offsetOutEmbed_injective gSep k gpad base),
      Finset.card_univ, Fintype.card_fin]
  push_cast
  ring

/-- **The output embedding is offset-LABELLED by `v`** (round-3 preservation): the offset value read
    from `offsetOutEmbed … v` is exactly `v`.  So `B.image offsetOutEmbed` is genuinely the
    "offset ∈ B" region of the output — confirming the discharge is a real offset-marginal equality. -/
theorem offsetOutEmbed_offsetRegVal (gSep k gpad : Nat) (base : Nat → Bool) (v : Fin (2 ^ gpad)) :
    offsetRegVal gSep k gpad (Gate.applyNat (runwayAddK gSep k) (offsetInput gSep k gpad base v))
      = (v : Nat) := by
  rw [runwayAddK_preserves_offsetRegVal, offsetInput_offsetRegVal]

#verify_clean FormalRV.Audit.GidneyEkera2021.RunwayOffsetMarginal.offsetInput_offsetRegVal
#verify_clean FormalRV.Audit.GidneyEkera2021.RunwayOffsetMarginal.offsetEmbed_injective
#verify_clean FormalRV.Audit.GidneyEkera2021.RunwayOffsetMarginal.offsetOutEmbed_injective
#verify_clean FormalRV.Audit.GidneyEkera2021.RunwayOffsetMarginal.uniformSuperposition_image_eq_sum
#verify_clean FormalRV.Audit.GidneyEkera2021.RunwayOffsetMarginal.runwayInputState_offsetMarginal
#verify_clean FormalRV.Audit.GidneyEkera2021.RunwayOffsetMarginal.runway_output_eq_uniform
#verify_clean FormalRV.Audit.GidneyEkera2021.RunwayOffsetMarginal.runway_output_offsetMarginal_eq_input
#verify_clean FormalRV.Audit.GidneyEkera2021.RunwayOffsetMarginal.offsetOutEmbed_offsetRegVal

end FormalRV.Audit.GidneyEkera2021.RunwayOffsetMarginal
