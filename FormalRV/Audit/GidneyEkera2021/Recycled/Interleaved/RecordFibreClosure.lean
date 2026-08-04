/-
  FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.RecordFibreClosure
  ═══════════════════════════════════════════════════════════════════════
  ★★★★★★ **`RecordFibreClosedForm` IS INHABITED — the band repair's second half, discharged.**

  `RecordBandReduction` left exactly one obligation:

      RecordFibreClosedForm a b t σ v hk  :=
        ∀ s, recordBandMassOf ((a+b)+t) (a+b) hk σ s = ∑ I, ‖v I s‖²

  and proved that `σ := pureDensity (fibreState a b t v)` does NOT satisfy it — `fibreState` places
  its control in the HIGH-order index bits (flat index `j·2^t + I`) while the record band is the LOW
  bits.  A control-in-low-bits reference was needed.

  §1 builds it and §2 proves the closed form, so the obligation is inhabited rather than merely
  stated.  ⇒ Together with `RecordBandReduction.recordBandMass_eq_of_outputDiagonalAgrees` (which
  showed the physics premise transfers unchanged), the band repair is complete as a REDUCTION: what
  remains for `hper` is the physics — that the real recycled circuit's output diagonal matches this
  reference — and nothing further about indices.

  ## Why this is stated at a general `(D, k)` rather than at `(a+b)+t`

  Writing it as `D` with the target block `Fin (2 ^ (D − k))` removes every type cast: the target
  index type IS `D − k` by construction, so no `2 ^ ((a+b)+t−(a+b)) = 2 ^ t` transport appears in the
  proof.  §3 then instantiates to the `(a, b, t)` shape `RecordBandReduction` uses, where the one
  reindex is a `finCongr`.

  ## ⚠ SCOPE — what is and is not claimed

  §1's reference is defined by its DIAGONAL, which is the only thing `recordBandMassOf` reads and the
  only thing `OutputDiagonalAgrees` constrains.  It is therefore the right object for this obligation,
  but it is NOT a pure state and carries no off-diagonal information; a purity-based argument would
  need more.  §4 records that, and records that inhabiting the obligation does not discharge `hper`.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` each deliverable.
-/
import FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.RecordBandReduction
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.RecordFibreClosure

open FormalRV.Framework
open FormalRV.Audit.GidneyEkera2021.RecycledBandDefect
  (recordFibreIndex recordFibreIndex_recovers_outcome)
open FormalRV.Audit.GidneyEkera2021.RecordBandReduction
  (recordBandMassOf RecordFibreClosedForm)

set_option autoImplicit false

noncomputable section

/-! ## §1. THE CONTROL-IN-LOW-BITS REFERENCE -/

/-- The high block of a flat index is below `2 ^ (D − k)`. -/
theorem div_lt_of_lt_pow (D k : Nat) (hk : k ≤ D) (i : Fin (2 ^ D)) :
    i.val / 2 ^ k < 2 ^ (D - k) := by
  refine (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)).mpr ?_
  have : (2 : Nat) ^ (D - k) * 2 ^ k = 2 ^ D := by
    rw [← pow_add]; congr 1; omega
  rw [this]
  exact i.isLt

#verify_clean FormalRV.Audit.GidneyEkera2021.RecordFibreClosure.div_lt_of_lt_pow

/-- **The RECORD-BAND FIBRE REFERENCE.**

The density whose diagonal at flat index `i` is `‖v (i / 2^k) (i % 2^k)‖²` — the CONTROL in the
LOW-order `k` bits (the record band) and the target block in the high bits.  The mirror of
`RecycledHperReduction.fibreState`, which puts the control in the high bits.

⚠ Defined by its diagonal: that is exactly what `recordBandMassOf` reads and what
`OutputDiagonalAgrees` constrains. -/
def recordFibreDensity (D k : Nat) (hk : k ≤ D)
    (v : Fin (2 ^ (D - k)) → Matrix (Fin (2 ^ k)) (Fin 1) ℂ) :
    Matrix (Fin (2 ^ D)) (Fin (2 ^ D)) ℂ :=
  Matrix.diagonal (fun i =>
    ((Complex.normSq (v ⟨i.val / 2 ^ k, div_lt_of_lt_pow D k hk i⟩
        ⟨i.val % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩ 0) : ℝ) : ℂ))

/-! ## §2. ★★★★★★ THE CLOSED FORM -/

/-- **The record-band index recovers its HIGH block by division.**  Companion to
    `recordFibreIndex_recovers_outcome`, which recovers the outcome by `%`. -/
theorem recordFibreIndex_recovers_block (D k : Nat) (hk : k ≤ D)
    (x : Fin (2 ^ k)) (y : Fin (2 ^ (D - k))) :
    (recordFibreIndex D k hk x y).val / 2 ^ k = y.val := by
  show (y.val * 2 ^ k + x.val) / 2 ^ k = y.val
  rw [Nat.mul_comm y.val (2 ^ k), Nat.mul_add_div (Nat.two_pow_pos k),
      Nat.div_eq_of_lt x.isLt, Nat.add_zero]

#verify_clean
  FormalRV.Audit.GidneyEkera2021.RecordFibreClosure.recordFibreIndex_recovers_block

/-- **★★★★★★ THE RECORD-BAND MASS OF THE REFERENCE IS THE FIBRE MASS.**

    `recordBandMassOf D k hk (recordFibreDensity D k hk v) s = ∑ y, ‖v y s‖²`.

At the band index `y·2^k + s` the reference's diagonal is `‖v y s‖²` — the division recovers `y`
(§2's first lemma) and the modulus recovers `s` (`recordFibreIndex_recovers_outcome`).  Summing over
the high block gives the fibre mass at outcome `s`. -/
theorem recordBandMassOf_recordFibreDensity (D k : Nat) (hk : k ≤ D)
    (v : Fin (2 ^ (D - k)) → Matrix (Fin (2 ^ k)) (Fin 1) ℂ) (s : Fin (2 ^ k)) :
    recordBandMassOf D k hk (recordFibreDensity D k hk v) s
      = ∑ y : Fin (2 ^ (D - k)), Complex.normSq (v y s 0) := by
  refine Finset.sum_congr rfl (fun y _ => ?_)
  -- Stated as an implication on an ARBITRARY index so both `rw`s hit exactly the subterms the
  -- definition produces after beta reduction; then discharged at the band index.
  have key : ∀ i : Fin (2 ^ D),
      (⟨i.val / 2 ^ k, div_lt_of_lt_pow D k hk i⟩ : Fin (2 ^ (D - k))) = y →
      (⟨i.val % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩ : Fin (2 ^ k)) = s →
      ((recordFibreDensity D k hk v) i i).re = Complex.normSq (v y s 0) := by
    intro i h1 h2
    unfold recordFibreDensity
    rw [Matrix.diagonal_apply_eq, Complex.ofReal_re, h1, h2]
  exact key (recordFibreIndex D k hk s y)
    (Fin.ext (recordFibreIndex_recovers_block D k hk s y))
    (Fin.ext (recordFibreIndex_recovers_outcome D k hk s y))

#verify_clean
  FormalRV.Audit.GidneyEkera2021.RecordFibreClosure.recordBandMassOf_recordFibreDensity

/-! ## §3. ★★★★★ THE OBLIGATION, INHABITED AT `RecordBandReduction`'s SHAPE -/

/-- **★★★★★★ `RecordFibreClosedForm` IS INHABITED.**

At `D := (a+b)+t`, `k := a+b`, the reference of §1 — built from `v` transported along the
(definitionally trivial) reindex `(a+b)+t − (a+b) = t` — satisfies the obligation
`RecordBandReduction` left open.

⇒ The band repair is complete as a reduction: the observable is corrected, the physics premise is
unchanged (`RecordBandReduction.recordBandMass_eq_of_outputDiagonalAgrees`), and the closed form
exists. -/
theorem recordFibreClosedForm_is_inhabited (a b t : Nat)
    (v : Fin (2 ^ t) → Matrix (Fin (2 ^ (a + b))) (Fin 1) ℂ)
    (hk : (a + b) ≤ (a + b) + t) :
    RecordFibreClosedForm a b t
      (recordFibreDensity ((a + b) + t) (a + b) hk
        (fun y => v (Fin.cast (by rw [Nat.add_sub_cancel_left]) y))) v hk := by
  intro s
  rw [recordBandMassOf_recordFibreDensity ((a + b) + t) (a + b) hk _ s]
  -- reindex the high block `Fin (2 ^ ((a+b)+t − (a+b)))` onto `Fin (2 ^ t)`
  exact Fintype.sum_equiv (finCongr (by rw [Nat.add_sub_cancel_left])) _ _ (fun _ => rfl)

#verify_clean
  FormalRV.Audit.GidneyEkera2021.RecordFibreClosure.recordFibreClosedForm_is_inhabited

/-- **★★★★★★ THE REPAIRED `hper`, FULLY ASSEMBLED FROM THE PHYSICS PREMISE ALONE.**

Diagonal agreement with the §1 reference gives the record-band control mass as the EH fibre mass.
Every index fact is now discharged; the ONLY input is the physics. -/
theorem recordBandMass_eq_fibreMass_of_diag (a b t : Nat)
    (c : BaseCom ((a + b) + t)) (rho : DensityMat ((a + b) + t))
    (v : Fin (2 ^ t) → Matrix (Fin (2 ^ (a + b))) (Fin 1) ℂ)
    (hk : (a + b) ≤ (a + b) + t)
    (hdiag : ∀ i, (FormalRV.Framework.BaseCom.c_eval c rho) i i
      = recordFibreDensity ((a + b) + t) (a + b) hk
          (fun y => v (Fin.cast (by rw [Nat.add_sub_cancel_left]) y)) i i)
    (s : Fin (2 ^ (a + b))) :
    recordBandMassOf ((a + b) + t) (a + b) hk
        (FormalRV.Framework.BaseCom.c_eval c rho) s
      = ∑ I : Fin (2 ^ t), Complex.normSq (v I s 0) :=
  FormalRV.Audit.GidneyEkera2021.RecordBandReduction.recordBandMass_eq_fibreMass_of_closedForm
    a b t c rho _ v hk hdiag (recordFibreClosedForm_is_inhabited a b t v hk) s

#verify_clean
  FormalRV.Audit.GidneyEkera2021.RecordFibreClosure.recordBandMass_eq_fibreMass_of_diag

/-! ## §4. ⚠ CONTROLS -/

/-- ⚠★★★★★ **INHABITING THE OBLIGATION DOES NOT DISCHARGE `hper`.**

§3 supplies the index half.  What remains is `hdiag`: that the REAL recycled circuit's output
diagonal is this reference's.  That is a statement about a circuit, and nothing here proves it — a
density can have any diagonal at all.

Stated so §3 is not read as "the physics is done". -/
theorem diagonal_agreement_is_not_automatic :
    ¬ (∀ (σ τ : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) (i : Fin (2 ^ 1)), σ i i = τ i i) := by
  intro h
  have := h 0 1 ⟨0, by norm_num⟩
  simp [Matrix.one_apply_eq] at this

#verify_clean
  FormalRV.Audit.GidneyEkera2021.RecordFibreClosure.diagonal_agreement_is_not_automatic

/-- ⚠★★★★ **THE REFERENCE IS GENUINELY THE MIRROR** — its control sits in the LOW bits, so at
    `k = 1`, `D = 2` the outcome is recovered by `% 2` and the block by `/ 2`, the opposite of
    `RecycledHperReduction.fibreState`'s `j·2^t + I`.

    Attributable: stated about `recordFibreIndex`'s own recovery equations. -/
theorem the_reference_reads_the_low_bits :
    (recordFibreIndex 2 1 (by norm_num) ⟨1, by norm_num⟩ ⟨1, by norm_num⟩).val % 2 ^ 1 = 1
    ∧ (recordFibreIndex 2 1 (by norm_num) ⟨1, by norm_num⟩ ⟨1, by norm_num⟩).val / 2 ^ 1 = 1 := by
  refine ⟨recordFibreIndex_recovers_outcome 2 1 (by norm_num) _ _,
    recordFibreIndex_recovers_block 2 1 (by norm_num) _ _⟩

#verify_clean
  FormalRV.Audit.GidneyEkera2021.RecordFibreClosure.the_reference_reads_the_low_bits

end

end FormalRV.Audit.GidneyEkera2021.RecordFibreClosure
