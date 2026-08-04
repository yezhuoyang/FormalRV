/-
  FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.RecordBandObligationCollapse
  ════════════════════════════════════════════════════════════════════════════════
  ⚠★★★★★★ **A CORRECTION TO `RecordFibreClosure` — the POINTWISE `hdiag` is the WRONG obligation,
  and it is not needed.**

  `RecordFibreClosure.recordBandMass_eq_fibreMass_of_diag` asks for

      hdiag : ∀ i, (c_eval C rho) i i = recordFibreDensity … i i

  — a POINTWISE identity on every diagonal entry.  I stated it that way and called it "the physics".
  Two things are wrong with that.

  ## 1.  IT IS NOT REQUIRED BY ITS OWN CONSUMER

  `RecordBandReduction.recordBandMass_eq_fibreMass_of_closedForm` takes the reference `σ` as a FREE
  parameter.  Instantiating `σ := c_eval C rho` makes `hdiag` literally `fun _ => rfl`, and the whole
  obligation collapses to the BAND-SUMMED

      RecordFibreClosedForm a b t (c_eval C rho) v hk
        =  ∀ s, recordBandMassOf … (c_eval C rho) s = ∑ I, ‖v I s‖² .

  §1 proves that.  No new lemma, no new plumbing — the free parameter was already there.

  ## 2.  AND THE POINTWISE FORM IS STRICTLY STRONGER — plausibly FALSE for the real circuit

  §2 proves pointwise ⟹ band-summed and that the CONVERSE FAILS: two densities can have identical
  band-sums at every outcome while differing on the diagonal.  So demanding the pointwise form asks
  for more than the chain needs.

  ⚠ And there is a concrete reason to expect it to be FALSE here: the recycled circuit RESETS its
  reused window register, so its output diagonal is supported on a proper subset of indices, while
  `recordFibreDensity` — built from `v` alone — is not.  §3 states the shape of that obstruction
  (a density vanishing where another does not cannot agree pointwise, yet CAN agree band-summed).

  ⇒ **The single remaining obligation is band-summed, on the real channel.**  Attacking the pointwise
  form would be attacking a statement that is both unnecessary and probably false.

  ⚠ SCOPE.  §3 does NOT prove the recycled circuit's diagonal has that support — no theorem here
  mentions `interleavedPerWindowRecycledFFCoh`.  It proves the IMPLICATION shape, so the risk is in
  the kernel rather than in a docstring.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` each deliverable.
-/
import FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.RecordFibreClosure
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.RecordBandObligationCollapse

open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Audit.GidneyEkera2021.RecycledBandDefect (recordFibreIndex)
open FormalRV.Audit.GidneyEkera2021.RecordBandReduction
  (recordBandMassOf RecordFibreClosedForm recordBandMass_eq_fibreMass_of_closedForm)

set_option autoImplicit false

noncomputable section

/-! ## §1. ★★★★★★ THE POINTWISE HYPOTHESIS EVAPORATES -/

/-- **★★★★★★ AT `σ := c_eval C rho` THE DIAGONAL HYPOTHESIS IS `rfl`.**

The repaired `hper` follows from the BAND-SUMMED obligation on the real channel alone.  `hdiag`
disappears because `recordBandMass_eq_fibreMass_of_closedForm`'s reference is a free parameter.

⇒ This supersedes `RecordFibreClosure.recordBandMass_eq_fibreMass_of_diag` as the shape to discharge:
same conclusion, strictly fewer inputs. -/
theorem recordBandMass_eq_fibreMass_of_closedForm_self (a b t : Nat)
    (c : BaseCom ((a + b) + t)) (rho : DensityMat ((a + b) + t))
    (v : Fin (2 ^ t) → Matrix (Fin (2 ^ (a + b))) (Fin 1) ℂ)
    (hk : (a + b) ≤ (a + b) + t)
    (hclosed : RecordFibreClosedForm a b t (c_eval c rho) v hk)
    (s : Fin (2 ^ (a + b))) :
    recordBandMassOf ((a + b) + t) (a + b) hk (c_eval c rho) s
      = ∑ I : Fin (2 ^ t), Complex.normSq (v I s 0) :=
  recordBandMass_eq_fibreMass_of_closedForm a b t c rho (c_eval c rho) v hk (fun _ => rfl) hclosed s

#verify_clean
  FormalRV.Audit.GidneyEkera2021.RecordBandObligationCollapse.recordBandMass_eq_fibreMass_of_closedForm_self

/-! ## §2. THE BAND-SUMMED FORM IS STRICTLY WEAKER -/

/-- **Pointwise diagonal agreement implies the band-summed form.**  So nothing is lost by asking only
    for the latter. -/
theorem closedForm_of_pointwise {D k : Nat} (hk : k ≤ D)
    (σ τ : Matrix (Fin (2 ^ D)) (Fin (2 ^ D)) ℂ) (h : ∀ i, σ i i = τ i i) (s : Fin (2 ^ k)) :
    recordBandMassOf D k hk σ s = recordBandMassOf D k hk τ s :=
  Finset.sum_congr rfl (fun y _ => by rw [h _])

#verify_clean
  FormalRV.Audit.GidneyEkera2021.RecordBandObligationCollapse.closedForm_of_pointwise

/-- ⚠★★★★★ **AND THE CONVERSE FAILS — equal band sums do NOT force equal diagonals.**

At `D = 1`, `k = 0` the band has a single outcome and its mass is the whole diagonal sum, so the
identity matrix and the matrix `diagonal ![2, 0]` have the SAME band mass (`2`) while differing at
index `0`.

⇒ Demanding the pointwise form asks strictly more than the chain consumes. -/
theorem band_sums_do_not_force_equal_diagonals :
    ∃ (σ τ : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ),
      (∀ s : Fin (2 ^ 0), recordBandMassOf 1 0 (by norm_num) σ s
        = recordBandMassOf 1 0 (by norm_num) τ s)
      ∧ ¬ (∀ i, σ i i = τ i i) := by
  classical
  refine ⟨(1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ),
    Matrix.diagonal (fun i => if i = ⟨0, by norm_num⟩ then 2 else 0), ?_, ?_⟩
  · intro s
    show (∑ y : Fin (2 ^ (1 - 0)), _) = (∑ y : Fin (2 ^ (1 - 0)), _)
    simp [recordFibreIndex, Matrix.one_apply, Matrix.diagonal_apply_eq, Fin.sum_univ_two,
      Matrix.diagonal_apply]
  · intro h
    have h0 := h ⟨0, by norm_num⟩
    simp [Matrix.one_apply_eq, Matrix.diagonal_apply_eq] at h0

#verify_clean
  FormalRV.Audit.GidneyEkera2021.RecordBandObligationCollapse.band_sums_do_not_force_equal_diagonals

/-! ## §3. ⚠ WHY THE POINTWISE FORM IS THE WRONG THING TO ATTACK -/

/-- ⚠★★★★★ **A RESET REGISTER MAKES POINTWISE AGREEMENT IMPOSSIBLE — the shape of the obstruction.**

If the real channel's output diagonal VANISHES at some index where the reference's does not, the two
cannot agree pointwise.  The recycled circuit resets its reused window register, so its output is
supported on a proper subset of indices while `recordFibreDensity` — built from `v` alone — is not.

⚠ SCOPE: this proves the IMPLICATION.  It does NOT prove the recycled circuit has that support; no
theorem here mentions `interleavedPerWindowRecycledFFCoh`.  It is stated so the risk to the pointwise
form is recorded in the kernel. -/
theorem vanishing_diagonal_blocks_pointwise_agreement {D : Nat}
    (σ τ : Matrix (Fin (2 ^ D)) (Fin (2 ^ D)) ℂ) (i : Fin (2 ^ D))
    (hσ : σ i i = 0) (hτ : τ i i ≠ 0) : ¬ (∀ j, σ j j = τ j j) := by
  intro h
  exact hτ (by rw [← h i, hσ])

#verify_clean
  FormalRV.Audit.GidneyEkera2021.RecordBandObligationCollapse.vanishing_diagonal_blocks_pointwise_agreement

/-- ★★★ **…yet the BAND-SUMMED form survives a vanishing diagonal**, because it only constrains sums.

Same `D = 1`, `k = 0` witness as §2, with the roles arranged so one diagonal entry is `0`: the band
masses agree while the pointwise identity fails.

⇒ The band-summed obligation is the one that can be true of the real circuit. -/
theorem band_summed_survives_a_zero_diagonal :
    ∃ (σ τ : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) (i : Fin (2 ^ 1)),
      σ i i = 0 ∧ τ i i ≠ 0
      ∧ (∀ s : Fin (2 ^ 0), recordBandMassOf 1 0 (by norm_num) σ s
          = recordBandMassOf 1 0 (by norm_num) τ s) := by
  classical
  refine ⟨Matrix.diagonal (fun i => if i = ⟨0, by norm_num⟩ then 0 else 2),
    Matrix.diagonal (fun i => if i = ⟨0, by norm_num⟩ then 2 else 0), ⟨0, by norm_num⟩, ?_, ?_, ?_⟩
  · simp [Matrix.diagonal_apply_eq]
  · simp [Matrix.diagonal_apply_eq]
  · intro s
    show (∑ y : Fin (2 ^ (1 - 0)), _) = (∑ y : Fin (2 ^ (1 - 0)), _)
    simp [recordFibreIndex, Matrix.diagonal_apply, Fin.sum_univ_two]

#verify_clean
  FormalRV.Audit.GidneyEkera2021.RecordBandObligationCollapse.band_summed_survives_a_zero_diagonal

/-! ## §4. THE CORRECTED SINGLE OBLIGATION -/

/-- **★★★★★★ WHAT IS ACTUALLY LEFT, IN ONE LINE.**

Given the band-summed closed form on the REAL channel, the repaired `hper` holds at every control.
This is `recordBandMass_eq_fibreMass_of_closedForm_self` restated as an implication so the obligation
is nameable on its own. -/
theorem repaired_hper_of_band_summed (a b t : Nat)
    (c : BaseCom ((a + b) + t)) (rho : DensityMat ((a + b) + t))
    (v : Fin (2 ^ t) → Matrix (Fin (2 ^ (a + b))) (Fin 1) ℂ)
    (hk : (a + b) ≤ (a + b) + t) :
    RecordFibreClosedForm a b t (c_eval c rho) v hk →
      ∀ s : Fin (2 ^ (a + b)),
        recordBandMassOf ((a + b) + t) (a + b) hk (c_eval c rho) s
          = ∑ I : Fin (2 ^ t), Complex.normSq (v I s 0) :=
  fun hclosed s => recordBandMass_eq_fibreMass_of_closedForm_self a b t c rho v hk hclosed s

#verify_clean
  FormalRV.Audit.GidneyEkera2021.RecordBandObligationCollapse.repaired_hper_of_band_summed

end

end FormalRV.Audit.GidneyEkera2021.RecordBandObligationCollapse
