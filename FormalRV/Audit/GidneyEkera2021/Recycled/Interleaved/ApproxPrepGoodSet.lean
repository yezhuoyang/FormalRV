/-
  FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.ApproxPrepGoodSet
  ═════════════════════════════════════════════════════════════════════
  ★★★★★ **THE GOOD-SET APPROXIMATE TRANSFER — and the two things it repairs.**

  `Recycled/Interleaved/ApproxPrepTransfer` states the agree-off-a-bad-set transfer at the AMPLITUDE
  level.  Two defects were found in it on 2026-08-02, and both are proved here rather than described.

  ## DEFECT A — THE TRANSFER IS STATED OVER `Finset.univ`, WHERE IT IS CONTENT-FREE

  `bornWeightOn s B = ∑ i ∈ B, Complex.normSq (s i 0)` (`Shor/CosetBornWeight.lean:82-83`).  So
  `bornWeightOn s Finset.univ` is the state's TOTAL Born mass — `1` for any normalised state.  Both
  `goodMass_transfer_of_agreesOffBad` (`:71`) and `totalWeight_ge_of_bad_le` (`:105`) have that
  quantity on BOTH sides.  §2 proves the consequence: on a normalised state their conclusion follows
  from `r ≤ 1` ALONE, with the agreement hypothesis and the bad-set bound both discarded.  A theorem
  whose conclusion does not need its hypotheses is not carrying the chain.

  ⇒ `goodMass_transfer_of_agreesOffBad` is a TOTAL-mass statement wearing a good-mass name.

  ## DEFECT B — THE GOOD-SET VERSION DID NOT EXIST AT THE AMPLITUDE LEVEL

  `Seam/RecordBandSeamApprox.goodMass_ge_of_bandAgreesOffBad` is the Good-set transfer, but it lives
  on OUTCOME DISTRIBUTIONS `Fin (2^k) → ℝ`.  Nothing anywhere gave `r − δ ≤ bornWeightOn s Good` for
  a proper `Good`, which is the form a state-level prep argument produces.  §1 supplies it, from the
  same `Finset` split the outcome-level version uses.

  ## ⚠ DEFECT C — AND THE ROUTE THAT WAS PROPOSED TO FEED IT IS MATHEMATICALLY IMPOSSIBLE

  The standing plan was: bound the welded oracle's deviation with a `pmDist` bound, convert that to a
  bad-set Born weight, and feed the transfer.  §3 proves the middle step cannot exist.
  `pmDist φ ψ = √(∑ᵢ ‖φᵢ − ψᵢ‖²)` (`Shor/Approx/GracefulDegradation.lean:33-34`) is an ℓ² distance:
  it constrains the SIZE of the discrepancy, never its SUPPORT.  A state perturbed by a tiny amount
  at EVERY coordinate has arbitrarily small `pmDist` and agrees with the ideal NOWHERE — so the only
  `B` satisfying `AgreesOffBad` is `Finset.univ`, at which §1's `δ` is the whole mass and the bound
  is empty.

  ⇒ **No `pmDist ≤ δ → AgreesOffBad s ideal B` lemma exists, and none should be sought.**  An
  agree-off-a-bad-set hypothesis is a SUPPORT claim and has to come from a support-level argument
  (which coordinates the truncated readout can move), not from a norm bound.  Recorded as a theorem
  because a docstring caveat is invisible to the kernel and to the next reader.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` each deliverable.
-/
import FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.ApproxPrepTransfer
import FormalRV.Shor.Approx.GracefulDegradation
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.ApproxPrepGoodSet

open FormalRV.SQIRPort (QState)
open FormalRV.Shor.Approx (pmDist)
open FormalRV.Shor.CosetBornWeight (bornWeightOn bornWeightOn_nonneg)
open FormalRV.Audit.GidneyEkera2021.ApproxPrepTransfer (AgreesOffBad badWeight)

set_option autoImplicit false

noncomputable section

/-! ## §1. ★★★★★ THE GOOD-SET TRANSFER — the statement that was missing -/

/-- `bornWeightOn` splits along any predicate, because it is a `Finset` sum. -/
theorem bornWeightOn_filter_split {dim : Nat} (s : QState dim) (Good B : Finset (Fin dim)) :
    bornWeightOn s (Good.filter (· ∈ B)) + bornWeightOn s (Good.filter (fun i => i ∉ B))
      = bornWeightOn s Good := by
  classical
  simpa [bornWeightOn, Finset.sum_filter] using
    Finset.sum_filter_add_sum_filter_not Good (· ∈ B) (fun i => Complex.normSq (s i 0))

#verify_clean FormalRV.Audit.GidneyEkera2021.ApproxPrepGoodSet.bornWeightOn_filter_split

/-- Off the bad set the two states are literally equal, so they carry equal weight there. -/
theorem bornWeightOn_off_bad_eq {dim : Nat} (s ideal : QState dim) (Good B : Finset (Fin dim))
    (hagree : AgreesOffBad s ideal B) :
    bornWeightOn s (Good.filter (fun i => i ∉ B))
      = bornWeightOn ideal (Good.filter (fun i => i ∉ B)) := by
  classical
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [hagree i (Finset.mem_filter.mp hi).2]

#verify_clean FormalRV.Audit.GidneyEkera2021.ApproxPrepGoodSet.bornWeightOn_off_bad_eq

/-- **★★★★★ THE GOOD-SET APPROXIMATE TRANSFER, AT THE AMPLITUDE LEVEL.**

If the ideal state clears a floor `r` on `Good`, the real state agrees with it off `B`, and the
ideal's weight on `Good ∩ B` is at most `δ`, then the real state clears `r − δ` **on `Good`**.

⇒ This is the amplitude-level analogue of `Seam/RecordBandSeamApprox.goodMass_ge_of_bandAgreesOffBad`
and the statement `ApproxPrepTransfer` was named for but did not prove: its `Good` is a genuine
parameter, not `Finset.univ`. -/
theorem goodWeight_ge_of_agreesOffBad {dim : Nat} (s ideal : QState dim)
    (Good B : Finset (Fin dim)) (hagree : AgreesOffBad s ideal B) (r δ : ℝ)
    (hideal : r ≤ bornWeightOn ideal Good)
    (hbad : bornWeightOn ideal (Good.filter (· ∈ B)) ≤ δ) :
    r - δ ≤ bornWeightOn s Good := by
  classical
  have hs := bornWeightOn_filter_split s Good B
  have hi := bornWeightOn_filter_split ideal Good B
  have hoff := bornWeightOn_off_bad_eq s ideal Good B hagree
  have hnn : 0 ≤ bornWeightOn s (Good.filter (· ∈ B)) := bornWeightOn_nonneg _ _
  linarith

#verify_clean FormalRV.Audit.GidneyEkera2021.ApproxPrepGoodSet.goodWeight_ge_of_agreesOffBad

/-- …and at `Good := Finset.univ` it specialises back to `ApproxPrepTransfer`'s total-mass form, so
    §1 SUBSUMES the existing statement rather than competing with it. -/
theorem goodWeight_at_univ_is_the_total_form {dim : Nat} (s ideal : QState dim)
    (B : Finset (Fin dim)) (hagree : AgreesOffBad s ideal B) (r δ : ℝ)
    (hideal : r ≤ bornWeightOn ideal Finset.univ)
    (hbad : badWeight ideal B ≤ δ) :
    r - δ ≤ bornWeightOn s Finset.univ := by
  classical
  refine goodWeight_ge_of_agreesOffBad s ideal Finset.univ B hagree r δ hideal ?_
  have : (Finset.univ.filter (· ∈ B)) = B := by
    ext i; simp
  rw [this]
  exact hbad

#verify_clean
  FormalRV.Audit.GidneyEkera2021.ApproxPrepGoodSet.goodWeight_at_univ_is_the_total_form

/-! ## §2. ⚠★★★★★ DEFECT A, PROVED — THE `univ` FORM'S CONCLUSION NEEDS NO HYPOTHESES -/

/-- ⚠★★★★★ **THE TOTAL-MASS TRANSFER IS CONTENT-FREE ON A NORMALISED STATE.**

`ApproxPrepTransfer.totalWeight_ge_of_bad_le` concludes `r − δ ≤ bornWeightOn s Finset.univ` from an
agreement hypothesis and a bad-weight bound.  On any normalised state that conclusion follows from
`r ≤ 1` and `0 ≤ δ` alone — this proof mentions neither `AgreesOffBad` nor any bad set.

⇒ The `univ` form cannot be what carries a good-outcome bound through the welded oracle; §1's
`Good`-parameterised version is.  Stated as a theorem so the distinction survives in the kernel. -/
theorem totalWeight_conclusion_needs_no_agreement {dim : Nat} (s : QState dim)
    (hnorm : bornWeightOn s Finset.univ = 1) (r δ : ℝ) (hr : r ≤ 1) (hδ : 0 ≤ δ) :
    r - δ ≤ bornWeightOn s Finset.univ := by
  rw [hnorm]; linarith

#verify_clean
  FormalRV.Audit.GidneyEkera2021.ApproxPrepGoodSet.totalWeight_conclusion_needs_no_agreement

/-- ⚠★★★★ **AND `Good` GENUINELY MATTERS** — the same conclusion on a proper `Good` is FALSE without
    the hypotheses.  Witness: a state with all its mass outside `Good`.

    ⇒ §1 is not §2 renamed; the `Good` parameter is load-bearing. -/
theorem goodWeight_conclusion_does_need_hypotheses :
    ∃ (s : QState 2) (Good : Finset (Fin 2)),
      bornWeightOn s Finset.univ = 1 ∧ bornWeightOn s Good = 0 := by
  classical
  refine ⟨(fun i _ => if i = 0 then (1 : ℂ) else 0), {1}, ?_, ?_⟩ <;>
    · simp [bornWeightOn]

#verify_clean
  FormalRV.Audit.GidneyEkera2021.ApproxPrepGoodSet.goodWeight_conclusion_does_need_hypotheses

/-! ## §3. ⚠★★★★★ DEFECT C, PROVED — A `pmDist` BOUND CANNOT PRODUCE A PROPER BAD SET

`AgreesOffBad s ideal B` demands EXACT equality of amplitudes off `B` — a claim about the SUPPORT of
the discrepancy.  `pmDist` bounds its ℓ² SIZE.  §3 shows no implication between them is available in
the useful direction, however small the bound. -/

/-- ⚠★★★★★ **AN ARBITRARILY SMALL `pmDist` STILL FORCES `B = Finset.univ`.**

For every `ε > 0` there are two states at `pmDist ≤ ε` such that the ONLY bad set off which they
agree is the whole index set.  The witness perturbs EVERY coordinate by `ε/2`.

⇒ At `B = Finset.univ` the `δ` in §1 is `bornWeightOn ideal Good` itself, so `r − δ ≤ …` degenerates
to `0 ≤ bornWeightOn s Good` and the transfer says nothing.  Therefore a `pmDist`/deviation bound is
**not** a route to the seam's agreement hypothesis, at any strength.

⚠ This refutes, as a theorem, the plan "pmDist bound → bad-set Born weight → approximate transfer".
The agreement hypothesis has to be established by a SUPPORT argument — which coordinates the
truncated readout and the carried mask seed can actually move — not by a norm estimate. -/
theorem small_pmDist_forces_the_full_bad_set (ε : ℝ) (hε : 0 < ε) :
    ∃ (s ideal : QState 2),
      pmDist s ideal ≤ ε
      ∧ ∀ B : Finset (Fin 2), AgreesOffBad s ideal B → B = Finset.univ := by
  classical
  refine ⟨(fun _ _ => ((ε / 2 : ℝ) : ℂ)), (fun _ _ => (0 : ℂ)), ?_, ?_⟩
  · -- `pmDist = √(2·(ε/2)²) = √(ε²/2) ≤ √(ε²) = ε`
    show Real.sqrt (∑ _i : Fin 2, Complex.normSq (((ε / 2 : ℝ) : ℂ) - (0 : ℂ))) ≤ ε
    have hone : Complex.normSq (((ε / 2 : ℝ) : ℂ) - (0 : ℂ)) = (ε / 2) * (ε / 2) := by
      rw [sub_zero, Complex.normSq_ofReal]
    have hb : (∑ _i : Fin 2, Complex.normSq (((ε / 2 : ℝ) : ℂ) - (0 : ℂ))) ≤ ε ^ 2 := by
      rw [Finset.sum_const, hone, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      nlinarith [sq_nonneg ε]
    calc Real.sqrt (∑ _i : Fin 2, Complex.normSq (((ε / 2 : ℝ) : ℂ) - (0 : ℂ)))
        ≤ Real.sqrt (ε ^ 2) := Real.sqrt_le_sqrt hb
      _ = ε := Real.sqrt_sq hε.le
  · -- every coordinate differs, so no index may be left out of `B`
    intro B hB
    ext i
    simp only [Finset.mem_univ, iff_true]
    by_contra hi
    have := hB i hi
    simp only at this
    have hne : ((ε / 2 : ℝ) : ℂ) ≠ 0 := by
      simpa using ne_of_gt (by positivity : (0:ℝ) < ε / 2)
    exact hne this

#verify_clean
  FormalRV.Audit.GidneyEkera2021.ApproxPrepGoodSet.small_pmDist_forces_the_full_bad_set

/-- ⚠★★★★ **…AND AT `B = Finset.univ` THE TRANSFER IS EMPTY.**

With the whole index set bad, §1's hypothesis `hbad` forces `δ` to be at least the ideal's entire
mass on `Good`, so `r − δ ≤ 0` and the conclusion is implied by non-negativity alone.

⇒ Together with §3's first theorem: a `pmDist` route yields exactly the useless instance.
Attributable — it is stated about §1's own quantities. -/
theorem transfer_is_empty_at_full_bad_set {dim : Nat} (ideal : QState dim)
    (Good : Finset (Fin dim)) (r δ : ℝ)
    (hideal : r ≤ bornWeightOn ideal Good)
    (hbad : bornWeightOn ideal (Good.filter (· ∈ (Finset.univ : Finset (Fin dim)))) ≤ δ) :
    r - δ ≤ 0 := by
  classical
  have h : (Good.filter (· ∈ (Finset.univ : Finset (Fin dim)))) = Good := by
    ext i; simp
  rw [h] at hbad
  linarith

#verify_clean
  FormalRV.Audit.GidneyEkera2021.ApproxPrepGoodSet.transfer_is_empty_at_full_bad_set

end

end FormalRV.Audit.GidneyEkera2021.ApproxPrepGoodSet
