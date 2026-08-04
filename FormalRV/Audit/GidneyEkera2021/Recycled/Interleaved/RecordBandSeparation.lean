/-
  FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.RecordBandSeparation
  ═════════════════════════════════════════════════════════════════════════
  ⚠★★★★★★ **THE TWO BAND OBSERVABLES ARE DIFFERENT FUNCTIONS — exhibited, on the SHIPPED one.**

  ## What was already proved, and the gap it left

  `RecycledBandDefect.the_two_indexings_differ` shows the two INDEX MAPS disagree: at `D = 2`, `k = 1`,
  outcome `1`, block `0` the flat indices are `1` (record band) and `2` (`partial_meas_index`).  That
  is a statement about `Nat`.

  What nobody had proved is that the two OBSERVABLES differ — that some density is assigned different
  masses by the two readings.  Different index maps do not by themselves give that: a map could be a
  permutation of the same fibre, and every existing "they differ" control in this column is the
  content-free `¬ (∀ x y : ℝ, x = y)` (`RecordBandReduction.closedForm_is_not_implied`), which
  restates its own input and would be provable if the repair changed nothing.

  §3 closes it: an explicit density whose record-band mass is `1` and whose `partial_meas_index` mass
  is `0`, at the same outcome.

  ## ★★★★★★ AND IT IS ABOUT THE SHIPPED OBSERVABLE

  §2's `recycledControlMass_eq_partialMeasBandMassOf` proves — by `rfl` — that the generic
  `partialMeasBandMassOf` of §1 IS the body of `RecycledDirectSuccess.recycledControlMass`.  Without
  that, §3 would be a theorem about a definition this file invented, which is exactly the wrong-object
  trap this repo has shipped before.

  ## ⚠⚠★★★★★★ THE NUMERICS — the separation is not an edge case

  `.recycle_design/validate_record_band_marginal.py` simulates the one-qubit-RECYCLED circuit
  (one window wire reused per exponent bit, each outcome copied to its own record wire by the
  GUARDED cell) against the coherent two-register Ekera–Hastad fibre mass, on full density matrices.

  Validated first (block 0, asserted not printed): CNOT truth table; measurement kills coherences;
  the guarded cell records-and-resets while the bare cell flips a `|0⟩`; coherent phase estimation on
  exact phases `n/2^a` is a delta at `n`; the two index maps differ.

  | reading | max │diff│ vs the EH fibre mass, over 5 instances (a,b,t varied) |
  |---|---|
  | **record band** (`recordFibreIndex`) | **2.8e-16** — MATCH |
  | `partial_meas_index` band (SHIPPED) | 2.5e-01 … 9.1e-01 — MISMATCH |
  | bare (unguarded) reset | 9.5e-02 … 5.7e-01 — MISMATCH |
  | record bit order scrambled | 1.5e-01 … 4.4e-01 — MISMATCH |

  ⇒ Two independent consequences.

  1. The repair TARGET is right: the recycled circuit's record-band marginal reproduces the EH fibre
     mass to machine precision, which is the consequence of the one remaining obligation
     `RecordFibreClosure.recordBandMass_eq_fibreMass_of_diag`'s premise `hdiag`.  That premise is
     `semiclassical-qft-marginal-thread`'s OPEN one-qubit-recycling item.
  2. The shipped reading is not off by a relabelling or a boundary case — it is off by up to `0.91`,
     against a `1/8 = 0.125` success floor.

  ⚠ TWO BUGS IN THE FIRST VERSION OF THAT SCRIPT PRINTED "MISMATCH", AND BOTH WERE MINE:
  an ASCENDING exponent loop (iterative phase estimation must run `2^(n-1)` DOWN to `2^0`, since it
  yields the least significant bit first) and a reversed record-wire assignment (which bit-REVERSES
  the outcome label — `1/8 → 4`, `3/8 → 6`, at probability `1`).  Both were invisible to a random
  instance: the distribution still normalises to `1`.  Only the EXACT-PHASE delta test caught them,
  and the surviving tell was that the sole passing case was `a = b = 1` — the one with no feedback.

  ## ⚠ SCOPE — what §3 does NOT prove

  §3 separates the two observables AT A DENSITY THIS FILE WRITES DOWN.  It does NOT evaluate either
  observable on the real recycled circuit, and it does NOT prove `RecycledDirectSuccess`'s
  `RecycledRealizesQFTIdeal` false — that needs the circuit's own output density, which no theorem
  here constructs.  The table above is SIMULATION EVIDENCE, not kernel-checked.

  What §3 DOES license: the two readings are genuinely different functions of the density, so
  re-pointing the observable at the record band is a change of content, and any theorem stated over
  `partial_meas_index` may not be quoted as a statement about the record band.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` each deliverable.
-/
import FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.RecordBandReduction
import FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.RecycledDirectSuccess
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.RecordBandSeparation

open FormalRV.Framework
open FormalRV.SQIRPort (partial_meas_index)
open FormalRV.Audit.GidneyEkera2021.RecycledBandDefect (recordFibreIndex)
open FormalRV.Audit.GidneyEkera2021.RecordBandReduction (recordBandMassOf)

set_option autoImplicit false

noncomputable section

/-! ## §1. THE SHIPPED READING, AS A GENERIC OBSERVABLE -/

/-- **The `partial_meas_index` band mass** — the outcome in the HIGH-order index bits, i.e. the
    LOW-numbered wires.  This is the body of `RecycledDirectSuccess.recycledControlMass`, lifted off
    the circuit so it can be compared with `recordBandMassOf` at a density of our choosing (§2 proves
    the lift is exact). -/
def partialMeasBandMassOf (D k : Nat) (hdvd : 2 ^ k ∣ 2 ^ D)
    (σ : Matrix (Fin (2 ^ D)) (Fin (2 ^ D)) ℂ) (x : Fin (2 ^ k)) : ℝ :=
  ∑ y : Fin (2 ^ D / 2 ^ k),
    (σ (partial_meas_index hdvd x y) (partial_meas_index hdvd x y)).re

/-! ## §2. ★★★★★★ IT IS THE SHIPPED OBSERVABLE, NOT A LOOKALIKE -/

/-- **★★★★★★ `recycledControlMass` IS `partialMeasBandMassOf` of the recycled output density.**

By `rfl` — it names the summand of `recycledControlMass`'s definition and nothing else.  Stated so §3
is provably about the observable the capstone consumes, rather than about a definition this file
introduced. -/
theorem recycledControlMass_eq_partialMeasBandMassOf
    (S : FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld.EHWeldSetting)
    (wEmax wMmax cm rest N nWin : Nat) (gSchedule ginvSchedule : ℕ → ℕ)
    (hdvd : 2 ^ (FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedTier4.kctrl S wEmax)
      ∣ 2 ^ (FormalRV.Audit.GidneyEkera2021.RecycledEHInterleaved.interleavedDimFF
              wEmax wMmax cm rest nWin))
    (x : Fin (2 ^ (FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedTier4.kctrl S wEmax))) :
    FormalRV.Audit.GidneyEkera2021.RecycledDirectSuccess.recycledControlMass
        S wEmax wMmax cm rest N nWin gSchedule ginvSchedule hdvd x
      = partialMeasBandMassOf
          (FormalRV.Audit.GidneyEkera2021.RecycledEHInterleaved.interleavedDimFF
            wEmax wMmax cm rest nWin)
          (FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedTier4.kctrl S wEmax) hdvd
          (FormalRV.Framework.BaseCom.c_eval
            (FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral.interleavedPerWindowRecycledFFCoh
              wEmax wMmax cm rest N nWin gSchedule ginvSchedule)
            (FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral.pureDensityFF
              (FormalRV.Shor.GidneyInPlace.Capstone.RunwayPrepCore.basis0
                (FormalRV.Audit.GidneyEkera2021.RecycledEHInterleaved.interleavedDimFF
                  wEmax wMmax cm rest nWin)))) x := rfl

#verify_clean
  FormalRV.Audit.GidneyEkera2021.RecordBandSeparation.recycledControlMass_eq_partialMeasBandMassOf

/-! ## §3. ⚠★★★★★★ THE SEPARATING DENSITY -/

/-- **The separating density** — `|1⟩⟨1|` at flat index `1` on `D = 2` wires.

Index `1` is visited by the record-band fibre at outcome `1` (`recordFibreIndex 2 1 _ 1 0 = 1`) and
by NO `partial_meas_index` fibre at outcome `1` (which visits `{2, 3}`). -/
def sepDensity : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ :=
  Matrix.diagonal (fun i => if i.val = 1 then 1 else 0)

/-- Evaluate `sepDensity` on its diagonal by the index's value.  Private helper: both §3 sums reduce
    to this plus an arithmetic fact about the index map. -/
private theorem sep_at (i : Fin (2 ^ 2)) :
    (sepDensity i i).re = if i.val = 1 then (1 : ℝ) else 0 := by
  unfold sepDensity
  rw [Matrix.diagonal_apply_eq]
  by_cases h : i.val = 1 <;> simp [h]

/-- **The record band sees it: mass `1`.**  The fibre at outcome `1` is `{1, 3}`, and the density is
    supported at `1`. -/
theorem recordBandMass_sepDensity :
    recordBandMassOf 2 1 (by norm_num) sepDensity ⟨1, by norm_num⟩ = 1 := by
  show ∑ y : Fin 2,
      (sepDensity (recordFibreIndex 2 1 (by norm_num) ⟨1, by norm_num⟩ y)
        (recordFibreIndex 2 1 (by norm_num) ⟨1, by norm_num⟩ y)).re = 1
  rw [Fin.sum_univ_two, sep_at, sep_at]
  norm_num [recordFibreIndex]

#verify_clean
  FormalRV.Audit.GidneyEkera2021.RecordBandSeparation.recordBandMass_sepDensity

/-- **The shipped band does not: mass `0`.**  Its fibre at outcome `1` is `{2, 3}`, disjoint from the
    density's support. -/
theorem partialMeasBandMass_sepDensity :
    partialMeasBandMassOf 2 1 (by norm_num) sepDensity ⟨1, by norm_num⟩ = 0 := by
  -- bind `hdvd` first: inside the `show` its expected type still has metavariables, so a bare
  -- `by norm_num` cannot elaborate there.  Definitional proof irrelevance makes the `show` match
  -- the goal's own (different) proof term anyway.
  have hd : (2 : ℕ) ^ 1 ∣ 2 ^ 2 := by norm_num
  show ∑ y : Fin 2,
      (sepDensity (partial_meas_index hd ⟨1, by norm_num⟩ y)
        (partial_meas_index hd ⟨1, by norm_num⟩ y)).re = 0
  rw [Fin.sum_univ_two, sep_at, sep_at]
  simp only [FormalRV.Audit.GidneyEkera2021.RecycledBandDefect.partial_meas_index_val 2 1
    (by norm_num) hd]
  norm_num

#verify_clean
  FormalRV.Audit.GidneyEkera2021.RecordBandSeparation.partialMeasBandMass_sepDensity

/-- ⚠★★★★★★ **THE TWO BAND OBSERVABLES ARE DIFFERENT FUNCTIONS OF THE DENSITY.**

At `sepDensity` and outcome `1` they return `1` and `0`.  So re-pointing the observable onto the
record band is a change of CONTENT, and a theorem proved over `partial_meas_index` may not be quoted
as a statement about the record band.

⚠ This does NOT say the shipped reading is wrong on the real circuit — see the module scope note. -/
theorem the_two_band_observables_differ :
    recordBandMassOf 2 1 (by norm_num) sepDensity ⟨1, by norm_num⟩
      ≠ partialMeasBandMassOf 2 1 (by norm_num) sepDensity ⟨1, by norm_num⟩ := by
  rw [recordBandMass_sepDensity, partialMeasBandMass_sepDensity]
  norm_num

#verify_clean
  FormalRV.Audit.GidneyEkera2021.RecordBandSeparation.the_two_band_observables_differ

/-! ## §4. ⚠ CONTROLS AND SCOPE -/

/-- ⚠★★★★★ **THE SEPARATION IS ATTRIBUTABLE, NOT AN ARTEFACT OF A DEGENERATE DENSITY.**

`sepDensity` is a genuine rank-one density: it is supported at exactly one index, and that index is
the one the record-band fibre at outcome `1` visits.  Stated so §3 cannot be dismissed as "the two
sums differ because the matrix was chosen adversarially and is not a state". -/
theorem sepDensity_is_a_rank_one_state :
    sepDensity ⟨1, by norm_num⟩ ⟨1, by norm_num⟩ = 1
      ∧ sepDensity ⟨2, by norm_num⟩ ⟨2, by norm_num⟩ = 0
      ∧ sepDensity ⟨3, by norm_num⟩ ⟨3, by norm_num⟩ = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [sepDensity, Matrix.diagonal_apply_eq]

#verify_clean
  FormalRV.Audit.GidneyEkera2021.RecordBandSeparation.sepDensity_is_a_rank_one_state

/-- ⚠★★★★★ **AND §3 IS NOT A CLAIM ABOUT THE CIRCUIT.**

No theorem in this module evaluates `c_eval` on `interleavedPerWindowRecycledFFCoh`.  §2 identifies
the observable; §3 separates the two observables at a density written down here.  The step from
"different observables" to "the shipped capstone is false" needs the circuit's own output density,
which is `RecordFibreClosure.recordBandMass_eq_fibreMass_of_diag`'s premise `hdiag` — still open.

Stated as a theorem so the module's own headline cannot be over-read. -/
theorem separation_is_not_a_circuit_claim :
    recordBandMassOf 2 1 (by norm_num) sepDensity ⟨1, by norm_num⟩ = 1
      ∧ partialMeasBandMassOf 2 1 (by norm_num) sepDensity ⟨1, by norm_num⟩ = 0 :=
  ⟨recordBandMass_sepDensity, partialMeasBandMass_sepDensity⟩

#verify_clean
  FormalRV.Audit.GidneyEkera2021.RecordBandSeparation.separation_is_not_a_circuit_claim

end

end FormalRV.Audit.GidneyEkera2021.RecordBandSeparation
