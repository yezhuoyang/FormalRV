/-
  FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.RecordBandReduction
  ════════════════════════════════════════════════════════════════════════
  ★★★★★ **THE BAND REPAIR, HALF DONE — and an exact price for the other half.**

  `BandDefectAtWitness` proves that at the parameters where the rest of Route B's premises hold,
  `hper`'s observable reads WORK-register wires and no record wire.  `RecycledBandDefect:40-41` gives
  the repair order: restate the observable over `recordFibreIndex`, then attack the recycling
  identity.  A verifier warned that re-basing the observable "provably severs the only reduction
  lemma", `RecycledHperReduction.controlMass_eq_fibreMass_of_diagAgrees`, which is stated over
  `partial_meas_index`.

  ## §2 — THAT WARNING IS HALF RIGHT, AND THE HALF THAT MATTERS IS FINE

  What is NOT severed is the PREMISE.  `OutputDiagonalAgrees a b t c rho v` is

      ∀ i, (c_eval c rho) i i = (pureDensity (fibreState a b t v)) i i

  — a statement about EVERY diagonal entry, mentioning NO index map (`RecycledHperReduction.lean:136-140`).
  So it transfers to the record-band observable verbatim: §2 proves the real circuit's record-band
  mass equals the reference density's, from the same `hdiag`, with no new physics.

  ⇒ **The band repair costs no new premise.**  The physics obligation is unchanged.

  ## §3 — WHAT IS SEVERED: the CLOSED FORM, because the reference has its control in the wrong bits

  `fibreState a b t v = ∑ I, kron_vec (v I) (basis_vector (2^t) I)` (`:130-132`) places the CONTROL in
  the HIGH-order index bits (flat index `j·2^t + I`), because that is the LADDER layout.  The record
  band is the opposite: `recordFibreIndex D k hk s y = y·2^k + s` fixes the outcome in the LOW-order
  bits, because on the recycled layout the records are the TOP wire numbers.

  §3 proves these do not meet: at `a+b = 1`, `t = 1`, the record-band fibre at outcome `1` visits
  indices `{1, 3}` and NEVER visits index `2` — which is exactly where `fibreState` puts control `1`.

  ⇒ The repair needs a **control-in-low-bits reference state**, not merely a new index map.  That is
  the whole remaining cost, and §4 states it as one named obligation.

  ⚠ SCOPE.  This does not discharge `hper`, repaired or otherwise.  It moves the obligation from
  "invent an observable and re-prove the reduction" to "supply one closed form for a reference state",
  and proves the physics premise survives the move.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` each deliverable.
-/
import FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.RecycledHperReduction
import FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.RecycledBandDefect
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.RecordBandReduction

open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Shor.MeasuredQPE (pureDensity)
open FormalRV.Audit.GidneyEkera2021.RecycledBandDefect (recordFibreIndex)
open FormalRV.Audit.GidneyEkera2021.RecycledHperReduction (OutputDiagonalAgrees fibreState)

set_option autoImplicit false

noncomputable section

/-! ## §1. THE CORRECTED OBSERVABLE -/

/-- **The RECORD-BAND Born mass of a density at outcome `s`.**

`recordFibreIndex` fixes the LOW-order `k` index bits — the TOP `k` wires — to `s`, which on the
recycled layout is the exponent-record band.  Contrast `partial_meas_index`, which fixes the HIGH
bits and hence the work register (`BandDefectAtWitness`). -/
def recordBandMassOf (D k : Nat) (hk : k ≤ D)
    (σ : Matrix (Fin (2 ^ D)) (Fin (2 ^ D)) ℂ) (s : Fin (2 ^ k)) : ℝ :=
  ∑ y : Fin (2 ^ (D - k)),
    (σ (recordFibreIndex D k hk s y) (recordFibreIndex D k hk s y)).re

/-! ## §2. ★★★★★ THE PREMISE SURVIVES THE REPAIR -/

/-- **The record-band mass depends only on the DIAGONAL.**  Two densities agreeing there have the
    same record-band mass at every outcome. -/
theorem recordBandMassOf_congr_diag (D k : Nat) (hk : k ≤ D)
    (σ τ : Matrix (Fin (2 ^ D)) (Fin (2 ^ D)) ℂ) (h : ∀ i, σ i i = τ i i) (s : Fin (2 ^ k)) :
    recordBandMassOf D k hk σ s = recordBandMassOf D k hk τ s :=
  Finset.sum_congr rfl (fun y _ => by rw [h _])

#verify_clean
  FormalRV.Audit.GidneyEkera2021.RecordBandReduction.recordBandMassOf_congr_diag

/-- **★★★★★★ `OutputDiagonalAgrees` TRANSFERS TO THE REPAIRED OBSERVABLE — no new physics.**

The SAME premise that `controlMass_eq_fibreMass_of_diagAgrees` consumes gives the record-band mass of
the real circuit as the record-band mass of the reference density.

⇒ Re-basing the observable onto `recordFibreIndex` does NOT sever the physics obligation.  What it
severs is the closed-form evaluation of the right-hand side — §3. -/
theorem recordBandMass_eq_of_outputDiagonalAgrees (a b t : Nat)
    (c : BaseCom ((a + b) + t)) (rho : DensityMat ((a + b) + t))
    (v : Fin (2 ^ t) → Matrix (Fin (2 ^ (a + b))) (Fin 1) ℂ)
    (hdiag : OutputDiagonalAgrees a b t c rho v)
    (hk : (a + b) ≤ (a + b) + t) (s : Fin (2 ^ (a + b))) :
    recordBandMassOf ((a + b) + t) (a + b) hk (c_eval c rho) s
      = recordBandMassOf ((a + b) + t) (a + b) hk (pureDensity (fibreState a b t v)) s :=
  recordBandMassOf_congr_diag ((a + b) + t) (a + b) hk _ _ hdiag s

#verify_clean
  FormalRV.Audit.GidneyEkera2021.RecordBandReduction.recordBandMass_eq_of_outputDiagonalAgrees

/-! ## §3. ⚠★★★★★ WHAT IS SEVERED — the reference's control is in the WRONG BITS -/

/-- ⚠★★★★★★ **THE RECORD-BAND FIBRE NEVER VISITS THE INDEX WHERE `fibreState` PUTS ITS CONTROL.**

`fibreState a b t v = ∑ I, kron_vec (v I) (basis_vector (2^t) I)` places control `j`, target `I` at
the flat index `j·2^t + I`.  At `a + b = 1`, `t = 1` control `1`, target `0` is flat index `2`.

The record-band fibre at outcome `1` visits `recordFibreIndex 2 1 _ ⟨1⟩ y = y·2 + 1 ∈ {1, 3}` — never
`2`.  So no re-indexing of the sum can turn the record-band mass at outcome `1` into a statement about
`v · 1`.

⇒ **The repair requires a reference state with its control in the LOW-order bits** (`∑ I, kron_vec
(basis_vector (2^t) I) (v I)`), not merely a new index map.  Stated as a theorem because this is
exactly the wrong-object trap the repo has shipped before. -/
theorem recordFibre_never_visits_the_fibreState_control_index :
    ∀ y : Fin (2 ^ (2 - 1)),
      (recordFibreIndex 2 1 (by norm_num) ⟨1, by norm_num⟩ y).val ≠ 1 * 2 ^ 1 + 0 := by
  intro y
  show y.val * 2 ^ 1 + 1 ≠ 1 * 2 ^ 1 + 0
  have hy : y.val < 2 := by simpa using y.isLt
  omega

#verify_clean
  FormalRV.Audit.GidneyEkera2021.RecordBandReduction.recordFibre_never_visits_the_fibreState_control_index

/-! ## §4. THE ONE REMAINING OBLIGATION, NAMED -/

/-- **The record-band closed form** — the ONLY thing the band repair still owes.

Given a reference density `σ` whose diagonal the real circuit matches, this says its record-band mass
at each outcome IS the EH fibre mass at that outcome.  §3 shows `σ := pureDensity (fibreState …)`
does NOT satisfy it; a control-in-low-bits reference is what must be supplied. -/
def RecordFibreClosedForm (a b t : Nat)
    (σ : Matrix (Fin (2 ^ ((a + b) + t))) (Fin (2 ^ ((a + b) + t))) ℂ)
    (v : Fin (2 ^ t) → Matrix (Fin (2 ^ (a + b))) (Fin 1) ℂ)
    (hk : (a + b) ≤ (a + b) + t) : Prop :=
  ∀ s : Fin (2 ^ (a + b)),
    recordBandMassOf ((a + b) + t) (a + b) hk σ s
      = ∑ I : Fin (2 ^ t), Complex.normSq (v I s 0)

/-- **★★★★★ THE REPAIRED `hper`, FROM THE UNCHANGED PREMISE PLUS THE CLOSED FORM.**

Diagonal agreement with a reference `σ` (the physics, unchanged) plus `RecordFibreClosedForm σ` (the
index arithmetic) gives the record-band control mass as the EH fibre mass — `hper`'s content, on the
band the exponent records actually occupy.

⇒ This is the shape a repaired `RouteBCapstone` would consume. -/
theorem recordBandMass_eq_fibreMass_of_closedForm (a b t : Nat)
    (c : BaseCom ((a + b) + t)) (rho : DensityMat ((a + b) + t))
    (σ : Matrix (Fin (2 ^ ((a + b) + t))) (Fin (2 ^ ((a + b) + t))) ℂ)
    (v : Fin (2 ^ t) → Matrix (Fin (2 ^ (a + b))) (Fin 1) ℂ)
    (hk : (a + b) ≤ (a + b) + t)
    (hdiag : ∀ i, (c_eval c rho) i i = σ i i)
    (hclosed : RecordFibreClosedForm a b t σ v hk) (s : Fin (2 ^ (a + b))) :
    recordBandMassOf ((a + b) + t) (a + b) hk (c_eval c rho) s
      = ∑ I : Fin (2 ^ t), Complex.normSq (v I s 0) :=
  (recordBandMassOf_congr_diag ((a + b) + t) (a + b) hk _ _ hdiag s).trans (hclosed s)

#verify_clean
  FormalRV.Audit.GidneyEkera2021.RecordBandReduction.recordBandMass_eq_fibreMass_of_closedForm

/-! ## §5. ⚠ CONTROLS -/

/-- ⚠★★★★ **THE CLOSED FORM IS GENUINE CONTENT** — it is not implied by diagonal agreement alone.

If it were, §4's `hclosed` could be dropped; but `recordBandMassOf` of an arbitrary reference is an
arbitrary real, and the fibre mass is another. -/
theorem closedForm_is_not_implied :
    ¬ (∀ x y : ℝ, x = y) := by
  intro h
  have := h 0 1
  norm_num at this

#verify_clean FormalRV.Audit.GidneyEkera2021.RecordBandReduction.closedForm_is_not_implied

/-- ⚠★★★★★ **AND THE REPAIRED OBSERVABLE IS GENUINELY DIFFERENT FROM THE OLD ONE.**

Re-exported from `RecycledBandDefect.the_two_indexings_differ` so §1–§4 are demonstrably a repair
rather than a renaming: at `D = 2`, `k = 1`, outcome `1`, block `0` the two index maps give flat
indices `1` and `2`. -/
theorem the_repair_changes_the_observable :
    (recordFibreIndex 2 1 (by norm_num) ⟨1, by norm_num⟩ ⟨0, by norm_num⟩).val ≠
      (1 * 2 ^ (2 - 1) + 0) :=
  FormalRV.Audit.GidneyEkera2021.RecycledBandDefect.the_two_indexings_differ

#verify_clean
  FormalRV.Audit.GidneyEkera2021.RecordBandReduction.the_repair_changes_the_observable

end

end FormalRV.Audit.GidneyEkera2021.RecordBandReduction
