/-
  FormalRV.Shor.SelectedCosetDataRefute — B1 analysis: the physical selected-coset data output is NOT the
  ideal coset target state, and the honest route is off-bad marginal transfer (not an exact equality).

  Gap B1 asks whether the physical selected-coset footprint output equals `cosetState target`.  After
  `footprint_full_to_controlBasis`, the physical data factor of a SINGLE input branch `(e1,e2,v)` is
  `f_to_vec dwFull (twoBaseExpInputOfAsym … ∘ controlFrontPerm)` — a single COMPUTATIONAL BASIS vector `|w⟩`
  (one representative), whereas the ideal `cosetState dim N cm target = (1/√2^cm) ∑_{j<2^cm} |target + j·N⟩` is
  a UNIFORM SUPERPOSITION over `2^cm` representatives.

  This file proves the mathematical crux that makes the naive "B1 exact equality" FALSE: a genuine coset state
  (with `≥ 2` representatives, i.e. `cm ≥ 1`) is not equal to ANY basis vector — it has two distinct nonzero
  entries of equal weight, a basis vector has exactly one nonzero entry.  So `selectedCosetData_eq_cosetState`
  is FALSE, and — per the standing directive — we must NOT try to prove "same residue mod N ⇒ same data state"
  (`IsCosetRep` gives only residue equality; it is a semantic cheat to promote it to state equality).

  THE HONEST PIVOT (paper-faithful, GE2021 / Gidney arXiv:1905.08488):  non-modular coset arithmetic is an
  APPROXIMATE encoded permutation.  The physical data and the ideal coset target agree under a data
  permutation `σ` OFF a finite wrap "bad set" (`selectedCosetBad`); the control marginal is then transferred
  within the bad-set Born weight by `prob_partial_meas_basis_dataPerm_offBad` (in `CosetMarginalShorBound`),
  and that Born weight is bounded by the per-add deviation `cosetState_wrap_bornWeight_le` (`= numAdds/2^cm`).
  That approximate-transfer chain — NOT an exact state equality — is the correct B1 closure.  It is coset/runway
  DEVIATION, a strictly weaker claim than the exact coherent ideal-QFT bridge closed in
  `EHCosetEncodedMarginal`.

  Kernel-clean: no `sorry`, no `native_decide`, no axioms beyond the prelude.
-/
import FormalRV.Shor.GidneyInPlace.Primitives.Def.ApproxOp
import FormalRV.Verifier.ProofGate
import Mathlib.Logic.Equiv.Basic

namespace FormalRV.Shor.SelectedCosetDataRefute

open FormalRV.Framework (basis_vector basis_vector_apply)
open FormalRV.SQIRPort (QState)
open FormalRV.Shor.GidneyInPlace.ApproxOp (cosetState)
open FormalRV.Shor.GidneyInPlace.CosetClass (cosetWindow mem_cosetWindow cosetRep_mem_window)

/-- The data-register permutation acting on a state: `(permState σ φ) i = φ (σ⁻¹ i)` (push amplitudes forward
    along `σ`).  A relabeling of the data register — it cannot change the number of nonzero entries. -/
noncomputable def permState {dim : Nat} (σ : Equiv.Perm (Fin dim)) (φ : QState dim) : QState dim :=
  fun i j => φ (σ.symm i) j

/-- **★ A genuine coset state is NOT a basis vector (refutes B1's exact equality).**  With `cm ≥ 1` the window
    has `≥ 2` representatives (`r` and `r+N`), both carrying equal nonzero amplitude `1/√2^cm`.  A basis vector
    has exactly one nonzero entry, so they cannot be equal.  Hence the physical selected-coset per-branch data
    (a single `f_to_vec` basis vector) is NEVER the ideal `cosetState target` — B1 must go through the off-bad
    approximate-transfer route, not an exact state equality. -/
theorem cosetState_ne_basisVector (dim N cm r w : Nat) (hN : 0 < N) (hcm : 1 ≤ cm)
    (hfit : r + (2 ^ cm - 1) * N < dim) :
    cosetState dim N cm r ≠ basis_vector dim w := by
  have h2 : (1 : ℕ) < 2 ^ cm :=
    lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hcm)
  have hrlt : r < dim := by omega
  have hge : N ≤ (2 ^ cm - 1) * N := by
    have h1N : 1 * N ≤ (2 ^ cm - 1) * N := by gcongr; omega
    simpa using h1N
  have hrNlt : r + N < dim := by omega
  have hamp : ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) ≠ 0 := by
    simp only [ne_eq, Complex.ofReal_eq_zero]; positivity
  intro h
  have key : ∀ idx : Fin dim, idx ∈ cosetWindow dim N cm r → idx.val ≠ w → False := by
    intro idx hidx hidxw
    have e := congrFun (congrFun h idx) 0
    rw [show cosetState dim N cm r idx 0 = ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) from by
          unfold cosetState; rw [if_pos hidx],
        basis_vector_apply, if_neg hidxw] at e
    exact hamp e
  by_cases hw : r = w
  · exact key ⟨r + N, hrNlt⟩
      (by rw [mem_cosetWindow dim N cm r hN]; exact ⟨1, h2, by show r + N = r + 1 * N; ring⟩)
      (by show r + N ≠ w; omega)
  · exact key ⟨r, hrlt⟩ (cosetRep_mem_window dim N cm r hN hrlt) (by show r ≠ w; exact hw)

/-- **★★ FEASIBILITY GATE (option B) — a coset state is NOT any DATA-PERMUTATION relabel of a single basis
    vector.**  For `cm ≥ 1`, no fixed data-register permutation `σ` and basis index `w` satisfy
    `cosetState dim N cm r y = |w⟩(σ y)` for all `y`.  Reason: a permutation is a BIJECTION, so it preserves
    support cardinality — the coset state has `≥ 2` nonzero entries (`r` and `r+N`, both in the window), while
    `y ↦ |w⟩(σ y)` has EXACTLY ONE nonzero `y` (the unique `y` with `σ y = w`).

    CONSEQUENCE for the GE2021 bridge: the PHYSICAL selected-coset/runway state is the coset-WINDOW
    superposition `twoBaseAsymCosetInputState` (accumulator over the `2^cm` representatives of a residue —
    `WindowedExpAsymCosetState.twoBaseWindowedExpGateAsym_on_cosetWindowState`, matching GE2021 §"coset
    representation", main.tex ~540/1007), NOT a single representative.  So a fixed `σ` cannot relate it to a
    selected-REPRESENTATIVE basis ideal `|sel r⟩` (that would collapse `2^cm` live reps to one — impossible by
    this theorem).  Hence the `EHSelectedRepOffBad` selected-representative layer is valid generic
    infrastructure but is NOT the physical paper bridge; the physical off-bad relation must be to the
    coset-window / `cosetState` ideal (the `EHCosetEncodedMarginal` layer), where physical and ideal share the
    same `2^cm`-representative support and are related off the wrap set. -/
theorem cosetState_not_dataPerm_of_basisVector (dim N cm r w : Nat) (hN : 0 < N) (hcm : 1 ≤ cm)
    (hfit : r + (2 ^ cm - 1) * N < dim) (σ : Equiv.Perm (Fin dim)) :
    ¬ (∀ y : Fin dim, cosetState dim N cm r y 0 = basis_vector dim w (σ y) 0) := by
  intro hagree
  have h2 : (1 : ℕ) < 2 ^ cm :=
    lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hcm)
  have hrlt : r < dim := by omega
  have hge : N ≤ (2 ^ cm - 1) * N := by
    have h1N : 1 * N ≤ (2 ^ cm - 1) * N := by gcongr; omega
    simpa using h1N
  have hrNlt : r + N < dim := by omega
  have hamp : ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) ≠ 0 := by
    simp only [ne_eq, Complex.ofReal_eq_zero]; positivity
  -- every window representative maps under σ onto the single basis index `w`
  have hcs : ∀ idx : Fin dim, idx ∈ cosetWindow dim N cm r → (σ idx).val = w := by
    intro idx hidx
    have e := hagree idx
    rw [show cosetState dim N cm r idx 0 = ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) from by
          unfold cosetState; rw [if_pos hidx],
        basis_vector_apply] at e
    by_contra hne
    rw [if_neg hne] at e
    exact hamp e
  have hσ1 : (σ ⟨r, hrlt⟩).val = w := hcs ⟨r, hrlt⟩ (cosetRep_mem_window dim N cm r hN hrlt)
  have hσ2 : (σ ⟨r + N, hrNlt⟩).val = w := hcs ⟨r + N, hrNlt⟩
    (by rw [mem_cosetWindow dim N cm r hN]; exact ⟨1, h2, by show r + N = r + 1 * N; ring⟩)
  -- so σ collapses two distinct reps to the same index — impossible for an injection
  have heq : σ ⟨r, hrlt⟩ = σ ⟨r + N, hrNlt⟩ := Fin.ext (hσ1.trans hσ2.symm)
  have hval : r = r + N := congrArg Fin.val (σ.injective heq)
  omega

/-- **★★ GUARDRAIL (state level) — a permuted coset state is NEVER a single basis representative.**  For
    `cm ≥ 1` and ANY data-register permutation `σ`, `permState σ (cosetState dim N cm r) ≠ basis_vector dim w`.
    (Instantiate `w := (sel r).val` for a selected-representative map `sel`.)  Corollary of
    `cosetState_not_dataPerm_of_basisVector` at the state level: `permState` relabels the data register
    bijectively, so it preserves the `≥ 2` nonzero support of a genuine coset superposition, which can never
    equal the single-entry `|w⟩`.

    HARD GUARDRAIL: the selected-representative basis encoding is NOT the GE2021 physical bridge — the physical
    coset-window superposition cannot be mapped to one representative by any fixed data permutation.  Aim the
    physical off-bad relation at the coset-window / `cosetState` ideal instead. -/
theorem cosetState_not_dataPerm_selectedRep (dim N cm r w : Nat) (hN : 0 < N) (hcm : 1 ≤ cm)
    (hfit : r + (2 ^ cm - 1) * N < dim) (σ : Equiv.Perm (Fin dim)) :
    permState σ (cosetState dim N cm r) ≠ basis_vector dim w := by
  intro h
  refine cosetState_not_dataPerm_of_basisVector dim N cm r w hN hcm hfit σ (fun y => ?_)
  have hy := congrFun (congrFun h (σ y)) 0
  simpa only [permState, Equiv.symm_apply_apply] using hy

#verify_clean FormalRV.Shor.SelectedCosetDataRefute.cosetState_ne_basisVector
#verify_clean FormalRV.Shor.SelectedCosetDataRefute.cosetState_not_dataPerm_of_basisVector
#verify_clean FormalRV.Shor.SelectedCosetDataRefute.cosetState_not_dataPerm_selectedRep

end FormalRV.Shor.SelectedCosetDataRefute
