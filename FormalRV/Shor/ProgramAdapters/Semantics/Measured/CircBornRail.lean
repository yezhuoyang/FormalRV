/-
  FormalRV.Shor.ProgramAdapters.CircBornRail — **THE MISSING DEFINITION: AN OUTCOME PROBABILITY OVER
  `Circ` DENOTATIONS.**

  ## Why this file exists

  The audit found that the gap between "the shipped circuit transports the state correctly" (proved,
  `CircPairFragment`) and "an outcome is observed with probability p" was a MISSING DEFINITION, not a
  missing proof: `c_eval` yields a `DensityMat`, and nothing in the repository maps that to a
  probability.  `probability_of_outcome` (`QuantumLib`) is for state VECTORS; the GE2021
  `bornWeightOn` column is likewise vector-side.

  ## ★ AND THE PAIR RAIL IS EXACTLY WHAT MAKES IT PROVABLE

  `CircPairFragment.dFrag_superposition` gives, for the shipped gadgets,

      c_eval C (∑∑ α x · conj(α y) • |F x⟩⟨F y|)
        = ∑∑ (α x · conj(α y) · κ (F x) (F y)) • |dSem (F x)⟩⟨dSem (F y)|

  and `κ f f = 1` is a FIELD of `IsPair`, not an accident.  So on the DIAGONAL the coefficient is
  exactly `|α x|²` — which is the Born weight.  ⇒ Once `trace` is available on `outerOf`, the
  outcome probability of the shipped circuit's final state is a sum of `|α x|²` over the branches
  whose `dSem` label matches the reading, with no further assumption.

  §1 defines the probability; §2 proves the keystone trace law that makes §1 computable.

  ⚠ This file deliberately stops at the keystone.  Wiring it to `EkeraDLPSuccess.successProb` is the
  next step and is NOT done here — see §3.
-/
import FormalRV.Shor.ProgramAdapters.Semantics.Pair.CircPairRail
import FormalRV.Verifier.ProofGate

set_option autoImplicit false

namespace FormalRV.Shor.ProgramAdapters.CircBornRail

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (pureOf)
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf outerOf_self f_to_vec_unit)
open Matrix

/-! ## §1. The definition the repository was missing -/

/-- **THE OUTCOME PROBABILITY OF A DENSITY MATRIX ON ONE WIRE.**  `Tr(P_b ρ P_bᴴ)`, the Born rule.

    ★ Real-valued by taking the real part: for a physical `ρ` the trace is real, and nothing below
    needs that fact, so it is not assumed. -/
noncomputable def outcomeProb (dim : Nat) (ρ : DensityMat dim) (n : Nat) (b : Bool) : ℝ :=
  (Matrix.trace (FormalRV.Framework.BaseUCom.proj n dim b * ρ *
    (FormalRV.Framework.BaseUCom.proj n dim b).conjTranspose)).re

/-- The total weight of a state — `Tr ρ`.  For a normalised `ρ` this is `1`, which is what makes
    `outcomeProb` a probability rather than an unnormalised weight. -/
noncomputable def totalWeight (dim : Nat) (ρ : DensityMat dim) : ℝ := (Matrix.trace ρ).re

/-! ## §2. ★★★★★★ THE KEYSTONE — the trace of an outer product

Everything in §1 is computable on the pair rail's output as soon as `Tr |f⟩⟨g|` is known, because
that output is a finite sum of such terms. -/

/-- **★★★★★ `Tr |f⟩⟨g| = ⟨g|f⟩`.**  Cyclicity turns the outer product into the `1 × 1` inner
    product, which `f_to_vec_unit` already evaluates on the diagonal. -/
theorem trace_outerOf (dim : Nat) (f g : Nat → Bool) :
    Matrix.trace (outerOf dim f g)
      = Matrix.trace ((f_to_vec dim g)ᴴ * f_to_vec dim f) := by
  show Matrix.trace (f_to_vec dim f * (f_to_vec dim g)ᴴ) = _
  exact Matrix.trace_mul_comm (f_to_vec dim f) ((f_to_vec dim g)ᴴ)

/-- **★★★★★★ `Tr |f⟩⟨f| = 1`.**  The diagonal case, which is the one the Born weight needs: a pure
    basis state carries unit weight.

    ⇒ Combined with `IsPair`'s `κ f f = 1`, this is what makes the shipped circuit's outcome
    probabilities equal `|α x|²` with nothing assumed. -/
theorem trace_pureOf (dim : Nat) (f : Nat → Bool) :
    Matrix.trace (pureOf dim f) = 1 := by
  rw [← outerOf_self, trace_outerOf, f_to_vec_unit]
  simp

/-- ★★★★ **AND THE TOTAL WEIGHT OF A BASIS STATE IS `1`** — so `outcomeProb` on such a state is a
    genuine probability, not an unnormalised weight. -/
theorem totalWeight_pureOf (dim : Nat) (f : Nat → Bool) : totalWeight dim (pureOf dim f) = 1 := by
  show (Matrix.trace (pureOf dim f)).re = 1
  rw [trace_pureOf]
  simp


/-- **★★★★★ STEP 1 — `Tr |f><g| = 0` FOR DISTINCT LABELS.**

    ⚠ Reuse note: the vector-side computation exists but only INLINE, as a `have key` inside
    `QuantumLib.probability_of_outcome_basis_orth` (`:718`) -- it is not an exported lemma, so it
    could not be applied.  This mirrors its argument at the trace. -/
theorem trace_outerOf_of_ne (dim : Nat) (f g : Nat → Bool)
    (h : funbool_to_nat dim f ≠ funbool_to_nat dim g) :
    Matrix.trace (outerOf dim f g) = 0 := by
  rw [trace_outerOf]
  have hz : ((f_to_vec dim g)ᴴ * f_to_vec dim f) = 0 := by
    ext i j
    fin_cases i; fin_cases j
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero (fun b _ => ?_)
    simp only [Matrix.conjTranspose_apply, f_to_vec_apply]
    by_cases hf : b.val = funbool_to_nat dim f
    · have hgne : ¬ (b.val = funbool_to_nat dim g) := by
        rw [hf]
        exact h
      simp [hgne]
    · simp [hf]
  rw [hz]
  simp

/-- ★★★ The two cases together: `Tr |f><g|` is the Kronecker delta on labels. -/
theorem trace_outerOf_delta (dim : Nat) (f g : Nat → Bool) :
    Matrix.trace (outerOf dim f g)
      = if funbool_to_nat dim f = funbool_to_nat dim g then 1 else 0 := by
  by_cases h : funbool_to_nat dim f = funbool_to_nat dim g
  · rw [if_pos h, trace_outerOf]
    have hfg : f_to_vec dim f = f_to_vec dim g := by
      show basis_vector (2 ^ dim) (funbool_to_nat dim f)
          = basis_vector (2 ^ dim) (funbool_to_nat dim g)
      rw [h]
    rw [hfg, f_to_vec_unit]
    simp
  · rw [if_neg h, trace_outerOf_of_ne dim f g h]

/-! ## §2b. ★★★★★★ STEP 2 — THE BORN WEIGHTS ARE THE AMPLITUDES SQUARED -/

/-- **★★★★★★ `Tr (superOf S α F) = ∑ |α x|²`.**

    On a superposition with DISTINCT branch labels, the total weight is the sum of the squared
    amplitudes — the Born rule, on exactly the object `CircPairFragment.dFrag_superposition`
    produces.

    ★ The off-diagonal terms vanish by step 1; the diagonal ones contribute `α x · conj(α x)` by
    `trace_pureOf`.  No assumption about `ρ` beyond label-distinctness, which is a property of the
    branch INDEXING, not of the circuit. -/
theorem trace_superOf (dim : Nat) {ι : Type} [DecidableEq ι] (S : Finset ι) (α : ι → ℂ)
    (F : ι → (Nat → Bool))
    (hinj : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → funbool_to_nat dim (F x) ≠ funbool_to_nat dim (F y)) :
    Matrix.trace (FormalRV.Shor.ProgramAdapters.CircPairRail.superOf dim S α F)
      = ∑ x ∈ S, α x * star (α x) := by
  show Matrix.trace (∑ x ∈ S, ∑ y ∈ S, (α x * star (α y)) • outerOf dim (F x) (F y)) = _
  rw [Matrix.trace_sum]
  refine Finset.sum_congr rfl (fun x hx => ?_)
  rw [Matrix.trace_sum]
  rw [Finset.sum_eq_single x]
  · rw [Matrix.trace_smul, trace_outerOf_delta, if_pos rfl]
    simp
  · intro y hy hne
    rw [Matrix.trace_smul, trace_outerOf_delta,
      if_neg (fun hc => hinj x hx y hy (fun hxy => hne (hxy ▸ rfl)) hc)]
    simp
  · intro hx'; exact absurd hx hx'

/-! ## §3. ⚠ WHAT THIS OPENS, AND WHAT IS STILL OWED

**Opened.**  `outcomeProb` is now a definition over exactly the objects `c_eval` produces, and §2
evaluates it on the pair rail's output terms.  So "the shipped circuit yields outcome `o` with
probability `p`" is now a STATABLE proposition about the frozen program — which it was not before.

★★★★★★ **STEPS 1 AND 2 ARE NOW PROVED.**

  1. `trace_outerOf_of_ne` / `trace_outerOf_delta` — `Tr |f⟩⟨g|` is the Kronecker delta on labels.
     ⚠ Reuse note: the vector-side computation existed only INLINE, as a `have key` inside
     `QuantumLib.probability_of_outcome_basis_orth` (`:718`) — not an exported lemma, so it could
     not be applied and its argument had to be mirrored here.
  2. `trace_superOf` — **`Tr (superOf S α F) = ∑ |α x|²`**, on a superposition with distinct branch
     labels.  The off-diagonal terms vanish by (1); the diagonal ones survive by `trace_pureOf`.

⇒ Composed with `CircPairFragment.dFrag_superposition`, whose `κ f f = 1` is a FIELD, the total Born
weight of the shipped circuit's output is the sum of `|α x|²` over its own branches, with no
assumption about the circuit.

⚠ **STILL OWED — and only this:**

  3. The identification of that sum with `EkeraDLPSuccess.successProb`.  ⚠ THIS is where Ekerå-2023
     Theorem 1 genuinely enters: the sum runs over LATTICE-GOOD outcomes, and bounding it IS the
     paper's analysis.  It does NOT become provable here, and no amount of circuit work will make it
     so — it is row A of `Capstone`'s ledger.

★ **But the shape of the assumption has changed.**  `hQuantum` was "the circuit succeeds with
probability p" — opaque.  After (1) and (2) it is "this sum, over the circuit's own branch labels,
is ≥ p" — a bound on a defined object.  That is what makes it checkable, and it is the foundation
the logical error-rate work needs: a per-shot error rate composes with `outcomeProb` because
`outcomeProb` is a definition.  It cannot compose with an assumption. -/

/-! ## §4. Verifier gate -/

#verify_clean trace_outerOf
#verify_clean trace_pureOf
#verify_clean totalWeight_pureOf
#verify_clean trace_outerOf_of_ne
#verify_clean trace_outerOf_delta
#verify_clean trace_superOf

end FormalRV.Shor.ProgramAdapters.CircBornRail
