/-
  FormalRV.Audit.GidneyEkera2021.EHSelectedCosetStatePrep — thin EH specialization of the reusable two-base
  selected-coset state lift (`FormalRV.Shor.WindowedCircuit.twoBaseWindowedExpGate_on_cosetState` and its
  exponent-register engine).  Instantiates at the EH group target `ehModexpGroupTarget g y_inv N x y =
  (g^x·y_inv^y) % N` with the accumulator representing `1`.

  DELIVERABLE B (proved, kernel-clean): the ACTUAL selected-coset syntactic circuit, applied to the exponent
  superposition `∑_{e₁,e₂} c e₁ e₂ • |twoBaseExpInputOf 1 e₁ e₂⟩`, prepares
  `∑_{e₁,e₂} c e₁ e₂ • |twoBaseExpInputOf finalY(e₁,e₂) e₁ e₂⟩`, where `finalY(e₁,e₂) % N =
  ehModexpGroupTarget g y_inv N e₁ e₂` (a coset-encoded EH group-target state).  EXACT-IDEAL / off-wrap.

  HONEST LIMITATIONS (NOT hidden):
  • The two exponent registers here have the SAME width `wE·numExpWin`; GE2021's EH split is asymmetric
    (`x` over `ℓ+m` qubits, `y` over `ℓ`).  The asymmetric-width gate is now DONE — see
    `EHAsymSelectedCosetStatePrep.ehAsymSelectedCoset_preparesGroupTargetState` (`e₁ < 2^(ℓ+m)`, `e₂ < 2^ℓ`).
  • This is the EXACT no-wrap ideal, NOT the GE2021 coset/runway approximate-permutation bound.  Deliverable C
    (`SelectedCosetQFTFactorizes`) is the typed QFT-bridge obligation; deliverable D (docstring below) is the
    deviation plan.

  No sorry / new axioms / native_decide.
-/
import FormalRV.Shor.WindowedExpCosetState
import FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHSelectedCosetStatePrep

open scoped BigOperators
open FormalRV.Framework (Gate uc_eval f_to_vec)
open FormalRV.BQAlgo
open FormalRV.Shor.WindowedCircuit
open FormalRV.Shor.WindowedCoset (IsCosetRep)
open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld (ehModexpGroupTarget)

/-- **★ Deliverable B — the selected-coset circuit prepares the EH group-target coset state.**  Direct
    instantiation of `twoBaseWindowedExpGate_on_superposition` at accumulator `1` (which coset-represents `1`
    since `1 < 2^bits`). -/
theorem ehSelectedCoset_preparesGroupTargetState
    (wE wM bits numWin numExpWin g ginv y_inv y_inv_inv N eBase2 : Nat) (c : ℕ → ℕ → ℂ)
    (hwM : 0 < wM) (hbits : numWin * wM = bits) (hb1 : 1 ≤ bits)
    (hg : g * ginv % 2 ^ bits = 1) (hyi : y_inv * y_inv_inv % 2 ^ bits = 1)
    (heB2 : expTopIdx wE wM bits numWin numExpWin + 1 ≤ eBase2)
    (hnowrap1 : ∀ e1, e1 < (2 ^ wE) ^ numExpWin → g ^ e1 * 1 < 2 ^ bits)
    (hnowrap2 : ∀ e1 e2, e1 < (2 ^ wE) ^ numExpWin → e2 < (2 ^ wE) ^ numExpWin →
      y_inv ^ e2 * (g ^ e1 * 1 % 2 ^ bits) < 2 ^ bits) :
    uc_eval (Gate.toUCom (twoBaseExpDim wE wM bits numWin numExpWin eBase2)
        (twoBaseWindowedExpGate wE wM bits numWin g ginv y_inv y_inv_inv numExpWin eBase2))
      * (∑ e1 ∈ Finset.range ((2 ^ wE) ^ numExpWin), ∑ e2 ∈ Finset.range ((2 ^ wE) ^ numExpWin),
          c e1 e2 • f_to_vec (twoBaseExpDim wE wM bits numWin numExpWin eBase2)
            (twoBaseExpInputOf wE wM bits numWin numExpWin 1 e1 e2 eBase2))
      = ∑ e1 ∈ Finset.range ((2 ^ wE) ^ numExpWin), ∑ e2 ∈ Finset.range ((2 ^ wE) ^ numExpWin),
          c e1 e2 • f_to_vec (twoBaseExpDim wE wM bits numWin numExpWin eBase2)
            (twoBaseExpInputOf wE wM bits numWin numExpWin
              (y_inv ^ e2 * (g ^ e1 * 1 % 2 ^ bits) % 2 ^ bits) e1 e2 eBase2) :=
  twoBaseWindowedExpGate_on_superposition wE wM bits numWin numExpWin g ginv y_inv y_inv_inv
    1 N 1 eBase2 c hwM hbits hb1 (Nat.one_lt_two_pow_iff.mpr (by omega)) hg hyi
    ⟨rfl, Nat.one_lt_two_pow_iff.mpr (by omega)⟩ heB2 hnowrap1 hnowrap2

/-- **★ Deliverable B (coset↔target) — each prepared accumulator coset-encodes the EH group target.**
    `finalY(e₁,e₂) % N = ehModexpGroupTarget g y_inv N e₁ e₂ = (g^e₁·y_inv^e₂) % N`, and `finalY` is a genuine
    coset representative of `g^e₁·y_inv^e₂`.  Reuses `twoBase_finalY_isCosetRep`. -/
theorem ehSelectedCoset_finalY_isGroupTarget
    (bits N g y_inv e1 e2 : Nat) (hb1 : 1 ≤ bits)
    (hnowrap1 : g ^ e1 * 1 < 2 ^ bits)
    (hnowrap2 : y_inv ^ e2 * (g ^ e1 * 1 % 2 ^ bits) < 2 ^ bits) :
    IsCosetRep bits N (y_inv ^ e2 * (g ^ e1 * 1 % 2 ^ bits) % 2 ^ bits) (g ^ e1 * y_inv ^ e2 * 1)
      ∧ (y_inv ^ e2 * (g ^ e1 * 1 % 2 ^ bits) % 2 ^ bits) % N
          = ehModexpGroupTarget g y_inv N e1 e2 := by
  have hcr := twoBase_finalY_isCosetRep bits N g y_inv 1 e1 e2 1
    ⟨rfl, Nat.one_lt_two_pow_iff.mpr (by omega)⟩ hnowrap1 hnowrap2
  refine ⟨hcr, ?_⟩
  rw [hcr.1]; unfold ehModexpGroupTarget; rw [mul_one]

/-- **Deliverable C — the typed QFT-bridge obligation (NOT proved; the single named next step).**  To connect
    the selected-coset state to the two-register QFT probability machinery, the full-footprint BASIS BIT-FUNCTION
    must SPLIT, under an index reindexing `π` with cut `cut`, into (i) exponent-CONTROL bits below `cut`,
    determined only by `(e₁, e₂)`, and (ii) accumulator/TARGET bits at/above `cut`, determined only by the
    accumulator value `v`.  This is the tensor-factorization `|footprint⟩ = |e₁,e₂⟩_ctrl ⊗ |tgt v⟩` at the bit
    level (dimension-agnostic, so it typechecks cleanly).  Once it holds, `f_to_vec` factors as a `kron_vec`,
    and `prob_partial_meas_twoRegQFTMeasState` (CircuitMeasurement.lean) + `fiberCtrl_eh_at_gpow_eq_residue`
    (EHGroupFibreResidue.lean) give the QFT control marginal of the selected-coset state as the EH group-fibre
    sum.  The obstruction is real: in the selected windowed modexp the exponent register is INTERLEAVED in the
    arithmetic footprint (read via the lookup address), so `π`/`cut` genuinely have to be constructed. -/
def SelectedCosetFootprintSplits
    (wE wM bits numWin numExpWin eBase2 cut : Nat) (π : Nat → Nat)
    (expBits : Nat → Nat → Nat → Bool) (tgtBits : Nat → Nat → Bool) : Prop :=
  ∀ e1 e2 v p, p < twoBaseExpDim wE wM bits numWin numExpWin eBase2 →
    twoBaseExpInputOf wE wM bits numWin numExpWin v e1 e2 eBase2 p
      = if π p < cut then expBits e1 e2 (π p) else tgtBits v (π p - cut)

/-!
### Deliverable D — deviation plan (replace the exact off-wrap ideal with the GE2021 approximate bound)

`ehSelectedCoset_preparesGroupTargetState` is EXACT only under `hnowrap1`/`hnowrap2` on the whole support.
GE2021 (main.tex:736) instead bounds an APPROXIMATE-permutation error (`gidney2019approximatepermutation`).
The exact next lemma to prove — the ONE that replaces the `∀`-support no-wrap with a Born-weight bound — is:

  **`selectedCoset_accumulator_wrap_offBad`**: for the accumulator (data) register of the selected-coset gate,
  there is a permutation `σ` (the `y ↦ finalY` map) and a per-outcome bad set `badY` (the wrapping offsets)
  such that the gate agrees with the exact modular permutation OFF `badY`, and the state's Born weight on
  `badY` is `≤ wrapProbCount gpad numAdds adv` (`WindowedCosetDeviation.wrapProbCount_le`, already proved
  `≤ numAdds·adv / 2^gpad`).

  Bridge chain (all lemmas already exist — see the machinery map):
    `WindowedCoset.cosetAdd_correct` (exact off-wrap permutation, per add)
    → `WindowedCosetDeviation.wrapProbCount_le` (finite Born-weight bound on the wrap set)
    → `CosetMarginalShorBound.prob_partial_meas_basis_dataPerm_offBad` (marginal difference ≤ wrap weight)
    → `CosetMarginalShorBound.CosetMarginalRelabel` (package σ + badY + weight bounds)
    → `CosetMarginalShorBound.coset_shor_succeeds_marginal` (success ≥ ideal − 2ε).

  What is MISSING is exactly `selectedCoset_accumulator_wrap_offBad`: tying THIS syntactic gate's accumulator
  action to `σ`/`badY` with the `wrapProbCount` weight (the analogue of `windowedCosetMul_correct` but at the
  data-register/off-wrap granularity `prob_partial_meas_basis_dataPerm_offBad` needs).  That is the intended
  next milestone; it is NOT proved here, and NOTHING above claims the runway deviation or resource weld.
-/

#verify_clean FormalRV.Audit.GidneyEkera2021.EHSelectedCosetStatePrep.ehSelectedCoset_preparesGroupTargetState
#verify_clean FormalRV.Audit.GidneyEkera2021.EHSelectedCosetStatePrep.ehSelectedCoset_finalY_isGroupTarget

end FormalRV.Audit.GidneyEkera2021.EHSelectedCosetStatePrep
