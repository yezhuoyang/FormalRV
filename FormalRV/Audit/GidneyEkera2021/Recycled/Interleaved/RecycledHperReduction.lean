/-
  FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.RecycledHperReduction
  ═════════════════════════════════════════════════════════════════════════
  ★★★★★ **`hper` REDUCED TO TWO FACTS ABOUT THE REAL CIRCUIT'S OUTPUT VECTOR.**

  `RecycledFibrePhysicsOnly` left the whole Route-B success bound resting on ONE obligation:

      hper : ∀ good x, recycledControlMass … x = fibreControlMass … x

  i.e. the REAL semiclassical recycled circuit's control Born mass equals the Ekerå–Håstad fibre
  amplitude mass.  A survey found the repo has **zero** theorems about that circuit's output, so
  `hper` had no scaffolding at all.  This module supplies it, without introducing any coherent-QFT
  circuit.

  ## THE REDUCTION

  `recycledControlMass` is a fibre-summed DIAGONAL of a density.  Three existing, circuit-free
  results carry it to an amplitude statement:

  * `MeasuredQPE.partialMeasDensity_eq_fibre_sum` — the fibre-summed diagonal IS `partialMeasDensity`;
  * `MeasuredQPE.partialMeasDensity_outer` — on a PURE density `ψψᴴ` that is `prob_partial_meas … ψ`;
  * `TwoRegisterQFT.prob_partial_meas_basis_sum_kron_orth_fintype` — for a state that regroups as
    `∑ᵢ (control amplitude)ᵢ ⊗ |i⟩` with an orthonormal target basis, the control Born mass is
    `∑ᵢ ‖(control amplitude)ᵢ at x‖²`.  This lemma mentions NO circuit and NO QFT: it is pure
    linear algebra over an arbitrary family, which is exactly why it is usable here.

  ⇒ §2 composes them into a PURE-STATE computation, and §3 states the obligation the REAL circuit
  can actually satisfy.

  ## ⚠ THE CORRECTION THAT MATTERS — PURITY IS FALSE HERE

  An earlier version of this module asked for

      (P) PURITY   — the output density is `ψψᴴ`,
      (R) REGROUP  — `ψ = ∑_I kron_vec (fiberCtrl … I) |I⟩`.

  **(P) is FALSE for the target object.**  `perWindowBodyCoh` (`RecycledEHInterleavedDeferral.lean:376-383`)
  contains `scIQFTAt`, and `scIQFTAt` (`SemiClassicalTwoRegIQFT.lean:119-124`) is a bit-reversal SWAP
  cascade followed by `semiClassicalCountdownAt`, whose stages carry `scCPhase = Com.meas`.  The
  "Coh" twin is coherent only ACROSS windows; the intra-window semiclassical IQFT still MEASURES.  So
  the output is a MIXTURE and no `ψ` exists.  Demanding (P) would have been an unsatisfiable premise —
  the same defect this repo's `Seam/RecordBandSeam` exists to fix.

  ## THE OBLIGATION THE REAL CIRCUIT CAN MEET

  A Born-probability statement reads only the DIAGONAL, and a mixed state can match a pure state's
  diagonal.  So the honest obligation is

      (D) DIAGONAL AGREEMENT — `∀ i, (c_eval c rho) i i = (pureDensity Ψ) i i`,
          where `Ψ := ∑_I kron_vec (fiberCtrl … I) |I⟩`.

  §3 proves (D) suffices.  (D) is implied by (P)+(R) but does NOT require purity, so it is available
  to a measuring circuit.  It is still the genuine physics: it says the real circuit's outcome
  statistics are the EH fibre statistics.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` each deliverable.
-/
import FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.RecycledFibrePhysicsOnly
import FormalRV.Audit.GidneyEkera2021.Oracle.Measured.EHMeasuredUnarySemiClassical
import FormalRV.QFT.TwoRegisterQFT.EncodedTargetMarginal
import FormalRV.QFT.TwoRegisterQFT.CircuitMeasurement
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.RecycledHperReduction

open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.SQIRPort (prob_partial_meas partial_meas_index)
open FormalRV.Shor.MeasuredQPE (partialMeasDensity pureDensity partialMeasDensity_outer)
open FormalRV.Audit.GidneyEkera2021.EHMeasuredUnarySemiClassical (partialMeasDensity_eq_fibre_sum)
open FormalRV.QFT.TwoRegisterQFT (prob_partial_meas_basis_sum_kron_orth_fintype
  target_basis_orthonormal)

set_option autoImplicit false

noncomputable section

/-! ## §1. THE TWO NAMED FACTS ABOUT THE REAL CIRCUIT'S OUTPUT -/

/-- **(P) PURITY** — the circuit's output density is the outer product of a vector.

Structural, not physical: a measurement-free command on a pure input stays pure. -/
def OutputIsPure {D : Nat} (c : BaseCom D) (rho : DensityMat D)
    (ψ : Matrix (Fin (2 ^ D)) (Fin 1) ℂ) : Prop :=
  c_eval c rho = pureDensity ψ

/-- **(R) REGROUP** — the output vector is the fibre decomposition: for each target value `I`, a
    control amplitude `v I` tensored with the target basis state `|I⟩`.

This is the physics.  `v` is intended to be `fiberCtrl a b t (ehInput …) (ehModexpGroupTarget …)`,
which is a closed-form amplitude sum — no circuit. -/
def OutputRegroups (a b t : Nat) (ψ : Matrix (Fin (2 ^ ((a + b) + t))) (Fin 1) ℂ)
    (v : Fin (2 ^ t) → Matrix (Fin (2 ^ (a + b))) (Fin 1) ℂ) : Prop :=
  ψ = ∑ I : Fin (2 ^ t), kron_vec (v I) (basis_vector (2 ^ t) I.val)

/-! ## §2. ★★★★★ THE REDUCTION -/

/-- **★★★★★ PURITY + REGROUPING ⟹ THE CONTROL MASS IS THE FIBRE MASS.**

The fibre-summed diagonal of the output density at control `s` equals `∑_I ‖v I at s‖²`.

That left-hand side is exactly `recycledControlMass`'s body, and — at
`v := fiberCtrl a b t (ehInput …) (ehModexpGroupTarget …)` — the right-hand side is exactly
`fibreControlMass`'s body.  So this IS `hper`, modulo instantiation.

Every step is a pre-existing circuit-free lemma; nothing here introduces a QFT circuit. -/
theorem controlMass_eq_fibreMass_of_pure_regroup (a b t : Nat)
    (c : BaseCom ((a + b) + t)) (rho : DensityMat ((a + b) + t))
    (ψ : Matrix (Fin (2 ^ ((a + b) + t))) (Fin 1) ℂ)
    (v : Fin (2 ^ t) → Matrix (Fin (2 ^ (a + b))) (Fin 1) ℂ)
    (hpure : OutputIsPure c rho ψ)
    (hregroup : OutputRegroups a b t ψ v)
    (hdvd : 2 ^ (a + b) ∣ 2 ^ ((a + b) + t))
    (s : Nat) (hs : s < 2 ^ (a + b)) :
    (∑ y : Fin (2 ^ ((a + b) + t) / 2 ^ (a + b)),
        ((c_eval c rho) (partial_meas_index hdvd ⟨s, hs⟩ y)
                        (partial_meas_index hdvd ⟨s, hs⟩ y)).re)
      = ∑ I : Fin (2 ^ t), Complex.normSq (v I ⟨s, hs⟩ 0) := by
  rw [← partialMeasDensity_eq_fibre_sum (fd := 2 ^ ((a + b) + t)) (2 ^ (a + b)) s hdvd hs,
      hpure, partialMeasDensity_outer (2 ^ (a + b)) s hdvd hs ψ, hregroup]
  exact prob_partial_meas_basis_sum_kron_orth_fintype s hs v
    (fun I => basis_vector (2 ^ t) I.val) (target_basis_orthonormal t)

#verify_clean
  FormalRV.Audit.GidneyEkera2021.RecycledHperReduction.controlMass_eq_fibreMass_of_pure_regroup

/-! ## §2b. ★★★★★ THE OBLIGATION THE MEASURING CIRCUIT CAN ACTUALLY SATISFY -/

/-- The EH fibre state: control amplitudes `v I` tensored with the target basis. -/
def fibreState (a b t : Nat) (v : Fin (2 ^ t) → Matrix (Fin (2 ^ (a + b))) (Fin 1) ℂ) :
    Matrix (Fin (2 ^ ((a + b) + t))) (Fin 1) ℂ :=
  ∑ I : Fin (2 ^ t), kron_vec (v I) (basis_vector (2 ^ t) I.val)

/-- **(D) DIAGONAL AGREEMENT** — the real circuit's output density agrees with the fibre state's
    density ON THE DIAGONAL.  No purity demanded, so a MEASURING circuit can satisfy it. -/
def OutputDiagonalAgrees (a b t : Nat) (c : BaseCom ((a + b) + t))
    (rho : DensityMat ((a + b) + t))
    (v : Fin (2 ^ t) → Matrix (Fin (2 ^ (a + b))) (Fin 1) ℂ) : Prop :=
  ∀ i : Fin (2 ^ ((a + b) + t)),
    (c_eval c rho) i i = (pureDensity (fibreState a b t v)) i i

/-- **★★★★★ DIAGONAL AGREEMENT ⟹ THE CONTROL MASS IS THE FIBRE MASS.**

This is `hper`, from a premise the real (measuring) circuit can meet.  The Born marginal reads only
diagonal entries, so agreement there is enough; purity is never used. -/
theorem controlMass_eq_fibreMass_of_diagAgrees (a b t : Nat)
    (c : BaseCom ((a + b) + t)) (rho : DensityMat ((a + b) + t))
    (v : Fin (2 ^ t) → Matrix (Fin (2 ^ (a + b))) (Fin 1) ℂ)
    (hdiag : OutputDiagonalAgrees a b t c rho v)
    (hdvd : 2 ^ (a + b) ∣ 2 ^ ((a + b) + t))
    (s : Nat) (hs : s < 2 ^ (a + b)) :
    (∑ y : Fin (2 ^ ((a + b) + t) / 2 ^ (a + b)),
        ((c_eval c rho) (partial_meas_index hdvd ⟨s, hs⟩ y)
                        (partial_meas_index hdvd ⟨s, hs⟩ y)).re)
      = ∑ I : Fin (2 ^ t), Complex.normSq (v I ⟨s, hs⟩ 0) := by
  have hstep : (∑ y : Fin (2 ^ ((a + b) + t) / 2 ^ (a + b)),
        ((c_eval c rho) (partial_meas_index hdvd ⟨s, hs⟩ y)
                        (partial_meas_index hdvd ⟨s, hs⟩ y)).re)
      = ∑ y : Fin (2 ^ ((a + b) + t) / 2 ^ (a + b)),
        ((c_eval (Com.cskip : BaseCom ((a + b) + t)) (pureDensity (fibreState a b t v)))
            (partial_meas_index hdvd ⟨s, hs⟩ y)
            (partial_meas_index hdvd ⟨s, hs⟩ y)).re :=
    Finset.sum_congr rfl (fun y _ => by rw [hdiag _]; rfl)
  rw [hstep]
  exact controlMass_eq_fibreMass_of_pure_regroup a b t Com.cskip
    (pureDensity (fibreState a b t v)) (fibreState a b t v) v rfl rfl hdvd s hs

#verify_clean
  FormalRV.Audit.GidneyEkera2021.RecycledHperReduction.controlMass_eq_fibreMass_of_diagAgrees

/-- ★★★ **(P)+(R) IMPLY (D)** — so nothing is lost by weakening; the pure form is the special case. -/
theorem outputDiagonalAgrees_of_pure_regroup (a b t : Nat)
    (c : BaseCom ((a + b) + t)) (rho : DensityMat ((a + b) + t))
    (ψ : Matrix (Fin (2 ^ ((a + b) + t))) (Fin 1) ℂ)
    (v : Fin (2 ^ t) → Matrix (Fin (2 ^ (a + b))) (Fin 1) ℂ)
    (hpure : OutputIsPure c rho ψ) (hregroup : OutputRegroups a b t ψ v) :
    OutputDiagonalAgrees a b t c rho v := by
  intro i
  rw [hpure, hregroup]
  rfl

#verify_clean
  FormalRV.Audit.GidneyEkera2021.RecycledHperReduction.outputDiagonalAgrees_of_pure_regroup

/-! ## §3. THE OBLIGATION, PACKAGED -/

/-- **The two remaining facts, as one named bundle.**  Everything Route B still owes on the analytic
    side, about the real circuit and nothing else. -/
structure RealOutputFibreForm (a b t : Nat) (c : BaseCom ((a + b) + t))
    (rho : DensityMat ((a + b) + t))
    (v : Fin (2 ^ t) → Matrix (Fin (2 ^ (a + b))) (Fin 1) ℂ) : Prop where
  /-- (P) the output density is pure. -/
  ψ_exists : ∃ ψ : Matrix (Fin (2 ^ ((a + b) + t))) (Fin 1) ℂ,
    OutputIsPure c rho ψ ∧ OutputRegroups a b t ψ v

/-- **★★★★★ THE BUNDLE DISCHARGES THE CONTROL-MASS IDENTITY AT EVERY CONTROL.** -/
theorem controlMass_eq_fibreMass_of_bundle (a b t : Nat)
    (c : BaseCom ((a + b) + t)) (rho : DensityMat ((a + b) + t))
    (v : Fin (2 ^ t) → Matrix (Fin (2 ^ (a + b))) (Fin 1) ℂ)
    (H : RealOutputFibreForm a b t c rho v)
    (hdvd : 2 ^ (a + b) ∣ 2 ^ ((a + b) + t))
    (s : Nat) (hs : s < 2 ^ (a + b)) :
    (∑ y : Fin (2 ^ ((a + b) + t) / 2 ^ (a + b)),
        ((c_eval c rho) (partial_meas_index hdvd ⟨s, hs⟩ y)
                        (partial_meas_index hdvd ⟨s, hs⟩ y)).re)
      = ∑ I : Fin (2 ^ t), Complex.normSq (v I ⟨s, hs⟩ 0) := by
  obtain ⟨ψ, hpure, hregroup⟩ := H.ψ_exists
  exact controlMass_eq_fibreMass_of_pure_regroup a b t c rho ψ v hpure hregroup hdvd s hs

#verify_clean
  FormalRV.Audit.GidneyEkera2021.RecycledHperReduction.controlMass_eq_fibreMass_of_bundle

/-! ## §4. CONTROLS -/

/-- ⚠ **THE BUNDLE IS SATISFIABLE** — at the zero state with the zero amplitude family it holds, so
    §2/§3 are not empty implications.

    ⚠ Shape only: this is the DEGENERATE witness (`ψ = 0`), and it is labelled as such precisely
    because an earlier module in this repo shipped a `ρ = 0` witness dressed up as evidence. -/
theorem realOutputFibreForm_is_inhabited_degenerately (a b t : Nat) :
    RealOutputFibreForm a b t Com.cskip 0 (fun _ => 0) := by
  refine ⟨⟨0, ?_, ?_⟩⟩
  · show c_eval Com.cskip 0 = pureDensity 0
    simp [pureDensity]
  · show (0 : Matrix (Fin (2 ^ ((a + b) + t))) (Fin 1) ℂ)
      = ∑ I : Fin (2 ^ t), kron_vec 0 (basis_vector (2 ^ t) I.val)
    refine (Finset.sum_eq_zero (fun I _ => ?_)).symm
    ext r c'
    simp [kron_vec]

#verify_clean
  FormalRV.Audit.GidneyEkera2021.RecycledHperReduction.realOutputFibreForm_is_inhabited_degenerately

/-- ⚠ **REGROUPING IS A REAL CONSTRAINT** — it is an equality of vectors, and vectors differ.  A
    reading of §3 as "defined away" is refuted by the fact that `OutputRegroups` can FAIL. -/
theorem outputRegroups_can_fail (a b t : Nat)
    (ψ : Matrix (Fin (2 ^ ((a + b) + t))) (Fin 1) ℂ)
    (v : Fin (2 ^ t) → Matrix (Fin (2 ^ (a + b))) (Fin 1) ℂ)
    (h : ψ ≠ ∑ I : Fin (2 ^ t), kron_vec (v I) (basis_vector (2 ^ t) I.val)) :
    ¬ OutputRegroups a b t ψ v := h

#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledHperReduction.outputRegroups_can_fail

/-- ⚠ **PURITY IS NOT AUTOMATIC.**  A general `BaseCom` output need not be an outer product — that is
    precisely why (P) is a separate obligation and not folded into (R).  Stated as the implication it
    is: if the output is NOT `ψψᴴ` for the candidate `ψ`, `OutputIsPure` fails. -/
theorem outputIsPure_can_fail {D : Nat} (c : BaseCom D) (rho : DensityMat D)
    (ψ : Matrix (Fin (2 ^ D)) (Fin 1) ℂ) (h : c_eval c rho ≠ pureDensity ψ) :
    ¬ OutputIsPure c rho ψ := h

#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledHperReduction.outputIsPure_can_fail

end

end FormalRV.Audit.GidneyEkera2021.RecycledHperReduction
