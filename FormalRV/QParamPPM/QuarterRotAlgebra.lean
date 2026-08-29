/-
  FormalRV/QParamPPM/QuarterRotAlgebra.lean — **THE XOR-PARITY TRICK, PROVED.**

  ★★ WHAT THIS DISCHARGES, AND WHAT IT DOES NOT.

  `Descent/CoherentPPM.lean`'s `quarterRot` corrects a π/4 rotation with TWO INDEPENDENT `when`s:

      measure (P ⊗ Z_anc) -> m[k]
      measure X_anc       -> m[k+1]
      when m[k]:   frame <P>
      when m[k+1]: frame <P>

  The ground rail's `lowerRotN` writes the same correction as `.correct [c, c+1] P` — an XOR
  PARITY of two outcomes.  **`QParamPPMAST` has no parity condition**: `.cond` takes ONE site, and
  nesting two gives AND, not XOR.  The claim that makes `quarterRot` expressible at all is:

      applying `P` once per SET outcome applies `P^(m₀ + m₁)`, and since `P·P = I`
      that is `P^(m₀ ⊕ m₁)` — the parity `.correct` asks for.

  ⚠⚠ THAT CLAIM WAS ONLY EVER CHECKED NUMERICALLY (`validate_ppm_quarter_arm.py` §A, 680/680).
  It is the ONE step of the gadget that is pure algebra rather than physics, so it is the one step
  that should be a THEOREM rather than a measurement.  This file makes it one.

  ⚠ **IT IS NOT THE WHOLE OBLIGATION.**  The open piece is still that the four-branch gadget
  realises `exp(∓iπP/4)` as a CHANNEL — projectors, the `|Y+⟩` ancilla, Born weights.  This file
  proves only that the two `cond`s compose to the parity correction; the physics of WHY that
  parity is the right correction is not here.  Recorded honestly:
  `.refactor/PROMPT_QPARAMPPM_FRESH_SESSION.md` §4(b).
-/
import FormalRV.PPM.Semantics.PPMDenote

namespace FormalRV.QParamPPM.QuarterRotAlgebra

open FormalRV.BQCode
open FormalRV.PPM.Semantics.PPMDenote

/-- The operator a single `when m: frame <P>` contributes: `P` when the outcome is set, `I`
otherwise.  ⚠ This is the honest reading of a `.cond` — it is a CONDITIONAL, so its contribution
is a function of the outcome, not a fixed matrix. -/
noncomputable def condCorr (P : Pauli) (m : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  if m then corrOp P else 1

/-- **A PAULI IS AN INVOLUTION** — the fact the whole trick rests on. -/
theorem corrOp_sq (P : Pauli) : corrOp P * corrOp P = 1 :=
  Pauli.toMatrix_mul_self P

/-- **★★★ THE XOR-PARITY THEOREM.**  Two independent conditional corrections compose to the
correction the PARITY asks for:

    condCorr P m₁ * condCorr P m₀  =  condCorr P (m₀ ⊕ m₁)

⚠ THE ORDER IS THE CIRCUIT ORDER: `m₀`'s correction is emitted first, so it is the RIGHT factor.
★ The `true, true` case is the whole content — it is where `P·P = I` collapses two corrections
into none, which is exactly what the parity says. -/
theorem condCorr_compose (P : Pauli) (m₀ m₁ : Bool) :
    condCorr P m₁ * condCorr P m₀ = condCorr P (xor m₀ m₁) := by
  cases m₀ <;> cases m₁ <;>
    simp [condCorr, corrOp_sq, Matrix.one_mul, Matrix.mul_one]

/-- ⚠ **AND IT IS NOT VACUOUS: the two corrections do NOT always cancel.**  Without this, a reader
could take `condCorr_compose` for "the corrections never matter".  `X` is not the identity, so the
odd-parity branches really do apply it. -/
theorem condCorr_odd_is_not_identity :
    condCorr Pauli.X true ≠ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  intro h
  have h00 : (corrOp Pauli.X) 0 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 := by
    simpa [condCorr] using congrArg (fun M => M 0 0) h
  simp [corrOp, Pauli.toMatrix, Matrix.one_apply] at h00

/-- ★ The four branches written out, so the parity is visible rather than inferred. -/
theorem condCorr_table (P : Pauli) :
    condCorr P false * condCorr P false = condCorr P false
  ∧ condCorr P false * condCorr P true  = condCorr P true
  ∧ condCorr P true  * condCorr P false = condCorr P true
  ∧ condCorr P true  * condCorr P true  = condCorr P false := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [condCorr, corrOp_sq, Matrix.one_mul, Matrix.mul_one]

/-- **⇒ THE TWO `cond`s ARE THE `.correct [c, c+1] P` THE GROUND RAIL WRITES.**

`lowerRotN` emits `.correct [c, c+1] P`, whose semantics (`ProgramSemantics.stepStmt`) applies `P`
exactly when `xorParity` of the two outcomes is set — i.e. `condCorr P (xor m₀ m₁)`.  `quarterRot`
emits two independent `cond`s, i.e. `condCorr P m₁ * condCorr P m₀`.  `condCorr_compose` says
these are the SAME OPERATOR on every one of the four branches.

★ So the parametric gadget and the ground lowering agree on the correction, and they agree for a
reason — `P·P = I` — rather than by construction. -/
theorem twoConds_eq_parityCorrect (P : Pauli) (m₀ m₁ : Bool) :
    condCorr P m₁ * condCorr P m₀ = condCorr P (xor m₀ m₁) :=
  condCorr_compose P m₀ m₁

/-- ⚠ **THE `neg` ARM IS A THIRD, UNCONDITIONAL FACTOR**, and it does NOT collapse into the parity:
`quarterRot` appends a bare `frame <P>` when the rotation is negative.  Composed with the parity
correction it flips it, which is the operator-level statement of
`exp(+iπP/4) ≐ exp(-iπP/4)·P`. -/
theorem neg_arm_flips_parity (P : Pauli) (m₀ m₁ : Bool) :
    corrOp P * (condCorr P m₁ * condCorr P m₀) = condCorr P (!(xor m₀ m₁)) := by
  rw [condCorr_compose]
  cases h : xor m₀ m₁ <;>
    simp [condCorr, corrOp_sq, Matrix.one_mul, Matrix.mul_one]

end FormalRV.QParamPPM.QuarterRotAlgebra
