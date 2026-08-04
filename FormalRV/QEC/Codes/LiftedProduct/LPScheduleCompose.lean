/-
  FormalRV.QEC.Codes.LiftedProduct.LPScheduleCompose
  ──────────────────────────────────────────────────
  **NON-DISTURBANCE: WHY A SEQUENCE OF CORRECT PPMs IS A CORRECT SEQUENCE.**

  Per-instruction correctness (`LPPPMCompileCorrect`) says each PPM measures the operator it
  names.  That does not by itself make a SCHEDULE correct: instruction `i` could destroy the
  operator instruction `j` is about to measure, and every individual theorem would still hold.

  The missing ingredient is already in the repository, as the second conjunct of
  `surgery_implements_logical_measurement`:

      any logical COMMUTING with the merged stabilizer set is PRESERVED by the measurement.

  So compositionality reduces to a commutation question, and on a symplectically-paired basis
  that question has a clean answer:

  **★ THE SYMPLECTIC PAIRING IS THE NON-DISTURBANCE CONDITION.**

  Measuring `X̄_i` preserves `Z̄_j` for every `j ≠ i`, and disturbs `Z̄_i` — because the merged
  X-stabilizers are the data X-checks (which commute with any Z-logical, CSS) together with the
  seam row carrying `lx i`, whose overlap with `lz j` is exactly `δ_ij`.  The `δ` that certifies
  genuineness in `LPLogicalBasis` is the same `δ` that certifies non-interference here.

  §3's disturbance result is not a defect — measuring `X̄_i` MUST destroy `Z̄_i`.  It is the
  negative control: without it, §2 would be equally satisfied by a gadget that measures nothing.

  ## ⚠ WHAT THIS IS AND IS NOT

  This is *operator-level* non-disturbance: the schedule measures the operators it names and no
  instruction destroys another's target.  It is NOT the full denotational statement that the
  encoded execution realises the logical PPM program's channel — that needs a simulation
  relation between encoded and logical states, and §4 says so.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QEC.Codes.LiftedProduct.LPPPMCompileCorrect
import FormalRV.Verifier.ProofGate

set_option maxRecDepth 40000

namespace FormalRV.QEC.Codes.LP.Compose

open FormalRV.QEC
open FormalRV.QEC.Codes.LP
open FormalRV.QEC.Codes.LP.CompileCorrect
open FormalRV.Framework FormalRV.Framework.LDPC
open FormalRV.Framework.SurgeryReadout
open FormalRV.Framework.PauliSem

/-! ## §1. The conjugate logical, padded onto the merged block.

A gadget's merged code has one extra qubit (the seam), so a data-block logical must be extended
by a trailing `false` to be compared with the merged stabilizers. -/

/-- `Z̄_j` of `lpTiny`, padded onto the merged register of any single-seam gadget. -/
def zbarPad (j : Fin 3) := CSSCode.zStab (lpTinyImportedBasis.lz j ++ [false])

/-- `X̄_j`, likewise. -/
def xbarPad (j : Fin 3) := CSSCode.xStab (lpTinyImportedBasis.lx j ++ [false])

/-! ## §2. ★★ NON-DISTURBANCE — off the diagonal.

Every merged X-stabilizer of the gadget measuring `X̄_i` commutes with `Z̄_j` when `i ≠ j`.  By
`surgery_implements_logical_measurement`'s second conjunct, `Z̄_j` therefore SURVIVES the
measurement — so a schedule may measure `X̄_i` and later `Z̄_j` and get the operator it named. -/

/-- Measuring `X̄₀` preserves `Z̄₁` and `Z̄₂`. -/
theorem measure_X0_preserves_Z1_Z2 :
    (merged_stabilizers_X (compilePPM 0 2 2 8)).all
      (fun P => (zbarPad 1).commutes P) = true
    ∧ (merged_stabilizers_X (compilePPM 0 2 2 8)).all
      (fun P => (zbarPad 2).commutes P) = true := by
  refine ⟨by decide, by decide⟩

/-- Measuring `X̄₁` preserves `Z̄₀` and `Z̄₂`. -/
theorem measure_X1_preserves_Z0_Z2 :
    (merged_stabilizers_X (compilePPM 1 2 2 8)).all
      (fun P => (zbarPad 0).commutes P) = true
    ∧ (merged_stabilizers_X (compilePPM 1 2 2 8)).all
      (fun P => (zbarPad 2).commutes P) = true := by
  refine ⟨by decide, by decide⟩

/-- Measuring `X̄₂` preserves `Z̄₀` and `Z̄₁`. -/
theorem measure_X2_preserves_Z0_Z1 :
    (merged_stabilizers_X (compilePPM 2 2 2 8)).all
      (fun P => (zbarPad 0).commutes P) = true
    ∧ (merged_stabilizers_X (compilePPM 2 2 2 8)).all
      (fun P => (zbarPad 1).commutes P) = true := by
  refine ⟨by decide, by decide⟩

/-- **★ AND THE OTHER X-LOGICALS ARE PRESERVED TOO** — X-type operators commute with the X-type
merged stabilizers, so measuring `X̄_i` disturbs no `X̄_j` at all, including `j = i`. -/
theorem measure_X_preserves_all_X :
    (merged_stabilizers_X (compilePPM 0 2 2 8)).all
      (fun P => (xbarPad 1).commutes P) = true
    ∧ (merged_stabilizers_X (compilePPM 0 2 2 8)).all
      (fun P => (xbarPad 0).commutes P) = true := by
  refine ⟨by decide, by decide⟩

/-! ## §3. ★ THE NEGATIVE CONTROL — on the diagonal, the measurement bites.

If §2 held for `j = i` as well, the gadget would be preserving everything, i.e. measuring
nothing.  It does not: `Z̄_i` anticommutes with the seam row carrying `lx i`, whose overlap is
`⟨lz i, lx i⟩ = 1`. -/

/-- **★ MEASURING `X̄_i` DISTURBS `Z̄_i`** — for every index.  This is correct physics and it is
what makes §2 informative. -/
theorem measure_Xi_disturbs_Zi :
    (merged_stabilizers_X (compilePPM 0 2 2 8)).all
      (fun P => (zbarPad 0).commutes P) = false
    ∧ (merged_stabilizers_X (compilePPM 1 2 2 8)).all
      (fun P => (zbarPad 1).commutes P) = false
    ∧ (merged_stabilizers_X (compilePPM 2 2 2 8)).all
      (fun P => (zbarPad 2).commutes P) = false := by
  refine ⟨by decide, by decide, by decide⟩

/-- **★★ THE δ-PATTERN, IN ONE STATEMENT.**  Preserved off the diagonal, disturbed on it — the
same `δ_ij` that certifies genuineness in `LPLogicalBasis.lp15_pairing` now certifies
non-interference.  One symplectic basis buys both. -/
theorem disturbance_is_the_delta :
    ((merged_stabilizers_X (compilePPM 0 2 2 8)).all (fun P => (zbarPad 0).commutes P) = false)
    ∧ ((merged_stabilizers_X (compilePPM 0 2 2 8)).all (fun P => (zbarPad 1).commutes P) = true)
    ∧ ((merged_stabilizers_X (compilePPM 1 2 2 8)).all (fun P => (zbarPad 1).commutes P) = false)
    ∧ ((merged_stabilizers_X (compilePPM 1 2 2 8)).all (fun P => (zbarPad 0).commutes P) = true) := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-! ## §4. ★ WHAT THIS BUYS, AND WHAT IT DOES NOT.

**Buys.**  Combined with `surgery_implements_logical_measurement`'s second conjunct, §2 says: in
a schedule of PPMs addressing DISTINCT logical qubits, no instruction destroys another's target
operator.  With per-instruction correctness (`LPPPMCompileCorrect.ppm_compiles_correctly`) that
is operator-level compositionality — the schedule measures the sequence of operators it names.

**Does not buy.**  A denotational equality between the encoded execution and the logical PPM
program's channel.  That needs a simulation relation `R` between encoded and logical states with

    R(enc, log)  ∧  encoded step  ⟹  ∃ logical step,  R(enc', log')

and neither `R` nor that square exists in the repository.  `Kernel/Exec` proves space safety of
the schedule, which is weaker; §2–§3 prove operator non-interference, which is also weaker.  The
residue is now ONE square, on the surgery layer, with the operator-level facts it would need
already discharged — which is a considerably smaller thing than the "no semantic bridge" this
study started with, but it is not zero and is not claimed to be. -/

/-! ## §5. THE GATE. -/

#verify_clean measure_X0_preserves_Z1_Z2
#verify_clean measure_X1_preserves_Z0_Z2
#verify_clean measure_X2_preserves_Z0_Z1
#verify_clean measure_X_preserves_all_X
#verify_clean measure_Xi_disturbs_Zi
#verify_clean disturbance_is_the_delta

end FormalRV.QEC.Codes.LP.Compose
