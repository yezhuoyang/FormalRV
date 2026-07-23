/-
  Audit · Cain–Xu 2026 (arXiv:2603.28627) · LOGIC-SCOPE COMPILER COMPARISON
  ═══════════════════════════════════════════════════════════════════════════════

  This module records one exact discrepancy between two compilation protocols; it does not identify
  either protocol with the other and does not claim that the paper is wrong.

  * The repository's `Gate`-IR compiler expands each CCX as `H; CCZ; H`.  Its proved resource
    theorem counts three Pauli measurements per source-level Toffoli.
  * Cain–Xu's subcircuit protocol counts four PPMs per Toffoli in the term `4mᵢ + 4βᵢ + γᵢ`.

  The fourth paper PPM can be protocol overhead absent from the repository compiler.  Accordingly,
  the theorems below compare the two counting conventions on the exact repository compiler object;
  they are not a semantic refinement theorem for Cain–Xu's teleport-in/PBC/teleport-out protocol.
  This `circuitToPPM (gateToHL g)` resource compiler is also distinct from the
  `compileArithmeticGateToMagicPPM`/`teleportCCX` IR used by `PPMEndToEnd`; no equivalence or count
  transfer between those two repository compilers is proved here.

  Separately, the paper selects Gidney 2025 for space-efficient/balanced RSA and Gidney 2019 for the
  time-efficient estimate, while stating that the latter is an approximate estimate without a
  concrete circuit or instruction set.  No theorem in this module equates the repository's vanilla
  windowed modular multiplier with either selected circuit family.
-/
import FormalRV.PPM.Resource.GateToPPMResource
import FormalRV.Shor.VerifiedShor.ShorSettingLemmas
import FormalRV.Verifier

namespace FormalRV.Audit.CainXu2026

open FormalRV.Framework
open FormalRV.PPM.Resource.CircuitToPPMResource
open FormalRV.PPM.Resource.GateToPPMResource
open FormalRV.PPM.Resource.PPMResourceCount

/-- Measurement count of the repository's exact `Gate`-IR → CCZ compiler object. -/
def repoCCZCompilerMeasurements (na : Nat) (g : Gate) : Nat :=
  numMeas (circuitToPPM na (gateToHL g))

/-- Cain–Xu's four-PPM per-Toffoli contribution, isolated from its wire and measurement terms. -/
def cainxuPaperToffoliPPMs (g : Gate) : Nat :=
  4 * toffCount g

/-- The repository compiler counts exactly three measurements per source-level Toffoli. -/
theorem repoCCZCompilerMeasurements_eq_three_mul_toffCount (na : Nat) (g : Gate) :
    repoCCZCompilerMeasurements na g = 3 * toffCount g := by
  exact numMeas_circuitToPPM_gateToHL na g

/-- The paper convention exceeds the repository compiler count by exactly one source Toffoli
    count.

    This is a comparison of protocol accounting, not evidence that Cain–Xu overcounts: the additional
    PPM may implement teleportation or other protocol overhead not represented by `circuitToPPM`. -/
theorem cainxuPaperToffoliPPMs_eq_repoCCZCompilerMeasurements_add_toffCount
    (na : Nat) (g : Gate) :
    cainxuPaperToffoliPPMs g = repoCCZCompilerMeasurements na g + toffCount g := by
  rw [repoCCZCompilerMeasurements_eq_three_mul_toffCount]
  unfold cainxuPaperToffoliPPMs
  omega

/-- For a circuit containing a Toffoli, the repository and paper protocol counts are strictly
    different.  This does not compare their semantics or assert that either convention is
    erroneous. -/
theorem repoCCZCompilerMeasurements_lt_cainxuPaperToffoliPPMs
    (na : Nat) (g : Gate) (hToffoli : 0 < toffCount g) :
    repoCCZCompilerMeasurements na g < cainxuPaperToffoliPPMs g := by
  rw [repoCCZCompilerMeasurements_eq_three_mul_toffCount]
  unfold cainxuPaperToffoliPPMs
  omega

/-- Inequality form of `repoCCZCompilerMeasurements_lt_cainxuPaperToffoliPPMs`. -/
theorem repoCCZCompilerMeasurements_ne_cainxuPaperToffoliPPMs
    (na : Nat) (g : Gate) (hToffoli : 0 < toffCount g) :
    repoCCZCompilerMeasurements na g ≠ cainxuPaperToffoliPPMs g :=
  Nat.ne_of_lt (repoCCZCompilerMeasurements_lt_cainxuPaperToffoliPPMs na g hToffoli)

/-! ## Vanilla-QPE width obstruction

    Cain–Xu's largest serial memory block supports at most 1,480 logical qubits.  The repository
    surrogate instead uses vanilla Shor QPE, whose `ShorSetting` requires `N² < 2^m`.  The theorem
    below derives, rather than assumes, that its QPE control register alone exceeds that capacity
    for a 2048-bit modulus.  This is a formal obstruction to identifying the surrogate with that
    serial circuit; it is not a criticism of the paper's different algorithm. -/

/-- A vanilla-QPE surrogate for a 2048-bit modulus needs more than 1,480 control qubits. -/
theorem vanillaShorQPE_control_width_gt_cainxu_serial_memory
    (a r N m bits : Nat)
    (hNlower : 2 ^ 2047 ≤ N)
    (hSetting : VerifiedShor.ShorSetting a r N m bits) :
    1480 < m := by
  have hSquare : ((2 : Nat) ^ 2047) ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left hNlower 2
  have hPow : (2 : Nat) ^ 4094 < 2 ^ m := by
    calc
      (2 : Nat) ^ 4094 = ((2 : Nat) ^ 2047) ^ 2 := by
        rw [show (4094 : Nat) = 2047 * 2 by omega, pow_mul]
      _ ≤ N ^ 2 := hSquare
      _ < 2 ^ m := VerifiedShor.ShorSetting.Nsq_lt hSetting
  have hExponent : 4094 < m := (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp hPow
  omega

/-- Consequently, adding any data or ancilla payload cannot fit the surrogate into 1,480 qubits. -/
theorem vanillaShorQPE_total_width_gt_cainxu_serial_memory
    (a r N m bits payload : Nat)
    (hNlower : 2 ^ 2047 ≤ N)
    (hSetting : VerifiedShor.ShorSetting a r N m bits) :
    1480 < m + payload := by
  have := vanillaShorQPE_control_width_gt_cainxu_serial_memory
    a r N m bits hNlower hSetting
  omega

end FormalRV.Audit.CainXu2026

#verify_clean FormalRV.Audit.CainXu2026.repoCCZCompilerMeasurements_eq_three_mul_toffCount
#verify_clean
  FormalRV.Audit.CainXu2026.cainxuPaperToffoliPPMs_eq_repoCCZCompilerMeasurements_add_toffCount
#verify_clean FormalRV.Audit.CainXu2026.repoCCZCompilerMeasurements_lt_cainxuPaperToffoliPPMs
#verify_clean FormalRV.Audit.CainXu2026.repoCCZCompilerMeasurements_ne_cainxuPaperToffoliPPMs
#verify_clean
  FormalRV.Audit.CainXu2026.vanillaShorQPE_control_width_gt_cainxu_serial_memory
#verify_clean
  FormalRV.Audit.CainXu2026.vanillaShorQPE_total_width_gt_cainxu_serial_memory
