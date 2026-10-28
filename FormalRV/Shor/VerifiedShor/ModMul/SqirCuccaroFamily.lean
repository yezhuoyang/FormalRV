import FormalRV.Arithmetic.ModMult
import FormalRV.Shor.VerifiedShor.ModMul.FamilyShorCorrect

/-!
# SQIR/Cuccaro instance of the verified-multiplier contract

This module packages the existing SQIR/Cuccaro modular-multiplier family `ModMul.circuitFamily` as
an instance of the generic `VerifiedModMulFamily` interface (`verifiedSqirModMulFamily`), and shows
that `correct_general` factors through it by applying the generic `shorCorrect`
(`correct_general_via_interface`); another verified multiplier would supply its own
`VerifiedModMulFamily` instance. Its documentation describes the controlled-modular-addition
contract `ControlledModAddImpl` below `VerifiedModMulFamily`: a gate with the six-conjunct clean
bundle (well-typed, target decode, read zero, top carry and flag false, control preserved) on the
Cuccaro layout, which excludes other register layouts and measurement-based adders.
-/

namespace FormalRV.Shor.VerifiedShor
open FormalRV.SQIRPort
open FormalRV.Arithmetic
open FormalRV.Framework (Gate)
open FormalRV.Arithmetic
open FormalRV.Framework (Gate update)
open FormalRV.Arithmetic
open FormalRV.Framework (Gate)
open FormalRV.Arithmetic
open FormalRV.Framework (Gate)
open FormalRV.SQIRPort
open FormalRV.Arithmetic
open FormalRV.Framework (Gate)
open FormalRV.SQIRPort
open FormalRV.Arithmetic
open FormalRV.Framework (Gate)
open FormalRV.Arithmetic
open FormalRV.Framework (Gate update)


/-- **SQIR/Cuccaro instance of the verified-multiplier contract.**  The
existing `ModMul.circuitFamily` (= `f_modmult_circuit_verified_bits`)
fits the generic `VerifiedModMulFamily` interface.  Any other
verified implementation (Gidney, windowed lookup, etc.) would expose
itself as a different `def` returning `VerifiedModMulFamily ...`. -/
noncomputable def verifiedSqirModMulFamily
    (a ainv N bits : Nat) (h_sizing : CircuitSizing N bits)
    (h_N_ge_2 : 2 ≤ N) (h_inv : a * ainv % N = 1) :
    VerifiedModMulFamily a N bits (ModMul.ancillaWidth bits) where
  family := ModMul.circuitFamily a ainv N bits
  mmi := ModMul.circuitFamily_modMulImpl a ainv N bits
      h_sizing.1 h_N_ge_2 h_sizing.2.1 h_sizing.2.2 h_inv
  wellTyped := ModMul.circuitFamily_wellTyped a ainv N bits
      h_sizing.1 (by omega) h_sizing.2.1 h_sizing.2.2

/-- **`correct_general` via the interface.**  Shows that the existing
`correct_general` theorem factors through `VerifiedModMulFamily` —
constructing the SQIR instance and applying the generic
`shorCorrect`.  Use this when prototyping with a different multiplier
implementation: replace `verifiedSqirModMulFamily` with your own
`VerifiedModMulFamily` instance. -/
theorem correct_general_via_interface
    (a r N m bits ainv : Nat)
    (h_setting : ShorSetting a r N m bits)
    (h_sizing : CircuitSizing N bits)
    (h_inv : a * ainv % N = 1) :
    FormalRV.SQIRPort.probability_of_success a r N m bits
      (ModMul.ancillaWidth bits)
      (ModMul.circuitFamily a ainv N bits)
      ≥ FormalRV.SQIRPort.κ / (Nat.log2 N : ℝ)^4 := by
  have h_a_pos : 0 < a := h_setting.1.1
  have h_a_lt : a < N := h_setting.1.2
  have h_N_pos : 0 < N := Nat.lt_of_lt_of_le h_a_pos (Nat.le_of_lt h_a_lt)
  have h_N_ge_2 : 2 ≤ N := by
    rcases Nat.lt_or_ge N 2 with h_lt | h_ge
    · exfalso
      have hN_eq : N = 1 := by omega
      rw [hN_eq, Nat.mod_one] at h_inv
      exact absurd h_inv (by decide)
    · exact h_ge
  exact (verifiedSqirModMulFamily a ainv N bits h_sizing h_N_ge_2 h_inv).shorCorrect
    r m h_setting

/-! ## Controlled modular addition layer

`ControlledModAddImpl` (`FormalRV/Shor/VerifiedShor/ModMul/ControlledModAddLayout.lean`) is the reusable contract below
`VerifiedModMulFamily` for the controlled-modular-add primitive; its SQIR/Cuccaro instance is
`sqirCuccaroImpl`, built from `sqir_style_controlledModAddConst_gate_clean`.

The interface is Cuccaro-layout-specific: it exposes the `cuccaro_target_val` /
`cuccaro_read_val` decoders and the hard-coded positions `1` (flag) / `2 + 2*bits` (top carry).

A new controlled modular adder (e.g. a Gidney-AND-based, QFT-adder-based, or windowed
lookup-table variant) implements the gate construction returning a `Gate`, proves the six-conjunct
`clean` bundle (well-typed, target decode, read zero, top carry false, flag false, control
preserved), and packages it as a term of type `ControlledModAddImpl`.

The interface does not support other register layouts (the decoders are Cuccaro-fixed), nor
measurement and qubit reuse: the `gate` field returns a `Gate` (deterministic, reversible), so a
measurement-based adder (e.g. Gidney's measurement-AND uncompute) must be compiled away upstream. -/

end FormalRV.Shor.VerifiedShor
