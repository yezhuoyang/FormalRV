/-
  FormalRV.Arithmetic.ControlledModAdd.Cuccaro.Bundle
  ───────────────────────────────────────────────────
  THE SINGLE TRANSLATION POINT from the legacy six-conjunct correctness bundle
  into the contract vocabulary.

  `Functional.lean` and `Ancilla.lean` both import this file and NEITHER imports
  the other — that is what keeps the two semantic certificates independently
  provable while the side-condition translation (`Spec.Valid` + `CallSite` ⟶
  the ten legacy hypotheses) is written once instead of twice.

  Source theorem (the ONLY thing this file consumes):
    * `FormalRV.BQAlgo.cuccaroControlledModAddConst_correct`
      (`ModularAdder/Cuccaro/Correctness.lean:57`), which is a thin re-export of
      `FormalRV.BQAlgo.sqir_style_controlledModAddConst_gate_clean`
      (`Cuccaro/CuccaroSQIRDirtyFlag/CuccaroControlledModularAddCorrectness.lean:1133`).

  No new mathematics; this is re-homing.
-/
import FormalRV.Arithmetic.ControlledModAdd.Cuccaro.Def
import FormalRV.Arithmetic.ModularAdder.Cuccaro.Correctness

namespace FormalRV.Arithmetic.ControlledModAdd.Cuccaro

open FormalRV.BQAlgo

/-- **The legacy bundle, instantiated at a contract `CallSite`.**

Reading of the six conjuncts, and which certificate each one becomes:

| # | legacy conjunct | certificate |
|---|---|---|
| 1 | `Gate.WellTyped (3·bits+11)` | `LayoutSafe` (re-proved typing-only in `WellTyped.lean`) |
| 2 | target decodes to `(x+c)%N` / `x` | `FunctionalCorrect` |
| 3 | read register reads `0` | `ReturnsZero` (register role) |
| 4 | top carry `= false` | `ReturnsZero` (wire role) |
| 5 | flag `= false` | `ReturnsZero` (wire role) |
| 6 | control bit preserved | `RestoresBorrowed` (NOT `ReturnsZero`) |
-/
theorem cuccaro_bundle_at {s : Spec} {x controlIdx : Nat} {control : Bool}
    (hc : CallSite cuccaroImpl s x controlIdx) :
    FormalRV.BQAlgo.Gate.WellTyped (sqir_modmult_rev_anc s.bits)
        (sqir_style_controlledModAddConst_gate s.bits 2 s.modulus s.addend controlIdx 1)
    ∧ cuccaro_target_val s.bits 2 (cuccaroImpl.run s x controlIdx control)
        = (if control then (x + s.addend) % s.modulus else x)
    ∧ cuccaro_read_val s.bits 2 (cuccaroImpl.run s x controlIdx control) = 0
    ∧ cuccaroImpl.run s x controlIdx control (2 + 2 * s.bits) = false
    ∧ cuccaroImpl.run s x controlIdx control 1 = false
    ∧ cuccaroImpl.run s x controlIdx control controlIdx = control := by
  obtain ⟨hbits, hN_pos, hN, hN2, hcc⟩ := hc.valid
  exact cuccaroControlledModAddConst_correct s.bits s.modulus s.addend x controlIdx
    control hbits hN_pos hN hN2 hcc hc.domain hc.controlAllowed hc.controlNeFlag
    hc.controlLtWidth

end FormalRV.Arithmetic.ControlledModAdd.Cuccaro
