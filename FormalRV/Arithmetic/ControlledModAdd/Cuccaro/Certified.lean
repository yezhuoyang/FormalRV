/-
  FormalRV.Arithmetic.ControlledModAdd.Cuccaro.Certified
  ──────────────────────────────────────────────────────
  THE INTEGRATION FILE.  It *collects* certificates that were proved
  independently in four sibling modules; it proves no new circuit fact.

    Layout.lean      ⟶ `cuccaro_layoutSafe`        (typing/static)
    Cost.lean        ⟶ `cuccaro_costBound_tcount`  (resource)
    Functional.lean  ⟶ `cuccaro_functionalCorrect` (semantics)
    Ancilla.lean     ⟶ `cuccaro_returnsZero` / `_restoresBorrowed` / `_resetSafe`

  Dependency shape (this is the design claim under test):

        Contracts ──┬──────────────┬──────────────┬──────────────┐
                    │              │              │              │
             Cuccaro/Def ──┬───────┴──────┐       │              │
                    │      │              │       │              │
              WellTyped  Bundle    CuccaroVariantsResource        │
                    │    ╱      ╲          │                     │
                 Layout Functional Ancilla Cost                  │
                    └──────┴──────┴─────────┴───── Certified ─────┘

  No certificate module imports another certificate module.  In particular
  `Cost.lean` and `Functional.lean` share only `Contracts.lean` and
  `Cuccaro/Def.lean`.
-/
import FormalRV.Arithmetic.ControlledModAdd.Cuccaro.Layout
import FormalRV.Arithmetic.ControlledModAdd.Cuccaro.Cost
import FormalRV.Arithmetic.ControlledModAdd.Cuccaro.Functional
import FormalRV.Arithmetic.ControlledModAdd.Cuccaro.Ancilla

namespace FormalRV.Arithmetic.ControlledModAdd.Cuccaro

open FormalRV.BQAlgo

/-- **THE AGGREGATE** — the SQIR/Cuccaro controlled modular adder is a
`CertifiedGadget` at every spec, with a `56·bits` T-count profile.

Assembled from four separately-provable theorems; the assembly itself is four
`exact`s. -/
theorem cuccaro_certified (s : Spec) :
    CertifiedGadget s cuccaroImpl cuccaroRoles tcountModel (56 * s.bits) where
  functional := cuccaro_functionalCorrect s
  clean := cuccaro_ancillaRestored s
  layout := cuccaro_layoutSafe s
  cost := cuccaro_costBound_tcount s

/-- The T-count-exact aggregate variant, for a nonzero constant. -/
theorem cuccaro_certified_exact (s : Spec) (h : s.addend ≠ 0) :
    CertifiedGadget s cuccaroImpl cuccaroRoles tcountModel (56 * s.bits)
    ∧ ExactCost tcountModel s cuccaroImpl (56 * s.bits) :=
  ⟨cuccaro_certified s, cuccaro_exactCost_tcount_of_pos s h⟩

/-! ## Consumer demonstrations

The point of the split is that a consumer requests the MINIMUM it needs.  The
two theorems below are deliberately stated with a single certificate as
hypothesis, over an ABSTRACT `Impl` — they compile without ever mentioning
Cuccaro, and are then instantiated. -/

/-- A correctness consumer needs `FunctionalCorrect` and nothing else — no
cost, no layout, no ancilla certificate appears in the hypotheses. -/
theorem consumer_correctness_only {s : Spec} {I : Impl}
    (hf : FunctionalCorrect s I) (x controlIdx : Nat) (control : Bool)
    (hc : CallSite I s x controlIdx) :
    I.layout.targetDecode s.bits (I.run s x controlIdx control)
      = s.eval control x := hf x controlIdx control hc

/-- A resource consumer needs `CostBound` and `QubitBound` and nothing else —
no semantic hypothesis appears. -/
theorem consumer_resource_only {s : Spec} {I : Impl} {model : CostModel}
    {t q : Nat} (hcost : CostBound model s I t) (hq : QubitBound s I q)
    (controlIdx : Nat) :
    model.eval (I.gate s.bits s.modulus s.addend controlIdx) ≤ t
      ∧ I.layout.ancillaWidth s.bits ≤ q := ⟨hcost controlIdx, hq⟩

/-- A composition consumer needs functional + workspace restoration, but still
no cost and no layout. -/
theorem consumer_composition {s : Spec} {I : Impl} {roles : WorkspaceRoles}
    (hf : FunctionalCorrect s I) (hz : ReturnsZero s I roles)
    (x controlIdx : Nat) (control : Bool) (hc : CallSite I s x controlIdx) :
    I.layout.targetDecode s.bits (I.run s x controlIdx control) = s.eval control x
    ∧ ∀ d ∈ roles.cleanRegisters s.bits controlIdx,
        d (I.run s x controlIdx control) = 0 :=
  ⟨hf x controlIdx control hc, (hz x controlIdx control hc).2⟩

/-- Instantiation of the abstract correctness consumer at the Cuccaro
certificate. -/
theorem cuccaro_consumer_correctness (s : Spec) (x controlIdx : Nat)
    (control : Bool) (hc : CallSite cuccaroImpl s x controlIdx) :
    cuccaroImpl.layout.targetDecode s.bits (cuccaroImpl.run s x controlIdx control)
      = s.eval control x :=
  consumer_correctness_only (cuccaro_functionalCorrect s) x controlIdx control hc

/-- Instantiation of the abstract resource consumer at the Cuccaro
certificates. -/
theorem cuccaro_consumer_resource (s : Spec) (controlIdx : Nat) :
    tcountModel.eval (cuccaroImpl.gate s.bits s.modulus s.addend controlIdx)
        ≤ 56 * s.bits
      ∧ cuccaroImpl.layout.ancillaWidth s.bits ≤ 3 * s.bits + 11 :=
  consumer_resource_only (cuccaro_costBound_tcount s) (cuccaro_qubitBound s) controlIdx

/-! ## Refinement

`Refines` is instantiated only reflexively here.  See `README.md`: no second,
strictly-lower-level implementation of THIS gadget at THIS layout exists in the
repo today, so a non-trivial witness cannot be produced by re-homing alone. -/

/-- The trivial refinement witness, plus the machine-checked statement that
functional correctness descends along it. -/
theorem cuccaro_refines_self (s : Spec) :
    Refines cuccaroImpl cuccaroImpl
      ∧ FunctionalCorrect s cuccaroImpl :=
  ⟨Refines.refl cuccaroImpl,
    (Refines.refl cuccaroImpl).functionalCorrect (cuccaro_functionalCorrect s)⟩

#verify_clean FormalRV.Arithmetic.ControlledModAdd.Cuccaro.cuccaro_certified
#verify_clean FormalRV.Arithmetic.ControlledModAdd.Cuccaro.cuccaro_functionalCorrect
#verify_clean FormalRV.Arithmetic.ControlledModAdd.Cuccaro.cuccaro_returnsZero
#verify_clean FormalRV.Arithmetic.ControlledModAdd.Cuccaro.cuccaro_restoresBorrowed
#verify_clean FormalRV.Arithmetic.ControlledModAdd.Cuccaro.cuccaro_resetSafe
#verify_clean FormalRV.Arithmetic.ControlledModAdd.Cuccaro.cuccaro_layoutSafe
#verify_clean FormalRV.Arithmetic.ControlledModAdd.Cuccaro.cuccaro_costBound_tcount
#verify_clean FormalRV.Arithmetic.ControlledModAdd.Cuccaro.cuccaro_exactCost_tcount
#verify_clean FormalRV.Arithmetic.ControlledModAdd.Cuccaro.cuccaro_qubitBound

end FormalRV.Arithmetic.ControlledModAdd.Cuccaro
