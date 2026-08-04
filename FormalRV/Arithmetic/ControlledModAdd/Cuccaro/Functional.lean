/-
  FormalRV.Arithmetic.ControlledModAdd.Cuccaro.Functional
  ───────────────────────────────────────────────────────
  CERTIFICATE 3 of 4 — `FunctionalCorrect` for the SQIR/Cuccaro controlled
  modular adder.

  **Nothing new is proved.**  The certificate is the SECOND conjunct of the
  existing six-conjunct bundle

    FormalRV.BQAlgo.cuccaroControlledModAddConst_correct
      (`ModularAdder/Cuccaro/Correctness.lean:57`)
      = FormalRV.BQAlgo.sqir_style_controlledModAddConst_gate_clean
        (`Cuccaro/CuccaroSQIRDirtyFlag/CuccaroControlledModularAddCorrectness.lean:1133`)

  re-homed against `Spec.eval` through `Cuccaro/Bundle.lean`.

  **This module imports NO resource module and NO system module** — in
  particular not `Cuccaro/CuccaroVariantsResource`, not
  `ModularAdder/Cuccaro/Resource`, not `ControlledModAdd/Cuccaro/Cost`, and not
  `FormalRV.Resource.*` / `FormalRV.System.*`.  It also does not import
  `Cuccaro/Ancilla.lean`.
-/
import FormalRV.Arithmetic.ControlledModAdd.Cuccaro.Bundle

namespace FormalRV.Arithmetic.ControlledModAdd.Cuccaro

open FormalRV.BQAlgo

/-- **CERTIFICATE — `FunctionalCorrect`.**  At every call site the target
register decodes to `Spec.eval control x`, i.e. `(x + c) % N` when the control
bit is set and `x` otherwise. -/
theorem cuccaro_functionalCorrect (s : Spec) :
    FunctionalCorrect s cuccaroImpl := by
  intro x controlIdx control hc
  exact (cuccaro_bundle_at hc).2.1

/-- Consequence for composition: the decoded output is again a legal input
(`Spec.Domain`), obtained by combining the certificate with the PURE spec lemma
`Spec.eval_mem_domain_of_valid` — no extra circuit reasoning.

This is the shape a multiplier's per-bit induction consumes, and it needs the
functional certificate ONLY (no ancilla, no layout, no cost). -/
theorem cuccaro_output_in_domain (s : Spec) (x controlIdx : Nat) (control : Bool)
    (hc : CallSite cuccaroImpl s x controlIdx) :
    s.Domain (cuccaroImpl.layout.targetDecode s.bits
      (cuccaroImpl.run s x controlIdx control)) := by
  rw [cuccaro_functionalCorrect s x controlIdx control hc]
  exact s.eval_mem_domain_of_valid control x hc.valid hc.domain

end FormalRV.Arithmetic.ControlledModAdd.Cuccaro
