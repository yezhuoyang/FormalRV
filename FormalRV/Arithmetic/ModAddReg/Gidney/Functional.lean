/-
  FormalRV.Arithmetic.ModAddReg.Gidney.Functional
  ────────────────────────────────────────────────
  ONE certificate: the target register decodes to `Spec.eval`.

  ## Re-homing, not re-proving

  The whole proof is the FIRST CONJUNCT of the already-proven
  `GidneyModAddReg.gidneyModAddRegMeasured_correct`.  Nothing new is established here; what is new
  is that the conjunct is now available WITHOUT its five siblings, so a consumer that needs the
  value and not the workspace does not import the workspace proof.

  ## What this module does NOT import

  No cost module, no resource model, no `Ancilla`/`Layout` sibling.  It imports `Def` (the
  implementation data) and `Contracts` (the obligation) and nothing else — which is the acceptance
  criterion "`Functional.lean` imports no resource/system module" from REFACTOR_PLAN_SPEC_DRIVEN §B2.
-/
import FormalRV.Arithmetic.ModAddReg.Gidney.Def

namespace FormalRV.Arithmetic.ModAddReg.Gidney

open FormalRV.Arithmetic.ModularAdder.GidneyModAddReg (gidneyModAddRegMeasured_correct)

/-- **FUNCTIONAL CORRECTNESS** — at every admissible call site the target register decodes to
`(x + b) % p`.

The proof is one projection: the keystone theorem's first conjunct, with `Config.Pre`'s five
components supplying its five hypotheses. -/
theorem gidney_functionalCorrect : FunctionalCorrect gidneyImpl := by
  intro c hpre
  exact (gidneyModAddRegMeasured_correct c.spec.bits c.spec.modulus c.addend c.acc
    (Pre.bits hpre) (Pre.modulus_pos hpre) (Pre.modulus_le hpre)
    (Pre.acc_lt hpre) (Pre.addend_lt hpre)).1

end FormalRV.Arithmetic.ModAddReg.Gidney
