import Lean

/-!
# The `#verify_clean` proof gate

This module defines the command `#verify_clean foo`, which succeeds exactly when `foo` is proved using
only the standard kernel axioms in `allowedAxioms` (`propext`, `Classical.choice`, `Quot.sound`) and
otherwise fails the build. It inspects the transitive axiom set of the declaration, so a proof that uses
`sorry` or an extra axiom is rejected. Self-tests check that the gate accepts a clean proof
(`clean_example`) and rejects an unproven one.
-/

open Lean Elab Command

namespace FormalRV.Verifier

/-- The ONLY axioms a verification-clean proof may transitively depend on.
    These are the standard classical-logic kernel axioms; everything else — most importantly
    `sorryAx` and any project `axiom` — is rejected. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- `#verify_clean foo`: ACCEPT iff `foo` depends only on `allowedAxioms`; otherwise a hard
    error (build fails).  The verifier rejects incomplete / cheating submissions. -/
elab "#verify_clean " name:ident : command => do
  let declName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo name
  let axs ← collectAxioms declName
  let bad := axs.filter (fun a => !allowedAxioms.contains a)
  if bad.isEmpty then
    logInfo m!"✓ verifier ACCEPTS `{declName}`  (axioms: {axs.toList})"
  else
    throwError m!"✗ verifier REJECTS `{declName}`: depends on disallowed axiom(s) {bad.toList}.\n\
      A complete, sorry-free, axiom-free proof of the WHOLE obligation is required — \
      the verifier does not accept partial or hand-wavy submissions."

/-- `#verify_rejects foo`: the DUAL regression check — succeeds iff `foo` WOULD be rejected
    (depends on a disallowed axiom / `sorryAx`), errors if `foo` is actually clean.  Lets the
    verifier's rejection behaviour be tested without failing the build. -/
elab "#verify_rejects " name:ident : command => do
  let declName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo name
  let axs ← collectAxioms declName
  let bad := axs.filter (fun a => !allowedAxioms.contains a)
  if bad.isEmpty then
    throwError m!"#verify_rejects FAILED: `{declName}` is verification-clean (would be ACCEPTED)."
  else
    logInfo m!"✓ verifier correctly REJECTS `{declName}`  (disallowed: {bad.toList})"

end FormalRV.Verifier

/-! ## Self-tests: the gate accepts a clean proof and rejects an unproven one. -/

namespace FormalRV.Verifier.SelfTest

theorem clean_example : 1 + 1 = 2 := rfl
#verify_clean clean_example          -- ✓ accepted (axiom-free)

/-- Test fixture (unused anywhere): a claim asserted as an `axiom` instead of proved — the kind
    of "cheat" the verifier must reject. -/
private axiom unproven_fixture : (2 : Nat) + 2 = 4
#verify_rejects unproven_fixture     -- ✓ correctly rejected (a real proof is required)

end FormalRV.Verifier.SelfTest
