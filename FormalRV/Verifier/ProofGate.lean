import Lean

/-!
# The `#verify_clean` proof gate

`#verify_clean foo` succeeds exactly when `foo` is proved from the standard axioms in `allowedAxioms`
(`propext`, `Classical.choice`, `Quot.sound`), and otherwise fails the build. It reads the transitive
axiom set of the declaration, so a proof that uses `sorry` or another axiom is rejected.

In the editor an accepted declaration is reported with the axioms it uses. A build prints nothing for an
accepted declaration unless `verify_clean.verbose` is set.

`FormalRVTest/Verifier/ProofGate.lean` tests the gate. The claims it must reject are an axiom and a
`sorry`, so the test is outside the library.
-/

open Lean Elab Command

namespace FormalRV.Verifier

/-- The axioms a proof may depend on: the three standard ones. Every other axiom is rejected: `sorryAx`,
    an axiom of the project, and the axiom that each `native_decide` adds. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

register_option verify_clean.verbose : Bool := {
  defValue := false
  descr := "`#verify_clean` and `#verify_rejects` report every declaration they pass, also in a build"
}

/-- The axioms `declName` depends on, and the ones among them that are not in `allowedAxioms`. -/
def axiomsOf (declName : Name) : CommandElabM (Array Name × Array Name) := do
  let axioms ← collectAxioms declName
  return (axioms, axioms.filter (!allowedAxioms.contains ·))

/-- Report a passed check: always in the editor, in a build only under `verify_clean.verbose`. -/
def reportPassed (message : MessageData) : CommandElabM Unit := do
  let options ← getOptions
  if Elab.inServer.get options || verify_clean.verbose.get options then
    logInfo message

/-- `#verify_clean foo` succeeds when `foo` depends only on `allowedAxioms`, and is an error otherwise. -/
elab "#verify_clean " name:ident : command => do
  let declName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo name
  let (axioms, disallowed) ← axiomsOf declName
  unless disallowed.isEmpty do
    throwError "✗ verifier rejects `{declName}`: it depends on {disallowed.toList}.\n\
      A proof may rest only on {allowedAxioms}: no `sorry` and no other axiom."
  reportPassed m!"✓ verifier accepts `{declName}` (axioms: {axioms.toList})"

/-- `#verify_rejects foo` is the dual check, for testing the gate: it succeeds when `#verify_clean foo`
    would be an error, and is an error when `foo` is clean. -/
elab "#verify_rejects " name:ident : command => do
  let declName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo name
  let (_, disallowed) ← axiomsOf declName
  if disallowed.isEmpty then
    throwError "`#verify_rejects` failed: `{declName}` depends only on {allowedAxioms}, so the verifier \
      accepts it."
  reportPassed m!"✓ verifier rejects `{declName}`, as expected (it depends on {disallowed.toList})"

end FormalRV.Verifier
