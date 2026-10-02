# Native factory admission — 2026-09-17

Scope: R1 local magic contracts and R3 complete resource accounting. This follows an audit of
the actual `Rules2.Magic` arm, not a new compiler model or a fault-tolerance obligation.

## Bugs reproduced and fixed

Native lowering checked factory latency but did not check the contract's encoded output size.
A real Steane QPPM T preparation compiled into a seven-qubit request with an authored one-qubit
factory output. A CCZ preparation compiled into a twenty-one-qubit request with an authored
seven-qubit output. A T preparation with zero factory workspace also compiled successfully.
All three contradict the existing `VerifiedResources.factoryFits` admission conditions.

`Factory_decl.check_request` now checks the exact physical output width, positive workspace,
and agreement between the cached workspace and declared field, in addition to existing latency
admission. Duplicate/missing output or workspace fields are refused for direct AST clients too.
`Rules2.Magic` applies this before workspace allocation or time advancement; output-width
multiplication now uses checked arithmetic. Existing latency APIs and theorem statements remain.

`Examples/DeliveryPorts/FactoryBefore` contains the actual pre-fix QEC and system files.
`FactoryAudit.lean` imports those system files with the standard parser and contract reader,
then checks the actual output/workspace discrepancies and strict factory rejection in Lean.
`FactoryAdmission.lean` supplies the general wrong-output, zero-workspace and under-allocation
rejection lemmas by using the existing factory-contract theorem.

## Validation

- `factory_output`: public QPPM → QEC → system T/CCZ positive and negative cases; malformed
  direct contracts; rejection before allocation/time mutation; real `NestedPortBounds.qppm`
  mixed T/CCZ refusal through both direct and printed/parsed QEC.
- Native regression suites: factory latency, logical delivery extents, magic scope,
  resource scheduling, physical ranges, resource lifetimes, system surgery, surgery consumer,
  full injection and surgery semantics. Old unit fixtures now declare their actual output and
  workspace sizes. The semantic T simulator uses one workspace qubit as required by admission.
- All 11 freshly regenerated DeliveryPorts artifacts match the saved files byte for byte.
  The positive T/CCZ resource certificates and the new negative audit use those actual files.
- Lean target: `FormalRV.Examples.DeliveryPorts.FactoryAudit`; clean-axiom checks are in the
  audit and generic admission module. Logs: `compiler/_scratch/factory-audit-lean.log` and
  `compiler/_scratch/factory-output-final.log`.
- `ReviewQecExamples.ps1` and the root import include the new audit. Frozen failures are
  deliberately excluded from regeneration.

## Boundaries

This is a resource-contract fix, not a proof of factory implementation fidelity. Positive
workspace is a requirement of the existing resource model, not a claim about all physical
factory designs. The native language currently has one factory contract; it cannot justify
both seven-qubit T and twenty-one-qubit CCZ outputs in the same Steane program. The compiler
now refuses that mismatch. Separate per-species native contracts would require an explicit
language extension; do not silently reinterpret exact output size as maximum capacity.

The OCaml/parser-to-Lean connection is still a validation boundary. General distinct-parent
preservation through relocation and final source-to-resource composition remain open under
the completion plan. No milestone was closed by counting these additional lemmas or tests.
