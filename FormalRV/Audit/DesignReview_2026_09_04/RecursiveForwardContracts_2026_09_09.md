# Forward-adder recursive contracts

Scope: `Audit/Gidney2025/Gidney2025.prog`. No compiler, `.qppm`, or `.sysprog` work.
Targeted Lean validation passed: **3,745 jobs, exit 0**. All six parsed local-contract
endpoints and the recursive caller applications pass the axiom and dependency checks.
The fresh checked source survey passes for all three papers. The full `Audit.Hoare`
aggregate was not rerun. The earlier 3,858-job record-source result is historical for
this source revision. Logs: `recursive-forward-check-3.log` and
`recursive-forward-source-survey.json` at the repository root. All 12 frozen
validation inputs still match. A fresh checked-parser comparison against the
turn-start source confirms **all parsed gadgets and programs are unchanged**;
see `recursive-forward-source-preservation-3.log`. An independent exact comparison
also preserves every pre-existing nonblank source line. The structured result is
`recursive-forward-validation-status.json`.

## What was missing

Six reachable forward-core gadgets had circuit proofs in the measured-adder example,
but no state contracts in the paper source: `gidneyFirst`, `gidneyInterior`,
`gidneyLast`, `finalCxCascade`, `gidneyForwardProp`, and `gidneyForward`.
The existing `Semantic/MeasAdderShared.lean` established circuit agreement, which
alone did not supply parsed paper contracts. This encouraged repeated arithmetic work.

Each now has explicit `requires`, `assumes`, and `ensures` in the canonical paper
source. The shared value definitions precede the program, as the existing parser
requires. Circuit bodies, gadget parameters and call arguments are unchanged.
No resource estimate is added to these semantic-only rows.

## Proof ownership and exact scope

- `HoareForwardSource.lean` binds all six paper rows, proves agreement of every
  reachable value definition with the example, and reuses its arithmetic proofs.
- `QParamSpec/Hoare/RangeBasisContract.lean` specializes the existing
  `block_of_basis_specTriple` rule to interval writers. It proves bounds,
  consistency, coverage and locality. It introduces no interpreter or gate semantics.
- The six `*_block` endpoints are local `Block` contracts on arbitrary supported
  matrices and spectator wires. The six `*_parsed` endpoints also provide the
  parsed gadget identity and actual lowering; a lowering is not left as a hypothesis.
- `HoareForwardCallUse.lean` checks that this six-gadget subgraph has no missing
  child rows. Its total `callsWellFormed` check resolves every call inside the source-filtered
  core environment and verifies argument counts. Its branch and forward-call
  applications use the new contracts at
  actual parsed caller expressions, with child sizes supplied by the parent layout.

These are **basis-support contracts**. They do not establish relative phases
between different operand values. The parent block proofs reuse existing whole
circuit arithmetic; the complete parent invariant that composes child postconditions
is still separate work. A source-coverage theorem does not discharge that invariant.

## Additional findings

1. The example's measuring rows implicitly prepare unnamed measurement records at
   zero. Importing those rows as unrestricted local contracts would be unsound.
   Fresh records must be explicit in the paper preconditions, and their use proved.
   This continuation deliberately does not count those measuring rows as closed.
2. The shared propagation parameter is `m`, while the paper's actual formal is
   `nSeg`. The general renaming theorem requires definition-environment freshness
   for both names, which fails for `m` in the recursive definitions. The existing
   value and fold lemmas already accept arbitrary parameter expressions; these are
   used directly, retaining the source formal and avoiding a false freshness premise.
3. `finalCxCascade` acts on `[0, 3*n-1)`, while the paper reserves `3*n` qubits.
   The local contract correctly covers the acted-on interval and permits arbitrary
   state on the additional reserved wire. No width or body change is needed.
4. Repeated row bindings reparse the same large source. This is a build-time cost,
   not a semantic gap. Future parser-caching work must track source dependencies;
   Lake currently does not track these elaborator IO reads automatically.

## Remaining coverage

The fresh checked survey reports GE2021: 0 missing source rows; CainXu2026: 25;
Gidney2025: 16 (previously 22). These counts concern source rows only.
The full Gidney2025 coherent outcome and complete recursive contract use remain open.

Remaining Gidney2025 rows:

`gQftStage`, `gidneyMeasInteriorRev`, `gidneyMeasFirstRev`, `accYSwapG`, `gUnloop3Rounds`, `addConstNoCarry`, `conditionalAddPNC`, `gidneyModAddSub`, `gidneyModAddBackRec`, `gUnloop3Round`, `prepConst`, `prepMaskedP`, `gidneyMeasReverse`, `gUnloop3HalfA`, `gUnloop3HalfB`, `gidneyMeasLastRev`.
