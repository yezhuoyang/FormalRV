# Hoare-interface refactor: implementation record

Follow-up: [HoareExpansion.md](HoareExpansion.md) records ten further source-bound gadget contracts and authorized legacy-code removal. This file retains the initial pass and its validation history.

This records implementation after the architectural review. `Validation.md` describes the
earlier read-only review, not the subsequent edits. The workspace contained extensive existing
uncommitted changes; this work does not attribute that entire diff to this refactor.

## Acceptance boundary

The requested end state is a proof of the three actual programs' final specifications from
their local contracts. **That end state is not yet established.** The completed local chains
below are checked progress toward it. No final success bound is inserted as an axiom, assumed
as a new theorem argument, or weakened to make an endpoint pass.

The source language, AST, lowering, and `c_eval` remain in use. Existing pair-channel,
measurement-mixture, arithmetic, and vector-action proofs supply the leaf mathematics.

## Interface changes

| Change | Why it matters |
|---|---|
| `QParamSpec/Hoare.lean` | One universal state-predicate triple, with sequence, consequence, bounded loop, and preservation rules |
| `CellStep` defined through `Hoare.Triple` | Existing cell proofs share the same calculus; old signatures remain compatible |
| `Hoare/Parsed.lean` | Distinguishes `BlockAt`/`Block` from the strictly prepared `PreparedAt` compatibility adapter |
| `Hoare/Cells.lean` | One conversion from existing basis-support proofs to parsed universal contracts |
| `Hoare/Physical.lean` | Reuses `ComOK`, positivity, and trace preservation; valid outputs cannot be the zero matrix |
| `Hoare/UnitaryFrame.lean` | Shares the unitary frame proof for assertions on untouched wires |
| `Hoare/Semantic.lean` | Restricts probability contracts to normalized states, checks classical input/output, rejects unsupported approximation fields |
| `Audit/HoareRules.lean` | Checks the common rule and bridge proofs for disallowed axioms |
| `Audit/Hoare.lean`, imported by `FormalRV.lean` | Makes the migrated modules reachable from the normal root build |
| `scripts/build/build_hoare.py` | Refreshes reachable source-binding module traces before normal Lake compilation |

`SemanticAt` demands quantum, classical, and outcome evidence about the same output state.
Its input includes positive semidefiniteness, trace one, and the current classical assertion;
its output preserves physical validity. Its projections retain that admissibility domain.
Both assertions must be present and exact (`err = none`), because the legacy interpreter
does not consume approximation fields. It does not certify resource claims. An outcome-only
row instead needs a physical invariant triple whose postcondition is its parsed `specOutcomes`.

## Concrete chains

| Source | Implemented proof | Scope |
|---|---|---|
| Cain–Xu `qclaComputeInv` | `HoareQcla.computeInv_parsedCall` | Actual three calls compose with `Triple.seq`; actual source `requires` discharges layout; universal parsed assumes/ensures |
| Cain–Xu `qclaNotB` | `HoareNotB.notB_parsedCall` | Symbolic per-bit invariant composed with `Triple.range`; actual parsed pre/post and lowering |
| Cain–Xu `cxIQFT` | `HoareProof.iqft_parsedCall` | Universal preservation of the parsed workspace assertion; shared unitary freshness and three nested loops; actual source lowering at fixed assertion fuel |
| Gidney `gLoop2` | `HoareLoop2Core` / `HoareLoop2` | Exact measurement-mixture invariant, fresh record propagation, actual lowered loop; prepared parsed arithmetic endpoint remains explicitly prepared |
| GE requested draft `gIdealIQFTRead` | `HoareIQFTRead.draft_call_prepared_hoare` | Actual checked draft lowering and parsed input/output; a vector invariant is composed with `Triple.range` and decoded at the endpoint |
| GE coherent IQFT family | `HoareIQFTRead.coherent_loop_hoare` | Finite coherent superpositions, including arbitrary background values, use the same loop certificate |
| GE draft IQFT resources | `HoareIQFTReadResources` | Actual lowered footprint and five gate-count fields; the draft's touched-qubit expression equals the proved footprint |

Exact-state and prepared-state predicates are visible in these theorem types. The Gidney
mixture proof is not a proof of arbitrary off-diagonal coherence. The GE coherent theorem
does retain those superpositions. Neither is advertised as the complete Shor outcome theorem.

## Source defects and corrections

1. **GE duplicate draft specification.** The draft included the canonical file and then
   redeclared `gIdealIQFTRead`. The checked parser rejected the expanded program, while the
   old spec extractor could select the first block and silently ignore the draft change.
   The approved split moves common declarations to `GE2021.shared.prog`; the canonical
   wrapper and requested draft each supply one explicit IQFT-read spec. Checked parsing and
   declaration comparisons establish identical canonical program/gadgets/definitions/specs
   modulo spec declaration order. The exact requested draft is now a valid checked target.
2. **Cain–Xu record allocation outside the state dimension.** The old `program[q: dim]`
   starts classical record slot zero at wire `dim`, already outside `DensityMat dim`.
   The program now declares `q: ctrlWire + 1` and requires
   `ctrlWire + 1 + recSlots ≤ dim`, matching the existing quantum layout and GE convention.
   `HoareLayout.program_quantum_width` and `program_record_bound` check the actual source.
3. **Cain–Xu IQFT register ordering contradicted its caller.** The old IQFT requirement put
   the exponent before `anzBase`; `cxLayout` puts both workspaces before the exponent.
   The requirement now uses workspace end ≤ exponent start and exponent end ≤ dimension.
   `HoareLayout.iqft_workspace_before_exponent` and `iqft_exponent_bound` extract the corrected
   obligations from the parsed source precondition. No circuit body changed.
4. **Gidney reduction step hides helper initialization.** Its input named only the data
   rail, although the measured-adder proof needs zero operand/helper rails. The prepared
   interpreter supplied those zeros silently. The source correction makes those rails
   explicit; record-state initialization remains an additional visible Hoare obligation.
5. **GE and Cain–Xu subtable stride uses the wrong width.** `W` counts output bits, while
   the lookup address has `wExp + wMul` bits. Both tops now require
   `tSize = 2^(wExp + wMul)`. `Audit/TableLayout.lean` extracts the actual clauses, proves
   distinct blocks do not overlap, and records a concrete collision under the former stride.
   This intentional correction follows the canonical-preserving GE source split described
   above; it changes the top precondition. See `TableContracts.md` for details and witness impact.
6. **Table entries did not inherit the QROM output-width requirement.** Both tops now require
   every accessed `T[a]` to fit `W` bits, across the two passes and all multiplication/source
   windows. `Audit/TableLayout.lean` extracts the exact quantified clauses from both parsed
   tops. The adjacent outcome comments now accurately state that the nonzero conjunct excludes
   the all-zero record, while the `1/8` margin and algorithmic table relation remain unproved.
   The event and probability bound were not changed.

## Further problems exposed during implementation

- **Outcome-only QFT row:** Gidney `gQftMeasure` deliberately has no `ensures`. A fixed pure
  postcondition for every measurement result would be false. Its basis-input uniform outcome
  theorem also cannot certify how approximate QFT acts on the superposition used by Shor.
  The source must eventually carry an appropriate expressible algorithmic contract, and the
  corresponding probability/approximation theorem must be proved. No pure-state post was invented.
- **Initialization versus numeric context:** a numeric condition on `c[...]` is not
  automatically an assertion about the current density state's record wires. Writing that
  condition does not discharge a fresh-record hypothesis in a compositional proof.
- **Global outcome residuals remain:** the existing Cain–Xu endpoint assumes `hlinear` and
  `hexpMass`; GE's endpoint assumes `hborn` after composing prepared rows; Gidney's final
  program probability link remains open. Work-register cleanup cannot prove those bounds.
- **Missing algorithmic table contracts:** GE and Cain–Xu accept semantically unrelated
  `T`/`Tbar` arrays, subject only to the added storage bound on `T`.
  Storage bounds do not establish the modular multiplication table or its coherent phase
  correction. `TableContracts.md` records the exact indexed phase relation and primary-paper
  arithmetic requirements, and distinguishes a source-level zero-table argument from a
  kernel-proved complete counterexample. These contracts and their circuit proofs are needed
  before the outcome residual can honestly be described as only an analytic bound.
- **Historical resource witnesses are now rejected:** GE `geTopEnv` uses
  `(wExp, wMul, tSize) = (2, 2, 4)`, and Cain–Xu `cxProgEnvAdm` uses `(1, 2, 2)`.
  Both violate the corrected parsed stride requirement. `TableLayout` proves these rejection
  facts independently of the old numeric transcriptions. Inline migration notices mark the
  historical witnesses; their existing gate-count equations are retained as equations about
  those old points, not evidence of current program admissibility.
- **Unproved margin in source outcome:** the added nonzero-first-word conjunct retains the
  bound `1/8`, with a comment appealing to negligible mass. That margin still needs a theorem
  on the declared parameter domain. It has not been weakened or certified here.
- **Draft qubit column:** the requested GE draft includes a meaningful touched-qubit count,
  but the old `specCostOK` ignores that key and full resource admission rejects it. A separate
  footprint theorem can justify the count; it does not automatically repair the resource API.
- **Import ownership:** Gidney `Semantic/Loop2Row` imported `Resource/OnePrime` for one
  elaboration helper. That dragged unrelated failing resource proofs into a state proof.
  The helper is extracted to `Bindings/Elaboration.lean`, preserving its original declaration
  namespace and signature. The semantic lane now imports that small owner directly.
- **External-source freshness:** changing a `.prog` does not invalidate its old `.olean`.
  The new validation command removes only generated `.trace` files of reachable source-binding
  modules and lets Lake rebuild them and their dependents. It is a targeted workaround;
  native Lake file dependencies are still the long-term fix. Concurrent builds must finish
  before using it.
- **Generated declaration simplification:** directly supplying a freshly generated
  `qparmspec_def` name to `simp` can trigger Lean's missing realization metadata error.
  `HoareLayout` explicitly unfolds the generated definition before simplifying its meaning.
  This is elaborator API debt, not a mathematical assumption.
- **New-interface review fixes:** the first `SemanticAt` draft allowed the zero matrix as
  input while demanding an absolute positive probability. That made such contracts impossible.
  The revised certificate has a normalized physical domain and preserves it; it also rejects
  ignored approximation fields instead of calling them checked. These issues were found by
  an independent review before the migration was accepted.
  The public Cain–Xu IQFT endpoint also fixes assertion fuel to 8; its internal arbitrary-fuel
  proof cannot be cited at fuel zero to erase the source's workspace widths. That endpoint
  proves the source's workspace frame, not the IQFT Fourier distribution.
- **Downstream artifact drift:** all three corrected `.qppm` files were synchronized and
  checked byte-for-byte against the OCaml compiler. Staged Cain–Xu QEC/system output is
  reproducible but rejected by the Lean readers, and an old-layout control exposes unrelated
  generator drift. Live QEC/system artifacts remain stale; see `ArtifactPropagation.md` for
  the exact failures. This migration does not certify a current end-to-end compiler pipeline.

## Validation

- Common rules, `Parsed`, `Cells`, and `Physical` built successfully.
- All 26 final common `#verify_clean` checks accepted only Lean's standard axioms,
  including the independent-review corrections and shared range/frame helpers.
- Both Cain–Xu local chains and the source layout checks compiled and passed their clean gates.
- GE draft checked parsing, canonical declaration preservation, the source-bound loop endpoint,
  and the footprint/count extension compiled and passed their proof gates.
- Gidney's exact-mixture loop and prepared arithmetic endpoint compiled; the existing endpoint
  now consumes the canonical loop proof, and all 12 checks in `HoareAudit` passed.
- **Final fresh aggregate build passed:** `python scripts/build/build_hoare.py` refreshed all 30
  reachable `.prog` binding modules and built `FormalRV.Audit.Hoare` successfully (3,814 jobs).
  The final log is `hoare-final-fresh-build.log`; input hashes and check counts are in
  `HoareValidation.json`. This includes all migrated endpoints, eight table-layout gates,
  and the corrected normalized/exact semantic interface. All 68 proof gates declared in the
  19 new Lean files have matching acceptances in that final log. Non-failing linter suggestions
  remain; the build is not advertised as warning-free.
- The first integration run reached the final aggregator but failed because its new
  `TableLayout` import was added after Lake discovered the build graph. That integration
  ordering mistake was repaired; it is not a pre-existing repository failure. The final
  fresh run above was started after the proof imports and program sources were frozen.
- `git diff --check` passed for the scoped migration changes. The new Lean files contain
  no `sorry`, `admit`, or axiom declarations and respect the 100-character line limit.

The existing whole-project resource lane also has failures in Gidney `Resource/Tail.lean`;
those were encountered before the new semantic proof elaborated. The import extraction
removes that accidental dependency from this lane. This record does not call the whole
workspace clean merely because the focused migration target compiles.
