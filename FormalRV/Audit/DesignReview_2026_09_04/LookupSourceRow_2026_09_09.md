# General lookup source-row continuation — 2026-09-09

This checkpoint follows `LookupAndRecursive_2026_09_09.md`. It concerns the canonical
`CainXu2026/CainXu2026.prog`, not QPPM generation. No `.prog`, `.qppm`, compiler,
or circuit-body changes were made in this continuation.

## Result and exact boundary

`CainXu2026.HoareLookupGeneralSource.parsed_prepared` proves the actual
`cxLaRunwayAt` quantum row for every complex amplitude function in its parsed binder,
for the general multiple-piece geometry admitted by its `requires`. It returns the
lowering of the real 15-argument gadget call and a guarded canonical `PreparedAt`.

The theorem has **no callee-correctness premise**. Context/natural parameter agreement,
agreement between source and runtime arrays, and the actual parsed `requires` remain
explicit. The quantum assertions are pinned to the parsed object by `source_columns`.
No success statement, function body, or table condition is supplied as an extra
semantic assumption.

**This is a prepared-input theorem, not a universal `Block`.** The existing
`PreparedState` interpretation initializes unnamed wires to zero. A caller satisfying
the same local assertion can carry arbitrary state on unnamed spectator wires; the
source row does not claim those wires as part of its input. Promoting this result to
the universal assertion interface therefore still requires a locality/reset-frame
proof for the actual general lookup command. This boundary is neither erased nor
counted as complete recursive contract discharge.

## Proof ownership

1. `HoareLookupGeneralValue.lean` proves the sparse table encoding, partial final
   segment, packed digit bounds and bits, and the actual piece-fold arithmetic.
   `outputAction_value` proves equality on **every physical bit**: accumulator digits
   contain the packed source sum; the entire padded addend band is cleared; all other
   original bits are restored. It uses the maintained QCLA piece action and unlookup
   action rather than introducing gate semantics.
2. `HoareLookupGeneralWriters.lean` pins the exact input and output ASTs and interprets
   all named bands, including QCLA scratch at `anzBase` and fresh records at `cb`.
   `input_output_action` identifies the actual circuit output with the source writer.
   `family_density` reuses the shared two-sum vector semantics and retains all
   address/accumulator off-diagonal terms. `output_wires_below` proves that the output
   does not own the release-record band.
3. `HoareLookupGeneralGuard.lean` derives layout and numeric bounds from `requires`,
   extracts both source table laws, and admits the relocated QCLA child. Its `ancBase`
   parameter is the caller's `anzBase`, not the QROM ancilla base. Packed phase-table
   interpretation reuses `HoarePhaseTableContract.phaseGuard_values` with checked
   definition agreement.
4. `HoareLookupGeneralSource.lean` applies the already proved general QROM / QCLA /
   deferred-unlookup channel to the actual input family. `parsed_quantum_channel`
   retains the normalized history of every release record. `post_of_channel` applies
   the existing `forgetRest_normalized_mix` theorem. `parsed_prepared` instantiates
   all source amplitude binders and uses equality of parsed lowering results to keep
   the same physical command across those binders.

The shared GE expression proof was factored into
`GidneyEkera2021.HoareRunwayValue.lookup_add_value_of_piece_count`. The original
`lookup_add_value` API is preserved. GE and CainXu spell the formal parameters of
`pieceCount` differently, so syntactic definition equality cannot justify transport
of that body. The new helper shares the packed-sum evaluation proof and takes the
already proved source-specific piece-count interpretation. It does not duplicate an
expression evaluator or rename source definitions just to satisfy a transport lemma.

## Findings and design notes

- **Prepared versus universal remains the main interface risk.** A matrix equality
  for the prepared source ket is useful but is not a local pre/post contract on
  arbitrary caller states. Preserve the different interfaces and count them separately.
- **Exact definition equality can be too strong.** Alpha-renamed `pieceCount`
  parameters blocked a naive reuse path. Share the semantic lemma at its true
  dependency boundary instead of duplicating a 50-line evaluator proof.
- **Scratch ownership must be literal.** The CainXu row includes a whole extra QCLA
  scratch band, unlike the GE writer. Reusing the GE writer AST directly would omit
  part of the actual source assertion. The new `rfl` pins check all source columns.
- **Record mixtures are part of the channel.** The output is not globally the pure
  post ket. It is a normalized mixture over QROM/unlookup/power-product-release records;
  only the source assertion's maintained forgetting semantics removes those records.
- **Bitwise modular arithmetic is not ordinary whole-register addition.** The general
  source operation adds separate `gSep`-bit table slices to `pieceLen`-bit accumulator
  chunks modulo `2^pieceLen`. The proof now establishes exactly this packed function,
  including padded gaps and a shorter final table segment.
- **Layout proofs should avoid exhaustive writer-case splitting.** An initial
  `split_ifs` / `simp_all` proof elaborated poorly. Proving that active address,
  accumulator, and control wires avoid each clean band gave a short deterministic
  normal-form proof and practical module checks.
- **Abbreviation mismatch can hide trivial inequalities from automation.** The first
  channel check treated `size v` and its unfolded product as unrelated arithmetic
  atoms. The final proof explicitly changes the scratch bound to `j < size v` and
  exposes the measurement-count formula before reassociating natural addition.

No new program/spec bug was found in this general lookup row. This continuation does
not strengthen earlier findings about the paper author's implementation: outstanding
Gidney2025 issues are in this repository's translation unless independently established
against the reference implementation.

## Validation

Direct accepted builds:

| Log in the Lake root | Result |
|---|---|
| `lookup-value-build-1.log` | exit 0; 3,964 jobs |
| `lookup-writers-build-1.log` | exit 0; initial writer normal form, before later additions |
| `lookup-guard-build-1.log` | exit 0; 3,973 jobs, includes full writer/action proofs |
| `lookup-source-build-2.log` | exit 0; 3,974 jobs, includes all final proof-module edits |

Earlier writer checks 2/3 and source check 1 failed on unfinished tactic scripts;
they are not validation evidence. Their failures were fixed before acceptance.
The final source theorem passes `#verify_clean` and a dependency gate requiring the
parsed row, source-guard/table extraction, actual general circuit, writer action,
coherent family interpretation, and normalized-record postcondition. The gate rejects
use of the old monolithic `SemanticProof.qclaRunwayAddC_correct` proof.

**Final aggregate: `lake --no-cache build FormalRV.Audit.Hoare` passed, exit 0,
4,466 jobs**, in `lookup-source-final-aggregate-1.log`. All final Lean edits are included;
the CainXu and GE2021 semantic endpoints and dependency gates passed their rechecks.
`FullChainValidation.json` records this checkpoint. `Audit.Hoare` imports the new source theorem.
All five audited source hashes match the prior fresh-source checkpoint; a source-reader
refresh is therefore unnecessary. The new Lean files contain no admitted proofs,
custom axioms, or `native_decide`, and all lines satisfy the 100-character skill limit.

## Remaining work

- Prove the general lookup's spectator locality and lift the prepared row to a
  universal guarded `Block`, using the existing reset-frame/marginal composition rules.
  The concrete next obligation is that the actual lowered command avoids every wire
  in `restWires dim (Ket.wires ... inputAssertion.ket)`. The shared
  `c_eval_forgetRest_comm` and `PreparedAt.marginal_step` are the intended interfaces;
  input/output wire inclusion and reset idempotence then handle the output's larger
  forgotten set. Do not replace this command-locality obligation by a caller-supplied
  final postcondition or silently strengthen `PreparedAt`.
- Close Gidney2025's actual outcome implementation. The saved lookup X-release masks,
  all-pass vent-phase accumulation, omitted unloop phase contributors, and coherent
  intermediate contracts remain to be repaired/connected; this continuation did not
  change or discharge them.
- Complete recursive source coverage and proof discharge. Inventory is unchanged:
  GE2021 33 reachable / 0 missing source rows; CainXu 50 / 25; Gidney2025 50 / 23.
  Source-row presence is not proof closure. The inherited fixed-basis
  `maskedPhaseFlips` row still does not certify coherent relative phases.
- The standalone `cxModExp` contract under its broader own guard remains distinct from
  its already proved canonical top-program call. The canonical CainXu and GE2021
  endpoint proofs retain their previously documented scope and success bounds.

No universal gadget family was newly closed in this continuation. One existing source
gadget family gained its general, coherent, guarded prepared-input proof.
