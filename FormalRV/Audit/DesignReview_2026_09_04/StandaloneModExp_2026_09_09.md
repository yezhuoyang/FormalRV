# Standalone CainXu modular exponentiation — 2026-09-09

**Validated:** `lake --no-cache build FormalRV.Audit.Hoare` passes, exit 0,
**4,474 jobs**, in `standalone-modexp-final-aggregate-1.log`. All final Lean edits
are included. The job count decreased by one because the redundant admission
module was removed. No source guard or circuit changed.

The actual standalone `cxModExp` row is now proved under its own parsed
`requires`, for every complex amplitude binder and every state satisfying its
full input assertion. The canonical final semantic endpoint consumes this
standalone assertion theorem. Gidney2025's outcome implementation and complete
recursive coverage/use remain open.

## Actual source obligation

The target remains `spec cxModExp` in `Audit/CainXu2026/CainXu2026.prog`.
Its own guard already requires `gSep = bits` and `pieceLen = bits`, as well as
QCLA logarithm bounds, address/workspace/record separation, truth-table bounds,
and the phase-table polynomial law. Thus the standalone gap was not a need for a
new multipiece-modexp algorithm: it was a missing decoder and proof adapter for
the gadget's own admitted inputs. No source requirement has been narrowed.

The standalone row admits more contexts and arbitrary bounded truth tables than
the top-level Shor success guard. The proof must not assume the top-level
number-theory, preparation, or success conditions.

## Changes and proof dependencies

- `HoareModExpScalars.numeric_of_row` derives the implementation's layout,
  one-piece width, QCLA parameters and complete window coverage from the actual
  parsed scalar guard. Direct check passes in `standalone-modexp-scalars-check-2.log`.
- `HoareModExpTables.table_guard_iff_values` is a bidirectional interpretation of
  both parsed table clauses, with the original nested quantifier domains. It
  reuses the existing polynomial evaluator. The forward caller-admission theorem
  now uses this decoder as well. Both direct table checks pass.
- `HoareModExpInput.input_writer_covers` proves that the original coherent input
  names every physical wire, including fresh measurement records and correlated
  spectators. Its direct check passes.
- `HoareModExpDischarge` now discharges the standalone parsed
  call using these decoders and the existing coherent arithmetic channel. The
  top-level call specializes the standalone `parsed_blockAt` assertion proof. The universal assertion proof
  uses the existing `PreparedAt.block_of_full_input` rule, justified by full
  input coverage; it does not silently promote a local prepared-state theorem.

- The now-unused `HoareModExpAdmission.lean` was removed after a repository-wide
  Lean reference check. It duplicated the top-program numeric decoder and wrapped
  the existing GE2021 `chain_records_eq`; the new implementation uses that shared
  measurement-count theorem directly. The top adapter's arithmetic proof is no
  longer duplicated.

## Review findings behind the refactor

1. The public implementation theorem required `cxTopReq.requires` even though its
   circuit proof needed only the smaller `cxModExp` guard. This hid which
   conditions belonged to the gadget and prevented standalone reuse. The new
   decoder derives the required implementation conditions from `cxModExp`.
2. The caller and implementation had different one-way table admission paths.
   The shared `table_guard_iff_values` now gives one checked interpretation of
   both clauses; the loop variables remain within their original source bounds.
3. The previous top-call proof mixed renamed parameters, implementation action,
   table admission and source writer interpretation. The implementation now has
   a standalone owner; the top adapter handles only its guard and actual call
   parameter renaming, then consumes the universal assertion theorem.
4. Full spectator coverage is needed to promote the prepared proof. The new
   coverage proof includes the fresh record band rather than dropping it from
   the input. The output still forgets exactly the measured arithmetic records
   according to the authored postcondition.
5. Removing the old admission module also exposed a namespace-sensitive rewrite:
   CainXu and GE use definitionally equal record-count expressions under
   different names. One explicitly typed local equality specializes the shared
   GE theorem; no second arithmetic-count proof is introduced.
6. Older status objects and four section headings still described earlier gaps
   as current. The JSON now has a concise authoritative `currentStatus` and a
   reading guide distinguishing historical completion snapshots.

## Other requested gaps

Gidney2025's outcome implementation is still open. The actual `tailAfterPrimes`
source reads the Z-basis dlog-reset band at
`cb + measL1(W1,w1,D) + b`; the phase masks that need cancellation are the
X-basis releases in each `gLoop1` pass, at each pass's ordinary record base plus
`j*(2^w1-w1+2*D-2) + (2^w1-w1-1) + (D-1) + b`.
The current final phase-table address `j*2^w1*4096 + b*2^(w1//2)` also omits the
pass-dependent table offset. Correcting just one of these is insufficient.
The caller contracts must retain the pending phases correlated with the saved
records until the final cancellation. The separate missing compute-time
contributors in `gUnloop3` must also be restored. These are repository translation
findings; they are not evidence that the paper's algorithm is false.

Complete recursive source coverage and caller consumption remain open. The fresh checked parser survey confirms GE2021 33 reachable / 0 missing source rows,
CainXu 50 / 25, Gidney2025 50 / 23. No rows have been added in this continuation. The survey passed with exit 0 in
`standalone-modexp-source-survey.json`; its success means the sources parsed,
not that all reachable contracts exist.
A proved parent implementation is not evidence that each recursive child
contract was present or consumed. In particular, the phase caller still needs
to consume the coherent phase contract under its entangled input, and the
basis-indexed selected-bit `powerProduct` contract does not determine all relative
phases of a coherent address input.

## Scope

No `.prog`, `.qppm`, `.sysprog`, circuit body, language, or basic semantic model
has been changed in this continuation. The existing heavily dirty checkout is
preserved. Four stale “Current”/“Latest” section headings in the CainXu gap
map were explicitly marked historical; their original findings are retained.

## Validation

- The first discharge check accepted `parsed_row`, `input_rest_nil`, and
  `parsed_block`, including clean/dependency gates. Its top adapter timed out
  while matching `modValues` call arguments. This was fixed by explicitly
  normalizing the gap and piece-length equalities before matching the call.
- The second check caught the removed alias's namespace in two record-count
  rewrites and a now-out-of-scope legacy dependency-gate name. Those were fixed;
  the scalar, table, input, and circuit statements were unchanged.
- `standalone-modexp-discharge-check-3.log` passes, exit 0, including the
  standalone `parsed_row`, `parsed_blockAt`, `parsed_block`, and both canonical
  top-call adapters. All clean/dependency gates pass; only the three standard
  Lean axioms are reported.
- `standalone-modexp-final-aggregate-1.log` passes, exit 0, **4,474 jobs**.
  The run waited for existing Lake builds before starting. It rebuilt the
  changed guard decoders, source-writer proof, standalone contract, and dependent
  CainXu chain. The final endpoint's dependency gate now explicitly requires
  `HoareModExpDischarge.parsed_blockAt` and passes all ten required citations.
- No `sorry`, `admit`, `native_decide`, or custom axiom was introduced; the
  changed proof files pass their clean/dependency gates.
- All five canonical/draft source hashes still match the preceding verified
  checkpoint. Source refresh is unnecessary for these Lean-only changes.

