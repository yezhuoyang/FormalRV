# GE2021 record origins at the declaration context, 2026-09-24

## Finding

Four GE2021 gadget assertions state measurement records at the wrong origin.

The maintained program-satisfies-spec judgment (`specSat`) lowers a unit at record
origin 0, so the body's `measure q ↦ c[cb + i]` writes physical wire `cb + i`. It
evaluates the assertion columns at `blockCtx`, whose record base is the unit's declared
`q:` width, so an assertion band `c[j]` means wire `qWidth + j`. The Gidney2025 correction
of September 21 adopted this standard and reopened `mxDescending` and `mzDescending`.
It was not applied to GE2021.

| Row | Declared `q:` | Record written | Record asserted at `blockCtx` |
|---|---|---|---|
| `gExpAllMeasure` | `recBase + numMults*wExp` | `cb + g` | `recBase + numMults*wExp + cb + g` |
| `readout` | `wBase + regWidth` | `cb + i` | `wBase + regWidth + cb + i` |
| `ge2021UnlookPhaseup` | `dim` | `cb + i` | `dim + cb + i`, outside the register |
| `ge2021Unlookup` | `dim` | `cb + i` | `dim + cb + i`, outside the register |

Each `requires` treats `cb` as a physical wire (for example
`expWire + i ≠ cb + j`, `ppHigh + 2^kH ≤ cb`). The existing proofs therefore evaluate
the assertion in hand-built contexts with record base 0:
`HoareExpMeasureRow.RowCtx.rbase`, `HoareReadoutDischarge.RowCtx.record_base`, and
`hRec` in `ge2021UnlookPhaseup_outcomes`. That docstring already notes that without
`hRec` the band names "a wire this circuit never touches". The channel proofs remain
valid. What fails is the identification of those contexts with the source assertion.

`gExpAllMeasure` was counted as reviewed complete on September 19. Under the September 21
standard that review is an overclaim, so the row is reopened here. `readout` was already
flagged as unresolved in the September 19 readout scope review.

## Checked evidence

Run: `compiler/_scratch/ge2021-record-origin-20260924`, raw `lean.exe` 4.29.1, two
threads, archived September 21 cache, no `-o`, no cache mutation.

- `ExpMeasureOrigin.lean` (`expmeasure2`, exit 0, 12 clean gates). Admitted normalized
  input: `wExp = 1`, `expWire = 0`, `recBase = 1`, `numMults = 1`, `cb = 2`, `dim = 5`,
  `e = 1`. The actual parsed call `gExpAllMeasure(1, 0, 1, 1, 2)` writes 1 on wire 2
  (`physical_record_probability = 1`). The declaration context has record base 2,
  so the authored outcome reads wire 4, which stays 0. `parsed_counterexample` proves
  the guard, validity, the input assertion, `¬ specOutcomes` and `¬ SemanticAt`.
- `ReadoutOrigin.lean` (`readout3`, exit 0, 14 clean gates). Admitted input:
  `bits = gSep = pieceLen = 1` (register width 3), `pBase = 0`, `wBase = 3`,
  `numMults = 0`, `cb = 6`, `dim = 15`, `u = 1`. The parsed body writes the word on
  wires 6–8. The declaration origin is 6, so the authored band is wires 12–14,
  whose reading 1 has probability 0. Same conclusions as above.
- `UnlookupOrigin.lean` (`unlookup2`, exit 0, 9 clean gates). For both `[q: dim]` rows,
  `blockCtx` has record base `dim`; the Born projector of any wire `≥ dim` is zero,
  so `Pr[c[cb + i] = 1] = 1/2` is false for every state (`half_outcome_false`).
  `upp_no_command` and `unl_no_command`: at such a context, no command satisfies either
  row on any admitted physical input.
- `UnlookupWitness.lean` (`witness2`, exit 0, 9 clean gates): an admitted
  `ge2021UnlookPhaseup` instance at `blockCtx` (`W = 1`, position wire 4, product bands
  `{0,1}` and `{2,3}`, `cb = 6`, `dim = 8`) with a physical input satisfying the
  assertion. `no_command`: no command satisfies the row there, so the previous result
  is not vacuous.

Hashes of every passing input and log are pinned in `validation.json` in the same run.

Earlier failed attempts (`expmeasure1`, `readout1`, `readout2`, `unlookup1`,
`witness1`) are kept and excluded; they failed on proof-script details only.

## Second defect: uninitialized record bands

Reported by the CainXu2026 owner for its twins, and confirmed here by reading the source.
`powerProductRelease`, `ge2021UnlookPhaseup` and `ge2021Unlookup` never set their record
band to `|0⟩` in `assumes`. Each body applies a correction `when c[…]` after
`measure … ↦ c[…]`, and the lowered measurement XORs its outcome into the record wire.
Under the universal local-assertion semantics the record band is arbitrary. A record
that starts at 1 inverts the correction, so the reset wire ends at 1 and the quantum
`ensures` fails at any record origin. The prepared-input results hold only because that
semantics pins unnamed wires to `|0⟩`.

Gidney2025 and CainXu2026 both state
`powerProductRelease` with `|0⟩_q[cb, cb + (2^k - k - 1))` in `assumes` and
`cb + (2^k - k - 1) ≤ dim` in `requires`; the GE2021 text has neither. That is direct
evidence of a GE2021 transcription gap. `ge2021UnlookPhaseup` also lacks
`cb + W ≤ dim`, which its legacy proof assumes (`hcbd`).

Checked in `UnlookupDirty.lean` (`dirty2`, exit 0, 18 clean gates):

- `dirty_cell`: a generic lemma for the cell `H j; measure j ↦ s; when s: (P; X j)`
  whose record `s` starts at 1. Both branches end with `j = 1`.
- `reset_fails`: such a mixture violates any cell assertion demanding `j = 0`.
- `block_fails`: the actual parsed `ge2021UnlookPhaseup(1, 4, 1, 1, 1, 1, 1, 0, 2, 0, 6)`
  call violates the row's own `BlockAt` at an admitted declaration-context instance.
  The input has position wire 4 at 0 and record wire 6 at 1; the output leaves wire 4 at 1.

The CainXu2026 owner reuses `dirty_cell` for its twins.

## Classification

Source assertion transcription mismatch. It is not a paper bug: every lowered circuit
writes the intended value to physical `cb + i`. No circuit, success bound or other row
is affected. The top-level `ge2021Ideal` theorem uses the declared program origin
(`hrecord`) and the parser's rebased calls, so the whole-program outcome proof stands.

`CainXu2026.prog` carries a byte-identical `gExpAllMeasure` block as
`cxExpMeasure` (see `QParamSpec/Basis/MeasBasis.lean` §5), which is also counted as
reviewed complete. It is owned by the CainXu2026 task and was not examined or edited
here.

## Proposed repair (not applied)

Follow the accepted Gidney2025 Fourier repair: state records relative to the declared
origin, and admit only records at or above it. Proposed text:

- `gExpAllMeasure`: add `recBase + numMults*wExp ≤ cb` to `requires`; write the outcome
  as `c[cb - (recBase + numMults*wExp), cb + numMults*wExp - (recBase + numMults*wExp))`.
- `readout`: add `wBase + regWidth(bits, gSep, pieceLen) ≤ cb`; subtract the same
  width in the ensures equation and the outcome band.
- `ge2021UnlookPhaseup`, `ge2021Unlookup`: `q: dim` leaves no in-range record wire, so
  the declaration must change. All quantum wires are already below `cb` by `requires`,
  so declare `q: cb` and write the outcome as `Pr[ c[i] = 1 ] = 1/2`.
  `ge2021UnlookPhaseup` also needs `cb + W ≤ dim` in `requires`: its existing proof
  assumes it (`hcbd`) and the guard does not imply it.

- `powerProductRelease`: adopt the Gidney2025/CainXu2026 text, adding
  `|0⟩_q[cb, cb + (2^k - k - 1))` to `assumes` and `cb + (2^k - k - 1) ≤ dim` to
  `requires`. Both unlookup rows likewise add their record bands to `assumes`
  (`|0⟩_q[cb, cb + W)`, plus the two release ranges for `ge2021Unlookup`).

Scope change, stated explicitly: standalone `gExpAllMeasure` and `readout` calls with
records below the declared width are no longer admitted. The program's calls satisfy
the new guards (`ge2021Layout` puts every quantum band below `ctrl`, and records start
at `ctrl + 1`). Success bounds are unchanged.

Coordination before applying: the resource task owns generated stages and is staging
GE shared-source patches; the declared width of the unlookup gadgets is used by the
parser's width checks and possibly by generated stages. The CainXu2026 owner should
decide on `cxExpMeasure`. After the edit, rebuild with
`scripts/build/build_hoare.py --source-directory FormalRV/Audit/GidneyEkera2021`.

## Repaired rows checked against the proposed text

Proposed files: `proposed/GE2021.shared.prog` (`1fc01d31…`) and an unchanged
`proposed/GE2021.prog` (`7dbc436a…`); patch `RECORD_ORIGIN_SOURCE.patch` (`8d12aaf6…`).
Each check binds its row with `qparmspec_def … from` the proposed `.prog`. The
`gExpAllMeasure`, `readout` and `powerProductRelease` gadget bodies are byte-identical
in the canonical and proposed files, so the canonical lowering lemmas apply. Same run,
cache and settings as above.

- `RepairedExpMeasure2.lean` (`repairedem2`, exit 0, 6 clean gates). `semantic_rows`:
  every admitted `e` of the repaired row has `SemanticAt` at a context whose record base
  is the declared width (`hrb : cm.recBase = recBase + numMults*wExp`). The other
  premises are the row's scalar lookups. The proof reuses the existing universal
  `row_support` and `geometry_of_row` at the same variables with base 0. The new
  `requires_vars`, `assumes_vars` and `ensures_vars` show that this row's guard, input and
  output read only the variable list. The outcome band is placed by
  `RecordPlacement.relative_range_wires` using the new guard `recBase + numMults*wExp ≤ cb`.
- `RepairedReadout.lean` (`readoutfix1`, exit 0, 8 clean gates). `parsed_contract`: the
  parsed body lowers to `roChain`, and every admitted `u` has `SemanticAt`, including the
  `ensures` record equation and the outcome. The row context's record base is
  `wBase + regWidth`, and `declared_width_value` shows that this is the value of the
  declared `q:` expression. The proof repeats the existing `HoareReadoutDischarge`
  argument under that context; only the guard decode (seventh conjunct) and the record
  band (`c_wires`, relative placement) change.
- `RepairedPPR.lean` (`pprfix1`, exit 0, 7 clean gates). `parsed_block`: the literal GE
  call lowers to `ppReleaseCom`, and the universal `Block` of the repaired row holds under
  `geDefs`. It is the CainXu2026 adapter with GE's four-conjunct guard. It reuses
  Gidney2025 `release_cells`, `source_cells` and `parsed_call_lower`, with definitions
  transported through the existing `geDefs_gDefs_agree`.
- `repairedem1` failed and is excluded. `Iff.rfl` cannot move the record base across
  `SExpr.evalF`, whose compiled definition does not unfold definitionally.

For production, the natural form of the first two changes the existing row contexts
rather than adding a second proof. `HoareExpMeasureRow.RowCtx.rbase` and
`HoareReadoutDischarge.RowCtx.record_base` would state the declared width instead of `0`,
and only the outcome and record-equation steps change. Their other consumers
(`HoareReadoutAdmission`, the measurement call context in `HoareExpMeasureRow`, the
contract chain) must then supply the declared width. This is part of the coordinated
integration.

Both unlookup rows are also proved against the proposed text
(`compiler/_scratch/ge2021-unlookup-20260924/UnlookupFull3.lean`, `fcf8790c…`).

- `upprow2` (exit 0, 16 clean gates): `upp_parsed_call_semantic` for `ge2021UnlookPhaseup`.
- `unlrow2` (exit 0, 31 clean gates): `unl_parsed_call_semantic` for `ge2021Unlookup`.
  The same file's first 16 declarations pass unchanged.

Both hold at every admitted binder instance, on every physical input, at the declaration
context whose record base is the new declared width `cb`. The layout is decoded from each
row's own guard. The body measures every position wire while the input names only
position `i`. The proof therefore does not use a frame lift. Instead, it proves on
arbitrary spectators that each trip keeps the cells it must keep (`cell_step`, from the
existing `phaseRelease_pair`). It also shows that the measured cell reads `1` with
probability exactly `1/2` (`cell_record_half`), and that later commands avoiding record `i`
preserve that probability (`prob_avoid`). The earlier failed runs `cells1`, `upprow1` and
`unlrow1` are excluded; they failed on proof-script details only.

`ProposedEnv.lean` (`env1`) checks that the proposed file parses to the canonical gadget
environment and `define` table (`rfl`). Gadget definitions record name, parameters and
body only, so the `q: cb` change cannot alter any lowering.
