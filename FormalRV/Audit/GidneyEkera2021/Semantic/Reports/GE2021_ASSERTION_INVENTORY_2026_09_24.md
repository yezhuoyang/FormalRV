# GE2021 assertion inventory, 2026-09-24

Scope: the 36 authored assertions parsed from `GE2021.prog`, which contains
`gIdealIQFTRead` and imports the other 35 through `use GE2021.shared.prog`. Source
bytes are unchanged since the September 21 review: `GE2021.prog`
`7dbc436a…9d06a8b`, `GE2021.shared.prog` `9fd396af…d703577`.

Standard applied: the actual parsed call or program must satisfy the parsed row under
the maintained semantics, for the whole admitted input scope. Rows with `outcomes none`
and no record equation need the universal `Hoare.Block`. Rows that state records or
outcomes need `SemanticAt` at the declaration context `blockCtx`. There, `c[j]` is wire
`qWidth + j`, where `qWidth` is the unit's declared `q:` width. Premises may only
identify natural parameters, array and environment bindings and the authored `requires`.
Prepared-input `specTriple` results do not meet this standard by themselves.

This is an inventory, not a count certificate. New checks below use the archived
September 21 cache, so they are development evidence until the coordinated aggregate
build and fresh census.

## Summary

| Class | Rows | Count |
|---|---|---:|
| Reviewed complete, standing | `ge2021Ideal`, `hadamards`, `cPrepConst`, `cPrepMasked`, `cxCascade`, `cuccaroMAJ`, `cuccaroUMA`, `relocMajChain`, `relocUmaChainRev`, `relocAdder`, `ctrlAddConst`, `addConstInto` | 12 |
| Reviewed-complete count reopened | `gExpAllMeasure` (checked counterexample; repaired text proved, see below) | 1 |
| Existing universal parsed-call `Block`, ready for review | `cosetPrepFromZero`, `mulAccConst`, `mulAccConstLow`, `mulFromLowConst`, `mulInPlaceConst`, `gRunwayAdd`, `powerProduct`, `maskedPhaseFlips`, `unaryQROMSegCoh` | 9 |
| Existing `Block` plus new argument or stride adapter (staged, checked) | `gModExpIdealLoaded`, `gMultiplicationRwLoaded`, `gMultiplyAddRwLoaded`, `accYSwapG` | 4 |
| New universal `Block` from the existing prepared proof (staged, checked) | `holdCtrl`, `copyWindowTo`, `gIdealIQFT`, `gLaRwAtLoaded` | 4 |
| New physical-input `SemanticAt` from the existing prepared proof (checked, not yet staged) | `gIdealIQFTRead` | 1 |
| New universal `Block` at every admitted piece count (checked, not yet staged) | `gLaRunwayAt` | 1 |
| Source assertion defects (record origin and/or record initialization); repaired text proved | `readout`, `powerProductRelease`, `ge2021UnlookPhaseup`, `ge2021Unlookup`, plus `gExpAllMeasure` | 4 (+1) |

12 + 1 + 9 + 4 + 4 + 1 + 1 + 4 = 36.

All five defective rows now have complete proofs against the proposed repaired text.
Those proofs become production evidence only after the source patch is applied under
coordination.

## Compositional chaining audit (call edges)

Proving each spec separately is not enough: a parent's proof should use its callees' proved
specs. The call graph of the source has 36 units. `holdCtrl` and `mulInPlaceConst` are never
called; the other 34 are reachable from `ge2021Ideal`. They have 37 parent → child call edges,
not counting `unaryQROMSegCoh`'s call to itself.

`compiler/_scratch/ge2021-chain-audit-20260924/ChainAudit.lean` (check `audit1`, exit 0,
archived cache, all 18 audited modules byte-identical to production) walks each parent
theorem's proof dependencies. An edge counts as discharged when some dependency's type is a
`Block`, `BlockAt`, `PreparedAt`, `SemanticAt` or `specTriple` judgment on the child's parsed
spec. This is necessary, not sufficient, for logical use.

Result: **24 of 37 edges (65%)** are discharged through the child's spec.
- Compositional: `ge2021Ideal` → all 6 callees; the arithmetic subtree
  (`mulFromLowConst`, `mulAccConst`, `mulAccConstLow`, `ctrlAddConst`, `addConstInto`,
  `accYSwapG`, `relocAdder`, `relocMajChain`, `relocUmaChainRev` → their callees, down to
  `cuccaroMAJ`/`cuccaroUMA`); `gRunwayAdd` → `relocAdder`; `ge2021Unlookup` →
  `ge2021UnlookPhaseup`, `powerProduct`, `powerProductRelease`.
- Not compositional (13): `cosetPrepFromZero` → `addConstInto`, `hadamards`,
  `mulFromLowConst`; the modexp spine `gModExpIdealLoaded` → `gMultiplicationRwLoaded` →
  `gMultiplyAddRwLoaded` → `gLaRwAtLoaded` → {`copyWindowTo`, `gLaRunwayAt`} and
  `gLaRunwayAt` → {`unaryQROMSegCoh`, `gRunwayAdd`, `ge2021Unlookup`};
  `ge2021UnlookPhaseup` → `maskedPhaseFlips`; `gIdealIQFT` → `gIdealIQFTRead`. These parents
  reason about their callees' lowered commands directly.
- Consequence: only **7 of the 34 reachable specs** are joined to the final theorem by an
  unbroken chain of spec uses (`ge2021Ideal` and its 6 callees). The compositional arithmetic
  subtree is cut off at `cosetPrepFromZero`, and the unlookup subtree at `gLaRunwayAt`.
- Spec-strength obstruction: `ge2021Unlookup` is stated per basis input (`∀ a < 2^w . ∀ i < W`,
  one position, support plus a record outcome). The framework's polarization rule
  (`QParamSpec/Hoare/CoherentPairs.lean`) recovers cross terms only from coherent `∀α` Σ-ket
  rows. It explicitly does not turn basis support into phase correctness. So that spec cannot
  certify the coherent phase cleanup `gLaRunwayAt` needs. Composing that edge requires a
  coherent restatement of the `ge2021Unlookup` spec, which is a source change. The other
  spine callees are coherent `∀α` rows or basis rows of reversible circuits, which the
  existing lifting covers.

## Record-origin finding

`gExpAllMeasure`, `readout`, `ge2021UnlookPhaseup` and `ge2021Unlookup` write their
records to physical wire `cb + i` (lowering origin 0). Their assertions state records as
`c[cb + …]`, which `blockCtx` places at `qWidth + cb + …`. The existing proofs assume
record base `0` via a hand-built context. This is the same defect class that reopened
Gidney2025 `mxDescending` and `mzDescending` on September 21. Details, checked
counterexamples and the proposed repair are in
[GE2021_RECORD_ORIGIN_2026_09_24.md](GE2021_RECORD_ORIGIN_2026_09_24.md).
It is a source transcription issue, not a paper bug; the lowered circuits write the
correct values. Separately, `powerProductRelease` and both unlookup rows leave their
record bands uninitialized, so their universal quantum postconditions fail on dirty
records; see the same report.

## Rows ready for review (existing proofs, no new mathematics)

Each theorem states: for every admitted parameter tuple, the literal parsed call lowers
to some command `C`, and `Block row geDefs F c dim C`. Context premises are scalar
lookups (`c.lookupVar name = value`); table rows also bind `T`/`Tbar` to the call's
array environment.

| Row | Theorem | Notes |
|---|---|---|
| `cosetPrepFromZero` | `HoareCoherentPrepRows.cosetPrepFromZero_call_contract` | Same pattern as the reviewed `hadamards` call contract |
| `mulAccConst` | `SharedMulAcc.mac_parsedCall` | `MACtx` lookups |
| `mulAccConstLow` | `SharedMulAcc.macLow_parsedCall` | plus `low` lookup |
| `mulFromLowConst` | `SharedMulInPlace.mfl_parsedCall` | binder `x < 2^low` |
| `mulInPlaceConst` | `SharedMulInPlace.mip_parsedCall` | not reachable from the program |
| `gRunwayAdd` | `SharedRunwayAdd.runway_parsedCall` | general `gSep`, `pieceLen`, all pieces |
| `powerProduct` | `HoarePowerProductContract.parsed_block` | Gidney twin reviewed |
| `maskedPhaseFlips` | `HoareMaskedPhaseFlips.parsed_block` | `Tbar` bound to the call's array |
| `unaryQROMSegCoh` | `SegCohRow.seg_parsedCall` | recursive measuring QROM; fuel `F + W + 3` |
| `gModExpIdealLoaded` | `HoareLoadedModExpBlock.parsed_block` + staged `parsed_block_source_args` | see adapters |
| `gMultiplicationRwLoaded` | `HoareLoadedMulRow.parsed_block` + staged adapter | |
| `gMultiplyAddRwLoaded` | `HoareLoadedPassRow.parsed_block` + staged adapter | |
| `accYSwapG` | `SharedSwapRow.sw_block` + staged `sw_parsedCall_strided` | |

New universal blocks from existing prepared proofs (checked, staged, not installed).
Each keeps the existing prepared theorem and adds only the universal lift and a lowering
stated at every array environment:

- `holdCtrl`: `SemanticProof.holdCtrl_parsed_block`, a one-wire cell step by
  `CellStep.ofMeet` on the `X` gate's pair channel and `blockAt_of_cellStep`.
  Evidence: `compiler/_scratch/ge2021-iqft-block-20260924/hold1.log` (3 clean gates).
- `copyWindowTo`: `SemanticProof.copyWindowTo_parsed_block`. It reuses
  `copyWindowTo_correct` through `block_of_basis_specTriple`; the new `cw_geometry` decodes
  the row's own `requires` at `geDefs`. Evidence: `copywin1.log` (4 clean gates).
- `gIdealIQFT`: `HoareIQFTFamily.gIdealIQFT_parsed_block`. It reuses `gIdealIQFT_correct`
  and the existing `giqft_pre_restWires_nil` through `PreparedAt.block_of_full_input`,
  the same lift the CainXu2026 twin already uses. Evidence: `iqft1.log` (2 clean gates).
- `gLaRwAtLoaded`: `HoareLoadedCellSource.parsed_block_source_args`, transferred from the checked
  CainXu2026 twin `cxLaAt`. `input_names_all` shows the `assumes` names every wire below
  `dim`, and `PreparedAt.block_of_full_input` lifts the existing channel result
  (`parsed_quantum_channel`, `post_of_channel`). The adapter decodes `gSep = bits` and
  `pieceLen = bits` from the row's own `requires`. Evidence: the whole staged module,
  `compiler/_scratch/ge2021-staged-20260924/cellsource1.log` (29 clean gates).

Staged adapters (checked, not installed):

- `accYSwapG`: the old binding `sw_parsedCall` covered only unit strides, while the row
  admits any positive strides. `accYSwapG_lower_strided` lowers the literal call at
  arbitrary strides with the existing `HoareCascadeSemantic.call_lower`;
  `sw_parsedCall_strided` pairs it with the existing general `sw_block`. Evidence:
  `compiler/_scratch/ge2021-swap-stride-20260924/swap1.log` (3 clean gates, exit 0).
- Loaded rows: the existing theorems name `bits` in the `gSep` and `pieceLen` argument
  positions. `parsed_block_source_args` rewrites with the rows' own decoded
  `gSep = bits` and `pieceLen = bits` (existing `layout_of_requires`). Evidence:
  `compiler/_scratch/ge2021-loaded-args-20260924/loaded1.log` (3 clean gates, exit 0).

## `gIdealIQFTRead` on physical inputs (checked, not yet staged)

The complete judgment for this row is `SemanticAt`, not `Block`. The input is a basis
writer and the output a Σ-ket, and the zero matrix meets the writer but not the Σ-ket,
so a universal `Block` is false for this shape.

`SemanticProof.gIdealIQFTRead_parsed_call_semantic` states: for every array environment,
the literal parsed call lowers to some `C` (the existing `iqr_lower`), and at every binder
instance `p, x, z` admitted by the row's own `requires`,
`SemanticAt geIQRReq geDefs (F + 2) cc dim C`. Its only context premises are the four
scalar lookups (`IQRParamsAt`) and `dim`. `iqr_requires_decodes` reads
`0 < nA`, `0 < wExp` and the window bound from the parsed guard at each binder instance.
The proof lifts the existing prepared row `gIdealIQFTRead_correct` by
`prepared_basis_semantic`: the input cells fit and are consistent, the Σ-ket names only
input wires, and the ladder avoids every wire outside `[expWire, expWire + (m+1)*wExp)`
(`iqr_avoids`, `iqr_comOK`).

Evidence: `compiler/_scratch/ge2021-iqft-read-20260924/iqftread1.log` (exit 0,
10 clean gates). The generic lift and the two ladder facts are verbatim copies of the
CainXu2026 owner's checked scratch (`cainxu-review-20260924/IQFTReadSemantic3.lean`,
label `iqfts3`). Production must keep one copy. Proposed homes: the generic lift
(`BasisSemantic` section) in shared core next to `PreparedFrame`, and `iqr_avoids`/
`iqr_comOK` in GE `Readout/Fourier/IdealIQFTRead.lean` beside `iqrCom`, which CainXu2026
already imports. The GE row section goes in the same GE module. The placement is a
shared-core edit, so the coordinator performs it.

## `gLaRunwayAt` at every admitted piece count (checked, not yet staged)

The existing `HoareLookupAddSource.parsed_source_correct` is a prepared-input `specTriple`
fixed to one runway piece (`gSep = pieceLen = bits`). The row's `requires` admit
`gSep ≤ pieceLen` and any piece count. Its input names only the local bands, so the
universal `Block` also needs locality of the whole lowered command.

`GELaGeneral.parsed_block` closes both gaps. It states: for every fuel and array
environment, the literal parsed call `gLaRunwayAt(w, W, bits, gSep, pieceLen, …)` lowers
to some `C`, and `Block lookupAdd definitions (F + 4) c dim C`. The premises are only
the 14 scalar lookups (`Values`), with `T`/`Tbar` bound identically in the context and in
the call's array environment. The theorem has no base-context `requires` premise; each
amplitude instance uses the row's own guard.

How the proof is built:
- `general_channel`: the lowered lookup, ripple runway and unlookup act on any coherent
  family at any piece count. It reuses GE's `parsed_call_lowering`, `lookup_superposition`,
  `runway_superposition_old_records`, `unlookup_superposition_old_records` and `raFold`.
- `geOutput_value` and `ge_source_value`: the action writes the authored
  `runwayLookupAdd` packed sum on the accumulator. It restores every other wire,
  including the padded addend band and the carries.
- `guard_of_requires`: every layout, width and word bound comes from the 16 parsed
  `requires` conjuncts. The two table laws come from the existing
  `HoareLookupAddSource.tables_of_requires`.
- `input_output_action` and `family_density`: both parsed Σ-columns range over
  `2^(pieceCount·pieceLen)` accumulator values, with every coherence term kept.
- `command_avoids` and `raGt_gIn`: the lowered command touches only the named bands
  (runway, address, ancilla, both power-product bands, control, record band).
  `PreparedAt.block_of_forget_comm` then lifts the prepared row to arbitrary spectators.

Evidence: `compiler/_scratch/ge2021-laruns-20260924/`: `lagen2` (3 clean gates),
`laval2` (8) and `lablock3` (22, exit 0). `lablock2` is the same proof with the extra
premise. Failed runs `lagen1`, `laval1` and `lablock1` are excluded. The scratch file
imports CainXu2026 lemmas about GE's segmented encoding and command footprints; the
[handoff](GE2021_SEMANTIC_HANDOFF_2026_09_24.md) gives the placement constraints.

GE's program calls this row only through `gLaRwAtLoaded` with `gSep = pieceLen = bits`.
This result covers the whole admitted scope independently of that.

## Defective rows: proofs against the proposed repaired text

The repaired text is `compiler/_scratch/ge2021-record-origin-20260924/proposed/`
(`RECORD_ORIGIN_SOURCE.patch`, not applied). Each check binds the row with
`qparmspec_def` to the proposed `.prog` and pins by `rfl` that `binders`, `assumes`
and the gadget body are unchanged. Details are in
[GE2021_RECORD_ORIGIN_2026_09_24.md](GE2021_RECORD_ORIGIN_2026_09_24.md).

| Row | Result on the repaired text | Evidence |
|---|---|---|
| `gExpAllMeasure` | `semantic_rows`: `SemanticAt` at every admitted `e`, at a context whose record base is the declared width `recBase + numMults*wExp` | `repairedem2` (6 clean gates) |
| `readout` | `parsed_contract`: the literal parsed body lowers to `roChain`, and `SemanticAt` holds at every admitted `u`, with record base `wBase + regWidth` | `readoutfix1` (8 clean gates) |
| `powerProductRelease` | `parsed_block`: the literal call lowers to `ppReleaseCom`, and the universal `Block` holds under `geDefs` | `pprfix1` (7 clean gates) |
| `ge2021UnlookPhaseup` | `upp_parsed_call_semantic`: the literal call lowers to the phase-up loop (`upp_lower`). `SemanticAt` holds at every admitted `b, u, v, i`, with record base `cb`; the layout comes from the row's own guard (`geo_of_req`). | `upprow2` (16 clean gates) |
| `ge2021Unlookup` | `unl_parsed_call_semantic`: the literal call lowers to `unlCom` (`HoareUnlookupCoh.parsed_call_lower`). `SemanticAt` holds at every admitted `a, i`, with record base `cb`; the layout comes from the guard (`ugeo_of_req`). | `unlrow2` (31 clean gates) |

The two unlookup proofs hold on arbitrary spectators, including the other position wires,
which the loop measures but the input does not name. Five pieces carry them:
- `cell_step`: each trip maps cell-supported pairs to cell-supported pairs. It comes from the
  existing `phaseRelease_pair` and `triple_of_pair_support`.
- `cell_record_half`: an H-then-measure cell on a basis-supported wire with a fresh
  record reads `1` with probability exactly `1/2`, by pair expansion.
- `prob_avoid`: later well-formed commands that avoid a record keep its probabilities.
- `ge2021Unlookup` composes the two power products (exact pair action), the phase-up loop
  and the two releases (Gidney2025 `release_cells`) with explicit frames.
- Neither row needs a `T`/`Tbar` premise: both are support-and-outcome rows, and the
  looked-up bit stays abstract.

Evidence: `compiler/_scratch/ge2021-unlookup-20260924/` (`loop1`, `upprow2`, `unlstages1`,
`unlrow2`).

## Top-level program

`ge2021Ideal` stays reviewed complete:
`HoareContractChain.canonical_program_semantic_row_from_proved_contracts`
(`Semantic/Contracts/HoareContractChainMeasured.lean`) proves `SemanticAt` for the
parsed program, with the declared-width record origin (`hrecord`) and the authored
outcome. The endpoint consumes the prepared `gIdealIQFT` rows and the proved modexp,
preparation and readout contracts internally. Their standalone gaps above do not
invalidate it.

Scope restriction, not yet removed: the premise `hcb : v "cb" = v "ctrl" + 1`. The program
never reads a global `cb`: it passes `0` as the child record base, and the parser rebases
by `ctrl + 1`. The `ge2021Ideal` assertion does not name `cb` either. But together with
`hv` and `hargs`, `hcb` requires the context and the call environment to bind `cb` to
`ctrl + 1`. `blockCtx` binds exactly the supplied environment. So an environment that
leaves `cb` unbound, or binds it to another value, is admitted by the row's `requires` yet
not covered by the theorem.

The premise enters through the modexp chain. `parsed_contract_from_top`,
`modexp_pre_of_top` and `layout_from_top` evaluate the child's `cb` in the caller's
context, and `arithmeticArgs` supplies `ctrl + 1` for that slot. Removing it needs one of:
- (a) Two generic core lemmas. The first is elaboration invariance under an unread
  environment binding; none exists, and only the call-specific `parsed_call_elab_env` is
  available. The second is `SemanticAt` congruence under an unread context variable.
  `QParamCtxCongr` covers `holds`, kets, writers, `underBinders` and `specTriple`, but not
  `cregHolds` or `outcomesHolds`/`eventProb`.
- (b) A GE-internal refactor so that the chain evaluates the child row at
  `c.withVar "cb" (ctrl + 1)` instead of reading the caller's `cb`.

Either is a shared-core or chain-wide change, so it is left to the coordinator, together
with the source-patch rebuild.

## Validation status

- Last validated reviewed minimum (September 21): GE2021 13/36, 64/152 overall.
  Pending coordinated validation of the counterexample, GE2021 should become 12/36.
  None of the new results above is counted until the coordinated review and census.
- Staged module preimages were re-hashed after these checks: all eight still match the
  production files, and both GE `.prog` files still match the canonical hashes above.
- New checks: archived September 21 cache, Lean 4.29.1, 2 threads, no `-o`, no cache
  mutation. Current refactored tree not yet validated.
- No `.prog`, `.qppm`, `.qec` or `.sysprog` file edited. No production Lean edited.
- All 36 rows now have a checked proof as development evidence on the archived cache:
  on the canonical text, or on the proposed repaired text for the five defective rows.
  Still to do: removing the top-level `hcb` scope restriction (see above); placement,
  installation and the source patch under coordination; then the aggregate build and
  census.
