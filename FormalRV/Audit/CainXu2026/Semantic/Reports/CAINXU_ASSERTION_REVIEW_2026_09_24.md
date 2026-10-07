# CainXu2026 assertion review, 2026-09-24

This records the standalone review of all 64 authored CainXu2026 specifications. Each row
lists the parsed endpoint, its admitted scope, and its hypotheses. Machine-readable
evidence, with source, fragment and check hashes, is in
[CAINXU_ASSERTION_REVIEW_2026_09_24.json](CAINXU_ASSERTION_REVIEW_2026_09_24.json).
Scratch run: `compiler/_scratch/cainxu-review-20260924`.

**This is not a validated count.** The September 21 validated minimum remains CainXu2026
5/64. Every result below still needs the coordinated aggregate build, a fresh census and a
rehash before any count changes. No production Lean, `.prog`, `.qppm`, `.qec` or `.sysprog`
file has been edited. No build was started.

## Acceptance standard

An assertion is complete when its actual parsed call satisfies the parsed row under the
maintained judgment, at the declaration context and for its full admitted scope:

- universal `Block` for state rows;
- `SemanticAt` on physical inputs for rows with outcomes, and for rows whose input is a
  basis writer but whose output is a coherent sum.

Hypotheses may only be scalar lookups, context/call array bindings, sufficient fuel, and
authored `requires` conjuncts that do not mention binders. Instances failing such a
conjunct are outside the admitted scope. Prepared-input `specTriple` or `PreparedAt`
results alone do not count.

For a basis-writer input with a coherent output, a universal `Block` is false by
construction. The zero matrix satisfies the writer projector but not the forget-equality
of the output sum. `SemanticAt` is the complete judgment for that shape, as for Gidney2025's
reviewed `gGradientPrep`.

## Summary

| Category | Rows |
|---|---:|
| Previously reviewed complete, still standing | 4 |
| Existing complete proofs, reviewed today | 38 |
| New proofs, scratch-checked and staged | 19 |
| False as authored (checked); repaired text proved in scratch | 3 |
| Open: prepared-input result only | 0 |

**Previously reviewed:** `cainxu2026`, `hadamards`, `qclaInitP`, `qclaInitG`.
`cxExpMeasure` is **reopened**: see below.

**Existing complete proofs, reviewed today.** Each is a universal `Block` of the parsed
call. Endpoints are in the JSON.

- QCLA levels, rounds, carry and compute: `qclaPLevel`, `qclaGLevel`, `qclaCLevel`,
  `qclaPRounds`, `qclaPRoundsInv`, `qclaGRounds`, `qclaGRoundsInv`, `qclaCRounds`,
  `qclaCRoundsInv`, `qclaCarry`, `qclaCarryInv`, `qclaNotB`, `qclaCompute`,
  `qclaComputeInv`, `qclaRunwayAddC`.
- Adders and constant arithmetic: `relocMajChain`, `relocUmaChainRev`, `relocAdder`,
  `cPrepMasked`, `ctrlAddConst`, `addConstInto`, `mulAccConst`, `mulAccConstLow`,
  `mulInPlaceConst`, `mulFromLowConst`, `cosetPrepFromZero`, `copyWindowTo`.
- Lookup and phase products: `unaryQROMSegCoh`, `powerProduct`, `powerProductRelease`,
  `maskedPhaseFlips`, `cxLaRunwayAt`.
- Multiplication, exponentiation and IQFT: `cxMultiplyAdd`, `cxMultiplication`,
  `cxModExp`, `cxIQFT`, `cxCascade`, `accYSwapG`.

Scope notes:

- `qclaPLevel` and `qclaGLevel` take `1 ≤ s` as a hypothesis, and `cPrepMasked` takes its
  layout. Both are authored, binder-free `requires` conjuncts.
- `cxMultiplyAdd` and `cxMultiplication` instantiate the call with
  `gSep = pieceLen = bits`. Their own `requires` state this equality.
- Array-free gadgets fix the empty array environment in their lowering. This is the same
  form as the previously accepted `qclaInitG`.

**New proofs, staged.** Each reuses the maintained prepared proof, with no arithmetic
re-proved.

- `cuccaroMAJ`, `cuccaroUMA`, `cPrepConst`, `qclaInPlace`, `qclaSumIn`, `qclaSumOut` and
  `qclaPieceAddC` are lifted through `block_of_basis_specTriple`. Locality comes from the
  existing gate lemmas; every structural premise is decoded from the parsed `requires`.
- The nine QCLA rows that the program does not reach are lifted the same way:
  `qclaOutOfPlace`, `qclaInPlaceStd`, `qclaOutOfPlaceStd`, `qclaFanout`, `qclaFanoutInv`,
  `qclaMask`, `qclaPieceAdd`, `qclaCtrlInPlace`, `qclaCtrlInPlaceStd`. The controlled
  rows get consistency from the existing seven-band encoding `ctrlEnc`. The fanout rows equate
  the parsed command with the gate form by lowering uniqueness.
- `qclaRunwayAdd` (also unreached) is composed with `CellStep.range` over its piece loop, like
  the existing `qclaRunwayAddC` chain. The named trip is the prepared `qclaInPlace` row,
  localized to the piece's three bands. Every other trip misses those bands
  (`CellStep.ofFrame`). It cites `qclaInPlace`, not `qclaPieceAdd`: the runway's `requires`
  admits `ancBase = qbase + regWidth`, and there the last piece misses `qclaPieceAdd`'s
  extra slack `qbase + 2n + 2 ≤ qanc`. That slack is a conservative piece `requires`, not a
  defect. The runway contract is unaffected.
- `cxLaAt` gets a universal `Block` from `parsed_source_correct` and
  `PreparedAt.block_of_full_input`. The new `input_names_all` shows its `assumes` names
  every wire below `dim`.
- `cxIQFTRead` gets a parsed-call `SemanticAt` for every admitted binder instance. It uses
  a new generic lift, `prepared_basis_semantic`, which generalizes Gidney's zero-band lift
  to any consistent basis writer, together with ladder locality and well-formedness lemmas
  stated on GE2021's own `iqrCom`.

Each fragment was checked as the target module's full current text plus the fragment:
exit 0, no errors. `HoareInPlaceCoh` (label `full-HoareInPlaceCoh-4`, 16 clean gates) gains
six imports of existing CainXu modules. None of them imports it. The one downstream
importer, `HoarePieceAddCoh`, was rechecked with the enlarged closure (`piececlosure1`,
exit 0). Four targets used the main cache. Three used the archived September 21
cache, whose copies of the target sources are byte-identical to current. The archive checks
stay provisional until the canonical build, because a few framework files differ.

## False as authored

**`cxPhaseFixup` and `cxUnlookup`.** Both are declared `q: dim`. At the declaration context
the record origin is `dim`, so the authored outcome `Pr[c[cb + i] = 1] = 1/2` reads a wire
outside the register. `ph_no_command` and `unl_no_command` prove that no command satisfies
either row on an admitted physical input. Evidence: `UnlookupOrigin.lean`, label
`unlorigin1`, 6 clean checks.

They have a second defect: `assumes` does not initialize the record band. The body applies
`X` to the position wire when `c[cb + i]` is set, so a dirty record leaves that wire at 1.
This part is argued, not machine-checked for CainXu. GE2021 checked the same cell pattern
for its twin (`ge2021-record-origin-20260924/UnlookupDirty.lean`).

Proposed repair (not applied):

- declare `q: cb`;
- state the outcome as `Pr[ c[i] = 1 ] = 1/2`;
- add `|0⟩_q` on the full record band to `assumes`.

The existing prepared proofs then supply the state columns.

**`cxExpMeasure`, reopened.** It is byte-identical to GE2021's `gExpAllMeasure`. At the
declaration context the record origin is `max(expWire + n, recBase + n)`, but the parsed
call writes physical `cb + g`. The earlier review relied on GE's hand-built record-base-0
context. Evidence: `ExpMeasureOrigin.lean`, label `expmeasure3`, 12 clean checks against
the archived cache. The instance is GE's, transported by `rfl` field equalities to CainXu's
own `blockCtx` and parsed call. The source bytes equal the current source.

Agreed repair, byte-identical with GE2021 and not applied:

- append `recBase + numMults*wExp ≤ cb` to `requires`;
- read the outcome at `c[cb - (recBase + numMults*wExp), cb + numMults*wExp - (recBase + numMults*wExp))`.

It must land in the same slot as GE's repair, because `HoareExpMeasureTransport` transports
GE's row by `rfl`. The top-level chain (`measurementCtx`, `RowCtx.rbase`) must also move to
record base = declared width. The top-level `cainxu2026` theorem uses the declared program
origin and is otherwise unaffected. No success bound changes.

All three are assertion transcription mismatches, not paper bugs. Every circuit writes the
intended value to physical `cb + i`.

**The repaired text is proved in scratch.** The CainXu repair is
`compiler/_scratch/cainxu-review-20260924/RECORD_ORIGIN_SOURCE.patch`, applied to a scratch
copy only. Its parse check (`proposed1`) shows gadget bodies, parameters and definitions
unchanged. The repaired `cxUnlookup` block is byte-identical to GE2021's proposed
`ge2021Unlookup`. The repaired `cxExpMeasure` block matches `gExpAllMeasure` except for
CainXu's pre-existing `qubits:` resource field. Each proof is `SemanticAt` with its outcome, at
the context whose record base is the declared width. All used the archived cache and
exited 0 with no errors:

- `cxExpMeasure`: `CXRecordOrigins.RepairedExpMeasure.semantic_rows` (`repairedcx3`). GE2021's
  repaired row is transported field by field. CainXu declares
  `q: max(expWire + n, recBase + n)`, which equals GE's `recBase + n` under the source guard.
- `cxPhaseFixup`: `CXPhaseFixupSemantic.ph_parsed_call_semantic` (`phfix7`).
  - The existing `phaseFixup_channel'` turns the measure-first body into the two products
    followed by the phase-up loop.
  - A new generic `pp_step` gives the product support on arbitrary states. GE2021's frame,
    loop-support and record-½ lemmas supply the rest.
  - GE2021's `ge2021UnlookPhaseup` is not a twin: it leaves out the products.
- `cxUnlookup`: `CXUnlookupSemantic.parsed_call_semantic` (`phfix7`). GE2021's repaired row is
  transported over the five shared definitions and the existing `parsed_unlookup_channel'`.

GE2021's generic lemmas are not duplicated: they are used from its scratch file
`ge2021-unlookup-20260924/UnlookupFull3.lean` and will be imported from wherever that lands.
The two new generic lemmas are staged as placement proposals: `pp_step` next to
`compute_cells`, and `semanticAt_of_equiv` next to `semanticAt_of_comOK`. Installation needs
the source repair in the same slot as GE2021's, and the coordinated integration.

## Open

No row has only a prepared-input result, and every row has a checked universal proof of its
authored text or of its proposed repair. What remains is integration, not proof:
- the source repair, landed in the same slot as GE2021's;
- placement of the shared lemmas;
- installing the staged fragments;
- the aggregate build, `#verify_clean`, census and rehash.

The top-level chain must also consume the repaired `cxExpMeasure` at record base = declared
width (`measurementCtx`, `RowCtx.rbase`).

## Compositional chaining, per call edge

Design rule: a caller may use only the callee's spec pre/post, applied at the call's shift. So
completion is measured per call edge of the parsed `.prog`, not per spec.

**Call graph (parsed from the `.prog`, `callgraph.json`/`reach.json`).**
- The program body calls `cosetPrepFromZero`, `hadamards`, `cxModExp`, `cxIQFT` and
  `cxExpMeasure`.
- 50 of 63 gadgets are reachable, with 60 call edges.
- 13 gadgets have no call path from `program cainxu2026`: `qclaCtrlInPlace`,
  `qclaCtrlInPlaceStd`, `qclaInPlaceStd`, `qclaOutOfPlace`, `qclaOutOfPlaceStd`, `qclaFanout`,
  `qclaFanoutInv`, `qclaMask`, `qclaCompute`, `qclaSumOut`, `qclaPieceAdd`, `qclaRunwayAdd` and
  `mulInPlaceConst`. Keeping or deleting them is an authoring decision.

**Edge audit** (`gen_chain_audit.py` → `CxChainAudit.lean`, label `cxaudit1`, archived cache).
An edge counts when the parent row theorem's proof closure contains a `Block`, `BlockAt`,
`PreparedAt`, `SemanticAt` or `specTriple` judgment on a CainXu binding of the child's spec.

| Edges | Count |
|---|---:|
| Discharged through the child spec | 34 / 60 |
| Parent proof only staged; audit after install | 9 |
| Not discharged through the child spec | 17 |

The 17 edges not discharged:
- `cosetPrepFromZero` → `hadamards`, `mulFromLowConst`;
- `addConstInto` → `cPrepConst`, `relocAdder`;
- `mulFromLowConst` → `accYSwapG`;
- `relocMajChain` → `cuccaroMAJ` and `relocUmaChainRev` → `cuccaroUMA`;
- `cxModExp` → `cxMultiplication` → `cxMultiplyAdd` → `cxLaAt`;
- `cxLaRunwayAt` → `cxUnlookup`, `unaryQROMSegCoh`;
- `cxUnlookup` → `cxPhaseFixup`, `powerProductRelease`;
- `cxPhaseFixup` → `powerProduct`, `maskedPhaseFlips`;
- `cxIQFT` → `cxIQFTRead`.

For three of these (`accYSwapG`, `cxLaAt` and `cxIQFTRead`), the audited environment has no
CainXu binding of the child spec, so the result is not yet conclusive. Until every edge is
discharged through the callee spec, the top-level theorem is not a compositional proof,
although it is a correct statement about the whole program.

## Full-state rewrite (decision of 2026-09-24)

**Why.** A basis-writer spec does not fix phases or entanglement. So a coherent parent cannot
consume it through its pre/post alone. The user chose full-state rows on GE2021's framework:
`Σ z < 2^dim . α(z) * |P(z)⟩_q[0, dim) ↦ Σ z . α(z) * |Q(z)⟩`, where `P` and `Q` are
whole-machine word maps. Each parent reads its callees only through their parsed rows:
`X_parsedCall` gives the lowered call and its `Block`, and `X_rowAction` turns that `Block`
into a `PairAction`. Parent proofs contain no gate names. Gate facts appear only in the
leaves' own lemmas.

**Where.**
- Run directory: `compiler/_scratch/cainxu-fullstate-20260924`.
- `apply_fullstate.py` builds `proposed/CainXu2026.prog` from the record-origin base.
- The shared defines are byte-identical with GE2021's `proposed/GE2021.shared.prog`:
  `getReg`, `setReg`, `getRegS`, `xorRegS`, `setRegS`, `addWord`, `pieceCount`, `regWidth`.
- `assemble.py` concatenates GE2021's checked `WordContract.lean`, pinned by sha256 in
  `wc-snapshots/`, with the `*.part.lean` fragments.
- Checks are read-only against the archived cache. Last clean check: `full1`, exit 0, 159
  `#verify_clean` accepts (GE2021's and CainXu's), 0 rejects. The base is GE2021's checked
  `all1` file (sha `9abbf43c…`): `WordContract` `d70cf683…` followed by every GE2021 part.

**Progress (installed and built in production, 2026-09-25):**

| Measure | Done | Of | % |
|---|---:|---:|---:|
| Reachable gadgets with a full-state row proved | 50 | 50 | 100 |
| Call edges discharged through the callee's row | 60 | 60 | 100 |
| CainXu-only gadgets proved | 29 | 29 | 100 |
| Program row `cainxu2026` (`SemanticAt`, outcome `≥ 1/16`) | 1 | 1 | 100 |

Edges are distinct caller→callee pairs of the proposed source, excluding
`unaryQROMSegCoh`'s call to itself. The 13 gadgets no reachable call uses keep their earlier
basis-row proofs. They are outside this count and have not been rewritten to full-state rows.

**The program row (2026-09-25).** `CxTop.cx_top_semantic` proves `cainxu2026`'s parsed
`SemanticAt` from its statements' rows: `requires`, `assumes`, `ensures` with every scratch band
clear, and `Pr[ehGoodPair(…) ∧ c[…] ≠ 0] ≥ 1/16`. Axioms: `propext`, `Quot.sound`,
`Classical.choice`. The proof:
- lowers the parsed program to the seven calls and gate plus its own readout loop
  (`CxTopProg`: `cxNewProg_split`, `cxRo_lower`);
- reads each call only through its row: `coset_rowAction`, GE2021's `had_rowAction` on the
  transported block, `mex_rowAction`, `iqx_rowAction` and `emx_rowAction`;
- encodes every callee `requires` from facts the production decoders read off the top
  `requires`. `cxModExp`'s requires come from production's `modexp_pre_of_top`, whose text is
  the proposed text (`modexp_req_of`);
- composes through GE2021's `top_chain`, with the zone band taken from `ancZone` to the end of
  the address zones (`meQN_zone`);
- identifies the retained state with production's Fourier reference (`cx_arith_eq`,
  `arith_vec_eq`) and takes the bound from production's `fourier_success_of_top`.

The proposed source renames the parameters of six defines the top row reaches (`pieceCount`,
`regWidth`, `zoneStride`, `measUnlookup`, `measLookupAdd`, `measLaChain`). `CxDefAlpha` proves
the production and proposed tables evaluate alike (`evalF_alpha`, with `holds_alpha`,
`assertion_alpha` and `eventProb_alpha`). Its side conditions are computed by `simp`
(`CxTopNames`: `top_req_iff`, `top_ens_iff`, `top_event_eq`).

`cxExpMeasure`'s whole row (`emx_semantic`: records and `Pr[records = exponent] = 1`) is GE2021's
`em_semantic` carried over by `emx_semAt`.

**Checks (read-only; oleans only under this run's `olean/`).** `cxsplit.py` builds on GE2021's
compiled scratch module `GEB_b3` (sha `169ccd3d…`) plus GE2021's checked top layer (`t2`,
`b01b90ba…`). That layer reads frozen copies of GE2021's source in `ge-frozen/`.
- `a1`: every settled CainXu part, exit 0, 173 accepts.
- `b3`: `LwCx`, `MaCx`, `MulCx`, `MeCx`, `EmCx`, `DefAlpha`, `CxRows`, `CxTopNames` and
  `CxTopProg`, exit 0, 60 accepts.
- `t4`: `CxTopFinal`, exit 0; `cx_top_semantic` accepted.
- `e3`: `EmSem`, exit 0, 2 accepts.

None of this is a canonical-build or production-aggregate result.

The 44 gadgets:
- the seven QCLA leaves: `qclaNotB`, `qclaInitP`, `qclaSumIn`, `qclaInitG`, `qclaPLevel`,
  `qclaGLevel`, `qclaCLevel`;
- the six rounds rows;
- `qclaCarry` and `qclaCarryInv`, each from four rounds rows;
- `qclaComputeInv`, from three rows;
- `qclaInPlace`, from eight rows;
- `qclaPieceAddC`, from `qclaInPlace`, with output `addWord`, the same contract as GE2021's
  `relocAdder`;
- `qclaRunwayAddC`, from `qclaPieceAddC` (`runway_parsedCall`). The loop is folded with the
  shared `rw_fold`, and the output is GE2021's `runwaySumWord`, the same contract as GE2021's
  `gRunwayAdd`;
- 16 gadgets shared with GE2021, transported from GE2021's checked rows
  (`Transport.part.lean`, namespace `CxShared`): `cuccaroMAJ`, `relocMajChain`, `cuccaroUMA`,
  `relocUmaChainRev`, `relocAdder`, `cPrepConst`, `cPrepMasked`, `addConstInto`,
  `ctrlAddConst`, `mulAccConst`, `mulAccConstLow`, `cxCascade`, `accYSwapG`,
  `mulFromLowConst`, `hadamards`, `copyWindowTo`. Their bodies are identical in both sources,
  and the proposed source carries GE2021's spec blocks byte for byte, with the seven defines
  their kets and requires reach. One `GenvAgree geGadgets cxGadgets` over the 16 names (closed
  under calls) and one `DefAgreeOn`/`DefClosedOn` over 20 defines serve every row. Each row is
  `parsedCall_transport` applied to GE2021's `X_parsedCall`.
- `maskedPhaseFlips`, `powerProduct` and `powerProductRelease`, transported the same way. This
  brings the transported shared gadgets to 19. The proposed source copies GE2021's
  binders-through-outcomes text only; CainXu's own `resource` clauses are kept byte for byte
  (checked for all 64 specs). The transport compares only the four fields `Block` reads
  (`SameRow`).
- `cxIQFTRead`: the full-state read row, proved once, generic over the gadget and define tables
  (`IqftRead.part.lean`, namespace `CxIQFT`), from GE2021's circuit lemmas `iqr_lower`,
  `c_eval_iqrCom` and `iqr_acts`. The spec text was agreed with GE2021, which carries it
  verbatim for `gIdealIQFTRead` and checks the same row as its instance.
- `cosetPrepFromZero`: CainXu names the offset `kOff`, GE2021 names it `k`. The value lemmas
  are generalised over that name (`CosetGen.part.lean`, which GE2021 adopts). CainXu's row
  composes the transported `hadamards`, `mulFromLowConst` and `addConstInto` rows with
  GE2021's `coset_action`.
- `cxIQFT`, from its `cxIQFTRead` rows only (`IqftFold`, `IqftSpec`, `IqftCx`). The reads of one
  ladder transform a register one window at a time (`ladder_fold`). The step is a phase
  identity (`ladder_phase`, from `revN_add` and `ph_scale`). The first `nA/wExp` reads build
  the low register and the rest the high one (`iqft_fold`). The full-state spec text was agreed
  with GE2021, and GE2021's `gIdealIQFT` is the same proof's instance (`GeIqft`).
- `cxPhaseFixup` (CainXu-only: read every position wire, both products, then one corrected
  `maskedPhaseFlips` trip per wire), from its `powerProduct` and `maskedPhaseFlips` rows
  (`Fixup1`–`Fixup7`, namespace `CxFixup`). The spec keeps the authored requires, adds the
  `Tbar` table law, and forgets its `W` records.
- `cxUnlookup`, from its `cxPhaseFixup` row and two `powerProductRelease` rows (`Unlx1`,
  `Unlx2`, namespace `CxUnl`). The spec is GE2021's `ge2021Unlookup` text verbatim (copied by
  `apply_fullstate.py`'s `CROSS` map). The fixup row carries the input to GE2021's word after
  its phase-up, and GE2021's `unl_release_tail` finishes.
- `unaryQROMSegCoh`, GE2021's text with the control named `ctrlIdx` (`RENAMED`). GE2021's row
  is stated for any block reading the control through a name (`UQBlock`), so CainXu's
  row is `uq_blockB` at `"ctrlIdx"`. The depth induction runs on CainXu's own parsed gadget
  (`UqCx.part.lean`); its table leaf calls no gadget, so both tables elaborate it alike.
- Check `ux2` (GE2021's `all11` base plus the `Transport`, `Fixup`, `Unlx` and `UqCx` parts):
  exit 0, 252 accepts, 0 rejects.

**Integration, stage 1 (2026-09-25, built).**
- `CainXu2026.prog` is now the proposed source. `CainXu2026.qppm` was regenerated by
  `progc --write --force CainXu2026`; `progc --check` reports it line-identical.
- The full-state proofs are production modules under [FullState](../FullState/README.md)
  (21 modules). Generic define-table congruence is `FormalRV/QParamSpec/GenvCongr.lean`.
  The top define table is production's `ProgramProof.cxDefs`, so `CxDefAlpha` is not needed.
- The renamed define parameters were patched in `Resource/Logical/Gadgets/Loops.lean`,
  `Program.lean`, `Readout/Fourier/HoareIQFT.lean` and `HoareIQFTAdmission.lean`.
- 242 declarations of 40 modules in the build closure pinned the old spec text (or depended on a
  declaration that did). They were removed. Nothing the full-state proofs or GE2021's FullState
  tree use was removed.
- Build: `scripts/build/build_hoare.py --source-directory FormalRV/Audit/CainXu2026 --target
  FormalRV.Audit.CainXu2026.Semantic.FullState.Top.Semantic`, 4272 jobs, exit 0, no verifier
  rejection. `CxTop.cx_top_semantic` and `CxEM.emx_semantic` are accepted with axioms `propext`,
  `Quot.sound`, `Classical.choice`. GE2021's FullState modules rebuilt green in the same build.
- Scope decided 2026-09-25 ("drop it"): the full-state `cxPhaseFixup` and `cxUnlookup` rows state
  `outcomes none`.

**Stages 2 and 3: legacy and unused code removed (2026-09-25).** The earlier basis rows broke
the encapsulation rule: their parents re-derived callee gates, for example `qclaCarry_correct`
through `carryGate_action`. The removal used two criteria:
- *Legacy modules.* Every CainXu Semantic module outside the import closure of
  `FullState.Top.Semantic`, GE2021's `FullState.Top.Final` and the CainXu Resource tree was
  deleted (64 modules). So were seven GE2021 legacy modules that only consumed them (agreed with
  GE2021).
- *Unused declarations.* A Lean probe recorded the constant-dependency graph of every surviving
  CainXu module. A declaration was kept only if it is reachable from `cx_top_semantic`,
  `emx_semantic`, a Resource proof, or a CainXu name that non-CainXu code mentions (a textual
  check also keeps names used by `simp [...]`). 637 declarations were removed and 12 modules
  left empty were deleted.
- The CainXu sections of the shared `Audit/Semantic/Shared` files (`accYSwapG` transport,
  masked-phase and power-product wrappers) and the obsolete handoff, prompt, gap-map and overview
  reports were removed. `FormalRV.lean` now imports `FullState.Top.Semantic`.

**Uncalled gadgets (2026-09-26).** Of the 13 gadgets no reachable call uses, five existed only
for our controlled adder, which has no paper anchor (`extensions-sec` builds no controlled
adder): `qclaCtrlInPlace`, `qclaCtrlInPlaceStd` and its helpers `qclaFanout`, `qclaFanoutInv`,
`qclaMask`, with the defines `ctrlToff`/`ctrlCliffD`. They were removed from the source, the
`.qppm` and the resource proofs. The other eight are the paper's own constructions, whose gate
counts the resource proofs check against `log-adder.tex`: `qclaCompute`, `qclaOutOfPlace`,
`qclaOutOfPlaceStd`, `qclaInPlaceStd`, `qclaPieceAdd`, `qclaRunwayAdd`, `qclaSumOut` and
`mulInPlaceConst`. They are kept and have no full-state row.

## Integration and coordination

- **Staged patch.** `compiler/_scratch/cainxu-review-20260924/stage.py` with
  `staged-plan.json` appends each fragment byte-exactly, after re-verifying preimage
  hashes. The targets are `RelocUmaRow`, `PrepMaskedRow`, `HoareInPlaceCoh`,
  `HoarePieceAddCoh`, `HoareLeaves` and `HoareLoadedCellSource`. `HoareIQFTReadRow` is
  held back until its imports exist.
- **No new modules or aggregate imports.** New names are prefixed to avoid clashes in the
  GE modules that open `RelocMajRow`.
- **Apply only after coordination.** Run it after the current canonical build round and
  with the coordinating task's agreement.
- **Generic lemmas.** GE2021 will reuse `prepared_basis_semantic`, `normalized_basis_*` and
  the `iqrCom` lemmas. As agreed with GE2021, CainXu production gets no copy. They are
  staged only as placement proposals: `staged/PROPOSAL_shared_PreparedBasisSemantic.lean`
  (shared core, next to `PreparedFrame`) and
  `staged/PROPOSAL_GE_IdealIQFTRead_iqrLadder.append.lean` (GE `IdealIQFTRead`).
  `HoareIQFTReadRow`'s row fragment imports them once they are placed.
