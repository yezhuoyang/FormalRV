# CainXu2026 source semantic interfaces

## Forward carry computation (2026-09-06)

`CainXu2026.prog` supplies a full arithmetic row for `qclaCompute`: its input is
the two operands and clean carry/temporary bands; its output contains the partial
propagate word `xorN(n, u-u%2, v)` and `carryWord(n,u,v)`. The maintained arithmetic
proof in `Semantic/QclaCarry.lean` already establishes that row on its prepared
basis input. Before this repair the universal Hoare interface exposed the inverse
operation but omitted the forward operation.

`HoareCompute.lean` now lifts the existing forward proof to the existing `Block`
meaning, which quantifies over every input matrix satisfying the parsed assertion.
It reuses the existing pair-channel proof, gate locality, writer-cell decoders,
cell bounds/consistency, and shared `blockAt_of_basis_meets` rule. Its endpoint
uses `qclaCompute_lower`, so it is attached to the actual parsed gadget body.
No new operational semantics, source grammar, arithmetic implementation, or
output-distribution premise was introduced.

The source forward/inverse requirements are definitionally equal. The new proof
pins that fact and reuses `computeInv_requires_layout`; no second copy of the
source geometry decoder was introduced. This closes the warning still present
near `Semantic/QclaCarry.lean:4082` that the forward theorem's geometry is only a
list of separately supplied Lean premises.

The older `qclaCompute_is_satisfiable` theorem establishes a prepared basis row,
not source-precondition admission. Its `cmpCtx` leaves `lg` and `dim` unassigned
(both default to zero), so it must not be cited as an example satisfying the full
source precondition. The new `compute_pre_inhabited` explicitly supplies both
variables and checks the parsed universal precondition at the maintained
four-bit interleaved operand layout. This preserves the old theorem API while
providing the admission evidence its name alone did not establish.

Validation: `cain-compute-block-final4.log` completed with exit 0 and all four clean
gates accepted: the source requirement equality, universal `Block`, actual parsed
call, and source-precondition witness. The parent ordinary build also accepted all
four gates (`ge-source-arithmetic-refresh.log`); an unrelated GE source parse
failure prevented the overall multi-target batch from completing. `Audit/Hoare.lean`
imports the new interface and retains the inverse interface transitively.
Subsequent aggregate builds passed, including `hoare-source-witness-cain-build.log`
(4,077 jobs); the earlier GE parse failure is resolved.

## Coherent in-place addition and its contiguous caller

`HoareInPlaceCoh` derives the actual `qclaInPlace` layout from its parsed
requirement. It decodes arbitrary scratch-clean input words, reuses the maintained
`inPlaceGate_action`, and lifts the exact arithmetic action to arbitrary complex
amplitude families. The output contains the modular sum, restores scratch, and
retains every spectator bit. Its four clean gates pass ordinary build 4,077.

`HoarePieceAddCoh` connects that result to the actual contiguous caller
`qclaPieceAddC`. The caller's parsed requirement implies the complete callee
requirement, including wire separation. Its one scratch interval is split inside
the proof. The final output is an update of the accumulator alone, preserving the
addend, spare carry and spectators. All four gates pass the maintained direct check
(`cain-piece-coherent-check.log`) and ordinary integration
(`hoare-source-caller-writers-build.log`, 4,079 jobs).

These are exact channel interfaces over parsed bodies. They do not yet constitute
complete parsed amplitude-family rows for every Cain gadget or a program outcome
proof. Existing basis-only source rows must not be used to infer relative-phase
behavior without these stronger proved channel facts.

## Scope still open

- This change lifts the maintained forward whole-gate arithmetic proof. It does
  not replace it with a new proof assembled from the three callee contracts.
- It does not establish the top-level factoring outcome. The source itself still
  marks the nonzero-record `1/8` bound unestablished and identifies missing modular
  truth-table and phase-table relations (`CainXu2026.prog`, top row).
- The `cxModExp` row only promises workspace cleanup. It does not state the
  modular arithmetic needed to derive the factoring outcome.
- The `cxIQFT` row only promises workspace framing. The exact Fourier transform
  is a separate maintained proof obligation, not a consequence of that weak row.
- Old long-file comments describe already repaired wire-separation issues in the
  present tense. They should be updated as source obligations are migrated; the
  new universal theorem uses the current parsed requirements, not those comments.
- The reusable `ciCells_wire` footprint lemma lives in `Semantic/ChainInPlace.lean`,
  although its cell type and bounds live in `Semantic/ChainQcla.lean`. Consequently
  the forward adapter imports the later in-place proof for one generic lemma.
  A future ownership cleanup can move that existing lemma beside `ciCells` and
  preserve its name, avoiding a duplicate footprint proof or a new cell semantics.

No CainXu2026 `.prog` file was changed in this bounded repair.
