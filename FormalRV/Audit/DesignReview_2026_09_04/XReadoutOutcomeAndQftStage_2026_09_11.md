# X-readout outcome row and the QFT-stage row (2026-09-11)

**Two Gidney2025 source rows now have complete parsed semantic proofs on the actual gadget
bodies: the strengthened `mxDescending` row (reset plus uniform record outcome) and a new
`gQftStage` row (deterministic record from the `|±⟩` product input).** The first-loop call of
`mxDescending` consumes the new row under both source binders, and the adjacent adder/readout
pair now takes its readout step from that call instance's parsed Block instead of a separately
prepared context.

`Audit.Hoare` passes **4615 jobs**, exit 0, with **1190 frozen inputs** and exact import
closure matching. The modules edited or added here pass 51 clean-proof checks and 14
dependency gates. Evidence: `tmp/qft-stage-row-validation.json`,
`tmp/qft-stage-row-inputs.json`, `tmp/qft-stage-row-aggregate.log`.

The canonical Gidney source changed twice since the last checkpoint and was refreshed twice:
the X-readout row edit was validated by a full 37-reader refresh
(`tmp/gidney-refresh-2026-09-11b.log`, 4614 jobs, exit 0); the QFT-stage row edit was
validated by a targeted 11-reader refresh of the two changed targets
(`tmp/qft-stage-targeted-2026-09-11.log`, 3939 jobs, exit 0) followed by a refresh of the
remaining 27 readers and the full aggregate (`tmp/gidney-refresh-2026-09-11c.log`). The
current canonical SHA-256 is `b6a4f022b6eef9c4b8ed6fb897f566009ed3dc12bfeb98ca72f6e821cb2e1f3e`. No `.qppm`, `.sysprog`, compiler, grammar or
circuit-body change was made; the `.qppm` still lacks both rows and is another owner's task.
The CainXu and GE2021 canonical endpoints remain in the aggregate.

## What changed in the source

1. `spec mxDescending` (edited by the preceding continuation, validated here): an independent
   record binder `mr < 2^W` and `outcomes Pr[ c[cb, cb + W) = mr ] = 1 / 2^W`.
2. `spec gQftStage` (new, 18 lines): for `r < 2`, requires the stage wire and its record slot
   inside the register and distinct; assumes
   `Σ x < 2 . (ω(r*x, 2)/sqrt(2)) * (|x⟩_q[base+k] ⊗ |0⟩_q[mb])`, the wire in `|+⟩` (`r = 0`)
   or `|−⟩` (`r = 1`) as an exact product with a fresh record; ensures `|r⟩_q[base+k]`;
   outcomes `Pr[ c[mb, mb+1) = r ] = 1`; resource one measurement and one Clifford. The
   checked inventory keeps 48 reachable Gidney gadgets and drops the missing rows from 5 to 4
   (`RecursiveContractCoverage.json`; the previous file is `QftStageLegacyInventory_2026_09_11.json`).

## Proof path

- `HoareXReadoutOutcomes.mx_semantic` / `mx_parsed_contract`: `SemanticAt` of the parsed
  `mxDescending` row for every `x`, `mr`. The quantum column reuses `mx_blockAt`; the outcome
  column is `HoareXReadoutInstrument.probability_on_cells`. The only repair needed was the
  division arm of the one evaluator: `change` cannot see through the mutual definition, so the
  arm is the named `HoareReadoutContracts.evalF_div_any`, mirroring the `evalF_*_any` family.
- `HoareLoop1ReadoutContract.readout_contract_at_iteration`: the actual first-loop call,
  lowered from the parsed body, supplies under both binders the parsed guard, the unrestricted
  parsed Block and the `SemanticAt` row. `binder_bound` derives the parsed `2^W` bound.
- `HoareLoop1AdderReadout.parsed_pair`: the readout step of the adder/readout sequence is the
  call instance's Block (binders `x := a`, `mr := 0`) transported to cells through
  `cellStep_of_blockAt`; the shared `HoareAdderReadoutChain.sequence_of_readout` takes that step
  as a hypothesis, and the old `sequence` is its instance at the readout's own prepared
  context. The pair's dependency gate now forbids `readout_source` and `sequence`.
- `HoareQftStageContract`: pins the parsed row; derives geometry from the parsed guard; lowers
  the actual call to `H ; writeCell`; computes the exact channel on the parsed two-term input
  (`f_to_vec_H_proved`, `writeCell_pureOf`); transports the parsed marginal condition through
  `c_eval_forgetRest_comm` and `satCells_of_forgetRest` (positive-semidefinite input); reads
  the ensures support and the record probability from the same output state; proves the
  resource line.

## Boundary, stated exactly

- The uniform record probability does not characterise the coherent readout instrument.
  `HoareXReadoutInstrument.chain_family` proves the record-dependent phases on arbitrary finite
  coherent inputs, but no source row states them and no caller consumes them. `gLoop1`'s parsed
  row has `outcomes none`, so its own contract needs no record distribution; a coherent parent
  row would.
- `gQftStage`'s row is a leaf. The enclosing `gQftMeasure` coherent row remains unproved; its
  truncated phase-kickback loop, gradient-register adder and record-conditioned corrections must
  establish each stage's `|±⟩` product input. Nothing here reaches the Fourier readout or the
  final success bound.
- Gidney2025 missing rows: `gUnloop3Rounds`, `gUnloop3Round`, `gUnloop3HalfA`,
  `gUnloop3HalfB`. Adequate rows need a strengthened `gUnloop3Step` contract (reverse
  arithmetic and vent phases), which `gUnloop3`'s ensures already presupposes.
- CainXu2026 missing rows remain 21; GE2021 0. Complete recursive coverage/use and the Gidney
  outcome remain open.
