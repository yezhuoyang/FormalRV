# GE2021's adder subtree: `cuccaroMAJ`, `cuccaroUMA`, `relocMajChain`, `relocUmaChainRev`, `relocAdder` proved as GE2021's OWN rows, each caller from its callee ROWS (2026-09-12)

**What is new.** Five more of GE2021's shared-file coherent rows are proved as GE2021's own parsed
rows at `geDefs`, bound to the parsed `geGadgets` calls, and every caller is proved FROM ITS
CALLEES' ROWS rather than from their circuits:

- `cuccaroMAJ`, `cuccaroUMA` (`SharedArithLeaves.maj_parsedCall`, `uma_parsedCall`): coherent
  triple Σ-kets over three single wires, proved from the cells' classical actions
  (`Arithmetic/Cuccaro/CuccaroCorrectness`) through the reverse bridge in its finite-sum form
  (`coherent_blockAt_of_gate_finsum`, `Finset.sum_product`).
- `relocMajChain`, `relocUmaChainRev` (`SharedRelocChains.majChain_parsedCall`,
  `umaChain_parsedCall`): the cell's action is read off the CELL ROW at a Dirac amplitude
  (`maj_cells` → `applyNat_eq_of_cellStep'` → `maj_row_spec`: the row's specification as a
  function on every basis state), the loop is the fold of that action (`majChain_row`,
  `List.foldl_ext`), and the fold's arithmetic is the paper-neutral rail
  (`CainXu2026/Semantic/RelocWords.maj_reloc_*`, `Arithmetic/Adder/RelocatedTransport`), whose
  proofs go through the concrete cell circuit: that rail fact is about the specification fold,
  not about GE2021's row, and a mutated cell row would leave `majChain_row` and the arithmetic
  lemma disagreeing on the fold. GE2021's defines `bit`, `geAdderCarry`, `geAdderMiddle` are
  re-evaluated at `geDefs` (`ge_middle_value`; same define text as CainXu's).
- `relocAdder` (`SharedRelocAdder.adder_parsedCall`): the two halves' actions are read off the
  HALF ROWS at Dirac amplitudes on the relocated encoding (`maj_row_action`, `uma_row_action`),
  composed, and landed by the reverse bridge.

`Audit.Hoare` passes **4640 jobs**, exit 0, with **1215 frozen inputs** and exact import
closure matching. The modules added here pass 5 clean-proof checks and 5 dependency
gates. Evidence: `tmp/gearith-rows-validation.json`, `tmp/gearith-rows-inputs.json`,
`tmp/gearith-rows-aggregate.log`. **No source changed**: every frozen `.prog` hash equals the
previous checkpoint's (GE2021 canonical `7dbc436a4f92bbc7ed02f36da0d3ea078a9cd1309fe52511f4cc8733f06d9a8b`, shared file `db4d2d6db3ec1a22e791db2447a930c8c038364c06df728125d0f0a71e21485b`). No `.qppm`,
`.sysprog`, compiler, grammar or circuit-body change was made.

## Consumption (`tmp/gearith-consumption.json`)

Each parsed-call theorem's proof term cites the `Block` of every row its gadget body calls
(`relocMajChain` → `maj_block`; `relocUmaChainRev` → `uma_block`; `relocAdder` →
`majChain_block`, `umaChain_block`), passes through `cellStep_of_coherent_blockAt`, and cites
neither `CainXu2026.RelocMajRow.block_maj`/`blockAt_maj` nor `RelocUmaRow.block_uma`/`blockAt_uma`
(the sibling paper's proofs of its basis copies). The CainXu modules are imported only for their
paper-neutral gate and word lemmas (`Layout`, `relocCells`, `majGate_gIn`, `middleN`, …).

## Boundary, stated exactly

- The cell rows are leaves: their proofs ARE the cell circuits' actions (there is nothing below
  them to consume).
- The chain rows are stated at fuel `F + 3` (the `geAdderMiddle` define needs three fuel levels
  to evaluate), as the CainXu basis copies are.
- GE2021 rows still without an implementation theorem (fresh census after this checkpoint):
  `cPrepMasked`, `ctrlAddConst`, `addConstInto`, `mulAccConst`, `mulAccConstLow` (next, same
  route), plus `gLaRwAtLoaded`, `gMultiplyAddRwLoaded`, `gMultiplicationRwLoaded`,
  `unaryQROMSegCoh`.
- CainXu2026 missing source rows remain 7; Gidney2025 4; GE2021 0. Complete recursive
  coverage/use for all three papers and the Gidney outcome remain open.
