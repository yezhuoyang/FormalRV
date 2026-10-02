# GE2021's shared-file coherent leaf rows: `cPrepConst`, `cxCascade`, `accYSwapG` proved as GE2021's OWN rows, the swap from the cascade ROW (2026-09-12)

**What is new.** GE2021 states its shared-file arithmetic rows COHERENTLY (`∀α .` over a packed
double Σ-ket `Σ x < 2^n . Σ y < 2^n . α(x + 2^n·y) * (|x⟩ ⊗ |y⟩)`), so neither the CainXu basis
rows nor the single-Σ Gidney/CainXu cascade and swap contracts (`HoareSwapContracts`,
`Gidney2025.HoareCascadeContract`) are statement-identical to them, and the census listed all
17 of GE2021's shared-file units without an implementation theorem. Three of them are now proved
as GE2021's own parsed rows, at `geDefs`, bound to the parsed `geGadgets` calls:

- `cPrepConst` (`SharedLeafRows.pc_parsedCall`): the coherent single-Σ row from the X-fold's
  classical action, through the new vector-level reverse bridge
  (`QParamSpec/Hoare/BasisToCoherent.coherent_blockAt_of_gate`).
- `cxCascade` (`SharedLeafRows.cc_parsedCall`): the coherent double-Σ row at ANY strides from the
  cascade's classical action (`coherent_blockAt_of_gate_vectors` over the pair list
  `pairsBelow`); the parsed call is at unit strides (`cxCascade_lower`).
- `accYSwapG` (`SharedSwapRow.sw_parsedCall`): the coherent double-Σ row from THREE READINGS OF
  GE2021's `cxCascade` ROW: each reading instantiates the row's `Block` at a Dirac amplitude
  (`diracCtx`), passes it through the pre-existing coherent-to-basis bridge
  (`CoherentCells.cellStep_of_coherent_blockAt`) to a cell step, and extracts the cascade's
  classical action from the cell step (`applyNat_eq_of_cellStep'`); the three actions compose
  to the XOR swap and the reverse bridge lands the row. The cascade's proof internals are never
  used: `cc_block` could be replaced by any other proof of the same row.

`Audit.Hoare` passes **4637 jobs**, exit 0, with **1212 frozen inputs** and exact import
closure matching. The modules added here pass 3 clean-proof checks and 3 dependency
gates. Evidence: `tmp/geleaf-rows-validation.json`, `tmp/geleaf-rows-inputs.json`,
`tmp/geleaf-rows-aggregate.log`. **No source changed**: every frozen `.prog` hash equals the
previous checkpoint's (GE2021 canonical `7dbc436a4f92bbc7ed02f36da0d3ea078a9cd1309fe52511f4cc8733f06d9a8b`, shared file `db4d2d6db3ec1a22e791db2447a930c8c038364c06df728125d0f0a71e21485b`). No `.qppm`,
`.sysprog`, compiler, grammar or circuit-body change was made.

## The reverse bridge, exactly (new, gate-only)

`QParamSpec/Hoare/BasisToCoherent.lean`: if a coherent row's `assumes` vector is a linear
combination `Σ_i a_i · |w_i⟩` of basis vectors, its `ensures` vector is the SAME combination of
`|w'_i⟩`, and the gate carries every `w_i` to `w'_i` (`hact`), then the `BlockAt` holds for the
gate command (`preparedAt_of_gate_vectors`, then `PreparedAt.block_of_avoids` with the gate local
to the row's named wires). This is linearity of a unitary gate over the Σ-ket; it is NOT a general
"basis callee under a coherent consumer" rule (a basis CALLEE ROW has no action to hand over; the
action is recovered from a coherent row through the Dirac reading, as `accYSwapG` does, or
stated for a gate). `cosetPrepFromZero`'s reverse need therefore remains open as stated before.

## Consumption (`tmp/geleaf-consumption.json`)

`sw_parsedCall` cites `geSwapRow`, `sw_block`, `casc_cells`, GE2021's `geCascadeReq` and
`cc_block`, `cellStep_of_coherent_blockAt` and `coherent_blockAt_of_gate_vectors`, and cites
neither sibling paper's cascade row (`Gidney2025.HoareCascadeContract.block`,
`HoareCascadeCells.source_cells`) nor the legacy basis driver (`swapCom_basis`). `pc_parsedCall`
and `cc_parsedCall` are leaves (their gadget bodies call nothing).

## Boundary, stated exactly

- The cascade row is proved at every stride; the parsed cascade and swap calls are bound at unit
  strides, the only instantiation GE2021's sources call.
- GE2021 rows still without an implementation theorem (fresh census after this checkpoint):
  the arithmetic subtree `cuccaroMAJ`, `cuccaroUMA`, `relocMajChain`, `relocUmaChainRev`,
  `relocAdder`, `cPrepMasked`, `ctrlAddConst`, `mulAccConst`, `mulAccConstLow`, `addConstInto`
  (all coherent, all `gateCom` lowerings: the same route applies, leaf rows from gate actions,
  callers from Dirac readings of their callee rows), plus `gLaRwAtLoaded`,
  `gMultiplyAddRwLoaded`, `gMultiplicationRwLoaded`, `unaryQROMSegCoh`.
- CainXu2026 missing source rows remain 7; Gidney2025 4; GE2021 0. Complete recursive
  coverage/use for all three papers and the Gidney outcome remain open.
