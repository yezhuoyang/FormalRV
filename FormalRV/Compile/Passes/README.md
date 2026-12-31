# `.qppm` → `.qec` as verified passes

[Compiler proofs](../README.md) · [Conventions](../../../docs/reference/CONVENTIONS.md) ·
[Pass design](../../../docs/design/QPPM_TO_QEC_PASSES.md)

This folder proves the lowering of a `.qppm` program to a `.qec` program pass by pass and composes
the passes; the OCaml twin is `compiler/lib/qppm_to_qec/lower_*.ml`. The chain is L2 binder hygiene
(`Hygiene`), L3 desugaring (`Desugar`), L4 instruction selection into VQEC (`Select/`), the optional
VQEC passes (`Fuse/`, `Readout/`, composed with L3 and L4 in `Select.front_soundPL`), and L5
layout into `.qec` (`Layout/`), which is resolution S6 followed by allocation S7
(`Allocation/`, `LayoutBridgeM.lays_of_resolves`). The target meaning is the per-statement ideal
semantics of `QecSemantics`, with no noise and no decoder; the declared code enters as a `Model`
(`CodeModel`). Modules whose names end in `M` (`L` for the VQEC passes) work over a family table, one
certified code per data family, and hold the simulation proofs of the layout pass. The module of the
same name without the suffix holds the single-family definitions (the rules `Lays`, the encoding, the
decidable checks) and the lemmas that hold for any family; the single-family soundness theorems are
the family-table ones at the one-family table (`SingleFamily/`). `Validate/` and `Certify/` turn the
theorems into checks of a printed program, which the compiler fixtures in `Examples/CompilerExport`
consume.

- `compile_sound` (`EndToEnd/EndToEnd`): L3, L4 and L5 composed, for one data family, as the
  instance of `compile_sound_frontPasses` at the one-family table. The emitted `.qec` program, run statement by
  statement on an encoded state of the extended logical register, simulates the source program on its
  view, at every call budget above the program's rank ceiling.
- `compile_sound_program` (`Validate/Validate`): a source and printed pair that `validateProgram`
  accepts implements its source, for every code model satisfying the encoding interface and every
  parameter point where the source operands fit the register and the printed program meets the
  model's obligations.
- `compile_sound_certified` and `compile_sound_certified_hygienic` (`Certify/Certify`): for a
  certified code block every hypothesis except the code certificate is a computation:
  `validateProgram`, `operandsB` (source operands and ports fit the register) and `qokB` (printed
  targets are represented and deliveries provided). The hygienic form validates against the source
  as R1 renames it, and its theorem is about the source as written (`Hygiene.eval_hygiene`).
- `Link.groundDenote_branches` and `Link.compiled_contract` (`Link/Program`, `Link/Contract`): for a
  program the walk `link` accepts, no observable on the data and the records tells the first
  compiler's channel from the branches this chain starts from, so a contract proved of the `.prog`
  source holds of the compiled `.qec` program. The walk refuses rotation requests, record parities,
  negated guards and `|AutoCCZ⟩`. `Examples/DJ/CompiledMeansSource` is the instance on three files.
- `EncodingInstance.multiBlock`: the encoding interface holds for every certified code block at
  every count of data and logical-ancilla blocks.
- Over a family table: `compile_soundM`, `compile_sound_frontPasses` (with the optional passes),
  `compile_soundM_multi`, `compile_soundM_multiPad` and `compile_sound_certifiedM`; the layout theorem
  `LayoutM.run_sound` (`Layout/LayoutCallM`), from the per-rule simulation `LayoutM.lays_simK`
  (`Layout/LayoutMainM`).

The `.qec` program is in SSA form for ancillas: each preparation of a source ancilla port defines a
fresh logical-ancilla block that is never redefined. The physical state therefore encodes an
extended logical state over the data wires and every logical-ancilla block, and the source state is
its view through a wiring (`WireView`): retired blocks are traced out, live blocks are read at their
source ports, and unprepared ports are `|0⟩`. A result about an emitted program rests on three
separate checks: the pass rule is sound, the printed program is the rule's output (`Validate/`), and
the code, operand and delivery hypotheses hold at the parameter point (`Certify/`).

| Folder | Subject | Main modules |
|---|---|---|
| [Select/](Select/) | L4, QPPM core → VQEC: the rules `Selects`, the VQEC semantics, and selection over a multi-family layout with its soundness `soundL` (the VQEC semantics equals the source semantics). | [Select](Select/Select.lean), [SelectSound](Select/SelectSound.lean), [SelectLayout](Select/SelectLayout.lean) |
| [Fuse/](Fuse/) | The fusion passes on VQEC (`fusePass`) and `fuse-fanout`: pattern rewrites, the algebra the fusion templates rest on, the fused patterns run on the source side, and `fusePass_sound` (over a family table `FusePassSoundL`). | [FusePass](Fuse/FusePass.lean), [FusePassSound](Fuse/FusePassSound.lean), [FusionAlgebra](Fuse/FusionAlgebra.lean), [FuseFan](Fuse/FuseFan.lean) |
| [Ccz/](Ccz/) | `fuse-ccz`: the `CCZ` algebra, ppmc's seven-injection pattern, the teleported `CCZ` as kernels and its views, and the simulation `simK_ccz` over a family table. | [CczAlgebra](Ccz/CczAlgebra.lean), [CczSource](Ccz/CczSource.lean), [CczTarget](Ccz/CczTarget.lean), [CczSoundM](Ccz/CczSoundM.lean) |
| [Toffoli/](Toffoli/) | `fuse-toffoli`: ppmc's `CCX` pattern, the program `toffV` it lays out, the pairing of their branches, and the simulation `simK_toffoli` over a family table. | [ToffoliAlgebra](Toffoli/ToffoliAlgebra.lean), [ToffoliSource](Toffoli/ToffoliSource.lean), [ToffoliSound](Toffoli/ToffoliSound.lean), [ToffoliSoundM](Toffoli/ToffoliSoundM.lean) |
| [Readout/](Readout/) | The optional pass `dead-port-read` (`vevalL_readoutPass`) and the destructive readout template. | [ReadoutPass](Readout/ReadoutPass.lean), [ReadoutTemplate](Readout/ReadoutTemplate.lean) |
| [Layout/](Layout/) | L5, VQEC → `.qec`: the rules `Lays` (single family and over a family table), the simulation framework, the lemmas every family shares, per-rule soundness and calls over a family table, conversion to printed output, `derive`, the main theorem `lays_simK`, and S6 and S7 as functions with translation validation through them. | [LayoutRules](Layout/LayoutRules.lean), [LayoutRulesM](Layout/LayoutRulesM.lean), [LayoutSoundM](Layout/LayoutSoundM.lean), [LayoutMainM](Layout/LayoutMainM.lean), [LayoutCallM](Layout/LayoutCallM.lean), [LayoutBridgeM](Layout/LayoutBridgeM.lean) |
| [Allocation/](Allocation/) | S6 resolution and S7 allocation as inference rules (S6's rules over a family table in `ResolvedM`), and the allocation ledger of a printed program with `ledger_sound`. | [Resolved](Allocation/Resolved.lean), [Allocated](Allocation/Allocated.lean), [Allocation](Allocation/Allocation.lean), [AllocationSound](Allocation/AllocationSound.lean) |
| [Register/](Register/) | Registers of blocks of different codes: concatenation, segments of one certified code each, and segments with unused logical qubits. | [RegisterCat](Register/RegisterCat.lean), [RegisterSegs](Register/RegisterSegs.lean), [RegisterSegsPad](Register/RegisterSegsPad.lean) |
| [Encoding/](Encoding/) | The encoding interface is satisfiable: `singleBlock` and `multiBlock` for certified code blocks, and one certified code per family, padded or not. | [EncodingInstance](Encoding/EncodingInstance.lean), [EncodingInstanceM](Encoding/EncodingInstanceM.lean), [EncodingInstancePadM](Encoding/EncodingInstancePadM.lean) |
| [EndToEnd/](EndToEnd/) | The end-to-end theorems: `compile_sound`, its family-table forms `compile_soundM` and `compile_sound_frontPasses`, and their instances at `multiFamily` and `multiFamilyPad`. | [EndToEnd](EndToEnd/EndToEnd.lean), [EndToEndM](EndToEnd/EndToEndM.lean), [EndToEndPassesM](EndToEnd/EndToEndPassesM.lean), [EndToEndMulti](EndToEnd/EndToEndMulti.lean) |
| [Validate/](Validate/) | Translation validation of whole programs and gadget libraries (`validateProgram`, `compile_sound_program`), through hygiene and through a renamed program given as data. | [Validate](Validate/Validate.lean), [ValidateRenamed](Validate/ValidateRenamed.lean), [ValidateM](Validate/ValidateM.lean) |
| [Certify/](Certify/) | Whole programs on certified code blocks certified by computation, and syntactic tests that the declared codes represent every compatible target (for one code and over a family table). | [Certify](Certify/Certify.lean), [CertifyDistinctOne](Certify/CertifyDistinctOne.lean), [CertifyM](Certify/CertifyM.lean), [CertifyDistinctM](Certify/CertifyDistinctM.lean), [CertifyDistinctMulti](Certify/CertifyDistinctMulti.lean) |
| [SingleFamily/](SingleFamily/) | The one-family table: the transfer lemmas that make `compile_sound` and `run_sound_single` instances of the family-table theorems, fusions included, and `callsOK_fuel_single` for the library theorems. | [SingleFamily](SingleFamily/SingleFamily.lean), [SingleFamilyFull](SingleFamily/SingleFamilyFull.lean), [SingleFamilyLibrary](SingleFamily/SingleFamilyLibrary.lean) |
| [Link/](Link/) | The two meanings of a `.qppm` program agree: the channel the first compiler targets (`groundDenote`) and the branches this folder starts from (`Instrument.eval`), for programs the decidable walk `link` accepts; a source contract at the compiled `.qec` program; printed files mean the program they were compiled from. | [Check](Link/Check.lean), [Relation](Link/Relation.lean), [Program](Link/Program.lean), [Contract](Link/Contract.lean), [Files](Link/Files.lean) |

Files here: [Hygiene](Hygiene.lean) (L2 binder hygiene),
[Desugar](Desugar.lean) (L3 desugaring),
[FrontPasses](FrontPasses.lean) (L3 ∘ L4 with the optional passes),
[QecSemantics](QecSemantics.lean) (per-statement ideal `.qec` semantics),
[QecMixture](QecMixture.lean) (branch mixtures),
[SurgeryTemplate](SurgeryTemplate.lean) (lattice-surgery measurement template),
[CodeModel](CodeModel.lean) (the declared code as a `Model`),
[WireView](WireView.lean) (wirings and the view),
[CallScope](CallScope.lean) (names and the static call context) and [CallScopeM](CallScopeM.lean) (dynamic versus static call scope),
[KernelEq](KernelEq.lean) (structural Boolean equality for kernel checks),
[HadamardGadget](HadamardGadget.lean) and [HadamardDensity](HadamardDensity.lean) (the `H` gadget, `fuse-h`),
[FamilyTable](FamilyTable.lean) (the family table and `codeModelM`),
[PadK](PadK.lean) (zero-padding unused logical qubits),
[Locality](Locality.lean) (locality law of a code model),
[ExtractBlocks](ExtractBlocks.lean) (extraction over blocks beyond the merge),
[ClonePass](ClonePass.lean) (clone pass, `eval_rename`),
[StreamZ](StreamZ.lean) (`stream-z`, `stream_sound`; parts in [StreamZ/](StreamZ/)),
[MoveSound](MoveSound.lean) (general-basis move of `stream-z`),
[MagicDelivery](MagicDelivery.lean) (deliveries commute off their wires, `prefetch-magic`).

Check: `lake build FormalRV.Compile.Passes.EndToEnd.EndToEnd FormalRV.Compile.Passes.Certify.Certify`
builds the single-family endpoints; `lake build FormalRV` builds every module here. These are the
generic theorems; for an actual emitted pair, follow the
[compiler example export](../../../compiler/examples/README.md).
