# `.qppm` → `.qec` as verified passes: the Lean rulebook

Design and status: [docs/design/QPPM_TO_QEC_PASSES.md](../../../docs/design/QPPM_TO_QEC_PASSES.md).
OCaml twin: `compiler/lib/lower_*.ml`.

**Headline:** `EndToEnd.compile_sound`.  For a source program whose body and gadgets the
current rules cover, the three proved passes compose into one theorem:

- desugar (L3), select (L4), layout (L5), with gadget calls, self-recursive gadgets,
  magic-state preparations and Pauli rotations;
- the emitted `.qec` program, run statement by statement against the declared code, simulates
  the source program on the encoded state.

**Certified by computation:** `Certify.compile_sound_certified`. For a certified code block,
every remaining hypothesis is a decidable check:
- `validateProgram`: the printed gadgets and body are the rules' layout of the source;
- `operandsB`: the source operands and ports fit the register at the parameter point;
- `qokB`: the printed program's targets are represented and its deliveries are provided.

`compile_sound_certified_hygienic` is the same for programs R1 renames before lowering: the
printed program is validated against the renamed source (`validateHygienic`), and the theorem
is about the source as written (`Hygiene.eval_hygiene`).

The ideal semantics has no noise and no decoder, both out of scope. `EncodingInstance` shows
the hypotheses hold for every certified code block, at every count of data blocks and
logical-ancilla blocks (`multiBlock`).

**Ports.** The `.qec` program is in SSA form for ancilla qubits as well as for classical
records. Each preparation of a source ancilla port defines a fresh logical-ancilla block, and a
block is never redefined. Preparing and reusing physical ancillas is the VM's job. So the
physical state encodes an *extended* logical state over the data wires and every
logical-ancilla block. The source state is its view through a wiring (`WireView`). A retired
block is a dead value, so it is traced out; live blocks are read at their source ports; and
unprepared ports are `|0⟩`.

| Module | Pass | Contents | Main results |
|---|---|---|---|
| [Desugar.lean](Desugar.lean) | L3 | Rules `Desugars`, function `desugar`, checker | `desugars_iff`, `check_sound`, `eval_sound` (`Instrument.eval` unchanged at every call budget) |
| [Select.lean](Select.lean) | L4 | VQEC syntax; rules `Selects`; function `select` | `select_iff` (the rules are the function's graph) |
| [SelectSound.lean](SelectSound.lean) | L4 | VQEC semantics `veval`; canonical leaves; placement invariant `Agree` | `vWord_operand` (the operand map), `sound` (VQEC = source semantics, every budget) |
| [ReadoutPass.lean](ReadoutPass.lean) | optional | `dead-port-read` on VQEC: `readoutPass` rewrites a measurement of one port factor of an eligible kind, prepared earlier in the same loop trip (`readoutIn`), into the leaf `readout`, which means the same measurement (docs §8.10); on a fused `CCX`, its program `toffV` with the negative quarters' ports read out (`toffVR`, the pass on its leaves, `readoutLeaves`), as R1 and the OCaml chain read them out | `veval_readoutPass` (exact at every call budget), `vevalBody_toffVR` |
| [FusePass.lean](FusePass.lean) | optional | `fuse-toffoli`, `fuse-ccz`, `fuse-cx`, `fuse-cz`, `fuse-hcxh`, `fuse-h`, `fuse-cx-pair` on VQEC (R1's `match_toffoli`, `match_ccz`, `fusable_cx`, `match_fused`, `match_hcxh`, `match_fused_pair`): the pattern at the head of a node's statement spine becomes `VLeaf.fused` (seventeen leaves), `VLeaf.fusedH` (forty-seven: `H_t`, the `CX` pattern, `H_t`), `VLeaf.hadamard` (fifteen) or `VLeaf.fusedPair` (twenty-three: `CX(c,t) CX(c,u)` with the `Z_c` quarters merged), taken only after the items are checked against the leaf's own leaves (`itemsEquivB`) | definitions |
| [FusePassSound.lean](FusePassSound.lean) | optional | The fusions keep every successful run (`SameOk`): reassociating the spine, the checked items | `fusePass_sound`, `veval_fusePass` (the gadget table fused alike) |
| [FrontPasses.lean](FrontPasses.lean) | L3∘L4 | Composition, with the readout pass over `π.eligible` (`frontGadget`, `frontBody`) | `front_sound` |
| [QecSemantics.lean](QecSemantics.lean) | target | Per-statement ideal semantics of every statement R1 emits; code `Model` and `Laws` | definitions |
| [QecMixture.lean](QecMixture.lean) | target | Branch mixtures; step kernels | `mix_flatMap_congr`, `schedule_fixed` |
| [SurgeryTemplate.lean](SurgeryTemplate.lean) | template | The eight-statement surgery block | `surgeryBlock_measures`: exactly the projective measurement of `P̄`, with deterministic internal records |
| [ReadoutTemplate.lean](ReadoutTemplate.lean) | template | The transversal readout of a uniform positive representative: the per-qubit projectors of the strings of each parity | `sum_readoutBranches` (they sum to `projHalf P̄ b`), `readout_observes` (grouped by parity, the projective measurement of `P̄` on every observable commuting with each factor) |
| [CodeModel.lean](CodeModel.lean) | template | The declared code in the stabilizer formalism | `codeModel_laws`, `surgeryBlock_measures_code`, `steaneYZ_certified` |
| [FusionAlgebra.lean](FusionAlgebra.lean) | fusions | The algebra the fusion templates rest on (docs §8.11): `J y P A B` (an operator by `P`'s eigenspaces and one wire), `quad` (two commuting involutions), `|Y+⟩` injections, cleaned states | `inject_op`/`inject_density` (a `|Y+⟩` injection on any Pauli-product axis), `injections_cx` (three injections are `CX` exactly), `three_injections` (on densities, ports reset: `1/64 · CX ρ' CX†`), `surgery_cx` (the lattice-surgery block with its frames is `± ½ CX`), `clean_killSrcs`, `injections_h` (ppmc's `H` is `(1+i)/2 · √2 H`), `h_cx_h` (`√2H · CX · √2H = 2 CZ`) |
| [FuseSource.lean](FuseSource.lean) | fusions | The fused patterns on the source side: three injections run to sixty-four branches, `H CX H`'s forty-seven leaves to `64³` (`runBase_fusedH`) | `cxBranches_view`, `czBranches_view`, `injBranches_view`, `hcxhBranches_view` (each branch cleans to `1/64³ · CZ (view R) CZ†`), `hadBranches_view` (ppmc's `H`: `1/128 · √2H (view R) √2H†`), `injBranches_records` |
| [HadamardGadget.lean](HadamardGadget.lean) | fusions | Two-wire operators (`wire2`: a `4 × 4` matrix on two wires; they multiply as their matrices, a single-wire operator is a Kronecker product) and the `H` gadget | `hgadget4` (the sixteen branches, entry by entry), `had_op` (on the register, `± ¼ · √2H_q |e⟩_x`) |
| [HadamardDensity.lean](HadamardDensity.lean) | fusions | The `H` gadget on densities | `had_density`, `had_gate_density` (in the nested form the target runs: `1/32 · √2H (|e⟩⟨e|_x ⊗ reset ρ) √2H†`), `injections_hX` |
| [FuseSteps.lean](FuseSteps.lean) | fusions | A fused pattern as steps (`PStep`: a `|Y+⟩` injection on an axis, or a frame), run generically: data wires identity-mapped (`DataFixed`), ports killed | `steps_run`, `stepsBranches_length` (`4^injections`), `stepsBranches_view` (every branch cleans to `4⁻ⁿ · Q (view R) Q†`, `Q` the steps' operator), `stepsBranches_records`, `stepsPorts_mem`; `fuse-cx-pair`: `pairSteps`, `pair_op` (`Π₊(A) + Π₋(A) B C`) |
| [FuseWeights.lean](FuseWeights.lean) | fusions | Unequal branch weights (`fuse-ccz`): a target branch cut into parts, one per source branch it is paired with; tuples of outcomes (`prodL`) | `simR_reassign` (parts of every target branch summing to one give `SimR`), `sum_prodL` (a sum of products over tuples is the product of the sums) |
| [CczAlgebra.lean](CczAlgebra.lean) | fusions | The `CCZ` algebra (docs §8.12): operators diagonal in the joint eigenprojectors of three commuting involutions (`diag3`), the `|T⟩` injection, the `|CCZ⟩` state as an insertion, the copy and readout of each ancilla | `tRots_ccz` (ppmc's seven `T` rotations are `CCZ` exactly), `tinject_density`, `ccz_teleport` (delivery, three surgeries, three readouts and the frames are the shifted `CCZ`), `fixups_shift` (the guarded `CZ`s and frames undo the shift) |
| [CczKind.lean](CczKind.lean) | fusions | The third factor of a teleported `CCZ`, `Z` or `X` (`fuse-toffoli`): its word (`kW`); conjugation by `√2 H` on one wire, normalised (`hc`) | `tri_kW`, `hc_mul`, `hc_zW` (`H Z H = X`), `hc_diag3`, `hc_prepW`, `view_hc` (the view commutes with it) |
| [CczSource.lean](CczSource.lean) | fusions | ppmc's `CCZ` pattern on the source side: seven `|T⟩` units (head, guarded quarter, trailing quarter), each run to its branches (`TBits`) | `runGItems_tItems`, `runGItems_units`, `out_view`/`units_view` (a branch cleans to `w · T R T†`), `ccz_source` (the seven units' operator is `CCZ`, their ports and cells the pattern's) |
| [CczTarget.lean](CczTarget.lean) | fusions | The teleported `CCZ`'s stages as kernels on encoded branches (`Enc`): surgery, readout, frame, guarded fused `CZ`, guarded frame; weighted conjugations (`act`) | `fusedBlock_mix` (a fused block's eight branches), `mix_bind_dep`, `nodup_dep`, `view_tele` (`1/64 · S (view R) S†`), `view_fix`, `act_chain` (the fix-ups close to `CCZ`) |
| [CczChain.lean](CczChain.lean) | fusions | The seventeen statements of `cczPlan` as one kernel; the branch indices `cczJ` | `cczPlan_sim` (each branch keeps the records below the cursor and is viewed as `w · CCZ (view R) CCZ†`, `w = 2⁻⁶ · 8⁻ᵏ`) |
| [CczPair.lean](CczPair.lean) | fusions | The pairing of source and target branches (`cczPhi`) and the parts (`cczPart`) | `cczPhi_mem`, `ccz_fibre` (the parts of every target branch sum to one) |
| [CczSound.lean](CczSound.lean) | L5 | A-Ccz | `simK_ccz` (the teleported `CCZ` simulates ppmc's seven-injection pattern) |
| [ToffoliAlgebra.lean](ToffoliAlgebra.lean) | fusions | `fuse-toffoli`'s algebra (docs §8.12): operators that are `A` on the target where both controls read `-1` and `B` elsewhere (`mix2`) | `ccz3_mix2`, `mix2_mul`, `quarter_ccz` (`Q(X_t) Z_t CCZ Q(X_t) = i · Q(Z_t)⁻¹ CCX Q(Z_t)⁻¹`), `injQ_inv` |
| [ToffoliSource.lean](ToffoliSource.lean) | fusions | ppmc's `CCX` pattern and the program `toffV`, run: quarters evaluated (`QV`), the two branch lists (`toffS`, `toffVB`) and their indices | `runGItems_toff`, `vevalBody_toffV`, `fS_view`, `fV_view`, `resets_compare`, `toff_ops` (the pattern's operator is `i` times the program's, for every pair of brackets), `fS_records`, `fV_records` |
| [ToffoliSound.lean](ToffoliSound.lean) | L5 | A-Toffoli | `simR_transfer` (a simulation of a program's branches is one of branches paired with parts of them), `toff_fibre`, `simK_toffoli` (the laid-out program's simulation is the pattern's, for the program with its quarters read out, `toffVR`), `leavesOK_toffV`, `leavesOK_toffVR`, `toffVR_written`, `toffVR_pmasks` (a readout writes the measurement's record and masks only the pattern's ports) |
| [LayoutMain.lean](LayoutMain.lean) | L5 | The main theorem, by induction on the rules | `lays_simK`, `layout_sound` |
| [WireView.lean](WireView.lean) | ports | Wirings between the source register and the extended register; the view (partial trace, relabelling, `|0⟩` on unprepared ports); preparation `prepW` | `lifts_product` (Pauli words pass through the view), `view_prep` (preparing and rebinding a port is the source preparation), `reset0_view`, `carrier_channel` (the source preparation is `prepW`) |
| [LayoutRules.lean](LayoutRules.lean) | L5 | Rules `Lays`: record and port bindings with barriers, cursors, template instances, preparations, rotations, parameter branches, ascending and descending loops, calls against gadget summaries (`GSum`: finish state, rank, depth, and a recursive gadget's recurrence `RecInfo`), self-calls (`selfCall`, reserving `[r ≠ 0]·S(args)`); loop exports (`Entry.family`, a slot and band in the trip, for every trip; `exportOK`) and fact-aware `lookup`; the last trip's bindings after a loop that runs at least once (`Entry.last`, `lastOf`, the flag `last`, `atLeastOnce`); barriers that hide the slots their index can denote, passed by a constant read outside them (`sepConst`); families passed when no trip can be the read (`famApart`); slots one above the other as polynomials (`sepPoly`); bindings of an enclosing frame, evaluated there (`Entry.frozen`, made only by proofs); the slots a call writes (`callSlots`: its callee's bindings); the facts a judgement holds under (`Fact`: loop ranges, branch brackets) and its rank ceiling; reserved names | `ofGPred_bracket` (the predicate translation meets the branch rule's premise) |
| [LayoutSim.lean](LayoutSim.lean) | L5 | Environment agreement (`Agrees`); encoding interface over data and logical-ancilla blocks, with delivery; record and port bindings; `PortsOK`; branch relation `Rel` through a wiring; simulation `SimR`/`SimKR` | `lookup_holds` (under the facts), `distinct_not_covers`, `famApart_sound`, `holds_last` and `fresh_last` (the last trip's bindings after the loop), `inRange_sound`, `slot_strictMono`, `lays_addRecs` (bindings appended below every entry change no derivation), `holds_freeze`, `fresh_freeze`, `plookup_holds`, `portTarget_words`, `portsOK_prep`, `rel_move`, `rel_exit` |
| [LayoutKernels.lean](LayoutKernels.lean) | L5 | Kernels of emitted statements; composing simulations | `block_implements` (the surgery block is one kernel on idle branches), `simKR_runIndices`, `simKR_runRange` (loops by an invariant indexed by trips) |
| [CallScope.lean](CallScope.lean) | L5 | Dynamic (VQEC) versus static (QEC) scope: read maps (`R`: the globals each gadget's call cone reads; `vbelow`, `VClosed`), visible globals, the callee's static context | `veval_congr`, `called_static` (a callee runs the same under both scopes when the caller shows the globals its cone reads) |
| [LayoutSound.lean](LayoutSound.lean) | L5 | Per-rule simulation lemmas under the facts and below the rank ceiling; calls through `CallsOK`, self-calls through `SelfCallsOK`; the two obligations `LeavesOK` (source) and `QOK` (printed program) | `request` (a request's product on both sides), `simK_prepare`, `simK_rotate` (a rotation about the represented axis is the source rotation), `simulates_ite`, `simulates_forRange` (with the loop's exports: `LoopInvX`, `export_fold`, `simKR_tripX`), the last trip's bindings (`LoopInvL`, `rel_insert`, `loopInvL_exit`), `simulates_forDown` (`LoopInvD`, `loopInvD_exit`), the fused gates (`simK_fusedCore`: the lattice-surgery gate onto a product target, its eight branches, `m` parts each, against a source leaf that is the gate on the view; `simK_fused`, `simK_fusedH`, `simK_fusedPair`), the `H` gadget (`simK_had`: sixteen branches, four parts each), `lays_simK`, `layout_sound` |
| [KernelEq.lean](KernelEq.lean) | L5 | Structural Boolean equality of expressions, `.qec` statements and programs, and layout states, for the checks the kernel evaluates (a derived `DecidableEq` transports along field equalities, which the kernel reduces by unfolding unevaluated terms) | `nexpr_iff`, `stmt_iff`, `prog_iff`, `lstate_iff` |
| [LayoutConv.lean](LayoutConv.lean) | L5 | Conversion from the rules' output to a printed program: canonical expressions (R1's Iverson conditionals, R1's folding of literals and guard clamps, then the verified normaliser), flat sequences | `rfold_eval`, `conv_sound` |
| [LayoutPitch.lean](LayoutPitch.lean) | L5 | R1's polarity walk: an upper bound of a loop trip's width over the binder's range (`extremes`, `boundOver`, `boundCursors`) | `extremes_sound` (the pair brackets the width at every binder value in the range), `boundCursors_sound` |
| [LayoutCall.lean](LayoutCall.lean) | L5 | The call rule: relocation of the callee's frame, instantiated record and port exports over the caller's bindings, a barrier over the caller's ports; summarised gadgets (`GadgetsLaid`); the call obligations `CallOK`, `QCallOK` | `rel_callee` (the callee starts over the caller's bindings, frozen), `rel_afterCall` (they come back, hidden only where the callee's own entries hide them; a callee's families instantiate through `callee_eval_bind`), `selfCallsOK_of_callsOK` (where the finish is the solved recurrence, a self-call at nonzero rank is the ordinary call, weakened), `callsOK_fuel` (every summarised gadget is implemented below its rank ceiling), `qok_conv`, `run_sound` |
| [LayoutDerive.lean](LayoutDerive.lean) | L5 | L5 as a function: `derive` makes R1's choices (parent count, reservation, bracket, pitch bounded over the binder's range, fresh names, call actuals, preparation blocks, port lookups, self-calls where the facts show the rank formal nonzero, a loop's exports from a first layout of its trip, `exportsOf`) and checks every side condition | `derive_sound` (every result is a derivation), `within_of_bound`, `rankNZ_sound`, `selfRankOK_sound` |
| [EndToEnd.lean](EndToEnd.lean) | all | Composition of L3, L4 and L5; decidable translation validation of a body `validateBody` | `compile_sound`, `compile_sound_conv`, `compile_sound_derive`, `compile_sound_validate` |
| [Allocation.lean](Allocation.lean) | ledger | The allocation ledger of a printed program: every allocation site (`alloc`, an extraction's workspace, a rotation's workspace) takes a band fresh in absolute indices; every helper, check ancilla and logical-ancilla block a statement names was allocated before it and is in scope; a helper is one qubit, a merge has one check ancilla per check measurement and an extraction one workspace qubit per stabilizer measurement. A guard's body is walked and its bands leave scope after it; `allocRun` walks a call in the callee's frame; `withinTotals` compares the bands with the header's totals | definitions |
| [AllocationSound.lean](AllocationSound.lean) | ledger | The invariant `Good`: every band lies below the cursors and every bound port names a block in scope; one lemma per rule; conversion keeps the walk | `alloc_surgery` (the template's helper, check ancillas and workspace are fresh, sized and allocated before use), `alloc_trips`, `allocBody_conv`, `lays_alloc`, `allocCallsOK_fuel`, `ledger_sound` (the walk of a printed body succeeds at every parameter point, calls included, and its bands lie below the final cursors) |
| [Resolved.lean](Resolved.lean) | S6 | L5's def-use half. VQECᴿ: definitions `Def`/`PDef`, bindings over definitions (`DEntry`, `DPEntry`), `dlookup`/`dplookup` (the lookups case for case), the resolution state, loop exports and the last trip's bindings (`DEntry.last`, `rlastIf`) over definitions; the rules `Resolves`, one per `Lays` rule, with their def-use premises | definitions |
| [Allocated.lean](Allocated.lean) | S7 | L5's storage half. The interpretation `Interp` of a unit's labels, `bandOf`/`blockOf`; the rules `Allocates`, one per `Lays` rule, with their cursor, width, pitch, freshness and band premises, judged against one interpretation | definitions |
| [LayoutBridge.lean](LayoutBridge.lean) | S6⨾S7 | The merge `toLState`; the summaries' combination `combine` under `SumsAgree` | `lookup_map`, `plookup_map`, `portTarget_map`, the barrier, mask and call-slot squares, `trip_eq`, `tripX_eq`, `afterLoopX_eq`, `afterLoopX_eqX`, `lastIf_map`, `afterCall_eq`, `afterPrep_eq`, `exportOK_of`; **`lays_of_resolves`**: a resolution and an allocation of the same VQECᴿ program are a `Lays` derivation |
| [LayoutSplit.lean](LayoutSplit.lean) | S6, S7 | The functions: `resolve` (`derive`'s def-use choices), `collect` (an unchecked layout recording each label's cursors: pitch probes, and a unit's interpretation), `alloc` (a checked layout against an interpretation) | `resolve_sound`, `alloc_sound` (every result is a derivation) |
| [LayoutSplitValidate.lean](LayoutSplitValidate.lean) | all | Translation validation through S6 and S7: summaries from both stages (`summariesSplit`, recursive gadgets included), checked (`checkGadgetsSplit`, `agreeB`); `validateProgramSplit`, `validateLibrarySplit`, and their hygienic forms | `layUnit_sound`, `checkGadgetsSplit_sound`, `compile_sound_program_split`, `compile_sound_library_split` |
| [Hygiene.lean](Hygiene.lean) | L2 | R1's renaming of shadowing formals and loop binders (`normalize`, unverified); the α-variant check `hygieneOK`: fresh or kept binders, injective formals, no renamed name read as a global below the binder (`readsOf`, `below R`) | `eval_hygiene` (a checked renaming runs exactly as the original, at every call budget), `sourceLeaf_respects` |
| [Validate.lean](Validate.lean) | all | Translation validation of whole programs: gadget summaries computed (unverified; a self-recursive gadget's by R1's recurrence, `recursiveSummary`) and checked, the recurrence by `recOK`; globals, binders, read maps (`readsOf`, `vclosedB`, `readsB`); the program's rank ceiling (`programFuel`); gadget libraries without a program body (`validateLibrary`); through hygiene (`validateHygienic`, `validateLibraryHygienic`); the header's totals against the final cursors (`totalsB`, by normal forms) | `recOK_sound` (the finish is the solved recurrence at every parameter point), `checkGadgets_sound`, `validateProgram_spec`, `compile_sound_program`, `compile_sound_library` (every gadget is summarised and implemented at every call budget), `compile_sound_hygienic`, `compile_sound_library_hygienic`, `ledger_sound_program` (a validated program allocates soundly within its header's totals) |
| [Certify.lean](Certify.lean) | all | The source obligations `LeavesOK`/`CallOK` decided (`operandsB`); the printed program's obligations `QOK`/`QCallOK` decided (`qokB`); the declared code's tests `codeLogicalB`, `encDeliverB` | `operandsB_sound`, `qokB_sound`, `compile_sound_certified`, `compile_sound_certified_hygienic` |
| [ValidateRenamed.lean](ValidateRenamed.lean) | L5 | Validation through a renamed program and read map given as data (untrusted: the α-check accepts them), for the kernel checks of the largest sources | `eval_hygieneWith`, `compile_sound_renamedWith`, `compile_sound_library_renamedWith` |
| [EncodingInstance.lean](EncodingInstance.lean) | non-vacuity | Any certified code block, with any number of data and logical-ancilla blocks in the compiler's register layout, satisfies the encoding interface; its delivery is the encoded preparation | `singleBlock`, `multiBlock`, `encDeliver` |

## Checking the modules

These modules are not yet imported by `FormalRV.lean`. Check them in dependency order. Each
command writes only that module's own `.olean`:

```sh
for m in Desugar Select SelectSound ReadoutPass QecSemantics QecMixture SurgeryTemplate \
         LayoutRules FusePass FusePassSound FrontPasses CodeModel WireView LayoutSim \
         LayoutKernels CallScope FusionAlgebra HadamardGadget HadamardDensity FuseSource \
         FuseSteps LayoutSound KernelEq LayoutConv LayoutPitch CczAlgebra CczKind CczTarget \
         CczChain FuseWeights CczSource CczPair CczSound ToffoliAlgebra ToffoliSource \
         ToffoliSound LayoutMain LayoutCall LayoutDerive EndToEnd Hygiene Allocation \
         AllocationSound Validate ValidateRenamed EncodingInstance Certify Resolved Allocated LayoutBridge \
         LayoutSplit LayoutSplitValidate ReadoutTemplate CertifyDistinct; do
  lake env lean -o .lake/build/lib/lean/FormalRV/Compile/Passes/$m.olean \
    FormalRV/Compile/Passes/$m.lean
done
```

## Certified artifacts

- [Examples/CompilerExport/KernelChecked/](../../Examples/CompilerExport/KernelChecked/)
  (written by `gen_kernel_examples.py`, built by `run_all_kernel.sh` / `resume_chain.sh`)
  validates the large programs in the kernel, each as a chain of part modules assembled by
  `validateRenamedFileWith_of_parts` or `validateLibraryRenamedFileWith_of_parts`; every `valid`
  passes `#verify_clean` with the standard axioms. The renaming, read map and summaries are
  untrusted literals the compiled evaluator computes (`renamed_tree_def`, `reads_tree_def`,
  `cert_tree_def`); the text-to-tree step is the one trust boundary. Checked at the default
  `-M 8000`: `DJ`, `Grover`, `MeasAdder`, `Lookup`, `Shor` (1161 merges), the libraries
  `Cuccaro`, `Gidney`, `ModMult`, `Primer`, and three optimised renders: `GroverToffoli` and
  `ShorToffoli` (`--opt fuse-toffoli`) and `CuccaroReadout` (`--opt dead-port-read`). The
  papers need more kernel memory for their largest parts (`resume_chain.sh`): `GE2021`
  (`-M 16000` for some gadgets), `CainXu2026` (`-M 16000`, and `-M 32000` for one body
  node of 446,000 characters). `Gidney2025` passes 126 of 133 parts; its gadgets 51 and 52
  (one call of 358,000 and 400,000 characters each) exceed this machine's memory until the
  normaliser is faster (docs/design/QPPM_TO_QEC_PASSES.md §7, item 2).
- [Examples/CompilerExport/PassesLayoutValidation.lean](../../Examples/CompilerExport/PassesLayoutValidation.lean)
  validates fifteen R1 outputs in the kernel: every example whose body lies inside the rules,
  whose `.qec` is on disk and which the kernel-checked readers parse. Four of them prepare
  magic or stabilizer states on source ancilla ports: repeatedly, under runtime guards, and a
  three-port `|CCZ⟩` on a code with two logical qubits per block. Each file is read by the
  kernel-checked reader, and `validateBody` accepts the pair. By `compile_sound_validate`, each
  printed body implements its source for every code model satisfying the encoding interface
  and every parameter point where its obligations hold.
- [Examples/CompilerExport/PassesGeneralCode.lean](../../Examples/CompilerExport/PassesGeneralCode.lean)
  instantiates that for `ArtifactGeneralCode.qec` with the [[5,1,3]] receipt. Its derivation is
  written out by hand, rule by rule.
- [Examples/CompilerExport/PassesCallValidation.lean](../../Examples/CompilerExport/PassesCallValidation.lean)
  validates three R1 outputs with gadget calls in the kernel (`validateProgram`):
  `94_PauliCall` (a parameter conditional in the callee), `40_GadgetLoop` (a measuring gadget
  called in a loop) and `parallel_frames` (Steane).
- [Examples/CompilerExport/PassesCallCertified.lean](../../Examples/CompilerExport/PassesCallCertified.lean)
  certifies `Examples/FiveQubitCall/95_FiveQubitCall.qec` end to end with
  `compile_sound_certified`: a measuring gadget called on two [[5,1,3]] blocks. Every
  hypothesis is a kernel computation except the code block's certificate.
- [Examples/CompilerExport/PassesPrepCertified.lean](../../Examples/CompilerExport/PassesPrepCertified.lean)
  certifies `Examples/FiveQubitPrep/96_FiveQubitPrep.qec` end to end: a `|T⟩` preparation on a
  logical-ancilla block of the [[5,1,3]] code, a measurement across the data block and the
  port's block, and a readout of the port. Every hypothesis is a kernel computation except the
  code block's certificate.
- [Examples/CompilerExport/PassesRotationCertified.lean](../../Examples/CompilerExport/PassesRotationCertified.lean)
  certifies `Examples/FiveQubitRotation/97_FiveQubitRotation.qec` end to end at `n = 2`,
  `e = 3`: a gadget whose loop prepares `|CCZ⟩` on three ports, measures across the data block
  and a port block, and rotates the data qubit with a reservation that grows with the loop
  binder, so the printed pitch is R1's bound over the range; the program ends with a rotation
  about `X̄`.
- [Examples/CompilerExport/PassesSourceRegisterCertified.lean](../../Examples/CompilerExport/PassesSourceRegisterCertified.lean)
  certifies `Examples/FiveQubitSourceRegister/103_FiveQubitSourceRegister.qec` end to end with
  `compile_sound_certified`: the program measures `Z̄` into `c[0]` and calls a gadget that
  applies `X̄` when `c[r]` is set. The gadget reads `source c[r]`, and the caller stores its
  outcome with `source c[0] <- c[4,6)`; `π.mirror = [c]` (`kept`). It also proves `allocated`.
- [Examples/CompilerExport/PassesHygieneCertified.lean](../../Examples/CompilerExport/PassesHygieneCertified.lean)
  validates `AutomaticRenaming/nested.qec` through hygiene in the kernel, and certifies
  `Examples/FiveQubitHygiene/98_FiveQubitHygiene.qec` with `compile_sound_certified_hygienic`:
  R1 renamed a gadget formal that shadows a parameter (`qecParam0`) and a loop binder that
  shadows one (`qecLoop1`), and the theorem is about the source as written.
- [Examples/CompilerExport/PassesRecursionCertified.lean](../../Examples/CompilerExport/PassesRecursionCertified.lean)
  certifies `Examples/FiveQubitRecursion/99_FiveQubitRecursion.qec` at `n = 2`: a gadget
  `walk(r)` that measures and corrects the data qubit and, at nonzero `r`, calls itself twice
  at `r - 1`. The validator reproduces R1's recursive contract and checks the recurrence; at
  call budget 4, the program's rank ceiling there, the printed program simulates the source
  through all seven runs of the gadget.
- [Examples/CompilerExport/PassesExportsCertified.lean](../../Examples/CompilerExport/PassesExportsCertified.lean)
  certifies `Examples/FiveQubitExports/100_FiveQubitExports.qec` at `n = 2`: one loop measures
  into `c[i]`, a second loop reads `c[j]`. The first loop exports its records as one family,
  and the read resolves by solving `j = x` and checking `j ∈ [0, n)` against the second loop's
  range.
- [Examples/CompilerExport/PassesCallEffectsCertified.lean](../../Examples/CompilerExport/PassesCallEffectsCertified.lean)
  certifies `Examples/FiveQubitCallEffects/101_FiveQubitCallEffects.qec`: a record bound before
  a call of a measuring gadget and read after it, and the callee's own record read after it.
- [Examples/CompilerExport/PassesPortCallCertified.lean](../../Examples/CompilerExport/PassesPortCallCertified.lean)
  certifies `Examples/FiveQubitPortCall/102_FiveQubitPortCall.qec`: a `|T⟩` port prepared before
  a call and measured after it across the data block, and a `|T⟩` port the callee prepares and
  the caller measures. It also proves `allocated`, as do the preparation, rotation and recursion
  modules: the printed program allocates soundly within its header's totals.
- [Examples/CompilerExport/PassesPortValidation.lean](../../Examples/CompilerExport/PassesPortValidation.lean)
  validates in the kernel the five R1 outputs in `Examples/PortEffects` that read a port past
  a call, a recursive call, or guards that prepare other ports (`CallReturn`, `EffectLoop`,
  `RecursivePortPreservation`, `PortOverwrite`, `NestedRuntimeGuards`).

The OCaml compiler is not trusted: its output is only read.

## Scope

- **Ideal semantics.** Measurements are projective, `decode` applies no correction, and magic
  delivery is a model parameter: the encoding interface asks that a delivery prepares the
  resource state on the encoded blocks. Noise and fault tolerance are out of scope.
- **L5 coverage.** The rules handle sequence, surgery measurement, frame, conditional frame,
  Pauli rotation, runtime guard, parameter branch, ascending and descending loops, calls, and
  preparations, on data and port operands. A rotation's ancilla and record reservations only
  advance the cursors; the ideal semantics conjugates by the rotation about the represented
  axis.
- **Ports.** A preparation binds its slots to fresh logical-ancilla blocks at the cursor, and
  port operands resolve by last-writer lookup, as records do. After a guard or parameter
  branch, each slot its body prepares at a source slot is masked (`PEntry.mask`, `pmasks`):
  hidden exactly, in the guard's environment. After a loop, every slot its body may prepare
  becomes a barrier, and so does every slot a call may prepare (the slots its callee's port
  bindings cover, `pcallSlots`). A call keeps the caller's port bindings below
  the callee's instantiated ones, as it keeps records (`PEntry.freeze`, `lays_addPorts`,
  `pholds_freeze`). The relation carries a wiring per branch, so a
  barrier only forgets what the rules know, never what the state holds. The invariant that
  every live logical-ancilla wire lies below the cursor makes each preparation fresh. It makes
  the loop pitch a semantic premise, and it requires a parameter branch's reserved binders to
  be absent from its arms' final logical cursors.
- **Calls.** A call is laid out against its callee's summary: the finish state of the callee's
  own layout from zero cursors, and a rank ceiling, its position plus a depth (an expression in
  its formals bounding how deep its calls nest). Every call's rank lies below its caller's
  ceiling wherever the caller's facts hold. A call keeps the caller's record bindings under the
  callee's instantiated ones: the proof lays the callee's body out over the caller's bindings
  frozen in the caller's environment (`Entry.freeze`, a derivation by `lays_addRecs`), so the
  callee's own simulation keeps each of them except where the callee's entries hide it. A loop
  or guard around a call bars only the slots the callee's bindings cover (`callSlots`). Port
  bindings are kept the same way. The call emits R1's actuals
  (source arguments, data base, the four resource cursors, both families), advances the
  cursors by the callee's finish cursors, and binds the callee's exports under a substitution
  of its formals. The source
  semantics scopes a callee dynamically and the QEC semantics statically. The two agree
  because gadget bodies read only their formals, the data base, and globals that no formal or
  loop binder shadows (`Closed`, checked by `validateProgram`).
- **Recursion.** A self-recursive gadget is summarised by its recurrence (R1's
  `Recursive_contract`): the rank formal `r` every self-call passes as `r - 1`, the number of
  self-calls a level makes (1 or 2, a call in a loop counted once per trip), and one level's
  cost `L`, from a layout whose self-calls reserve nothing. The solved recurrence is
  `S = levels · L` (`r + 1` or `2^(r+1) - 1` levels). In the gadget's own body, a self-call
  under a branch that shows `r ≠ 0` reserves `[r ≠ 0] · S(args)`, hides every record slot,
  and bars the recurrence's port slots `pbar` (`selfCall`); the finish of that layout is the
  summary. `pbar` is empty when the finish binds no port, and `*` otherwise; `pbarOK` checks
  that it covers every port entry of the finish at any actuals (`pbar_pcovers`). `recOK` checks, by normal forms, that
  every self-call descends, that `L` is the same at every self-call's actuals, and that the
  finish is `L` plus the reservations; then the finish is `S` at every parameter point
  (`recOK_sound`), and a self-call is the ordinary call of the summary. The gadget's depth is
  `r`, so its ceiling decreases on every self-call; a caller's depth is the sum of its callees'
  depths at their actuals, and the program needs call budget `programFuel`.
- **Two environments.** Emitted code binds reserved names (`rv_` other than `rv_database`) the
  source does not have. The simulation runs the two programs in environments that agree on
  every other name (`Agrees`). Every expression a rule copies must be reserved-free
  (`srcFree`).
- **Reads.** Record reads and port operands resolve by last-writer lookup. A read passes a
  binding whose slot differs from it at every parameter point: different registers or literals,
  or a difference that normalises to a positive constant (`6·i + 1` against `6·i`); it matches
  a binding with the same normal form (R1's `slot_key`, `anc_lookup`). After a guard,
  parameter branch or loop, every slot its body may write becomes a barrier, passed only by a
  different register or literal: a symbolic barrier hides its whole register, since after a
  loop its slot names some trip's slot. A loop trip also starts from those barriers.
- **The source record register.** R1 keeps a record register in the source record register
  when some read of it has no writer last-writer lookup can name: one cell per source record
  index, in source coordinates, which the target state carries beside its records
  (`State.source`, `CSel.src`, `Stmt.storeSrc`). `Protocol.mirror` names the kept registers
  (`keptRegs` reads them off the file). For a kept register, a measurement lays out its
  surgery block and then stores its outcome parity (`measureStore`,
  `source c[i] <- c[lo,hi)`), and a conditional frame or runtime guard may read the cell
  (`condFrameSrc`, `guardSrc`), whatever the lookup finds. `derive` and R1 (`read_record`) read
  the cell for every such read of a kept register, so their choice depends only on the kept
  set and never on how far either lookup gets. The relation gains `Rel.mirror`: every kept
  register's cells equal the source's records. Between a measurement's surgery block and its store the relation
  exempts the one cell the store writes (`RelAt`). No rule changes the kept set
  (`lays_mirror`), and a call requires its callee's summary to keep the caller's set
  (`sg.finish.mirror = Γ.mirror`), so a gadget is still laid out on its own and names a cell by
  the index its own formals give. The top theorems start the target with the register holding
  the source's input records.
- **Loop exports.** An ascending loop exports, per register, the records its trips write at a
  symbolic slot `f(v)`: a family `c[f(x)] ↦ band(x)` for `x ∈ [lo, hi)`, newest in the
  record map (R1's `lift_exports`). `exportOK` admits it when `f` increases strictly with the
  trip (so trips write different slots), the trip ends with `f(v)` bound to `band(v)`, and
  every other entry the trip adds in that register binds the same slot. During the trips the
  family covers the trips before (`x ∈ [lo, v)`), so the trip's own layout carries it and every
  rule preserves it; at a trip's end the trip's binding folds in (`export_fold`). A read
  `c[g]` resolves against a family by solving `g = f(e)` and placing `e` in the range by the
  facts. A callee's families instantiate at its calls.
- **Resource premises.** The reservation width bounds physical resources, and the ideal proofs
  never read it. The loop pitch also keeps each trip's preparations below the next trip's
  cursor. When a trip's width mentions the binder, the pitch is R1's bound of the width over
  the range (`LayoutPitch`); the loop rules ask only that every trip fits within it.
- **Allocation.** The ideal semantics gives every check measurement an ancilla of its own, so
  it cannot see a forgotten or reused ancilla. The ledger (`Allocation`) is a second semantics
  of the same printed program that sees only allocations. Qubits are virtual: every index names
  one qubit, allocated once, and the machine layer reuses and routes them. `ledger_sound`
  proves, for every derivation and every parameter point, that the walk succeeds: each surgery
  block allocates its helper (one qubit) and its check ancillas (two per round, one per check
  measurement) at the physical cursor before its `prepare` and `merge` name them, and
  declares its extraction workspace (one qubit per stabilizer measurement of the parent
  blocks, per round) with `using ancilla`; a rotation allocates its workspace; a preparation
  allocates its logical-ancilla blocks before the delivery fills them; and every
  logical-ancilla block an operand names is a live allocation. `totalsB` checks the header's
  totals against the final cursors, so every band fits the header. It accepts the header of
  every validated corpus program but two (by evaluation), among them `Shor`, `CainXu2026`,
  `Lookup` and `MeasAdder` with their symbolic totals. In `ConditionalIndices` and
  `ConditionalRotation`, R1 declares the extent of the arm a parameter branch takes
  (`3·[c] + 6·[¬c]`), tighter than the final cursor past both arms; the bands fit it at the
  witness point, but `Good` bounds them only by the cursor. `PassesPrepCertified`,
  `PassesRotationCertified` and `PassesRecursionCertified` prove `allocated` in the kernel.
- **Geometry.** Lattice-surgery geometry is not modelled, by design: all qubits are virtual and
  fully connected, and the machine layer routes a pair of qubits before each two-qubit gate.
- **Rules versus the OCaml output.** Bands in the rules are unnormalised expressions, and the
  OCaml output's are folded. `LayoutConv.conv` compares the two modulo the verified normaliser
  (`Core/Symbolic/Poly.lean`), after R1's own folding of literals and guard clamps, and
  sequence flattening. The `commuting` annotations of merges and rotations are R1's claims for
  the next layer, not part of the ideal semantics, and conversion erases them.
  `LayoutDerive.derive` computes the derivation. Every program R1 renders in `compiler/test`
  (69) and `FormalRV/Examples` (42) validates against R1's output (`validateHygienic`, by
  evaluation), among them `Lookup`, `DJ`, `Grover`, `MeasAdder` and `Shor`. Ten of them keep
  `c` in the source record register: `IncomingRecord`, `ScalarRecordWriters` and
  `ScalarNestedRecordWriters` (a gadget reads a record its caller measured), `RecordAlias`,
  `LoopStableRecord`, `ReadOnlyLoopGuard`, `CallLoopGuard`, `RecursiveEffect` and
  `RecursiveReturnEffect` (a newer write may alias the read, or a loop, call or recursion may
  rewrite it), and `103_FiveQubitSourceRegister`. Both papers R1 compiles, `GE2021` and
  `CainXu2026`, validate as committed; they keep no register. The reader parses a source's
  `noise` block (`SourceFile.noise`), and `CainXu2026`'s working copy, which opens with one,
  validates too. `GE2021`'s working copy (2026-09-28, being rewritten) fails in `derive` on the
  program body. In
  `compiler/examples`, 22 of the 30 single-code programs
  validate. In the other eight (`22`–`25`, `27`–`29`, `31`), none of which keeps a register, the
  lookup cannot resolve a read R1 resolves (in `22`, placing a loop-export read needs
  `0 < n + 1`, which no fact supplies), so `derive` fails. The
  four gadget libraries without a program body (`Cuccaro`, `Gidney`, `ModMult`, `01_primer`,
  78 gadgets) validate through hygiene (`validateLibraryHygienic`); three of them R1 renames.
- **Hygiene.** R1 renames a gadget formal that shadows an ambient name some call rebinds
  (`qecParam⟨k⟩`) and a loop binder already in scope (`qecLoop⟨k⟩`). The source semantics
  scopes calls dynamically, so a renaming is invisible to it only where no gadget a call reaches
  reads the renamed name as a global. `hygieneOK` checks that condition, fresh or kept binders
  and injective formals; `eval_hygiene` proves the renamed program runs exactly as the original
  at every call budget.
