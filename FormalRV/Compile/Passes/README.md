# `.qppm` → `.qec` as verified passes: the Lean rulebook

Design and status: [docs/design/QPPM_TO_QEC_PASSES.md](../../../docs/design/QPPM_TO_QEC_PASSES.md).
OCaml twin: `compiler/lib/qppm_to_qec/lower_*.ml`.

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

## Read this as a chain of obligations

For an exact covered transformation, the useful equation is
$`\mathrm{view}(\mathcal E_{\mathrm{target}}(\mathrm{encode}(\rho)))= \mathcal E_{\mathrm{source}}(\rho)`$, including classical outcome information.
For example, the fused $`H_t\,\mathrm{CX}_{c,t}\,H_t`$ pattern must produce the
same CZ channel after its helpers and correction records are accounted for.

There are three distinct checks: the pass rule is sound, the emitted program
matches that rule, and the code/operand/delivery hypotheses hold. The existing
certification endpoints combine these only within their documented scope.
Multi-family layout L4/L5 proofs remain pending. Options supported only by R1
must not inherit the pass chain's theorem merely because their output parses.

<details>
<summary>Pass modules, theorem endpoints and detailed coverage</summary>

| Module | Pass | Contents | Main results |
|---|---|---|---|
| [Desugar.lean](Desugar.lean) | L3 | Rules `Desugars`, function `desugar`, checker | `desugars_iff`, `check_sound`, `eval_sound` (`Instrument.eval` unchanged at every call budget) |
| [Select.lean](Select/Select.lean) | L4 | VQEC syntax; rules `Selects`; function `select` | `select_iff` (the rules are the function's graph) |
| [SelectSound.lean](Select/SelectSound.lean) | L4 | VQEC semantics `veval`; canonical leaves; placement invariant `Agree` | `vWord_operand` (the operand map), `sound` (VQEC = source semantics, every budget) |
| [ReadoutPass.lean](Readout/ReadoutPass.lean) | optional | `dead-port-read` on VQEC: `readoutPass` rewrites a measurement of one port factor of an eligible kind, prepared earlier in the same loop trip (`readoutIn`), into the leaf `readout`, which means the same measurement (docs §8.10); on a fused `CCX`, its program `toffV` with the negative quarters' ports read out (`toffVR`, the pass on its leaves, `readoutLeaves`), as R1 and the OCaml chain read them out | `veval_readoutPass` (exact at every call budget), `vevalBody_toffVR` |
| [FusePass.lean](Fuse/FusePass.lean) | optional | `fuse-toffoli`, `fuse-ccz`, `fuse-cx`, `fuse-cz`, `fuse-hcxh`, `fuse-h`, `fuse-cx-pair` on VQEC (R1's `match_toffoli`, `match_ccz`, `fusable_cx`, `match_fused`, `match_hcxh`, `match_fused_pair`): the pattern at the head of a node's statement spine becomes `VLeaf.fused` (seventeen leaves), `VLeaf.fusedH` (forty-seven: `H_t`, the `CX` pattern, `H_t`), `VLeaf.hadamard` (fifteen) or `VLeaf.fusedPair` (twenty-three: `CX(c,t) CX(c,u)` with the `Z_c` quarters merged), taken only after the items are checked against the leaf's own leaves (`itemsEquivB`) | definitions |
| [FusePassSound.lean](Fuse/FusePassSound.lean) | optional | The fusions keep every successful run (`SameOk`): reassociating the spine, the checked items | `fusePass_sound`, `veval_fusePass` (the gadget table fused alike) |
| [FrontPasses.lean](FrontPasses.lean) | L3∘L4 | Composition, with the readout pass over `π.eligible` (`frontGadget`, `frontBody`) | `front_sound` |
| [QecSemantics.lean](QecSemantics.lean) | target | Per-statement ideal semantics of every statement R1 emits; code `Model` and `Laws` | definitions |
| [QecMixture.lean](QecMixture.lean) | target | Branch mixtures; step kernels | `mix_flatMap_congr`, `schedule_fixed` |
| [SurgeryTemplate.lean](SurgeryTemplate.lean) | template | The eight-statement surgery block | `surgeryBlock_measures`: exactly the projective measurement of `P̄`, with deterministic internal records |
| [ReadoutTemplate.lean](Readout/ReadoutTemplate.lean) | template | The transversal readout of a uniform positive representative: the per-qubit projectors of the strings of each parity | `sum_readoutBranches` (they sum to `projHalf P̄ b`), `readout_observes` (grouped by parity, the projective measurement of `P̄` on every observable commuting with each factor) |
| [CodeModel.lean](CodeModel.lean) | template | The declared code in the stabilizer formalism | `codeModel_laws`, `surgeryBlock_measures_code`, `steaneYZ_certified` |
| [FusionAlgebra.lean](Fuse/FusionAlgebra.lean) | fusions | The algebra the fusion templates rest on (docs §8.11): `J y P A B` (an operator by `P`'s eigenspaces and one wire), `quad` (two commuting involutions), `|Y+⟩` injections, cleaned states | `inject_op`/`inject_density` (a `|Y+⟩` injection on any Pauli-product axis), `injections_cx` (three injections are `CX` exactly), `three_injections` (on densities, ports reset: `1/64 · CX ρ' CX†`), `surgery_cx` (the lattice-surgery block with its frames is `± ½ CX`), `clean_killSrcs`, `injections_h` (ppmc's `H` is `(1+i)/2 · √2 H`), `h_cx_h` (`√2H · CX · √2H = 2 CZ`) |
| [FuseSource.lean](Fuse/FuseSource.lean) | fusions | The fused patterns on the source side: three injections run to sixty-four branches, `H CX H`'s forty-seven leaves to `64³` (`runBase_fusedH`) | `cxBranches_view`, `czBranches_view`, `injBranches_view`, `hcxhBranches_view` (each branch cleans to `1/64³ · CZ (view R) CZ†`), `hadBranches_view` (ppmc's `H`: `1/128 · √2H (view R) √2H†`), `injBranches_records` |
| [HadamardGadget.lean](HadamardGadget.lean) | fusions | Two-wire operators (`wire2`: a `4 × 4` matrix on two wires; they multiply as their matrices, a single-wire operator is a Kronecker product) and the `H` gadget | `hgadget4` (the sixteen branches, entry by entry), `had_op` (on the register, `± ¼ · √2H_q |e⟩_x`) |
| [HadamardDensity.lean](HadamardDensity.lean) | fusions | The `H` gadget on densities | `had_density`, `had_gate_density` (in the nested form the target runs: `1/32 · √2H (|e⟩⟨e|_x ⊗ reset ρ) √2H†`), `injections_hX` |
| [FuseSteps.lean](Fuse/FuseSteps.lean) | fusions | A fused pattern as steps (`PStep`: a `|Y+⟩` injection on an axis, or a frame), run generically: data wires identity-mapped (`DataFixed`), ports killed | `steps_run`, `stepsBranches_length` (`4^injections`), `stepsBranches_view` (every branch cleans to `4⁻ⁿ · Q (view R) Q†`, `Q` the steps' operator), `stepsBranches_records`, `stepsPorts_mem`; `fuse-cx-pair`: `pairSteps`, `pair_op` (`Π₊(A) + Π₋(A) B C`) |
| [FuseWeights.lean](Fuse/FuseWeights.lean) | fusions | Unequal branch weights (`fuse-ccz`): a target branch cut into parts, one per source branch it is paired with; tuples of outcomes (`prodL`) | `simR_reassign` (parts of every target branch summing to one give `SimR`), `sum_prodL` (a sum of products over tuples is the product of the sums) |
| [CczAlgebra.lean](Ccz/CczAlgebra.lean) | fusions | The `CCZ` algebra (docs §8.12): operators diagonal in the joint eigenprojectors of three commuting involutions (`diag3`), the `|T⟩` injection, the `|CCZ⟩` state as an insertion, the copy and readout of each ancilla | `tRots_ccz` (ppmc's seven `T` rotations are `CCZ` exactly), `tinject_density`, `ccz_teleport` (delivery, three surgeries, three readouts and the frames are the shifted `CCZ`), `fixups_shift` (the guarded `CZ`s and frames undo the shift) |
| [CczKind.lean](Ccz/CczKind.lean) | fusions | The third factor of a teleported `CCZ`, `Z` or `X` (`fuse-toffoli`): its word (`kW`); conjugation by `√2 H` on one wire, normalised (`hc`) | `tri_kW`, `hc_mul`, `hc_zW` (`H Z H = X`), `hc_diag3`, `hc_prepW`, `view_hc` (the view commutes with it) |
| [CczSource.lean](Ccz/CczSource.lean) | fusions | ppmc's `CCZ` pattern on the source side: seven `|T⟩` units (head, guarded quarter, trailing quarter), each run to its branches (`TBits`) | `runGItems_tItems`, `runGItems_units`, `out_view`/`units_view` (a branch cleans to `w · T R T†`), `ccz_source` (the seven units' operator is `CCZ`, their ports and cells the pattern's) |
| [CczTarget.lean](Ccz/CczTarget.lean) | fusions | The teleported `CCZ`'s stages as kernels on encoded branches (`Enc`): surgery, readout, frame, guarded fused `CZ`, guarded frame; weighted conjugations (`act`) | `fusedBlock_mix` (a fused block's eight branches), `mix_bind_dep`, `nodup_dep`, `view_tele` (`1/64 · S (view R) S†`), `view_fix`, `act_chain` (the fix-ups close to `CCZ`) |
| [CczChain.lean](Ccz/CczChain.lean) | fusions | The seventeen statements of `cczPlan` as one kernel; the branch indices `cczJ` | `cczPlan_sim` (each branch keeps the records below the cursor and is viewed as `w · CCZ (view R) CCZ†`, `w = 2⁻⁶ · 8⁻ᵏ`) |
| [CczPair.lean](Ccz/CczPair.lean) | fusions | The pairing of source and target branches (`cczPhi`) and the parts (`cczPart`) | `cczPhi_mem`, `ccz_fibre` (the parts of every target branch sum to one) |
| [CczSound.lean](Ccz/CczSound.lean) | L5 | A-Ccz | `simK_ccz` (the teleported `CCZ` simulates ppmc's seven-injection pattern) |
| [ToffoliAlgebra.lean](Toffoli/ToffoliAlgebra.lean) | fusions | `fuse-toffoli`'s algebra (docs §8.12): operators that are `A` on the target where both controls read `-1` and `B` elsewhere (`mix2`) | `ccz3_mix2`, `mix2_mul`, `quarter_ccz` (`Q(X_t) Z_t CCZ Q(X_t) = i · Q(Z_t)⁻¹ CCX Q(Z_t)⁻¹`), `injQ_inv` |
| [ToffoliSource.lean](Toffoli/ToffoliSource.lean) | fusions | ppmc's `CCX` pattern and the program `toffV`, run: quarters evaluated (`QV`), the two branch lists (`toffS`, `toffVB`) and their indices | `runGItems_toff`, `vevalBody_toffV`, `fS_view`, `fV_view`, `resets_compare`, `toff_ops` (the pattern's operator is `i` times the program's, for every pair of brackets), `fS_records`, `fV_records` |
| [ToffoliSound.lean](Toffoli/ToffoliSound.lean) | L5 | A-Toffoli | `simR_transfer` (a simulation of a program's branches is one of branches paired with parts of them), `toff_fibre`, `simK_toffoli` (the laid-out program's simulation is the pattern's, for the program with its quarters read out, `toffVR`), `leavesOK_toffV`, `leavesOK_toffVR`, `toffVR_written`, `toffVR_pmasks` (a readout writes the measurement's record and masks only the pattern's ports) |
| [LayoutMain.lean](Layout/LayoutMain.lean) | L5 | The main theorem, by induction on the rules | `lays_simK`, `layout_sound` |
| [WireView.lean](WireView.lean) | ports | Wirings between the source register and the extended register; the view (partial trace, relabelling, `|0⟩` on unprepared ports); preparation `prepW` | `lifts_product` (Pauli words pass through the view), `view_prep` (preparing and rebinding a port is the source preparation), `reset0_view`, `carrier_channel` (the source preparation is `prepW`) |
| [LayoutRules.lean](Layout/LayoutRules.lean) | L5 | Rules `Lays`: record and port bindings with barriers, cursors, template instances, preparations, rotations, parameter branches, ascending and descending loops, calls against gadget summaries (`GSum`: finish state, rank, depth, and a recursive gadget's recurrence `RecInfo`), self-calls (`selfCall`, reserving `[r ≠ 0]·S(args)`); loop exports (`Entry.family`, a slot and band in the trip, for every trip; `exportOK`) and fact-aware `lookup`; the last trip's bindings after a loop that runs at least once (`Entry.last`, `lastOf`, the flag `last`, `atLeastOnce`); barriers that hide the slots their index can denote, passed by a constant read outside them (`sepConst`); families passed when no trip can be the read (`famApart`); slots one above the other as polynomials (`sepPoly`); bindings of an enclosing frame, evaluated there (`Entry.frozen`, made only by proofs); the slots a call writes (`callSlots`: its callee's bindings); the facts a judgement holds under (`Fact`: loop ranges, branch brackets) and its rank ceiling; reserved names | `ofGPred_bracket` (the predicate translation meets the branch rule's premise) |
| [LayoutSim.lean](Layout/LayoutSim.lean) | L5 | Environment agreement (`Agrees`); encoding interface over data and logical-ancilla blocks, with delivery; record and port bindings; `PortsOK`; branch relation `Rel` through a wiring; simulation `SimR`/`SimKR` | `lookup_holds` (under the facts), `distinct_not_covers`, `famApart_sound`, `holds_last` and `fresh_last` (the last trip's bindings after the loop), `inRange_sound`, `slot_strictMono`, `lays_addRecs` (bindings appended below every entry change no derivation), `holds_freeze`, `fresh_freeze`, `plookup_holds`, `portTarget_words`, `portsOK_prep`, `rel_move`, `rel_exit` |
| [LayoutKernels.lean](Layout/LayoutKernels.lean) | L5 | Kernels of emitted statements; composing simulations | `block_implements` (the surgery block is one kernel on idle branches), `simKR_runIndices`, `simKR_runRange` (loops by an invariant indexed by trips) |
| [CallScope.lean](CallScope.lean) | L5 | Dynamic (VQEC) versus static (QEC) scope: read maps (`R`: the globals each gadget's call cone reads; `vbelow`, `VClosed`), visible globals, the callee's static context | `veval_congr`, `called_static` (a callee runs the same under both scopes when the caller shows the globals its cone reads) |
| [LayoutSound.lean](Layout/LayoutSound.lean) | L5 | Per-rule simulation lemmas under the facts and below the rank ceiling; calls through `CallsOK`, self-calls through `SelfCallsOK`; the two obligations `LeavesOK` (source) and `QOK` (printed program) | `request` (a request's product on both sides), `simK_prepare`, `simK_rotate` (a rotation about the represented axis is the source rotation), `simulates_ite`, `simulates_forRange` (with the loop's exports: `LoopInvX`, `export_fold`, `simKR_tripX`), the last trip's bindings (`LoopInvL`, `rel_insert`, `loopInvL_exit`), `simulates_forDown` (`LoopInvD`, `loopInvD_exit`), the fused gates (`simK_fusedCore`: the lattice-surgery gate onto a product target, its eight branches, `m` parts each, against a source leaf that is the gate on the view; `simK_fused`, `simK_fusedH`, `simK_fusedPair`), the `H` gadget (`simK_had`: sixteen branches, four parts each), `lays_simK`, `layout_sound` |
| [KernelEq.lean](KernelEq.lean) | L5 | Structural Boolean equality of expressions, `.qec` statements and programs, and layout states, for the checks the kernel evaluates (a derived `DecidableEq` transports along field equalities, which the kernel reduces by unfolding unevaluated terms) | `nexpr_iff`, `stmt_iff`, `prog_iff`, `lstate_iff` |
| [LayoutConv.lean](Layout/LayoutConv.lean) | L5 | Conversion from the rules' output to a printed program: canonical expressions (R1's Iverson conditionals, R1's folding of literals and guard clamps, then the verified normaliser), flat sequences | `rfold_eval`, `conv_sound` |
| [LayoutPitch.lean](Layout/LayoutPitch.lean) | L5 | R1's polarity walk: an upper bound of a loop trip's width over the binder's range (`extremes`, `boundOver`, `boundCursors`) | `extremes_sound` (the pair brackets the width at every binder value in the range), `boundCursors_sound` |
| [LayoutCall.lean](Layout/LayoutCall.lean) | L5 | The call rule: relocation of the callee's frame, instantiated record and port exports over the caller's bindings, a barrier over the caller's ports; summarised gadgets (`GadgetsLaid`); the call obligations `CallOK`, `QCallOK` | `rel_callee` (the callee starts over the caller's bindings, frozen), `rel_afterCall` (they come back, hidden only where the callee's own entries hide them; a callee's families instantiate through `callee_eval_bind`), `selfCallsOK_of_callsOK` (where the finish is the solved recurrence, a self-call at nonzero rank is the ordinary call, weakened), `callsOK_fuel` (every summarised gadget is implemented below its rank ceiling), `qok_conv`, `run_sound` |
| [LayoutDerive.lean](Layout/LayoutDerive.lean) | L5 | L5 as a function: `derive` makes R1's choices (parent count, reservation, bracket, pitch bounded over the binder's range, fresh names, call actuals, preparation blocks, port lookups, self-calls where the facts show the rank formal nonzero, a loop's exports from a first layout of its trip, `exportsOf`) and checks every side condition | `derive_sound` (every result is a derivation), `within_of_bound`, `rankNZ_sound`, `selfRankOK_sound` |
| [EndToEnd.lean](EndToEnd/EndToEnd.lean) | all | Composition of L3, L4 and L5; decidable translation validation of a body `validateBody` | `compile_sound`, `compile_sound_conv`, `compile_sound_derive`, `compile_sound_validate` |
| [Allocation.lean](Allocation/Allocation.lean) | ledger | The allocation ledger of a printed program: every allocation site (`alloc`, an extraction's workspace, a rotation's workspace) takes a band fresh in absolute indices; every helper, check ancilla and logical-ancilla block a statement names was allocated before it and is in scope; a helper is one qubit, a merge has one check ancilla per check measurement and an extraction one workspace qubit per stabilizer measurement. A guard's body is walked and its bands leave scope after it; `allocRun` walks a call in the callee's frame; `withinTotals` compares the bands with the header's totals | definitions |
| [AllocationSound.lean](Allocation/AllocationSound.lean) | ledger | The invariant `Good`: every band lies below the cursors and every bound port names a block in scope; one lemma per rule; conversion keeps the walk | `alloc_surgery` (the template's helper, check ancillas and workspace are fresh, sized and allocated before use), `alloc_trips`, `allocBody_conv`, `lays_alloc`, `allocCallsOK_fuel`, `ledger_sound` (the walk of a printed body succeeds at every parameter point, calls included, and its bands lie below the final cursors) |
| [Resolved.lean](Allocation/Resolved.lean) | S6 | L5's def-use half. VQECᴿ: definitions `Def`/`PDef`, bindings over definitions (`DEntry`, `DPEntry`), `dlookup`/`dplookup` (the lookups case for case), the resolution state, loop exports and the last trip's bindings (`DEntry.last`, `rlastIf`) over definitions; the rules `Resolves`, one per `Lays` rule, with their def-use premises | definitions |
| [Allocated.lean](Allocation/Allocated.lean) | S7 | L5's storage half. The interpretation `Interp` of a unit's labels, `bandOf`/`blockOf`; the rules `Allocates`, one per `Lays` rule, with their cursor, width, pitch, freshness and band premises, judged against one interpretation | definitions |
| [LayoutBridge.lean](Layout/LayoutBridge.lean) | S6⨾S7 | The merge `toLState`; the summaries' combination `combine` under `SumsAgree` | `lookup_map`, `plookup_map`, `portTarget_map`, the barrier, mask and call-slot squares, `trip_eq`, `tripX_eq`, `afterLoopX_eq`, `afterLoopX_eqX`, `lastIf_map`, `afterCall_eq`, `afterPrep_eq`, `exportOK_of`; **`lays_of_resolves`**: a resolution and an allocation of the same VQECᴿ program are a `Lays` derivation |
| [LayoutSplit.lean](Layout/LayoutSplit.lean) | S6, S7 | The functions: `resolve` (`derive`'s def-use choices), `collect` (an unchecked layout recording each label's cursors: pitch probes, and a unit's interpretation), `alloc` (a checked layout against an interpretation) | `resolve_sound`, `alloc_sound` (every result is a derivation) |
| [LayoutSplitValidate.lean](Layout/LayoutSplitValidate.lean) | all | Translation validation through S6 and S7: summaries from both stages (`summariesSplit`, recursive gadgets included), checked (`checkGadgetsSplit`, `agreeB`); `validateProgramSplit`, `validateLibrarySplit`, and their hygienic forms | `layUnit_sound`, `checkGadgetsSplit_sound`, `compile_sound_program_split`, `compile_sound_library_split` |
| [Hygiene.lean](Hygiene.lean) | L2 | R1's renaming of shadowing formals and loop binders (`normalize`, unverified); the α-variant check `hygieneOK`: fresh or kept binders, injective formals, no renamed name read as a global below the binder (`readsOf`, `below R`) | `eval_hygiene` (a checked renaming runs exactly as the original, at every call budget), `sourceLeaf_respects` |
| [Validate.lean](Validate/Validate.lean) | all | Translation validation of whole programs: gadget summaries computed (unverified; a self-recursive gadget's by R1's recurrence, `recursiveSummary`) and checked, the recurrence by `recOK`; globals, binders, read maps (`readsOf`, `vclosedB`, `readsB`); the program's rank ceiling (`programFuel`); gadget libraries without a program body (`validateLibrary`); through hygiene (`validateHygienic`, `validateLibraryHygienic`); the header's totals against the final cursors (`totalsB`, by normal forms) | `recOK_sound` (the finish is the solved recurrence at every parameter point), `checkGadgets_sound`, `validateProgram_spec`, `compile_sound_program`, `compile_sound_library` (every gadget is summarised and implemented at every call budget), `compile_sound_hygienic`, `compile_sound_library_hygienic`, `ledger_sound_program` (a validated program allocates soundly within its header's totals) |
| [Certify.lean](Certify/Certify.lean) | all | The source obligations `LeavesOK`/`CallOK` decided (`operandsB`); the printed program's obligations `QOK`/`QCallOK` decided (`qokB`); the declared code's tests `codeLogicalB`, `encDeliverB` | `operandsB_sound`, `qokB_sound`, `compile_sound_certified`, `compile_sound_certified_hygienic` |
| [ValidateRenamed.lean](Validate/ValidateRenamed.lean) | L5 | Validation through a renamed program and read map given as data (untrusted: the α-check accepts them), for the kernel checks of the largest sources | `eval_hygieneWith`, `compile_sound_renamedWith`, `compile_sound_library_renamedWith` |
| [EncodingInstance.lean](Encoding/EncodingInstance.lean) | non-vacuity | Any certified code block, with any number of data and logical-ancilla blocks in the compiler's register layout, satisfies the encoding interface; its delivery is the encoded preparation | `singleBlock`, `multiBlock`, `encDeliver` |

</details>

## Reproduce a covered check

From the repository root:

```powershell
lake build FormalRV.Compile.Passes.EndToEnd FormalRV.Compile.Passes.Certify
```

This builds the generic theorem endpoints. It does not freshly elaborate every
external source/target artifact. For an actual emitted pair, follow the
[compiler example export](../../../compiler/examples/README.md), retaining the applicable hypotheses.
