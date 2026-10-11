# Duplicate theorems: consolidation list (2026-10-04)

`scripts/check_duplicate_theorems.py` reports 514 groups of theorems with the same name and the same normalised statement in several files (392 identical, 122 differing only in binder names). Three agents classified every group and a reviewer re-checked every "real duplicate" verdict and a sample of the rest:

- **331 per-instance:** same text about each file's own definitions (generated certificates, per-paper contract tables). Not duplication.
- **173 real duplicates** (303 copies): the same fact about the same shared definitions, proved again. Each keeps one copy in a general module; the others are deleted and their users import the kept one.
- **10 unsure:** listed at the end.

**Rule for agents (AGENTS.md, code map):** before proving a lemma about shared definitions, search for it (`python scripts/codemap/codemap.py search "<name or words>"`, `python scripts/check_duplicate_theorems.py --name <name>`); a general lemma goes in the module that defines its constants.

**Ratchet (2026-10-10):** `python scripts/check_duplicate_theorems.py --check` fails on a new copy. Its baseline, `scripts/checks/duplicate_theorems_baseline.txt`, records each theorem name that several files state identically with the number of those files (565 names, the per-example copies under `FormalRV/Examples/` included: owner decision of 2026-10-10; only the generated certificate chunks `FormalRV/Shor/Witness/RSA2048Residue/Chunk*.lean` are exempt). Consolidating a group lowers its number or deletes its line; the check fails until that is done.

Consolidation needs a Lean edit and a compile check per group, so it runs after the subfolder move and its build. Groups with a copy in a claimed path are done by, or with, the claimant.

| Lemma | Keep (or move to) | Copies to delete | Claimed copies |
|---|---|---|---|
| `decodeReg_eq_mod_of_testBit` | `FormalRV/Arithmetic/Adder.lean` | 2 |  |
| `decodeReg_eq_zero` | `FormalRV/Arithmetic/Adder.lean` | 2 |  |
| `decodeReg_lt_two_pow` | `FormalRV/Arithmetic/Adder.lean` | 2 |  |
| `decodeReg_succ_eq` | `FormalRV/Arithmetic/Adder.lean` | 2 |  |
| `decodeReg_testBit` | `FormalRV/Arithmetic/Adder.lean` | 2 |  |
| `f_to_vec_congr_below` | `FormalRV/Arithmetic/Correctness.lean` | 2 | FormalRV/Audit/Gidney2025/Semantic/Readout/Fourier/QftStagePairs.lean (formalrv-0e) |
| `boolN_xor` | `FormalRV/Audit/CainXu2026/Semantic/Arithmetic/QCLA/QclaCarry.lean` | 1 | all 2 copies claimed by formalrv-8e |
| `table_lookup` | `FormalRV/Audit/CainXu2026/Semantic/Readout/Outcomes/HoareSuccessTables.lean` | 1 | all 2 copies claimed by formalrv-8e |
| `table_value` | `FormalRV/Audit/CainXu2026/Semantic/Readout/Outcomes/HoareSuccessTables.lean` | 1 | all 2 copies claimed by formalrv-8e |
| `window_lookup` | `FormalRV/Audit/CainXu2026/Semantic/Readout/Outcomes/HoareSuccessTables.lean` | 1 | all 2 copies claimed by formalrv-8e |
| `gGadgets_count` | `FormalRV/Audit/Gidney2025/Resource/Logical/Gadgets/Bindings.lean` | 1 | all 2 copies claimed by formalrv-0e |
| `pAtN_le` | `FormalRV/Audit/Gidney2025/Resource/Logical/Gadgets/OnePrime.lean (≤ 65171 beside pAtN and pAtN_ge_two)` | 2 | FormalRV/Audit/Gidney2025/Resource/Logical/Gadgets/Approx.lean (formalrv-0e); FormalRV/Audit/Gidney2025/Resource/Logical |
| `gAdmDefs_is_gDefs` | `FormalRV/Audit/Gidney2025/Resource/Logical/Witnesses/WitnessPoint.lean` | 1 | all 2 copies claimed by formalrv-0e |
| `gAdmTopReq_is_gTopReq` | `FormalRV/Audit/Gidney2025/Resource/Logical/Witnesses/WitnessPoint.lean` | 1 | all 2 copies claimed by formalrv-0e |
| `recs_length` | `FormalRV/Audit/Gidney2025/Semantic/Arithmetic/Adders/HoareAddNoCarryCoherent.lean` | 2 | FormalRV/Audit/Gidney2025/Semantic/Arithmetic/Adders/HoareConstAddCoherent.lean (formalrv-0e); FormalRV/Audit/Gidney2025 |
| `testBit_div_pow` | `FormalRV/Audit/Gidney2025/Semantic/Arithmetic/Adders/HoareConstAddCoherent.lean` | 1 | all 2 copies claimed by formalrv-0e |
| `addNoCarry_comOK` | `FormalRV/Audit/Gidney2025/Semantic/Arithmetic/Modular/HoareModAddBackPhysical.lean` | 1 | all 2 copies claimed by formalrv-0e |
| `fpCell_comOK` | `FormalRV/Audit/Gidney2025/Semantic/Arithmetic/Modular/HoareModAddBackPhysical.lean` | 1 | all 2 copies claimed by formalrv-0e |
| `ncCell_comOK` | `FormalRV/Audit/Gidney2025/Semantic/Arithmetic/Modular/HoareModAddBackPhysical.lean` | 1 | all 2 copies claimed by formalrv-0e |
| `relCom_comOK` | `FormalRV/Audit/Gidney2025/Semantic/Arithmetic/Modular/HoareModAddBackPhysical.lean` | 1 | all 2 copies claimed by formalrv-0e |
| `pp_defines` | `FormalRV/Audit/Gidney2025/Semantic/Composition/SemanticProof.lean` | 2 | all 2 copies claimed by formalrv-0e |
| `release_defines` | `FormalRV/Audit/Gidney2025/Semantic/Composition/SemanticProof.lean` | 2 | all 2 copies claimed by formalrv-0e |
| `mem_wordCells` | `FormalRV/Audit/Gidney2025/Semantic/Loops/Loop1/Composition/HoareLoop1CopyCells.lean` | 2 | all 2 copies claimed by formalrv-0e |
| `retained_off` | `FormalRV/Audit/Gidney2025/Semantic/Loops/Loop3/Composition/HoareLoop3RetainedAddress.lean (holding the stronger statement now in HoareLoop3A2ExactFrame)` | 1 | FormalRV/Audit/Gidney2025/Semantic/Loops/Loop3/A2/Locality/HoareLoop3A2ExactFrame.lean (formalrv-0e); FormalRV/Audit/Gid |
| `modInv_app_value` | `FormalRV/Audit/Gidney2025/Semantic/Primes/HoareContributionValues.lean` | 1 | all 2 copies claimed by formalrv-0e |
| `fourth_prefix_le_width` | `FormalRV/Audit/Gidney2025/Semantic/Primes/HoarePrimeRecordPrefix.lean` | 1 | all 2 copies claimed by formalrv-0e |
| `sign_word_zero` | `FormalRV/Audit/Gidney2025/Semantic/Readout/Graph/HoareReadoutGraphFamily.lean` | 2 | all 2 copies claimed by formalrv-0e |
| `supported_and` | `FormalRV/Audit/Gidney2025/Semantic/Readout/Graph/HoareReadoutGraphTransport.lean` | 2 | all 2 copies claimed by formalrv-0e |
| `uniform_coset_sum_order` | `FormalRV/Audit/GidneyEkera2021/Semantic/Arithmetic/Contracts/HoareArithmeticReference.lean` | 1 | FormalRV/Audit/CainXu2026/Semantic/Readout/Fourier/HoareStraddledRecoverBound.lean (formalrv-8e) |
| `ge_bit_lookup` | `FormalRV/Audit/GidneyEkera2021/Semantic/Bindings/Bindings.lean` | 1 |  |
| `getRegN_lt` | `FormalRV/Audit/GidneyEkera2021/Semantic/FullState/Core/WordContract.lean` | 2 |  |
| `getRegN_split` | `FormalRV/Audit/GidneyEkera2021/Semantic/FullState/Core/WordContract.lean` | 2 |  |
| `related_output` | `FormalRV/Compile/DynamicReplay.lean` | 2 |  |
| `run_one` | `FormalRV/Compile/ExecutionLaws.lean` | 1 |  |
| `guard_implements` | `FormalRV/Compile/Passes/CczTarget.lean` | 1 |  |
| `sameE_eval` | `FormalRV/Compile/Passes/FusePassSound.lean` | 1 |  |
| `sameR_cell` | `FormalRV/Compile/Passes/FusePassSound.lean` | 1 |  |
| `enter_congr` | `FormalRV/Compile/Passes/LayoutCall.lean` | 1 |  |
| `condFrame_implements` | `FormalRV/Compile/Passes/LayoutSound.lean` | 1 |  |
| `stmt_prepState` | `FormalRV/Compile/Passes/LayoutSound.lean` | 1 |  |
| `parity_succ` | `FormalRV/Core/Boolean.lean (proposed home)` | 2 |  |
| `cEvalMeasPure1` | `FormalRV/Core/DensitySem.lean (proposed, next to c_eval_meas at line 112)` | 2 |  |
| `cEvalMeasPure2` | `FormalRV/Core/DensitySem.lean (proposed, next to c_eval_meas)` | 2 |  |
| `foldl_max_replicate_one` | `FormalRV/Core/FoldMax.lean` | 2 |  |
| `proj_false_on_denote_sum` | `FormalRV/Core/GateDecompositions.lean (proposed, next to proj_false_on_f_to_vec at line 490)` | 2 |  |
| `proj_false_map` | `FormalRV/Core/GateDecompositions.lean (proposed, next to proj_false_on_f_to_vec)` | 2 |  |
| `hMatrix_` | `FormalRV/Core/PadAction/PadActionComposite/SevenTPhaseCancellation.lean (existing Core copy)` | 1 |  |
| `hh_star` | `FormalRV/Core/PadAction/PadActionGateEntry/FToVecBridge.lean (proposed, with hh_sq)` | 2 |  |
| `hh_sq` | `FormalRV/Core/PadAction/PadActionGateEntry/FToVecBridge.lean (proposed: one named sqrt(2)/2 constant and its lemmas next to f_to_vec_H_uc_eval, which uses (Real.sqrt 2 / 2 : ℂ))` | 2 |  |
| `update_self` | `FormalRV/Core/QuantumLib.lean (existing @[simp] update_self)` | 2 |  |
| `sgn_xor` | `FormalRV/Core/QuantumLib.lean (proposed single home for sgn and its lemmas)` | 2 |  |
| `sumBelow_mono` | `FormalRV/Core/Symbolic/NExpr.lean` | 2 | all 2 copies claimed by formalrv-45 |
| `tableMaximum_mono` | `FormalRV/Core/Symbolic/NExpr.lean (beside tableMaximum_congr)` | 3 | FormalRV/Compile/SysPasses/Monotone.lean (formalrv-45); FormalRV/Compile/SysPasses/ProverFacts.lean (formalrv-45) |
| `suppPush` | `FormalRV/Core/UComUnitary.lean (proposed, near proj_conjTranspose)` | 2 |  |
| `proj_eq_pad` | `FormalRV/Core/UComUnitary.lean (proposed, next to BaseUCom.proj_conjTranspose)` | 2 |  |
| `proj0_` | `FormalRV/Core/UComUnitary.lean (proposed, next to bool_to_matrix_conjTranspose and proj_conjTranspose)` | 2 |  |
| `pad_sandwich` | `FormalRV/Core/UComUnitary.lean (proposed, next to pad_u_conjTranspose and pad_u_unitary)` | 2 |  |
| `proj_X_swap` | `FormalRV/Core/UComUnitary.lean (proposed, next to proj_conjTranspose)` | 2 |  |
| `PR_X` | `FormalRV/Core/UComUnitary.lean (proposed, with proj_X_swap)` | 2 |  |
| `proj0_mul_` | `FormalRV/Core/UnitarySem/MatrixFoundations.lean` | 1 |  |
| `uc_eval_X_eq` | `FormalRV/Core/UnitarySem/UnitarySemantics.lean (new lemma beside uc_eval)` | 3 |  |
| `half_pow` | `FormalRV/Descent/Passes/AdmitContract.lean` | 3 | FormalRV/Audit/CainXu2026/Semantic/Compilation/Admission/Lookup.lean (formalrv-8e,formalrv-46); FormalRV/Audit/Gidney202 |
| `lt_two_pow'` | `FormalRV/Descent/Passes/AdmitContract.lean` | 2 | FormalRV/Audit/CainXu2026/Semantic/Compilation/Admission/Lookup.lean (formalrv-8e,formalrv-46); FormalRV/Audit/GidneyEke |
| `mul_step` | `FormalRV/Descent/Passes/AdmitContract.lean` | 3 | FormalRV/Audit/CainXu2026/Semantic/Compilation/Admission/ModExp.lean (formalrv-8e,formalrv-46); FormalRV/Audit/Gidney202 |
| `one_le_two_pow'` | `FormalRV/Descent/Passes/AdmitContract.lean` | 2 | FormalRV/Audit/CainXu2026/Semantic/Compilation/Admission/Lookup.lean (formalrv-8e,formalrv-46); FormalRV/Audit/GidneyEke |
| `par_cases` | `FormalRV/Descent/Passes/AdmitContract.lean` | 2 | FormalRV/Audit/CainXu2026/Semantic/Compilation/Admission/ModExp.lean (formalrv-8e,formalrv-46); FormalRV/Audit/GidneyEke |
| `pieces_one` | `FormalRV/Descent/Passes/AdmitContract.lean` | 3 | FormalRV/Audit/CainXu2026/Semantic/Compilation/Admission/Lookup.lean (formalrv-8e,formalrv-46); FormalRV/Audit/CainXu202 |
| `release_offset` | `FormalRV/Descent/Passes/AdmitContract.lean` | 3 | FormalRV/Audit/CainXu2026/Semantic/Compilation/Admission/Lookup.lean (formalrv-8e,formalrv-46); FormalRV/Audit/Gidney202 |
| `rev_lt` | `FormalRV/Descent/Passes/AdmitContract.lean` | 2 | FormalRV/Audit/CainXu2026/Semantic/Compilation/Admission/Lookup.lean (formalrv-8e,formalrv-46); FormalRV/Audit/GidneyEke |
| `runway_pos` | `FormalRV/Descent/Passes/AdmitContract.lean` | 2 | FormalRV/Audit/CainXu2026/Semantic/Compilation/Admission/Lookup.lean (formalrv-8e,formalrv-46); FormalRV/Audit/GidneyEke |
| `step_pow` | `FormalRV/Descent/Passes/AdmitContract.lean` | 2 | FormalRV/Audit/CainXu2026/Semantic/Compilation/Admission/Lookup.lean (formalrv-8e,formalrv-46); FormalRV/Audit/GidneyEke |
| `two_pow_lt` | `FormalRV/Descent/Passes/AdmitContract.lean` | 3 | FormalRV/Audit/CainXu2026/Semantic/Compilation/Admission/Lookup.lean (formalrv-8e,formalrv-46); FormalRV/Audit/Gidney202 |
| `two_pow_succ_le` | `FormalRV/Descent/Passes/AdmitContract.lean` | 3 | FormalRV/Audit/CainXu2026/Semantic/Compilation/Admission/Lookup.lean (formalrv-8e,formalrv-46); FormalRV/Audit/Gidney202 |
| `xConj_pureV` | `FormalRV/Examples/Lookup/ListDriver.lean (next to def xConj at line 162)` | 2 |  |
| `find_xorLow` | `FormalRV/Examples/Lookup/Proof.lean (beside lkDefs_names)` | 2 |  |
| `find_bit` | `FormalRV/Examples/Lookup/Proof.lean (beside lkDefs_names, where lkDefs is declared by qparmspec_defs)` | 2 |  |
| `foldl_add_init` | `FormalRV/QEC/Circuit/ExtractionCount.lean` | 1 |  |
| `dotBit_comm` | `FormalRV/QEC/GF2Linear.lean` | 2 |  |
| `exp_neg_pi_I` | `FormalRV/QFT/IQFTCircuitCorrectness/CircuitActionColumns.lean` | 1 |  |
| `cRz_wellTyped` | `FormalRV/QPE/QPE.lean` | 2 | both audit copies claimed by formalrv-0e; QPE/QPE.lean unclaimed |
| `foldl_modify_cases` | `FormalRV/QParam/DepthOne.lean` | 1 |  |
| `foldl_modify_mem` | `FormalRV/QParam/DepthOne.lean` | 1 |  |
| `foldl_modify_notMem` | `FormalRV/QParam/DepthOne.lean` | 1 |  |
| `foldl_modify_size` | `FormalRV/QParam/DepthOne.lean` | 1 |  |
| `getD_modify_cases` | `FormalRV/QParam/DepthOne.lean` | 1 |  |
| `getD_modify_eq` | `FormalRV/QParam/DepthOne.lean` | 1 |  |
| `getD_modify_ne` | `FormalRV/QParam/DepthOne.lean` | 1 |  |
| `getD_replicate_zero` | `FormalRV/QParam/DepthOne.lean` | 1 |  |
| `mem_le_foldl_max` | `FormalRV/QParam/DepthOne.lean` | 1 |  |
| `stepSched_cliff` | `FormalRV/QParam/DepthOne.lean` | 1 |  |
| `stepSched_toff` | `FormalRV/QParam/DepthOne.lean` | 1 |  |
| `schedAll_append` | `FormalRV/QParam/ExH_QFT.lean (proposed, next to def schedAll at line 952)` | 2 |  |
| `crzCost_one` | `FormalRV/QParam/GateLang.lean (beside crzCost)` | 2 |  |
| `cost_zero_add` | `FormalRV/QParam/GateLang.lean (move the public copy down from QParamSpec/Basis/CostAlgebra.lean)` | 4 |  |
| `litSub_filter` | `FormalRV/QParam/GateLang.lean (single litSub and litSub_filter beside Circ.substE)` | 2 | FormalRV/Descent/Passes/SourceSubst.lean (formalrv-46, Descent/Passes/**) |
| `advance_eval` | `FormalRV/QParamPPM/TRecordAllocation.lean` | 1 |  |
| `record_eval` | `FormalRV/QParamPPM/TRecordAllocation.lean` | 1 |  |
| `cost_add_eq` | `FormalRV/QParamSpec/Basis/CostAlgebra.lean` | 1 |  |
| `cost_ext` | `FormalRV/QParamSpec/Basis/CostAlgebra.lean` | 2 |  |
| `popcN_eq_list_sum` | `FormalRV/QParamSpec/Basis/CostAlgebra.lean` | 3 |  |
| `restWires_congr` | `FormalRV/QParamSpec/Basis/ForgetBasis.lean` | 2 |  |
| `mem_restWires` | `FormalRV/QParamSpec/Basis/ForgetBasis.lean (add the iff beside the forward mem_restWires)` | 2 |  |
| `forgetRest_of_support` | `FormalRV/QParamSpec/Basis/ForgetBasis.lean (proposed, beside forgetRest_pure; move the ListDriver.lean proof there)` | 2 |  |
| `c_eval_resetAt` | `FormalRV/QParamSpec/Basis/ForgetBasis.lean (proposed, beside resetAt_pure; move the ListDriver.lean proof there)` | 2 |  |
| `satisfiesKetStab_of_two_branches` | `FormalRV/QParamSpec/Basis/ForgetBasis.lean (proposed; keep StabArm.lean's membership form)` | 2 |  |
| `resetAt_blind_to_X` | `FormalRV/QParamSpec/Basis/ForgetBasis.lean (proposed; move the ListDriver.lean proof there)` | 2 |  |
| `resetAt_of_support` | `FormalRV/QParamSpec/Basis/ForgetBasis.lean (proposed; move the ListDriver.lean proof there)` | 2 |  |
| `forgetRest_add` | `FormalRV/QParamSpec/Basis/ForgetMix.lean` | 2 |  |
| `forgetRest_smul` | `FormalRV/QParamSpec/Basis/ForgetMix.lean` | 1 |  |
| `forgetRest_zero` | `FormalRV/QParamSpec/Basis/ForgetMix.lean` | 2 |  |
| `bandProj_mul_outerOf` | `FormalRV/QParamSpec/Basis/FourierReadout.lean` | 1 |  |
| `bandReadsProb_of_sum_outer` | `FormalRV/QParamSpec/Basis/FourierReadout.lean` | 1 |  |
| `gram_eq_fibre_normSq` | `FormalRV/QParamSpec/Basis/FourierReadout.lean` | 1 |  |
| `sqrt2_half_pow_mul` | `FormalRV/QParamSpec/Basis/FourierReadout.lean` | 1 |  |
| `trace_outerOf_indicator` | `FormalRV/QParamSpec/Basis/FourierReadout.lean` | 1 |  |
| `sum_pairs` | `FormalRV/QParamSpec/Basis/IQFTUniform.lean (make it public; a general Core Finset helper would be better)` | 1 |  |
| `applyNat_downGate_seed` | `FormalRV/QParamSpec/Basis/Rail.lean` | 1 |  |
| `bitN_lt_two` | `FormalRV/QParamSpec/Basis/Rail.lean` | 1 | FormalRV/Audit/Gidney2025/Semantic/Composition/TopOrtho.lean (formalrv-0e); FormalRV/Audit/Gidney2025/Semantic/Readout/F |
| `clear_ite1` | `FormalRV/QParamSpec/Basis/Rail.lean` | 2 | all 2 copies claimed by formalrv-0e |
| `clear_ite3` | `FormalRV/QParamSpec/Basis/Rail.lean` | 2 | all 2 copies claimed by formalrv-0e |
| `valN_if_lt` | `FormalRV/QParamSpec/Basis/Rail.lean` | 2 |  |
| `valN_iteCmp_le` | `FormalRV/QParamSpec/Basis/Rail.lean` | 1 |  |
| `writeBits_congr_at` | `FormalRV/QParamSpec/Basis/Rail.lean` | 2 | FormalRV/Audit/Gidney2025/Semantic/Loops/Loop3/Coherent/HoareLoop3CohTrip.lean (formalrv-0e); FormalRV/Audit/Gidney2025/ |
| `writeBits_ite1` | `FormalRV/QParamSpec/Basis/Rail.lean` | 2 | all 2 copies claimed by formalrv-0e |
| `writeBits_ite3` | `FormalRV/QParamSpec/Basis/Rail.lean` | 2 | all 2 copies claimed by formalrv-0e |
| `mem_stride3` | `FormalRV/QParamSpec/Basis/Rail.lean (general mem_strideWires)` | 3 | FormalRV/Audit/Gidney2025/Semantic/Arithmetic/Adders/HoareConstAddCoherent.lean (formalrv-0e); FormalRV/Audit/Gidney2025 |
| `mem_stride1` | `FormalRV/QParamSpec/Basis/Rail.lean (new general lemma beside strideWires)` | 5 | FormalRV/Audit/Gidney2025/Semantic/Arithmetic/Adders/HoareConstAddCoherent.lean (formalrv-0e); FormalRV/Audit/Gidney2025 |
| `band_read_diag` | `FormalRV/QParamSpec/Basis/ReadoutEvent.lean` | 2 | all 2 copies claimed by formalrv-0e |
| `band_read_outer` | `FormalRV/QParamSpec/Basis/ReadoutEvent.lean` | 2 | all 2 copies claimed by formalrv-0e |
| `band_read_pairs` | `FormalRV/QParamSpec/Basis/ReadoutEvent.lean` | 2 | all 2 copies claimed by formalrv-0e |
| `lookupVar_withVar_ne` | `FormalRV/QParamSpec/ExprLemmas.lean` | 1 |  |
| `projector_one` | `FormalRV/QParamSpec/Hoare/RecordMeasurement.lean` | 1 |  |
| `resetAt_outerOf` | `FormalRV/QParamSpec/Hoare/ResetFrame.lean` | 2 | all 2 copies claimed by formalrv-0e |
| `lower_unrollAsc_eq` | `FormalRV/QParamSpec/LoweringDomain.lean (proposed, beside lower_unrollAsc at line 448; core build)` | 2 |  |
| `lower_seq_ops_left` | `FormalRV/QParamSpec/LoweringDomain.lean (proposed, next to lower_seq and def comOps)` | 2 |  |
| `lower_seq_ops_right` | `FormalRV/QParamSpec/LoweringDomain.lean (proposed, next to lower_seq and def comOps)` | 2 |  |
| `setAt_ne` | `FormalRV/QParamSpec/QParamAst.lean (proposed, next to def setAt at line 52)` | 2 |  |
| `dj_qWidth_is_the_declaration` | `FormalRV/QParamSpec/QParamBinding.lean` | 1 |  |
| `toI_intCast` | `FormalRV/QParamSpec/QParamEval.lean` | 1 | FormalRV/Audit/Gidney2025/Semantic/Lookup/LookupPPValue.lean (formalrv-0e) |
| `aff_value` | `FormalRV/QParamSpec/QParamExpr.lean` | 2 | FormalRV/Audit/CainXu2026/Semantic/FullState/Qcla/Leaves.lean (formalrv-8e) |
| `evalF_div_any` | `FormalRV/QParamSpec/QParamExpr.lean` | 2 | all 2 copies claimed by formalrv-0e |
| `evalF_iteCmp_any` | `FormalRV/QParamSpec/QParamExpr.lean` | 2 | FormalRV/Audit/Gidney2025/Resource/Logical/Gadgets/OnePrime.lean (formalrv-0e) |
| `toN_of_natCast` | `FormalRV/QParamSpec/QParamExpr.lean` | 2 | FormalRV/Audit/CainXu2026/Resource/Logical/Gadgets/Program.lean (formalrv-8e); FormalRV/Audit/Gidney2025/Resource/Logica |
| `twice_value` | `FormalRV/QParamSpec/QParamExpr.lean` | 3 | FormalRV/Audit/CainXu2026/Semantic/Compilation/PrintedSpec.lean (formalrv-8e,formalrv-46); FormalRV/Audit/Gidney2025/Sem |
| `toVec_sumBasis` | `FormalRV/QParamSpec/QParamMeaning.lean (proposed, next to denote_singleton_of_isBasis)` | 2 |  |
| `bindPure` | `FormalRV/QParamSpec/QParamMeaning.lean (proposed, with toVec_sumBasis)` | 2 |  |
| `classical_injective` | `FormalRV/QParamSpecSys/CompositionalSSA.lean` | 1 |  |
| `quantum_injective` | `FormalRV/QParamSpecSys/CompositionalSSA.lean` | 1 |  |
| `left_only` | `FormalRV/QParamSpecSys/LifetimeInterleaving.lean` | 2 |  |
| `right_only` | `FormalRV/QParamSpecSys/LifetimeInterleaving.lean` | 2 |  |
| `site_count` | `FormalRV/QParamSpecSys/ResourceTransportServices.lean` | 1 |  |
| `drop_reifies` | `FormalRV/QParamSpecSys/SystemInstrumentPaths.lean (proposed, next to inductive Reifies, reifies_append and reifies_map)` | 2 |  |
| `tcount_reverse` | `FormalRV/Shor/GidneyInPlace/Gate/Def/GateReversible.lean` | 1 |  |
| `star_sqrt2_half` | `FormalRV/Shor/MeasuredANDUncompute.lean` | 1 |  |
| `costScaleSucc` | `FormalRV/Shor/Program/CostSym.lean` | 2 |  |
| `cost_scale_succ` | `FormalRV/Shor/Program/CostSym.lean` | 3 |  |
| `cif_toBaseCom` | `FormalRV/Shor/ProgramAdapters/Semantics/BaseCom/CircBaseComBridge.lean` | 1 |  |
| `foldl_congr_mem` | `FormalRV/Shor/ProgramAdapters/Semantics/Core/CircGround.lean` | 1 | FormalRV/Descent/Passes/GroundSource.lean (formalrv-46) |
| `hasCall_false_of_noCall` | `FormalRV/Shor/ProgramAdapters/Semantics/Core/CircGround.lean` | 1 | FormalRV/Descent/CallInv.lean (formalrv-46) |
| `superOf_congr_amp` | `FormalRV/Shor/ProgramAdapters/Semantics/Pair/CircPairRail.lean` | 3 | FormalRV/Audit/Gidney2025/Semantic/Arithmetic/Adders/HoareConstAddConsume.lean (formalrv-0e); FormalRV/Audit/Gidney2025/ |
| `superOf_congr_lab` | `FormalRV/Shor/ProgramAdapters/Semantics/Pair/CircPairRail.lean` | 2 | all 2 copies claimed by formalrv-0e |
| `superOf_map` | `FormalRV/Shor/ProgramAdapters/Semantics/Pair/CircPairRail.lean` | 4 | all 4 copies claimed by formalrv-0e |
| `superOf_pairs` | `FormalRV/Shor/ProgramAdapters/Semantics/Pair/CircPairRail.lean` | 3 | FormalRV/Audit/Gidney2025/Semantic/Loops/Loop3/A2/Composition/HoareLoop3StepWhole.lean (formalrv-0e); FormalRV/Audit/Gid |
| `superOf_product` | `FormalRV/Shor/ProgramAdapters/Semantics/Pair/CircPairRail.lean` | 2 | all 2 copies claimed by formalrv-0e |
| `superOf_congr` | `FormalRV/Shor/ProgramAdapters/Semantics/Pair/CircPairRail.lean (add the F-congruence and the α-congruence beside superOf)` | 4 | FormalRV/Audit/Gidney2025/Semantic/Arithmetic/Adders/HoareCascadeContract.lean (formalrv-0e); FormalRV/Audit/Gidney2025/ |
| `pure_ne_zero` | `FormalRV/Shor/ProgramAdapters/Semantics/Pair/CircPairRail.lean (outerOf_self_ne_zero, existing, line 103)` | 2 |  |
| `pure_flip_ne` | `FormalRV/Shor/ProgramAdapters/Semantics/Pair/CircPairRail.lean (proposed, beside outerOf_self_ne_zero)` | 2 |  |
| `pure_diag_one` | `FormalRV/Shor/ProgramAdapters/Semantics/Pair/CircPairRail.lean (proposed, beside outerOf_self_ne_zero, stated over outerOf dim f f)` | 2 |  |
| `flatMap_singleton` | `Lean core List.map_eq_flatMap (use .symm); no repo copy needed` | 2 |  |
| `bodyCom_pure` | `LookupD1Run.lean general-n version, moved to a new shared Lookup helper (e.g. FormalRV/Examples/Lookup/RunCommon.lean)` | 1 |  |
| `recC5` | `LookupD1Run.lean general-n version, moved to a new shared Lookup helper (e.g. FormalRV/Examples/Lookup/RunCommon.lean)` | 1 |  |
| `bodyM_basis` | `LookupD1Run.lean's general-n bodyM/bodyCom/blockCom and lemmas, moved to a new shared Lookup helper module (e.g. FormalRV/Examples/Lookup/RunCommon.lean) that both Run files import` | 1 |  |
| `foldl_congr_fn` | `Mathlib List.foldl_ext (no repo copy needed)` | 3 |  |

## Status (2026-10-05)

- Consolidated: 20 groups whose kept copy already sat in an importable module (`dc49327a`) and 47 groups whose lemma first had to move into its home module (`59e583a3`). Every edited file and its direct importers in a build target were compiled before the commit.
- Left to their owners: the groups in the table above with a claimed copy. Each owner deletes its copy and imports the kept one.
- Not consolidated, with the reason:

  - `proj0_mul_σz`: Already done: the QuarterRotEncapsulation copy is gone and MatrixFoundations holds the lemma.
  - `decodeReg_lt_two_pow`: The claimed, untracked CainXu file Audit/CainXu2026/Semantic/ModExp/HoareStraddledModExp.lean (formalrv-8e) cites BabbushQROM.decodeReg_lt_two_pow by its qualified name. Removing the Babbush copy would break it, and that file cannot be edited.
  - `decodeReg_testBit`: Its proof needs decodeReg_lt_two_pow, which stays in BabbushQROM and WindowedCircuit (see above). The move cannot be done cleanly without that one.
  - `forgetRest_zero`: The claimed file Audit/Gidney2025/Semantic/Composition/TopCross.lean cites GEWordContract.forgetRest_zero, so the WordContract copy cannot be removed. ListDriver does not import WordContract.
  - `mem_restWires`: ForgetBasis already has a forward mem_restWires in BasisForget. An iff under the same name would be ambiguous in files that open both namespaces, including the claimed Gidney2025 HoareConstAddCoherent. The name mem_restWires_iff is already used by the claimed Gidney2025 QftFramedParse.lean.
  - `uc_eval_X_eq`: The claimed Gidney2025 HoareLoop1Contract.lean opens ListDriver (… uc_eval_X_eq) by name, and the claimed Descent/Passes/TraceNorm.lean (formalrv-46) cites MeasureResetCore.uc_eval_X_eq. Neither copy can be removed.
  - `sgn_xor`: Each copy is about its own file-local sgn definition, and sgn itself is defined three times. This needs a definition merge first, not a theorem dedup.
  - `sum_pairs`: There is no fitting existing general Finset module. The IQFTUniform copy sits behind Audit/Vanilla imports, and OddBinomial (a Grover example in no build target) should not import that. A new Core file would be needed.
  - `update_self (MeasAdder/State.lean copy)`: The claimed Gidney2025 files HoareCompareInverse and HoareCompareRelease cite FormalRV.Examples.MeasAdder.Spec.update_self, so that copy stays. Only the DictionaryLeg copy was removed.
  - `satisfiesKetStab_of_two_branches`: The two copies have different hypotheses (membership vs restWires = [w]). StabArm's proof depends on file-local forgetRest_blind_mem and resetAt_comm_X, and ListDriver derives its copy from its own list driver. Neither can move without other non-group lemmas.
  - `cEvalMeasPure1`: The proposed home DensitySem does not import UComUnitary (needed for proj_conjTranspose and pad_u_conjTranspose), and the proofs use the file-local outerOfMul. The SegCohD2Run copy is an n = 10 instance.
  - `cEvalMeasPure2`: Same as cEvalMeasPure1.
  - `hh_sq`: hh is a file-local def in each file, so the lemma is about different constants. A shared sqrt(2)/2 constant would have to be introduced first.
  - `hh_star`: Same as hh_sq.
  - `bodyM_basis`: About file-local bodyM defs (general n vs a separate n = 10 def). This needs a new shared Lookup module, and new files are disallowed when avoidable.
  - `bodyCom_pure`: Same as bodyM_basis.
  - `recC5`: Same as bodyM_basis.
  - `drop_reifies`: Cannot be verified in this environment. SystemInstrumentPaths needs SystemInstrumentTrace and 55 other modules that have no .olean, and GuardedNamedPorts/Resources fails at import (stale MachineContract.weight). The three edited files were restored with git checkout and their mirror links re-created.


## Unsure

- `piS_help`: Same constant piS (defined HoareUnloop3RoundMaps.lean:96, opened by Loop3CohTripRound) and same conclusion text, but the hidden section hypotheses differ: HoareLoop3CohTripRound has `variable (h : HoareLoop3Layout.Layout v) include h` and gets SwapT via swapT_of, while HoareUnloop3RoundMaps has `inc
- `piS_off`: Same reason as piS_help (differing included hypotheses: HoareLoop3Layout.Layout v vs SwapT v and HLay v).
- `piS_res`: Same reason as piS_help (differing included hypotheses: HoareLoop3Layout.Layout v vs SwapT v and HLay v).
- `conj_outer_product`: Not a duplicate; the name normaliser produced a false positive. MeasuredStageCoherence.lean declares conj_outer_product₂ for two vectors ψ₁ψ₂ᴴ, which generalises the one-vector MeasuredANDUncompute.conj_outer_product that the same file opens. An optional cleanup would derive the one-vector lemma as 
- `injQ_inv`: Not a duplicate; the name normaliser produced a false positive. ToffoliSource.lean:583 declares injQ_inv₂, the reverse product (true * false) of ToffoliAlgebra.injQ_inv (false * true), which ToffoliSource already uses by name. It is a distinct fact, derivable through Matrix.mul_eq_one_comm.
- `qm_inv`: Not a duplicate; the name normaliser produced a false positive. ToffoliSource.lean:576 declares qm_inv₂, the reverse-order product (true * false) of ToffoliAlgebra.qm_inv (false * true). It is a distinct fact, derivable through Matrix.mul_eq_one_comm.
- `smul_outer_product`: Not a duplicate; the name normaliser produced a false positive. MeasuredStageCoherence.lean:373 declares smul_outer_product₂ for two vectors u and v, which generalises MeasuredANDUncompute's one-vector lemma. Optionally the one-vector lemma could be derived as the case u = v.
- `sum_split`: The statements differ. Gidney's copy splits range(2^(a+b)) into nested sums; GE2021's says ∑ over A, then over B, of F(Y + A*y) equals the sum over range(A*B). Gidney's is the A=2^a, B=2^b case of GE2021's after Finset.sum_comm and pow_add. Both are general Finset facts kept in audit folders, so the
- `_note_scratch_collision`: This is a note about the run, not a duplicate group. The classifier reported writing dups/f.py, dups/names.txt, dups/stmts.txt and possibly dups/shard.json in the shared scratch dir before switching to dups/simnonex/. Sibling shards' files with those names may have been overwritten and may need rege
- `root_work`: Not a duplicated fact; the checker grouped it as SIMILAR only after normalisation. The objects are shared (Input.timing, program.env, ReadoutAssembly.rootOps, both files opening the same namespaces), but the statements differ: ReadoutLower.root_work is the lower bound 1023516000 ≤ work (active plus 
