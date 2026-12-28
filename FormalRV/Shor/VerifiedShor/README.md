# Verified textbook Shor assembly

This subsystem supplies a concrete modular-multiplier family to the reusable order-finding theorem.

## A small example

The oracle obligation is $`|x\rangle\mapsto|a^{2^i}x\bmod N\rangle`$ for controlled iteration i, under the specified encoding and valid-input conditions. Satisfying it connects arithmetic to phase estimation.

Read the capstone hypotheses and transitive axiom gate. This textbook assembly does not automatically certify a differently optimized paper source or its physical schedule.

## Source map

Theorem hypotheses are stated in each file.

**Setting and the headline theorem**
- [RelaxedSetting.lean](RelaxedSetting.lean): the relaxed Shor setting and the verified-circuit sizing predicates.
- [ShorSettingCircuitSizing.lean](ShorSettingCircuitSizing.lean), [ShorSettingLemmas.lean](ShorSettingLemmas.lean),
  [CanonicalBitWidth.lean](CanonicalBitWidth.lean): the public setting, its projections and the canonical width.
- [RelaxedBasicSetting.lean](RelaxedBasicSetting.lean), [RelaxedQPEModMulImpl.lean](RelaxedQPEModMulImpl.lean),
  [RelaxedQPEInvFact.lean](RelaxedQPEInvFact.lean): QPE success and Shor correctness at the relaxed setting.
- [VerifiedShorTheorem.lean](VerifiedShorTheorem.lean): the verified SQIR Shor theorem.
- [ModExpWelded.lean](ModExpWelded.lean): success bound and resource count on one modular-exponentiation term.

**[ModMul/](ModMul/): the verified modular multiplier and its interfaces**
- [CircuitImpl.lean](ModMul/CircuitImpl.lean): the SQIR multiplier family implements `ModMulImpl`.
- [BitWidth.lean](ModMul/BitWidth.lean), [Gate.lean](ModMul/Gate.lean): the canonical register width, the gate
  `gateMCP` and its QPE family.
- [VerifiedFamily.lean](ModMul/VerifiedFamily.lean), [FamilyShorCorrect.lean](ModMul/FamilyShorCorrect.lean): the
  `VerifiedModMulFamily` interface and the Shor success bound for any family that implements it.
- [SqirCuccaroFamily.lean](ModMul/SqirCuccaroFamily.lean): the SQIR/Cuccaro instance of that interface.
- [ControlledModAddLayout.lean](ModMul/ControlledModAddLayout.lean),
  [MultiplierStepLayout.lean](ModMul/MultiplierStepLayout.lean),
  [McpAdapterLayout.lean](ModMul/McpAdapterLayout.lean): the three layout layers below the interface (controlled
  modular addition, multiplier step, MCP adapter), each proved for the SQIR/Cuccaro instance.

**[Windowed/](Windowed/): the windowed multiply-add**
- [Window2Gates.lean](Windowed/Window2Gates.lean), [Window2StateEq.lean](Windowed/Window2StateEq.lean),
  [Window2NoOps.lean](Windowed/Window2NoOps.lean), [Window2Spec.lean](Windowed/Window2Spec.lean): the toy window-2
  selected-add gates, their state equalities, the no-op cases and the spec.
- [SelectedAddFrames.lean](Windowed/SelectedAddFrames.lean): the multi-window selected add and the shifted-layout
  frame lemmas.
- [SwapLoader.lean](Windowed/SwapLoader.lean), [SwapLoaderApply.lean](Windowed/SwapLoaderApply.lean): the windowed
  SWAP loader, its apply theorem and its composition with the selected add.
