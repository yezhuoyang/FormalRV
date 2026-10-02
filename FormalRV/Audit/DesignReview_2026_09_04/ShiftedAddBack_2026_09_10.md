# Shifted add-back and the third-loop arithmetic chain — 2026-09-10

The actual `gLoop3Step` subtraction, operand readout and shifted add-back
statements now compose to the add-back source row's exact `ensures` writer.
The previous checkpoint proved only the next call's input. This continuation
proves its execution through the child source contracts and consumes that
implementation at the actual parsed call.

The `.prog` sources, circuit bodies, numerical definitions and resource rows
are unchanged. No `.qppm` or compiler file was edited. The whole `gLoop3Step`,
outer-loop invariant, complete recursive coverage/use and Gidney2025 coherent
outcome remain open. This is a support proof at fixed operand binders; it
does not establish relative phases between different operands.

## Proof path

The endpoint is
[`HoareLoop3Arithmetic.parsed_triple`](../Gidney2025/Semantic/Loops/Loop3/State/HoareLoop3Arithmetic.lean).
It extracts statements 4, 5 and 6 from the parsed `gLoop3Step`, proves their
lowering for arbitrary array environments, derives the layout from the actual
parent `requires`, and composes the following chain with `Triple.seq`:

| Stage | Contract consumed | Established state needed next |
| --- | --- | --- |
| Shifted subtraction | `gidneyModAddSub`, including its placed `gidneyAddNoCarry` child | Sum retained on target; operand retained for readout; carry cleared |
| Operand readout | `mxDescending` | Operand reset; target sum and carry retained; next flag/scratch/persistent record still fresh |
| Shifted add-back | Exact `gidneyModAddBackRec` assumes/ensures | Correct conditional correction of the sum; flag, operand and carry cleared |

For `sum = (a+b) % 2^(ell+1)`, the target output is the source expression
interpreting `(sum + bit(sum,ell)*modulus) % 2^(ell+1)`. This describes the
executed arithmetic. Relating the preceding lookup's encoded operand to the
intended modular multiplication is a separate outer-caller obligation.

The segment input still names both operands and all fresh workspace/records.
The preceding copy/lookup prefix must establish it. The theorem does not
infer initialization from a numerical guard or assume that the complete
parent precondition has already reached this intermediate state.

## Shared implementation owners

- [`HoarePrepPlacement`](../Gidney2025/Semantic/Preparation/HoarePrepPlacement.lean) transports the
  existing preparation source contracts through `applyNat_shiftGate_at`.
  It uses the maintained pure-state/cell-support conversion and
  `CellStep.ofMeet`; it introduces no new quantum semantics. Both constant
  and masked preparation contracts, plus their frames, can be placed.
- [`HoareConditionalAddPlacement`](../Gidney2025/Semantic/Arithmetic/Modular/HoareConditionalAddPlacement.lean)
  composes placed preparation, the measured-adder source contract and
  unpreparation. The existing XOR and modular arithmetic lemmas supply the
  two handoffs. It does not assume a whole conditional-adder implementation.
- [`HoareConditionalAddSourcePlacement`](../Gidney2025/Semantic/Arithmetic/Modular/HoareConditionalAddSourcePlacement.lean)
  decodes the actual source writers once, proves their placed contract and
  provides the caller interface. Its frame preserves later physical records.
- [`HoareModAddBackPlacement`](../Gidney2025/Semantic/Arithmetic/Modular/HoareModAddBackPlacement.lean)
  composes the existing CNOT copy and flag-release contracts with that placed
  conditional source contract. The persistent record survives all three
  conditional-adder stages and is then consumed by release.
- The earlier
  [`HoareLoop3AddBackHandoff`](../Gidney2025/Semantic/Loops/Loop3/Composition/HoareLoop3AddBackHandoff.lean)
  now shares the new guard and source-placement proofs, and its derived
  layout is shared with the three-statement endpoint. Its existing theorem
  signatures are retained. This removes 25 lines from the prior module.

Dependency gates require the source contracts and sequencing rules and reject
dependence on the monolithic `MxLC_condAddPNCAt` implementation. The old
standalone source contracts remain available and checked.

## Interface defects repaired

1. **Shifted contract use was missing.** The standalone add-back implementation
   at offset zero did not close the call under `shift(helpBase)`. The new
   placed source contract is now consumed by that actual caller segment.
2. **Array environments were unnecessarily fixed to empty.** Six existing
   shifted lowering lemmas in `Semantic/PrepGadgets.lean` and
   `Semantic/ConstAdders.lean` now accept arbitrary arrays. Their old calls
   retain `[]` as the default. This lets the arithmetic lowering coexist
   with the real `Tanf` lookup environment without replacing that environment.
3. **Quantum and record coordinates require different treatment.** The
   add-back flag shifts along with the helper rails; the scratch band and
   persistent record stay absolute. Full source-writer equalities check this
   distinction, including the singleton persistent record.
4. **Copied placement proofs were diverging.** The preceding handoff had its
   own guard and writer-placement proofs. Those now use the same owners as
   the implementation they feed. Conditional source-writer decoding is also
   shared between the source contract and caller adapter.
5. **The placed conditional interface has an explicit supported layout.**
   It requires the shifted flag before scratch. This follows from the
   actual add-back parent guard. It is not presented as a proof for every
   possible placement admitted by the more general standalone row.

Initial checks caught list-normalization omissions, a costly implicit
assertion inference, and two parsing/rewrite issues. Explicit cell lists and
the existing placement equality resolved these; the final targeted check
passes without placeholder proofs or new axioms.

## Remaining work

1. Complete the `gLoop3Step` source Block: the two initial copies and lookup
   must supply the proved arithmetic input and preserve the rest of the
   source frame; then compose the two final copies and derive the entire
   parent `ensures`.
2. Repair and prove the outer `gLoop3` interface and invariant. The recorded
   initialization, table-agreement and final-window bounds/padding defects
   remain; see the [earlier arithmetic report](Loop3ArithmeticHandoff_2026_09_10.md).
3. Carry coherent phase/record correlations through these operations and
   their reverse corrections. A fixed-binder support proof cannot supply
   the coherent prime/tail and final success theorem by itself.
4. Complete recursive source coverage and actual contract use for both
   papers. Source presence remains CainXu **50 reachable / 22 missing**,
   Gidney2025 **50 / 5**, GE2021 **33 / 0**. No missing source row or new
   standalone gadget implementation is counted here. The progress is placed
   implementation discharge and an additional executed caller edge.

## Validation

The final targeted check, `shifted-loop3-arithmetic-check-3.log`, passes
**3,946 jobs**. It includes all five new proof modules and the refactored
handoff, with the clean-proof and dependency gates enabled.

The final `Audit.Hoare` aggregate passes **4,538 jobs**, exit 0, in
`shifted-addback-aggregate-check-1.log`. All 53 selected frozen inputs match.
The result is recorded in `shifted-addback-validation-status.json`
and `shiftedAddBack` in [FullChainValidation.json](FullChainValidation.json).
The selected validation snapshot contains 53 proof/source inputs. All five
canonical source hashes match the preceding freshly elaborated checkpoint;
the existing checked source inventory therefore remains applicable.

`shifted-addback-interface-preservation.json` checks that all 13 preceding
handoff theorem signatures are unchanged and that edits to the two shared
semantic modules are confined to the six intended lowering lemmas. Their
empty-array defaults are retained. The scoped whitespace check also passes.
