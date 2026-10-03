# Gidney2025: Readout/Graph

<!-- gidney-addback-mixed-20260926 -->
September 26: the checked add-back extension handles mixed readout labels,
reusing shared polarization, mixture and label-admission proofs. The actual
lookup/subtraction/readout/add-back sequence is composed, including both record sums.
Enclosing parent input admission and the whole reverse-step assertion remain open.
Validation: aggregate build, source bindings and fresh census passed. No new whole specification is counted.
<!-- /gidney-addback-mixed-20260926 -->

<!-- gidney-mixed-input-20260925 -->
September 26: the actual two copies, lookup, subtraction and first readout
compose through parsed assertions on the mixed state. Seven new helpers
reuse existing Hoare rules; three proofs were generalized in place. Four
additional lookup-locality bypass/dependent declarations were removed.
Parent admission and the final >=1/8 outcome remain open.
Validation: aggregate source validation and fresh implementation census passed. See the current gap map for scope.
<!-- /gidney-mixed-input-20260925 -->

September 25 continuation: the actual mixed subtraction/readout handoff and
supported-matrix subtraction consumer reuse parsed assertions and shared proofs.
The 21 new helper theorems pass 59 focused checks. Review removed 100 callee-body
bypasses and dependent claims, with no authored specification removed. Whole
parent composition and the final at-least-1/8 outcome remain open. Last verified
Gidney lower bound:19/52; new whole specifications claimed:0.

Current aggregate validation is blocked by another paper's source changes and
build errors. The component build includes every changed Lean module and excludes
two untouched modules with those failing external dependencies. See the latest
semantic gap map for exact scope, evidence and pending census; do not infer a
whole-paper result from the older entries below.

[Back to semantic index](../../README.md)

File placement identifies the subject; it does not assert that every obligation is closed.

- [HoareReadoutGraphAssertions](HoareReadoutGraphAssertions.lean)
- [HoareReadoutGraphBasis](HoareReadoutGraphBasis.lean)
- [HoareReadoutGraphCaller](HoareReadoutGraphCaller.lean)
- [HoareReadoutGraphCells](HoareReadoutGraphCells.lean)
- [HoareReadoutGraphChannel](HoareReadoutGraphChannel.lean)
- [HoareReadoutGraphConsume](HoareReadoutGraphConsume.lean)
- [HoareReadoutGraphDensity](HoareReadoutGraphDensity.lean)
- [HoareReadoutGraphFamily](HoareReadoutGraphFamily.lean)
- [HoareReadoutGraphInsertion](HoareReadoutGraphInsertion.lean)
- [HoareReadoutGraphLabels](HoareReadoutGraphLabels.lean)
- [HoareReadoutGraphLegacy](HoareReadoutGraphLegacy.lean)
- [HoareReadoutGraphMask](HoareReadoutGraphMask.lean)
- [HoareReadoutGraphOutcomeConsume](HoareReadoutGraphOutcomeConsume.lean)
- [HoareReadoutGraphPhase](HoareReadoutGraphPhase.lean)
- [HoareReadoutGraphReindex](HoareReadoutGraphReindex.lean)
- [HoareReadoutGraphSemantic](HoareReadoutGraphSemantic.lean)
- [HoareReadoutGraphSource](HoareReadoutGraphSource.lean)
- [HoareReadoutGraphSupport](HoareReadoutGraphSupport.lean)
- [HoareReadoutGraphSyntax](HoareReadoutGraphSyntax.lean)
- [HoareReadoutGraphTransport](HoareReadoutGraphTransport.lean)
- [HoareReadoutGraphValues](HoareReadoutGraphValues.lean)
