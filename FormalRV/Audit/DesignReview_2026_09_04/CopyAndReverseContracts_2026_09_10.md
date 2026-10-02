# Copy and measured reverse contracts — 2026-09-10

This continuation works on the canonical `.prog` sources. It leaves compiler and
QPPM work to the separate task. **The final targeted check passed 3,855 Lean jobs, exit 0**, in
`reverse-sweep-final-check-4.log`. All 26 frozen proof/source inputs match; the checked
source inventory and parsed circuit-preservation comparisons pass.

## Closed in the first checked batch

`copy-reverse-check-6.log` passed 3,854 targeted Lean jobs, exit 0. The new
endpoints have clean dependency checks and no new trusted axioms.

| Source row | Proof owner | Scope |
| --- | --- | --- |
| CainXu `copyWindowTo` | `CainXu2026/HoareCopyWindow.lean` | Universal full-register basis-support Block; actual parsed CNOT loop; source requires supply all geometry |
| Gidney `gidneyMeasFirstRev` | `Gidney2025/HoareReverseSource.lean` | Universal local support Block with explicit fresh record |
| Gidney `gidneyMeasInteriorRev` | Same shared proof | Universal local support Block with explicit fresh record |
| Gidney `gidneyMeasLastRev` | Same shared proof | Universal local support Block with explicit fresh record |

`HoareReverseCallUse.step_contract` applies the first/interior contracts to the
actual `gidneyAddNoCarry` reverse-loop branches. It derives each child's guard
from the parent width and allocated record interval and selects the actual
per-iteration record `cb+j`. The data and record state still have to arrive in
the child's precondition; this theorem does not prove the complete parent
state invariant.

The first checked survey reported GE2021 33 reachable / 0 missing rows,
CainXu 50 / 22, and Gidney2025 50 / 10. Source presence, implementation proofs,
actual call applications, and complete parent handoffs are different counts.

## Complete reverse sweep

`Gidney2025/HoareReverseSweep.lean` proves the added `gidneyMeasReverse` row for
every admitted width, including `n=2`. Its source assumes the data word and the
entire zero record band `[cb, cb+n)`; its postcondition describes the data after
last-cell release, all descending interior releases, and first-cell release.
`parsed_all` derives width/layout from the actual guard and supplies the actual
source lowering. `minimal_admission` proves that `n=2, cb=6, dim=8` is admitted.

The implementation reuses `MxLC_maRev` and `maRev_lower_zero`, then applies the
same universal support adapter as the three cells. It does not assume a final
gadget-correctness theorem. Its dependency gate excludes the old prepared-only
`gidneyMeasReverse_correct`. `recursive_source_coverage` checks all four reverse
rows and the arities of every actual nested call. The whole-sweep implementation
uses the maintained loop semantics; this coverage check does not claim a parent
state proof composed from the new child source Blocks.

The **final checked inventory** is GE2021 **33 / 0**, CainXu **50 / 22**, and
Gidney2025 **50 / 9** (reachable gadgets / missing source rows). Thus this batch
adds and proves **five** source contracts: one CainXu copy and four Gidney reverse
contracts. The exact missing units are in `RecursiveContractCoverage.json`.

## Interface repairs and review findings

1. **Implicit clean records in prepared examples.** The older measured-adder
   examples initialize unspecified wires to zero. Their prepared-input proofs
   therefore cannot establish a caller-safe Block whose input omits the record.
   Each new reverse row explicitly assumes record zero and requires a disjoint,
   in-range record address. Its output omits the now-mixed record. The new
   endpoint dependency gate excludes the old prepared-only `*_correct` proofs;
   it reuses the maintained full mixture actions.
2. **Copy means XOR, including uncomputation.** `copyWindowTo` toggles the target
   with source bits; it does not overwrite arbitrary target bits. Its source
   function keeps the target's old value. Repeating the copy restores it.
3. **Definition transport must include guards.** The shared
   `QParamSpec/Hoare/DefinitionTransport.lean` now transports `SProp'.holds`
   under agreement and closure of every called definition, including calls
   in quantified bounds. Copy transport checks both source guards and state
   columns; no new evaluator is introduced.
4. **Basis support is not a coherent amplitude contract.** The existing Kraus
   support theorem extends the new contracts to arbitrary correlated spectator
   matrices. It does not determine relative phases between different values of
   the source data binder. Gidney's coherent outcome needs that stronger relation.
5. **Actual syntax and semantic equality differ.** The old measured-adder helper
   environment associates some sequential commands differently from the parsed
   paper source. The leaf bridge checks equality of the actual lowered channels.
   A raw syntax-equality claim at that point would be false.
6. **Imports obscured proof ownership.** The CainXu copy proof initially pulled
   in the entire GE preparation/readout interface. Its final imports use only
   maintained copy semantics, the shared range adapter, source bindings and
   definition transport.
7. **Avoid ambiguous helper names.** The reverse-cell fuel helper is called
   `elabDepth`, avoiding collision with the existing `QParam.depth`.
8. **Keep one support adapter.** The one-record and whole-band reverse contracts
   share the same `mixture_band_cells` argument. Existing channel semantics,
   record mixtures and positivity are reused; there is no second interpreter.

These are repository contract and proof-interface findings. They do not by
themselves establish an error in the published algorithms.

## Boundaries still open

- Gidney2025's full coherent outcome implementation, including its documented
  record/table selection, Fourier readout and final probability obligations.
- Complete recursive source coverage and implementation discharge.
- Complete higher caller state handoffs and coherent consumption of the new
  support rows. A lowering equality or a passed guard is not a state handoff.
- The full `Audit.Hoare` aggregate has not been rerun for this continuation.

The canonical GE2021 and CainXu semantic endpoints were proved under their source
requirements in earlier checkpoints. This batch does not replace those results
with a claim of complete recursive use.
