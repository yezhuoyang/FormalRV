# Pinnacle: resource audit milestone

[Paper guide](../README.md) · [Current validation](Reports/Validation.md) · [Initial equation report](Reports/FirstMilestone.md)

The standard OCaml compiler now lowers the complete installed Pinnacle QPPM
source using the actual `PinnacleGB254 [[254,14,16]]` declarations. All 48
gadgets are present in the generated 40,860,916-byte QEC output; parser
readback succeeds and the process exits 0. The [direct compiler
receipt](Reports/DirectCompiler.log) records the invocation and outcome.
The catalog importer now accepts declarations-only code catalogs through the
existing parser, without inserting a workload or changing the source.

The output remains a diagnostic in
`compiler/_scratch/audit-continuation-20261017/PinnacleProduction254.qec`.
It uses generic `canonical_product` merges with `distance=unclaimed`, retains
580 layout obligations and two `ppmrot` sites, and does not implement the
paper's sparse measurement protocol or shared engine. Gadget requirements are
carried where readable; the optional whole-program contract wrapper still
refuses the proof-level ambient `dim`. The full architecture, machine inputs
and source-contract transport remain open. This is full-source compiler
coverage, not a paper-faithful QEC/System listing or a resource-VM result.

The OCaml implementation in [pinnacle.ml](../../../../compiler/analysis/system_sensitivity/pinnacle.ml) replays the resource equations in Sections V–VI of Pinnacle v2. The generated [AuthorModel.json](Reports/AuthorModel.json) records all parameters and assumptions, a fixed-parameter parallelism sweep, two integer-prime-count conventions, and a serial-only search over the published algorithmic ranges.

The [finite GB code catalog](Inputs/README.md) represents all five actual Table I codes with the existing code declarations and checker, including complete logical pairing. The sparse cyclic seed and measurement-gadget implementation now checks the actual families, gauge checks and explicit augmentation witnesses. These finite checks establish neither code distance nor fault-tolerant extraction, decoding or the complete logical-to-physical program.

The [QEC component receipt](QEC/README.md) also records complete ideal measurement
units: repeated physical extraction, explicit decoder inputs, returned parity,
split readout and codespace/logical recovery. They pass the existing physical
check-circuit verifier and scheduling with an explicitly labeled test machine.
They have not been composed with the authored serial source into the paper's
full hardware execution. The equation witnesses below are separate from that
source family and must not be presented as its measured resource use.

At a 1-us code cycle it finds a 93,600-qubit, 28.71-day serial witness for physical error 1e-3, and a 52,659-qubit, 15.29-day serial witness for physical error 1e-4. These are **conditional equation results**, not admitted schedules or proof of the paper's global optimum. The paper's rounded 94-kqubit and 53-kqubit month entries are consistent with them.

From `compiler/`, with the repository's OCaml 5 / Dune environment:

```text
dune exec analysis/system_sensitivity/pinnacle_cases.bc
dune exec analysis/system_sensitivity/export_pinnacle.exe -- ../FormalRV/Audit/Pinnacle/Resource/Reports/AuthorModel.json
```

The checks cover the five published processing-block sizes, distinct processing/engine code distances, factory cycle duration, ten subroutine rows, memory-sharing and batch boundaries, prime-count rounding, stable small-error evaluation, invalid-input rejection and a published equation discrepancy. See the [system obligations](System/README.md) and [hardware ledger](Inputs/Hardware/README.md) for the remaining connections. There is no full-program VM verdict in this branch.

## Language and full-stack execution

| Boundary exercised by the actual source | Finding |
|---|---|
| Standard full-source QPPM→QEC compilation | Actual GB254 catalog, all 48 gadgets and 40,860,916 output bytes; parser readback and process exit 0. Diagnostic generic canonical-protocol QEC remains in scratch with 580 layout obligations and two rotations |
| Serial arithmetic, compact measured lookup and Jones helper | Expressed with existing source and logical syntax |
| Actual GB code families and ideal Pauli measurement | Existing code declarations and physical instructions suffice for checked components |
| In-block Y reset, Pauli frames and complete Jones helper | Existing physical instructions lower one grounded actual helper call through C4 routing and P5 allocation, under explicit codespace, placement, ideal-decoder and four preloaded-T input conditions; no engine or paper timing result |
| Logical operands and record destinations | Explicit Q/Anc placements and symbolic C/M destinations can be preserved; full architecture placement, selected operands and transport remain integration work |
| Complete symbolic data-readout loop | The actual program call to `mzDescending` retains its loop, symbolic block addresses, C records and outcome-conditioned reset. All 14 GB254 logical residues have C2-checked templates (3,962 rows), and every arm passes C4/P5 under an explicit caller layout contract |
| Shared engine and maintained memory | The detached encoded-state factory interface does not describe resident states inside a shared GB block; a service/ownership interface remains to be resolved |
| Timing model | A deterministic VM bound does not certify expected time under stochastic rejection/retry |
| Paper resource result | No paper-faithful QEC/System listing or resource-VM verdict; the complete diagnostic QEC does not establish the paper's architecture or timing |

The [source-linked QEC receipt](QEC/LogicalPaulis.json) inventories the complete
installed logical stage and identifies the remaining integration requirements.
Its static site counts are not executed gate counts or physical coverage. These
findings test both implementation support and the adequacy of the layer interfaces;
they do not yet establish that the complete paper fits the current language stack.
No syntax extension has been introduced.
