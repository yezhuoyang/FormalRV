# Pinnacle: resource audit milestone

[Paper guide](../README.md) · [Current validation](Reports/Validation.md) · [Initial equation report](Reports/FirstMilestone.md)

The standard OCaml compiler lowers the complete installed Pinnacle QPPM
source in a single family with its entry contract and rotation-synthesis items, using the actual
`PinnacleGB254 [[254,14,16]]` declarations. The 40,947,470-byte QEC output
contains 54 gadgets: the original 48, one entry wrapper and five rotation
items. Parser readback succeeds and the process exits 0. The [direct compiler
receipt](Reports/DirectCompiler.log) records the invocation and outcome.
This uses the existing `--requires --entry-contract --opt synth-rotations`
path and the declarations-only code catalog, without changing the source.

The latest complete-source attempt at `53467af1` uses the source-grounded
[memory/processing layout](Inputs/README.md), public `w1=7`, the same entry and
synthesis options, and `--opt clone-by-value`. It reaches 91 gadgets but exits
1 after 1266.9051819 seconds without QEC. The selected-register address in
`pnLoop1` remains unresolved in its actual source context, even though the
focused arithmetic/layout regression passes with explicit hypotheses.
The earlier single-family output remains a generic diagnostic.

The approved shared compiler integration now supports exact GB254 single X/Z
sparse providers using existing syntax. All 28 providers round-trip, and actual
Z0 compiles from QPPM through admitted QEC to System with all 283 extraction
rows and physical recovery. The existing OCaml harness uses its labeled
fixture machine. This establishes the production component path; complete
source coverage, engine sharing, paper services and VM admission remain open.
See the [System guide](System/README.md) for scope and decoder requirements.

The wrapper carries 59 readable program clauses. It binds semantic `dim` to
`pnTop + (pnTop + pnRecords)`, the parsed QPPM `q+c` logical contract width;
this is not physical qubit capacity, and original gadget dimension scopes
remain unchanged. Two rotation requests over one axis use five item gadgets
from the existing certified Clifford+T word policy at depths 1–32; deeper
requests have empty words under that policy. The System walker consumes these
items. The `ppmrot` requests remain in QEC, so this is not a claim that rotations
have disappeared or that the full algorithm's approximation bound is proved.

The output remains a diagnostic in
`compiler/_scratch/audit-continuation-20261017/PinnacleEntrySynth254.qec`.
It uses generic `canonical_product` merges with `distance=unclaimed`, retains
580 layout obligations and two `ppmrot` sites, and does not implement the
paper's sparse measurement protocol or shared engine. Requirements outside
the QEC precondition language remain explicit projection gaps. The full
architecture, machine inputs and complete source-contract transport remain
open. This is full-source compiler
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
| Standard full-source QPPM→QEC compilation | Actual GB254 catalog, 54 gadgets (48 original, one entry, five rotation items) and 40,947,470 output bytes; parser readback and process exit 0. Diagnostic generic canonical-protocol QEC remains in scratch with 580 layout obligations and two retained rotation requests |
| Program contract and rotation synthesis | 59 readable entry clauses; semantic `dim` bound to parsed QPPM `q+c`. Existing synthesis policy supplies five System-consumed items for two requests over one axis, depths 1–32; deeper words are empty. Rich-contract projection gaps and full approximation obligations remain explicit |
| Serial arithmetic, compact measured lookup and Jones helper | Expressed with existing source and logical syntax |
| Actual GB code families and sparse measurement | All five code families and 28 GB254 single X/Z providers use existing declarations. Actual Z0 reaches standard QPPM/QEC/System compilation with 283 extraction rows and physical recovery; fixture machine only |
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
