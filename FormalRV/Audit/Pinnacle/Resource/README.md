# Pinnacle: resource audit milestone

**Full-stack implementation milestone completion: 37.5% (3/8), as of
18 October 2026; change: 0 percentage points.** See the [shared completion rubric and remaining milestones](Reports/Validation.md#completion-percentage).
This is the overall audit status, not this component's proof coverage or a time estimate.

[Paper guide](../README.md) · [Current validation](Reports/Validation.md) · [Initial equation report](Reports/FirstMilestone.md)

The complete authored serial source compiles through the existing OCaml logical
and QEC compilers. The installed logical stage remains the four-T Jones
implementation; experimental architecture variants stay in scratch until their
paper obligations are discharged. No new language syntax has been added.

The installed-source single-family baseline has **942 native measurement sites**
and **889 residual serial merges**, 54 gadgets and 53,966,266 output bytes.
These are static body counts, including one count per dispatch rather than
its fourteen arms. Parser readback and the shared surgery admission pass;
580 layout obligations, source-contract projection gaps and full-paper
System/VM admission remain open. The banked retry completes with exit 1 after 2314.233 seconds: the reachable
Jones helper cannot assign `jB` to one family. It emits no banked QEC. Exact
receipts are recorded in [Validation.md](Reports/Validation.md) and
[DirectCompiler.log](Reports/DirectCompiler.log).

A new opt-in `prepare_mapped_qppm --jones --pbc` path reuses the existing signed
Clifford-frame transport, external CCZ protocol and scoped synthesis policy.
It generates the complete authored source in 67.796 seconds: four exact Jones
calls are externalized, and two symbolic rotations use ordered synthesis
words on private ancillas. The resulting logical stage is 6,604,678 bytes.
It still contains 850 Q-only and three additional mixed Q/Anc quarter
capsules; eight emitted bodies still reference the original Jones helper.
These inventories cover emitted bodies, not executed gates. The original
synthesis/truncation error budget remains an obligation; primitive expansion
is not an exact-rotation certificate. This is partial PBC implementation,
not full Clifford elimination, packing or an admitted physical schedule.

That complete PBC variant also passes standard QEC generation and surgery
admission: **53 gadgets, 84,154,159 bytes**, in 308.958 seconds plus 14.083
seconds for admission. It has 1,089 static native sites, 1,034 serial merges
and 588 layout obligations. This uses one data family and remains in scratch;
its changed body inventory cannot be compared as executed resource coverage
with the installed-source baseline. Full System and resource-VM admission
remain open.

Two actual source helpers have complete compiler-to-VM component results:

| Actual helper | Explicit fixture | VM upper bounds |
|---|---|---|
| `mzDescending` | Full symbolic readout loop, all fourteen GB254 residues; test machine, `maintenance none` | 819 qubits; 8,841,400 ns |
| `cxCascade` | Two-trip, two-block caller; three sparse singleton readouts, three serial joint measurements; test `factory_y`, `maintenance none` | 1,073 qubits; 8,508,500 ns |

Both independent VM runs require contracts and validate resources, with zero
record/routing diagnostics. Their callers and machine services are explicit
regression fixtures, not published paper settings. The
[validation record](Reports/Validation.md) preserves the contracts, hashes,
remaining commutation obligation and exact scope. The paper's shared engine,
maintained memory and complete machine services remain separate requirements.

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
| Standard full-source QPPM→QEC compilation | Installed-source single-family baseline: extended GB254 catalog, 54 gadgets and 53,966,266 bytes; parser readback and surgery admission pass. 942 native sites, 889 serial merges and 580 layout obligations remain. Banked and PBC variant outcomes are recorded separately in the validation report |
| Program contract and rotation synthesis | 59 readable entry clauses; semantic `dim` bound to parsed QPPM `q+c`. Existing synthesis policy supplies five System-consumed items for two requests over one axis, depths 1–32; deeper words are empty. Rich-contract projection gaps and full approximation obligations remain explicit |
| Serial arithmetic, compact measured lookup and Jones helper | Expressed with existing source and logical syntax |
| Actual GB code families and sparse measurement | All five code families and 28 GB254 single X/Z providers use existing declarations. Actual Z0 reaches standard QPPM/QEC/System compilation with 283 extraction rows and physical recovery; fixture machine only |
| In-block Y reset, Pauli frames and complete Jones helper | Existing physical instructions lower one grounded actual helper call through C4 routing and P5 allocation, under explicit codespace, placement, ideal-decoder and four preloaded-T input conditions; no engine or paper timing result |
| Logical operands and record destinations | Explicit Q/Anc placements and symbolic C/M destinations can be preserved; full architecture placement, selected operands and transport remain integration work |
| Complete symbolic data-readout loop | The actual program call to `mzDescending` retains its loop, symbolic block addresses, C records and outcome-conditioned reset. All 14 GB254 logical residues have C2-checked templates (3,962 rows), and every arm passes C4/P5 under an explicit caller layout contract |
| Private logical-ancilla readouts | The unchanged `cxCascade` retains its symbolic loop and corrections. Three singleton sites share one 283-row sparse extraction unit; three joint sites stay canonical. Standard System and independent VM pass under the explicit diagnostic caller, fixture Y service and no background maintenance |
| Shared engine and maintained memory | The detached encoded-state factory interface does not describe resident states inside a shared GB block; a service/ownership interface remains to be resolved |
| Timing model | A deterministic VM bound does not certify expected time under stochastic rejection/retry |
| Paper resource result | No paper-faithful QEC/System listing or resource-VM verdict; the complete diagnostic QEC does not establish the paper's architecture or timing |

The [source-linked QEC receipt](QEC/LogicalPaulis.json) inventories the complete
installed logical stage and identifies the remaining integration requirements.
Its static site counts are not executed gate counts or physical coverage. These
findings test both implementation support and the adequacy of the layer interfaces;
they do not yet establish that the complete paper fits the current language stack.
No syntax extension has been introduced.
