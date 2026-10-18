# Pinnacle system verification

**Full-stack implementation milestone completion: 37.5% (3/8), as of
18 October 2026.** See the [shared completion rubric and remaining milestones](../Reports/Validation.md#completion-percentage).
This is the overall audit status, not this component's proof coverage or a time estimate.

[Resource audit](../README.md) · [Hardware inputs](../Inputs/Hardware/README.md)

The complete actual `mzDescending` helper now passes the System checks with
fourteen GB254 residue protocols, using the shared OCaml compiler and the
existing fixture machine. The diagnostic preserves the parsed helper and its
symbolic loop, all source stores and measured resets. It has 3,962 checked
physical extraction rows, 42 proved decode-band readiness obligations and
101 proved allocation separations, with no C5 or C1 capacity residual. The
fixture schedule is 8,841,400 ns. Its diagnostic caller and fixture services
are specified in the [validation record](../Reports/Validation.md); this is
not the full paper's source or machine result.

The independent OCaml VM also accepts the complete helper diagnostic listing
with required contracts and full resource validation: **819 qubits** and
**8,841,400 ns** as upper bounds, with the fixture's explicit `maintenance none`.
Its record and routing diagnostics are zero. This is a full-stack component
result using the actual helper, not a whole-paper result.

The unchanged `cxCascade` helper also passes standard QPPM/QEC/System and the
independent resource VM at the diagnostic caller `cxCascade(2,1,0,1,14)` on
28 logical data wires. Its three private logical-ancilla X readouts use the
exact sparse X0 provider, sharing one checked 283-row extraction unit. Its
three joint measurements remain serial canonical merges, with the existing
source commutation side condition. The symbolic loop and all original
outcome-conditioned corrections are retained. The fixture upper bounds are
**1,073 qubits** and **8,508,500 ns**; record and routing diagnostics are zero.
This run uses the same fixture machine plus an explicit test-only `factory_y`
contract and `maintenance none`. It does not establish the paper's shared
engine, bank assignment or machine costs; exact assumptions and receipts are
in the [validation record](../Reports/Validation.md).

Native lowering now selects the checked graph protocol and reserves its full
syndrome/outcome/split-readout envelope before loop frames and call summaries.
Both lowerers use the existing source cells for kept outcomes, including
selected-Pauli and parity readers across calls. The graph's private physical,
syndrome and record fields use the existing relocation paths; source indices
remain absolute. This replaces late body rewriting and its private-record
overlap restriction. The actual helper's independent VM rerun passes with the
same bounds above. Complete finite residue dispatch still reuses existing
System `Cases`, with one maximum-width workspace. Unsupported operands and
incomplete catalogs remain explicit; no new language syntax is added.

The earlier standard compiler run lowers an actual GB254 declared Z0 sparse measurement
from QPPM through QEC to System, passing the existing C2/L3/C4/C6 checks. The
`pinnacle_code_cases.exe --providers` run passes in 3.39 seconds, including
roundtrip checks for all 28 declared single-X/Z providers. This exercises the
production compiler with an existing fixture machine; it does not supply the
paper's machine services or establish a full-program resource result. The full
paper still has no admitted `.sysprog` or resource VM verdict.

The current private-readout extension compiles the complete source with **942
native measurement sites**: 51 dispatched sites produce 714 residue arms and
891 fixed singleton sites use the existing exact providers. This includes the
65 sites previously handled by the top-level postpass; they are not additional
sites. Serial merges decrease from 1,715 to **889**. These are static body
counts, not executed RSA operations. Compilation and parser readback pass in
298.3449255 seconds and produce 53,966,266 bytes. The existing surgery admission
accepts all 54 gadgets and 56 declarations in 13.3931622 seconds. The
single-family assignment, 580 layout obligations, source predicate projection
gaps and missing full-paper System/VM result remain explicit. The generated
diagnostic stays in scratch.

The preceding complete-source run at `31f32476` passes with **51 native measurement
sites and 714 exact residue arms**, up from 8 sites and 112 arms at the previous
checkpoint. The existing top-level pass also retains 65 authored graph sites;
residual serial merge sites fall from 1,758 to **1,715**. These are static
lowered-body counts, not executed RSA operations. Standard compilation and
parser readback finish in 553.2501847 seconds, producing 54,752,123 bytes.
The shared surgery certificate accepts all 54 gadgets and 56 declarations in
8.9860848 seconds. The source still uses the single-family assignment and
retains 580 layout obligations, 48 gadgets carrying requirements, two symbolic
rotation requests and the known source-predicate projection gaps. The mixed
QEC stays in scratch; it is not a complete paper-faithful System/VM result.
The exact commands and fingerprints are in [DirectCompiler.log](../Reports/DirectCompiler.log).

The preceding complete-source run at `9b5ad387` succeeds: **eight native source
measurements become 112 exact residue arms**, alongside the existing 65 graph
sites. Serial merge sites fall from 1,766 to **1,758**. The standard compiler
emits 41,209,689 bytes in 535.8556171 seconds with parser readback and exit 0;
the shared surgery certificate accepts all 54 gadgets and 56 declarations.
These are static source/body counts, not execution counts. At that checkpoint, eight other units
retained widened serial bodies because private record reads could not be
proved separate from replaced outcome bands. Early provider selection replaces that postprocessing restriction; the
current complete-source coverage above records the resulting improvement. The complete source still
uses one code family, retains 580 layout obligations and has no full-program
System/VM admission. The successful helper VM result above has its own scope.

The complete-source compiler run at `3464e518` also succeeds with the new
catalog and `--opt merge-windows`: 65 exact sparse-provider sites across nine
helpers and 1,766 residual serial merge sites. The 41,022,075-byte QEC diagnostic
passes parser readback in 510.3209236 seconds. The shared surgery admission
checker also accepts all 54 gadgets and 56 declarations. This is static QEC coverage;
the actual readout helper and dedicated seed case were run through System. The complete
source retains generic measurements and uses one code family, with 580 layout
obligations. No full System/VM claim follows from this successful QEC run.

The current bank-layout run at `691ee675` completes family cloning, call-site
fact inference and final family placement. Exact call-site result reuse cuts
the first placement pass from 205.485 to 82.344 CPU seconds; subsequent fixed
point rounds report 0.000 CPU seconds at the profiler's resolution. Total
cloning is 240.594 CPU seconds, site facts 33.390 and final placement 72.719.
The remaining delay is after placement; the current markers do not distinguish
selection from resolve/allocation. The run was explicitly stopped after
924.2308484 wall seconds, without QEC. This is an incomplete bounded run,
not a compiler refusal, successful banked artifact or paper resource verdict.
No native graph selection was enabled for this separate layout diagnostic.
The successful 942-site single-family result and helper VM receipts retain
their separate scopes.

The affine-fact bank-layout retry used the source-grounded Memory/Processing
layout, public `w1=7`, entry/synthesis options and `--opt clone-by-value`.
It reached 91 source gadgets and family-aware lowering, then was stopped after
2716.7121179 seconds (45 minutes) without producing QEC. This is a deliberately
bounded execution attempt, not a compiler refusal or a successful banked result.
The exact selector now passes with all 76 source facts; complete banked
compilation remains unestablished, with compile time an open practical issue.
This run did not enable native graph selection; the successful 51-site
single-family result above is a separate run.

The following connections must be established before promoting a result:

| Connection | Required evidence |
|---|---|
| Algorithm to logical program | Compact processing workspace, residue-prime inputs and the paper's deferred phase handling; no substitution of an inflated Gidney layout |
| Logical program to GB measurements | Sparse seed-orbit decomposition, all gadget gauge checks, expansion edges and bridges for the selected physical code |
| Measurements to physical schedule | The actual extraction circuit and outcome parity; compatible extraction ordering, maintained memory and magic-engine sharing |
| Physical schedule to machine | Complete authored service timings/capacities, explicit rejection policy, matching input and output payloads |
| System result | Full-listing VM admission at the stated RSA-2048 input, with source/stage provenance and remaining error-model assumptions |

## Standard compiler integration (tested, 2026-10-18)

The existing `Surgery`, `ExtractSurgery` and `SplitSurgery` statements carry the
protocol without new syntax. `prepare_qec` retains authored parts and systems,
and `--opt merge-windows` selects an exact matching sparse provider.
`Qec_surgery_certificate` and `Sysc_expand` share a checked descriptor for the
parent, vertex and cycle rows and physical split recovery. The existing
`check_circuit`, `window_certs` and `Sysc_templates.check_window` paths check the
emitted extraction circuit.

[PinnacleCodes.codes](../Inputs/PinnacleCodes.codes) retains all five code
families and adds 28 GB254 parts and 28 one-slot systems. The extended catalog
is 114,612 bytes, SHA256
`ac1204eb79442efbc5a3107e19063d975c3985eda2dd7d912a4c96b1ae750597`.
The logical representatives use published sparse seeds; the added graph edges
are the retained independently checked augmentation witnesses within published
budgets, not an author-supplied edge list.

Protocol selection is explicit in the serialized extraction width. The exact
legacy width (parent plus vertex rows) retains legacy behavior. The exact
larger width adds the checked cycle basis and selects graph recovery; other
widths refuse. This graph mode requires one connected part with nonzero cycle
rank, one positive logical product, one slot and no bridges or symmetry-family
binding. Unsupported system rows or shapes refuse. Distinct deformation edges
are grouped by parent to construct `S_i * product_k Z[a.k]`; repeated identical
pairs, invalid indices and noncommuting checks remain invalid.

The tested GB254 Z0 provider has 28 edge qubits, 16 vertex rows and 13 cycle
rows. Appending the cycles after the 254 parent and 16 vertex rows gives
**283 C2-checked extraction rows per round**, with matching syndrome strides and
unchanged logical-outcome indices. Its descriptor derives the cycle basis from
the declared incidence and checks spanning-tree physical recovery against the
parent checks and the surviving logical centralizer. Physical recovery replaces
the logical split frames in this mode; it is not applied twice.

Graph lowering requires the adjacent source sequence
`Decode(syndrome); Decode(outcome); SplitSurgery`, with matching bands and round
counts and no intervening observation, control or call. The backend first reads
the split edges, submits the complete merged-syndrome history and edge records
to one joint decoder, forms and decodes the logical outcome, then applies the
certified physical recovery. Bare or nonadjacent graph decoding refuses. The
decoder must provide corrected, cycle-compatible split outcomes; the algebraic
certificate does not implement or prove a noisy decoder. This mixed
syndrome/record decode remains a batch job even with `stream-decodes`, whose
current streaming path accepts syndrome-only bands. For this provider the
joint input is `283 * rounds + 28` bits (4,556 bits at 16 rounds), before the
separate logical-outcome decode.

The existing surgery-certificate, surgery-window and staged-window harnesses
cover exact provider selection, catalog roundtrip, grouped deformations, cycle
rows, decoder bands, every-round strides, physical recovery and legacy
behavior. Negative controls reject malformed graphs, incorrect widths/strides
and an intervening use before split. See the [validation record](../Reports/Validation.md).

## Remaining full-program obligations

This production integration covers the selected single-seed measurement shape.
It does not establish the full Pinnacle source's family placement, symbolic
dispatch beyond the measured readout shape, composite/bridged measurements, maintained memory or
resident magic-engine schedule. The recorded `53467af1` full bank-layout run precedes
this provider integration and refused a selected address in `pnLoop1`;
its outcome is retained in [DirectCompiler.log](../Reports/DirectCompiler.log).
The broader [sparse-gadget components](../QEC/README.md), including signed
composite parity and spectator recovery, remain component evidence.

The actual `mzDescending` integration is complete for the stated diagnostic
caller: early provider selection preserves its symbolic loop, source outcome
stores and per-trip allocation, and all three private surgery namespaces
relocate through the existing shifters. The System and independent VM receipts
above cover that complete helper. Full-source coverage and bank assignment
remain separate obligations. `cxCascade` and Jones additionally require genuine
multi-slot products, outside the present one-slot provider catalog. Private
logical-ancilla singleton readouts with a literal logical index now use that
catalog before allocation. Their decoded one-bit outcome remains an ordinary
private result binding, and surgery targets, slots and split factors relocate
with the original port's binding depth. Anonymous compiler-internal
measurements remain outside provider selection; ambiguous slot depths refuse.

The [published hardware ledger](../Inputs/Hardware/Published.json) leaves
primitive timings, decoder throughput/latency, service capacities and shared
engine delivery obligations explicit. The standard machine parser requires
concrete quantities and a complete declaration. Existing symbolic program
parameters and VM `--inputs` cannot bind omitted machine services. The optional
`decoder_latency_model` permits a function of job input size with concrete
coefficients, not unknown hardware parameters. The paper's ten-cycle reaction
assumption is not the decoder latency after all inputs arrive, and its resident
engine does not supply the current detached-output factory contract. No
invented machine values or rejection-adjusted worst-case delays are used to
turn this integration test into a paper resource claim.
