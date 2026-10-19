# Pinnacle system verification

**Full-stack implementation milestone completion: 37.5% (3/8), as of
19 October 2026; change: 0 percentage points.** See the [shared completion rubric and remaining milestones](../Reports/Validation.md#completion-percentage).
This is the overall audit status, not this component's proof coverage or a time estimate.

[Resource audit](../README.md) · [Hardware inputs](../Inputs/Hardware/README.md)

The actual `mzDescending` and `cxCascade` helpers pass the standard OCaml
QPPM/QEC/System compiler and independent resource VM under explicit regression
callers and fixture machines. Their complete receipts are in the
[validation record](../Reports/Validation.md) and
[direct compiler log](../Reports/DirectCompiler.log).

| Component | Checked result | Scope |
|---|---|---|
| `mzDescending` | Fourteen GB254 residue protocols, 3,962 extraction rows, 42 decode-band readiness obligations and 101 allocation separations; VM bounds 819 qubits and 8,841,400 ns | Complete parsed symbolic helper loop, source stores and measured resets; explicit fixture caller, test machine and `maintenance none` |
| `cxCascade` | Three sparse singleton readouts share one 283-row extraction unit; VM bounds 1,073 qubits and 8,508,500 ns | Actual helper at a two-trip/two-block caller; three joint measurements remain canonical, with the source commutation obligation; test `factory_y` and `maintenance none` |
| Preceding logical source | Historical single-family QEC diagnostic: 942 native sites, 889 serial merges, 54 gadgets, 56 declarations and 53,966,266 bytes | Parser readback and surgery admission, with 580 layout obligations; no complete System/VM result |
| Corrected installed logical source | Single-family GB254 QEC generation/readback: 55,347,652 bytes, 1,014 native sites and 955 serial merges | 668 layout obligations; latest two banked inference attempts each retain 6/6 required Jones bounds in all three rounds, and the first full selection pass completes. No complete banked QEC/System/VM result |
| Historical opt-in PBC variant (preceding source) | Complete 6,604,678-byte logical stage; 84,154,159-byte QEC passes parser readback and surgery admission, 53 gadgets/56 declarations | One data family; 1,089 static native sites, 1,034 serial merges and 588 layout obligations. Full frame elimination, synthesis error budget, bank assignment and physical packing remain open |

Component VM runs require contracts and full resource validation, and return
zero record/routing diagnostics. Their times and qubit counts are fixture
bounds. They do not estimate the paper's hardware costs. Static QEC counts
are not executed RSA operation counts. The latest banked run, launched from
`71715a66` with `--closed-program`, completes its first whole-program placement
and full gadget-selection pass (4,592.609 CPU seconds). Its 0.657-CPU-second
resolve/allocation attempt triggers source-record retention; it is not an
admission result. Both inference attempts complete three rounds with all six
required generic Jones Processing bounds. The assistant stops the repeated
placement after 7,723.1832741 seconds elapsed, before the original 10,800-second
or 4-GiB caps. Peak private memory is 3,143,118,848 bytes. No QEC artifact or
natural compiler refusal is produced, and no paper System/VM result follows.
Compile-local reuse of completed selection is installed in `05a15d4c`; the
two focused OCaml suites pass. A new production run remains necessary; no
production speedup or new artifact is claimed. The validation report and
`PinnacleClosedBanked254` receipt preserve the exact terminal state, separately
from the historical 3,600-second selection cap and successful single-family
diagnostics. Overall completion remains **37.5% (3/8), change 0 points**.

Native lowering selects the checked graph protocol before forming loop frames,
call summaries and result bindings. It reserves syndrome, outcome and split
records through the existing relocation machinery. Kept source outcomes use
existing source cells; source indices remain absolute. Complete finite residue
dispatch reuses System `Cases` and one maximum-width workspace. Unsupported
shapes and incomplete catalogs remain explicit, with no new language syntax.

The following connections must be established before promoting a result:

| Connection | Required evidence |
|---|---|
| Algorithm to logical program | Compact workspace, concrete residue-prime inputs and complete deferred phase handling |
| Logical program to GB measurements | Sparse decomposition, all gauge checks, expansion edges and bridges for the selected code |
| Measurements to physical schedule | Actual extraction and outcome parity, compatible ordering, maintained memory and resident engine sharing |
| Physical schedule to machine | Authored service timings/capacities, rejection policy and matching input/output payloads |
| Full resource result | Independent VM admission of the complete listing at the stated RSA-2048 input, with provenance and explicit error-model obligations |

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
resident magic-engine schedule. Earlier bank-layout refusals and subsequent full-source attempts are retained
in [DirectCompiler.log](../Reports/DirectCompiler.log); the current outcome
is summarized in [Validation.md](../Reports/Validation.md).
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

## Loop-bound specialization (18 October 2026)

The source-linked Jones diagnostic identifies `powerProduct(k, ...)` as one
unresolved strict processing-bank endpoint. Its data addresses use
loop variables bounded by `k`; its callers pass closed parameter expressions
such as `w3` and `w4 / 2`. The preceding `clone-by-value` relevance analysis
retained the address bases but not this loop-bound parameter.
Three and six rounds of call-site inference give the same missing facts.

The user-authorized change is confined to the relevance walk in
`compiler/lib/qppm_passes/split_residues.ml`: reuse its existing `window_loops`
traversal for both enabled relevance markers, `0` (clone by value) and
`window_k` (window copies). If a relevant callee argument mentions an enclosing
loop variable, propagate that marker to the caller formals in the loop bounds.
The traversal runs when either existing option is enabled. No new syntax,
point values, loop-unroll threshold, copy budget, or admission assumption is
introduced. The existing `closed_here` check must continue to reject caller
formals and live loop binders as closed specialization arguments.

Focused cases pass in the existing `multicode_layout.ml` harness:
closed symbolic bounds reach their clones; caller-local bounds remain generic;
with both options disabled, the former behavior remains unchanged. The existing
39 refusal controls also pass. The actual-source diagnostic completes ordinary three-round inference in
450.1305567 seconds but retains only `m <= jB` of the six required generic
Jones Processing bounds. The other five remain unresolved; a full banked
compilation is therefore held. This evidence uses the pre-correction source.
The observed `powerProduct` contract ordering and local width are not used as
shortcuts for bounds. The authored calls are now corrected through the existing local-to-physical
map representation, with shared helpers unchanged. The full regenerated
logical stage passes source checks and parser readback; its six release-record
arguments are unchanged. Current-source QEC evidence and source fingerprints
are in the validation report.

The user authorized this narrow change on 18 October 2026 despite the other
session's claim in `docs/codemap/owners.json`; unrelated changes remain excluded.
The symbolic-quotient change uses the existing natural-index checker and
requires proved positive-divisor and numerator bounds before substitution.
Overall completion remains **37.5% (3/8), change 0 points**.

## Two-slot catalog and pending graph integration

The catalog construction below is implemented in the existing analysis code.
Production graph admission and lowering still need coordinated changes to
shared files claimed by other sessions. Completion remains **37.5% (3/8),
change 0 percentage points**.

`Pinnacle_pauli.declared_seed_pair_provider` reuses the checked seed parts,
`make_packed`, split-frame masks and the existing catalog serializer. The
serialized system keeps two original-code slots, one joint positive product
and the published matching edges. The packed code is an internal algebra
view; it supplies no physical placement or adjacency. Ordinary catalog output
is unchanged.

The focused `pinnacle_pauli_cases --two-slot-providers` run extracts the actual
`cxCascade` ZZ/XZ measurement shapes through the shared program reader. Both
GB254 catalog cases pass `check_part`, `check_system`, parser roundtrip and
corrupted/missing bridge and frame controls in **3.4102703 seconds**. They have
16 bridge edges, 72 total graph-edge ancillas and 41 global cycle checks:
581 complete extraction rows including parent and vertex checks. The graph
selector still refuses the unsupported two-slot cycle protocol, as required by
the test. Receipts are `PinnacleSeedPair` in the existing audit scratch directory.

System-level `SrBy` masks are parity certificates here. They overlap the parts'
`PrBy` corrections; executing both legacy correction paths is not the physical
graph recovery. The coordinated backend must recover once. These catalog
results do not establish symbolic source placement, a schedule or a VM result.

The first source witness is the actual `cxCascade` second measurement,
`Z q[cBase+cStride*i] Z anc[3*i+1] -> m[6*i+2]`; its third measurement is
`X q[tBase+tStride*i] Z anc[3*i+2] -> m[6*i+4]`. Preserve the original loop,
preparations, outcomes and conditional corrections. The first measurement can
span three slots and is outside this initial extension.

1. **Implemented and tested independently:** extend the existing seed catalog in
   `compiler/analysis/system_sensitivity/pinnacle_pauli.ml` with an exact
   two-slot `SSystem`, one positive product and explicitly checked `SrBridge`
   edges. Reuse the checked seed parts and graph/readout-mask machinery.
   Generic bridge synthesis is not evidence for the paper's topology.
2. In `compiler/lib/qec_admission/qec_surgery_certificate.ml`, reuse the
   current graph checks for an assembled graph of exactly two declared slots.
   Retain an exact slot/local-data map and part-edge/bridge readout order.
   Check the global cycle basis, signs, centralizer and physical recovery.
   Reuse the existing tensor-code algebra construction if needed, moving a
   general operation to its defining module rather than copying it. This
   internal algebra view must not replace the program's two physical codes.
   The current one-slot descriptor is a specialization; legacy extraction
   widths keep their existing behavior.
3. In the window section of `compiler/lib/qec_to_sys/sysc_expand.ml`, lower
   cycle rows and recovery through each slot's actual block binding. One joint
   decode consumes all syndrome history and split-edge records, followed by
   the logical-outcome decode and one physical recovery. Keep the existing
   adjacent decode/split requirement and avoid applying logical split frames
   a second time.
4. In `compiler/lib/qppm_to_qec/surgery_windows_pass.ml`, reuse `gslots`,
   `Local_plan`, `gwindow_body`, existing resource reservation and private/source
   outcome binding to select exact two-slot catalog products before allocation.
   Initial matching covers one data factor and one prepared logical-ancilla
   port with supported literal or proved bounded-residue logical indices.
   Do not enlarge serialized resource bands after allocation.

Required evidence is the actual second/third source measurements under their
symbolic loop, private and retained outcomes, shifted/rebased ports, ordinary
QEC readback/admission and the existing complete-helper System/VM path.
Preserve current single-slot tests. Refuse aliased or unproved slot bindings,
absent/wrong bridges, disconnected graphs, wrong cycle/syndrome widths,
changed products/signs, incomplete recovery, nonadjacent decoding, unsupported
code pairs and the three-slot first measurement.

Family identity and physical placement remain obligations. `Memory` and
`Processing` currently both name GB254 in the selected layout, but they are
distinct families. Slot order is not evidence of physical adjacency; do not
invent placement by adding 254 to a base or transfer the two-Processing test
machine's claim to Memory/Processing. This extension supplies neither missing
paper timings nor a full-program architecture or VM result.

### Concrete pending implementation (19 October 2026)

Two scratch patches make the proposal reviewable. They are **unapplied,
unbuilt and untested**, and are not part of the running compiler or an audit
result. Both preserve the existing program syntax. Shared-file coordination
remains pending under the ownership rule in `AGENTS.md`.

| Pending patch in `compiler/_scratch/audit-continuation-20261017/` | SHA256 | Proposed scope |
|---|---|---|
| `PinnacleGraphPair.pending.patch` | `3b0eb061f7f38f18cd36871f4d6ca295cab3e5c140e5dc7fc15489a541af3a39` | Move the existing tensor construction to `compiler/lib/inputs/code.ml` and reuse it from `pinnacle_pauli.ml`; extend `qec_surgery_certificate.ml`, the window section of `sysc_expand.ml`, and the existing `staged_surgery_window.ml` tests. |
| `PinnacleTwoSlotSelection.pending.patch` | `c11a1142a965c749128b78f0b8e17c25e41c62a01006a300ec67645f997d422a` | Extend `surgery_windows_pass.ml` and the existing `pinnacle_pauli_cases.ml` harness with exact ordered two-slot catalog selection before allocation. |

Commit `171cdea9` subsequently adds the independent `Code.two_qubit_surface`
constructor to `compiler/lib/inputs/code.ml` for Beverland. Any later authorized
application of the graph patch must reconcile that target revision and preserve
the constructor; the pending patch itself has not been changed or applied.

The graph proposal preserves two physical slots, checks the combined graph
through the existing algebra, and extracts all global cycle checks. One joint
decoder consumes the syndrome history and edge records before one physical
recovery. The selector reserves the complete bands before allocation and
retains source/private outcome bindings and port relocation. Activation requires
an explicit catalog covering every requested product and residue; the current
default catalog does not acquire those entries automatically.

Independent static review found no blocking issue. Proposed tests reuse the
existing System fixtures and actual GB254 catalog harness: row counts and
strides, recovery, both lowering paths, private/retained outcomes, complete
residue coverage, and malformed or ambiguous inputs. The new two-factor
dispatch control compares the existing presence-loop bodies with the proposed
finite dispatch; it is only a P2 control, not a whole-System result. These tests
still need execution after coordination and release of the production-run
build freeze. Three-slot products, physical placement and missing hardware
services remain outside this proposal. Completion remains **37.5% (3/8),
change 0 percentage points**.

### Remaining reachable measurement coverage

A read-only review of the joined source and the existing closed-program census
finds the following coverage boundary. The census retains 22 of 48 gadgets;
these are reachable program shapes, not unused library examples.

| Reachable shape | Current boundary and reusable implementation |
|---|---|
| Singleton data or private-ancilla X/Z | Existing native provider, subject to family placement and outcome binding. |
| One data factor and one prepared ancilla | Pending exact ZZ/XZ pair selection; includes the second and third `cxCascade` measurements. |
| Two prepared ancillas | Jones uses ZZ/XZ pairs. The pending selector requires one data factor; the next extension must resolve both live ports and their binding depths. |
| Two data factors and one ancilla | The first `cxCascade` measurement, and occurrences in `powerProduct`, `pnVentApply`, `pnTailPhase` and Jones. Distinct data blocks need a three-slot graph; a shared data block needs a composite product within one slot. Neither case is covered by the pending pair slice. |
| One data factor and two ancillas | Four Jones measurements require three resolved slots and combined cycle extraction/recovery. |

These operations fit existing `MeasP`, `SPart`, `SSystem`, `SrBridge` and joint
product syntax. The gaps are in compiler integration and physical bindings.
Reuse `Pinnacle_pauli.construct`, `make_packed`, `lower_measp_placed` and
`lower_jones_call`; connect their checked algebra to symbolic slot selection,
resource reservation and the production decoder/recovery path. The complete
Jones component already preserves measurements, guards and private records,
but requires preloaded T cells 4, 10, 16 and 22. It does not implement their
preparation, delivery or rejected-attempt schedule. Closing the pending pair
integration alone will therefore not complete milestone 4.
