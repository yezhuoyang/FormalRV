# Pinnacle sparse QEC components

**Full-stack implementation milestone completion: 37.5% (3/8), as of
18 October 2026.** See the [shared completion rubric and remaining milestones](../Reports/Validation.md#completion-percentage).
This is the overall audit status, not this component's proof coverage or a time estimate.

[SparseGadgets.json](SparseGadgets.json) is an OCaml-generated component receipt. It records explicit physical checks, graph edges, the surviving logical observables, split-frame corrections and physical extraction instructions for the actual Pinnacle code families. It is not a `.qec` or `.sysprog` program stage and carries no full-paper or VM verdict.

The construction follows [Webster, Smith and Cohen v1](https://arxiv.org/html/2511.15989v1), Sections II.1-II.2, Table 1 and Appendix A, as cited by [Pinnacle v2](https://arxiv.org/html/2602.11457v2), Section V and Table I. The source provides the augmentation budgets but does not give the added-edge lists. The receipt records **our explicit searched edge witnesses**, independently checked against all graph cuts, within those budgets. It does not attribute our chosen edges to the authors.

| Data code | Seed weight | Base edges | Added edges | Gauge checks | Gadget physical qubits | Direct bridge physical qubits |
|---|---:|---:|---:|---:|---:|---:|
| `[[126,12,10]]` | 10 | 15 | 0 | 6 | 31 | 19 |
| `[[254,14,16]]` | 16 | 24 | 4 | 13 | 57 | 31 |
| `[[510,16,24]]` | 26 | 39 | 10 | 24 | 99 | 51 |

Gadget counts exclude the parent block's `2n` physical qubits. Each edge adds one gadget data qubit; one ancilla measures each vertex or cycle-space check. The distance-24 seed has weight 26. Each direct bridge joins two disjoint same-width seed gadgets by a perfect matching, adding `w` edge data and `w-1` cycle checks. The footprint matches the published bridge budget.

The checker establishes pairwise check commutation, signed consistency, merged stabilizer rank, exact measured target parity and absence of additional measured logical information. It enumerates all nontrivial cuts modulo complementation for each single seed graph (up to `2^25-1`), requiring boundary at least the smaller side. Bridge expansion follows from checked components and the verified perfect-matching structure. Graph expansion is not a proof of the parent code's distance or the circuit-level distance.

Split-frame recovery covers the complete `2k-1` dimensional logical centralizer of the measured Pauli. Each preserved observable receives a checked Z-edge lift commuting with the merged checks. A spanning-tree physical Pauli recovery restores the parent stabilizer signs and all surviving logical signs. The checker covers the entire cycle-compatible edge-readout subspace through its incidence generators. Fresh edges start in `|0>` and all positive Z-cycle checks remain +1 in the noiseless protocol; a noisy decoder must supply corrected outcomes satisfying these constraints. This is an ideal Pauli-algebra check; it does not establish noisy decoder correctness.

The complete ideal unit starts with parent data in the declared codespace, prepares fresh graph edges, repeatedly extracts all merged checks, reads the edge qubits in Z, requests decoding, records the last vertex parity, and applies physical Pauli recovery. The decoder is an explicit service and correctness assumption, not an implemented decoding algorithm. The physical record result is `pinnacle_result[0]` before allocation.

Physical extraction reuses `Sysc_expand.check_circuit`. Existing C2 symbolic stabilizer simulation checks each actual emitted check circuit for every input state. Independent protocol readback validates preparation, split measurements, decoder bands, the returned parity and the emitted recovery. Every finite round must preserve the checked physical circuit while writing its own distinct syndrome slots; wrong parity and wrong round stride are rejected. The compiler inserts physical initialization, routing, gates and measurement, checks resource lifetimes, allocates physical ancillas, and schedules against a complete caller-supplied machine. Regression scheduling uses an explicitly labeled test service fixture, not inferred paper timing. No machine defaults are supplied by these components.

`pinnacle_pauli.ml` now composes up to four shifted seeds per active block into an arbitrary logical Pauli measurement, including Y and negative operators. [LogicalPaulis.json](LogicalPaulis.json) records representative complete units for d10/d16/d24 and the direct data-readout node taken from the installed `Pinnacle.qppm`, with its joined-source fingerprint and explicit grounding. The construction bridges before merging pairs of X checks, pairs of Z checks, and a remaining X/Z pair at each overlapping physical site. Parallel edges and loops remain in the physical graph. Signed equivalence against the declared logical basis is checked modulo the positive parent stabilizer group. The same complete physical-unit checker and split recovery cover the contracted graph; no second circuit evaluator is introduced. Adjacent active blocks retain their L-then-R logical ordering. Four gadgets on one block occupy 433, 829 and 1569 physical qubits respectively; adding the reserved external bridge gives the published 452, 860 and 1620 processing-block budgets.

The existing `MeasP` AST has a direct adapter for grounded operands, explicit
physical bases and consecutive active processing blocks. A caller-supplied,
injective placement can bind distinct `Q` and `Anc` cells to distinct logical
labels; this does not supply their preparation or engine protocol. Symbolic `c`
or `m` destinations retain their expression and become helper formals. Missing,
aliased or out-of-range placements, record-selected operands and inactive
intervening blocks are refused. Regression tests also check that substitution of
a destination parameter does not capture the physical parity loop's binder.
This is a physical backend entry point, not a full paper System stage.

`lower_symbolic_data` removes the literal-operand restriction for single-data
Pauli measurements and frames. It consumes explicit `Code_layout` families and
physical bases through the existing L3/L4 passes. The family-relative quotient
selects the physical block; the modulo-`k` residue selects one of all `k`
C2-checked measurement templates. Frames reuse the declared-normalizer helper.
The source loop, symbolic block address, source `C` destination and runtime
outcome guard remain in the System IR. Both parameter branches are retained.
The returned caller contract keeps the supplied `requires` and layout
obligations. Nonempty ranges, family membership and disjoint physical spans
must be established under that contract; an unresolved crossing between
families is refused. Call/layout parameters cannot capture loop binders.
Selected factors, symbolic `Anc` placement, unscoped private `M` records,
joint products and unsupported source operations remain explicit refusals.

The actual program call `mzDescending(f, pnAcc, 1, pnTop + pnRead)` now has a
complete symbolic component regression on GB254. Its full loop writes
`c[pnTop + pnRead + i]` and retains the outcome-conditioned logical X reset.
All 14 residue templates pass C2, totaling 3,962 physical check rows, and all
arms pass existing C4 routing/group checks and P5 allocation. Tests check
addresses across three blocks, both parameter alternatives and the measured
guard, plus missing bounds, overlap, capture and unsupported-placement
controls. The regression process exits normally. The family binding is an
explicit compiler-test contract, not a disclosed paper allocation. Codespace
inputs, in-bounds source records and ideal cycle-compatible decoding remain
entry conditions; no whole-program physical stage or VM result follows.

The same adapter now implements an in-block `YPlus` reset by measuring logical
Y and applying logical X for the negative outcome. The correction anticommutes
with that Y, commutes with the parent stabilizers, and commutes with both logical
generators of every spectator. A wrong correction or one that changes a
spectator is rejected. Logical Pauli frames use the declared GB normalizer
representatives. Outer unused blocks are left untouched; cropping a measurement
to its active interval does not permit an inactive interior block.

`lower_jones_call` composes the complete actual `jonesFourT` helper from the
installed QPPM: 32 in-block Y resets, 72 Pauli measurements, its Pauli frames and
record guards. Source `M[0..71]` becomes one private record group, while every
physical measurement protocol gets fresh group names. The source admission
check requires unique, dominating record writes and preparation before each
ancilla use. Its four T-preparation cells are `[4,10,16,22]`. Skipping those four
resets is allowed only under an explicit independent preloaded-|T> entry
condition, and only after checking that each source reset is unconditional and
the first use of that distinct cell. This supplies no state-production, delivery
or idle-maintenance implementation or cost.

The distance-16 whole-helper regression emits 104 checked measurement protocols
and validates 38,818 physical check rows. It also passes existing C4 routing,
lifetime and group-bound checks and P5 physical allocation, exiting normally.
The distance-24 run completed the same assertions with 74,995 physical check
rows, then was interrupted during optional scratch-text rendering after opening
the output file. It has no normal-exit or completed-text-export receipt.
The three-block
placement is an explicit compiler-test allocation, not a disclosed Pinnacle
placement or a paper resource result. Input blocks must already be in their
codespaces and decoding must return ideal, cycle-compatible outcomes. The
generated component does not carry a machine schedule, full QEC/System stage,
magic-engine implementation or resource-VM verdict.

The 2026-10-18 receipt includes a complete static inventory of the installed
5,001,542-byte QPPM stage: 48 gadget declarations, 23 syntactically reachable
units including the program, 163 calls and 1,821 Pauli-measurement sites. The
measurement total agrees with the existing independent AST census. Of those
sites, 1,690 contain symbolic quantum operands, 1,770 require ancilla/engine
placement and 909 require data placement; the categories overlap. Controls,
call arguments, mappings and record destinations are retained at each site.
All declarations are inspected, including those outside the syntactically
reachable set; loops and both parameter branches are visited structurally.
These are not dynamic operation counts or a claim of physical coverage.
The source also contains 881 YPlus preparations, four T preparations and two
symbolic rotations. The whole workload still lacks their composed GB
implementation; the actual Jones helper is the conditional physical integration
described above. The actual
`gQftStage` readout now retains `c[mb]` symbolically, with `mb` a helper formal;
its 560 physical check rows still pass. Full distance-10/16/24 physical cases
and placement/record negative controls pass after this change.

Single-seed expansion certificates and the two-component bridge argument do not establish full boundary expansion one for an arbitrary longer chain. Before contraction, a four-component chain cut containing its first two components has only `w` boundary edges and `2w` vertices on each side. The checker instead establishes the weaker bound `boundary >= min(side size, complement size, d)`: cyclic graph isomorphisms transport the exhaustively checked single-seed cuts; a finite dynamic program checks the chain's cut-size lower bound for every total size; vertex contraction preserves the bound. Connecting this bound to the merged code's distance still needs a separate theorem. The receipt therefore does **not** certify distance preservation or refute the paper's claimed distance. Ideal signed parity and recovery are checked separately.

Remaining integration obligations include distance and fault-tolerant extraction certificates for the composed gadget, decoder and noisy-gadget evidence, the full memory-port protocol, the in-block magic engine, complete algorithm placement, and the full System/VM schedule. In particular, the existing factory interface returns a separate encoded output block, whereas Pinnacle consumes states kept inside its engine block; that mismatch must be resolved explicitly.

The ordinary production integration point is `Surgery_windows_pass.gshape`,
called through `lower_with_windows` by `compiler/bin/prepare_qec.ml`. It currently
generates a surgery shape instead of selecting the sparse component above.
Although `--codes-from` reads full QEC catalogs, the driver retains only their
code declarations and symmetries, not their `SPart`/`SSystem` providers. Retaining
those declarations alone would not select sparse physics. A first useful slice
would select an exactly matched, checked single-seed provider and reuse the
existing window planning, allocation and extraction path. This requires
coordinated changes to the existing `surgery_windows_pass.ml`,
`qec_surgery_certificate.ml` and `sysc_expand.ml`; the component adapters are not
an installed whole-program provider.

That route has a concrete semantic mismatch. Production window extraction
currently includes parent and vertex checks only; the GB254 single-seed
protocol also extracts 13 cycle-Z checks. Their extraction, syndrome storage
and decoder inputs must be accounted for together. Production `PrBy` split
rows apply logical normalizers, while the checked Pinnacle spanning-tree
recovery also restores parent stabilizer signs with physical data Paulis.
Replacing it with logical frame rows would not implement that recovery.
Composite contractions add another limit: they can deform one parent check
with several edge-Z factors, whereas current `PrDeform` admission rejects a
second deformation of the same parent check. These boundaries must be resolved
explicitly before reusing the catalog as a complete sparse provider.

The code basis, seed operators, explicit searched edge witnesses, cycle basis
and ideal recovery construction are already available locally. Integrating
and checking their physical circuits does not require invented machine
timings. A scheduled paper result additionally needs complete primitive and
decoder/service timing and capacity inputs, an implemented resident-engine
protocol, and a complete algorithm parameter/table instance and placement.
The public reaction-time and SWAP-layer descriptions do not uniquely specify
those machine fields; the published optimization regime does not supply a
complete optimized parameter tuple or its associated residue tables. These missing
inputs are separate from the production-provider engineering above.

Implementation and regeneration commands are indexed in [Inputs/README.md](../Inputs/README.md). The implementation extends `compiler/analysis/system_sensitivity/pinnacle_code.ml` and `pinnacle_pauli.ml`; no grammar or DSL construct has been added. Run `pinnacle_pauli_cases.exe --full` for the actual d10/d16/d24 families, and `export_pinnacle_pauli.exe FormalRV/Audit/Pinnacle/Resource/QEC/LogicalPaulis.json FormalRV/Audit/Pinnacle/Pinnacle.qppm` from a directory where that output path resolves (or supply its absolute path).

For whole-helper integration, run `pinnacle_pauli_cases.exe --jones-only --source
../FormalRV/Audit/Pinnacle/Pinnacle.qppm --jones-distance 16` from `compiler/`;
distance 24 selects the other processing family. Optional `--emit-jones PATH`
writes the allocated component only to a compiler scratch path. The joined
source fingerprint and exact entry contract are retained in
`LogicalPaulis.json` under `actual_jones_helper_contract`.

For symbolic integration, run `pinnacle_pauli_cases.exe --jones-contract-only
--symbolic --source ../FormalRV/Audit/Pinnacle/Pinnacle.qppm` from `compiler/`.
This also runs the default distance-10 component regressions. The unchanged
joined-source fingerprint, exact actual call and conditional backend interface
are recorded under `actual_symbolic_data_contract`; the normal-exit receipt is
in [PhysicalTests.log](../Reports/PhysicalTests.log).
