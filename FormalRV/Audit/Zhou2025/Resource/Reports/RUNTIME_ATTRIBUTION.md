# Zhou2025 runtime attribution at Table II's point

[Resource findings](../README.md) · [Validation receipts](Validation.md) · [Layer runtimes](../Runtime/README.md) · [Guide](../../README.md)

**As of the listing before (md5 `bb4ad956`).** Since 9 November 2026 the listing of record merges by
seam-strip lattice surgery at full distance and takes 9,018.7 days on the machine of the seven-audit standard (4,359.1 days on
the machine before it) on VM `0a2ebfcc` ([Validation](Validation.md#system-listing-and-vm-verdict)); it is
not attributed per gadget yet.
The figures below are those of the listing before, whose products were measured by ladders and cats.

This report attributes the distance between the listing of record then (4,376.5 days, admitted by the
resource VM, finding Z8) and the paper's 5.6 days, per gadget, and says how much of it comes from the
compilation (compiler, machine model, VM accounting) and how much from the paper's (timings it assumes but does not
schedule). Last updated 2026-10-21; the history is in git. The layer-by-layer longest paths, from
the paper's estimate down to the listing, are in [Runtime](../Runtime/README.md).

The point is [Table II](../Inputs/README.md): `d = 27`, `w_exp = 3`, `w_mul = 4`, `r_sep = 96`,
`r_pad = 43`, 1,010 exponent windows of 544 lookup-additions each pass, transversal logical gates.
The machine's operation times are the paper's where stated; a syndrome round comes out at
1,003,000 ns (four 100 µs two-qubit layers and a 500 µs measurement), a route at 500 µs, a decode at
1 ms; the factory latency, 34 ms for `|CCZ>` and `|AutoCCZ>`, is an assumption.

**Every Toffoli takes one auto-corrected CCZ state (2026-10-21).** The paper's MAJ and UMA each use
one Toffoli through a distilled `|CCZ>` whose measurements decide which conditional CZ fix-ups run
on extra ancilla qubits (`main.tex:555-559`, citing Gidney–Fowler's auto-corrected CCZ). The
`.qppm` now compiles every Toffoli that way (S-ACCX and S-ACCX-OPEN, one `|AutoCCZ>` each), where it
was the dictionary's seven-T body, which the encoded stage then re-fused into a plain CCZ consumed
through transversal gates. The listing of record before the change took 3,769.9 days (git history).

## Result

| | Paper | Listing of record |
|---|---|---|
| Whole program | 5.57 d (1.07 × 10⁶ lookup-additions × 0.45 s, Z3) | **4,376.5 d** (`RESOURCE_VALIDATED`) |
| Lookup-additions | 1.07 × 10⁶ × (0.17 s + 0.28 s) | 1,098,880 × 340.09 s = 4,325.4 d (98.8%) |
| Runway preparation, folds | not charged | 21.0 d + 8.8 d |
| Semiclassical readout (3,029 bits, rotation synthesis) and Hadamards | not charged | 21.3 d |

The gap is the lookup-addition: **340.1 s against 0.45 s, a factor of 756**.

| Per lookup-addition | Paper | Listing |
|---|---:|---:|
| Lookup (`unaryQROMSegCoh`, 128 entries) | 0.17 s | 113.52 s (33%) |
| Unlookup (`ge2021Unlookup`) | not charged | 198.43 s (58%) |
| Runway addition (`gRunwayAdd`, 22 pieces of 139 bits) | 0.28 s | 28.12 s (8%) |
| Window copies | | 0.02 s |

## Inside the gadgets

**A Toffoli takes 117 ms.** `cuccaroMAJ` spans 117.1 ms: the `|AutoCCZ>` request holds for the
machine's 34 ms; then the state's three couplings to the data are lattice-surgery merges of 27
rounds each (the `.qppm`'s joint measurements on the state's ports), followed by the reads of the
state and of its routing blocks and their decodes. The encoded stage keeps the two CX of the MAJ
transversal. Before the change the seven-T body was fused into a plain `|CCZ>` consumed through
transversal gates (`Transversal_rules.transversal_ccz`), 13.4 ms after its 34 ms wait (47.4 ms in all). R1 has
that transversal coupling for a plain CCZ state only; for the `|AutoCCZ>` it lowers the couplings
by surgery. The paper's Toffoli is reaction-limited at 1 ms, with states produced in advance by up
to 192 factories.

**The lookup's leaves are lattice surgery at 1 ms a round.** 127 internal nodes, now each an
`|AutoCCZ>` Toffoli (37.5 s, 14.4 s before), and 128 leaves at about 594 ms (76.0 s). A leaf writes a
2,048-bit table entry through one multi-target CX by surgery (a cat state over 2,049 patches grown in
12 layers of 16.2 ms, then merges of 27 rounds); the paper's GHZ copies are not implemented
([Inputs](../Inputs/README.md)).

**The unlookup reads its target one wire at a time.**

| Part | Listing |
|---|---:|
| X readout of the 2,048 output qubits: per wire a `|Y+>` request (34 ms) and a surgery Hadamard (27 rounds), the trips one after another | 135.9 s (66.4 ms per wire) |
| Phase leaves: 128 classically controlled transversal CZs, each 729 physical (route 500 µs, CNOT 100 µs) pairs one after another | 56.6 s (442.4 ms per leaf) |
| Unary register and the rest (its Toffolis now `|AutoCCZ>`) | 5.9 s (2.2 s before) |

The transversal CZ in a phase leaf is the only place found where a transversal gate's 729 routes
are issued one after another; in `cuccaroMAJ`, `cuccaroUMA`, the lookup and the readout the routes
of a transversal gate run at one time. The phase leaf's gate sits under a `when`; whether that is
why the scheduler serialises it is not established here.

**The runway addition** runs the 22 pieces together; a piece is 137 cells at a pitch of 205 ms
(MAJ and UMA, each 117 to 121 ms, partly overlapped), against the paper's 2 Toffolis of 1 ms per
bit.

## Counterfactual compiles

Each is the recipe of [Validation](Validation.md#system-listing-and-vm-verdict) on the stored
`.qec`, with machine inputs changed ([Inputs/Counterfactual_ready_magic](../Inputs/Counterfactual_ready_magic/README.md),
[Inputs/Counterfactual_ready_magic_fast_route](../Inputs/Counterfactual_ready_magic_fast_route/README.md)).
A compile takes about 3.5 minutes.

| Configuration | Runtime | Per lookup-addition | Lookup | Unlookup | Addition |
|---|---:|---:|---:|---:|---:|
| Listing of record | 4,376.5 d (VM) | 340.09 s | 113.52 s | 198.43 s | 28.12 s |
| States ready within a round (factory and request latency 1 µs) | 3,355.6 d | 261.11 s | 109.20 s | 128.12 s | 23.77 s |
| … and a route of 1 µs instead of 500 µs | 2,068.4 d | 160.78 s | 67.80 s | 76.88 s | 16.07 s |

The second row removes the 34 ms waits: a Toffoli falls to 86.3 ms, which is the surgery
consumption of the `|AutoCCZ>` alone (16.6 ms on the stage before, whose plain CCZ was consumed
transversally). The third row shows how much rides on routes: the Toffoli falls to 58.3 ms and the
phase leaves from 442 ms to 79 ms (what remains there is 729 CNOTs of 100 µs in series). A 1 µs
route is not the paper's figure (a patch-width move is about 500 µs); it measures the
serialisation, not a proposal.

## How the factor of 756 divides

| Factor | Share | Whose |
|---|---|---|
| Waiting 34 ms for a magic state at every Toffoli and every readout wire | 1,021 of the 4,376 days | the paper's assumption that states are ready (192 factories); our machine requests them on demand, at an assumed latency |
| The 500 µs route on the path of a two-block operation (the fast-route row) | 1,287 of the 4,376 days | the phase leaves' serial routes are ours (the scheduler); a route per two-block gate is the machine model's (the paper's own 500 µs move) |
| The `|AutoCCZ>` consumed by lattice surgery, 27 rounds per coupling, where the plain CCZ of the stage before was consumed transversally | 607 of the 4,376 days (the listing of record against the one before, 3,769.9 d) | ours: R1 has no transversal coupling for the `|AutoCCZ>`'s ports; the paper couples through transversal gates |
| Lattice surgery where the paper uses transversal gates and GHZ copies, each merge 27 rounds of 1 ms, and the readout's 2,048 trips not overlapped | most of the remaining 2,068 days | ours: the fan-outs and the readout Hadamards are not transversal in the encoded stage, and the readout loop is scheduled one wire at a time; the paper assumes one syndrome round per transversal gate, which the lowering does not model |
| The unlookup, which the paper does not charge | 58% of the listing's lookup-addition | the paper: GE2021's "quickly uncomputed" has no schedule |

These overlap and are given as the compiles measured them, in the order run.

## Not attributed

- Why a controlled transversal CZ's routes, and the readout loop's trips, are scheduled one after
  another.
- The 21.3 days of the semiclassical readout (rotation synthesis at 1 ms rounds) and the Hadamards,
  which the paper does not cost.
