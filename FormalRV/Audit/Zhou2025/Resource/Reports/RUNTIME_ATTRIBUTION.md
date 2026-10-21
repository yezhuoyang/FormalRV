# Zhou2025 runtime attribution at Table II's point

[Resource findings](../README.md) · [Validation receipts](Validation.md) · [Guide](../../README.md)

This report attributes the distance between the listing of record (3,770 days, admitted by the
resource VM, finding Z8) and the paper's 5.6 days, per gadget, and says how much of it is ours
(compiler, machine model, VM accounting) and how much the paper's (timings it assumes but does not
schedule). Last updated 2026-10-20; the history is in git.

The point is [Table II](../Inputs/README.md): `d = 27`, `w_exp = 3`, `w_mul = 4`, `r_sep = 96`,
`r_pad = 43`, 1,010 exponent windows of 544 lookup-additions each pass, transversal logical gates.
The machine's operation times are the paper's where stated; a syndrome round comes out at
1,003,000 ns (four 100 µs two-qubit layers and a 500 µs measurement), a route at 500 µs, a decode at
1 ms; the factory latency, 34 ms for `|CCZ>`, is an assumption.

## Result

| | Paper | Listing of record |
|---|---|---|
| Whole program | 5.57 d (1.07 × 10⁶ lookup-additions × 0.45 s, Z3) | **3,769.9 d** (`RESOURCE_VALIDATED`) |
| Lookup-additions | 1.07 × 10⁶ × (0.17 s + 0.28 s) | 1,098,880 × 294.0 s = 3,739.3 d (99.2%) |
| Runway preparation, folds, Hadamards | not charged | 6.6 d + 2.8 d + 0.02 d |
| Semiclassical readout (3,029 bits, rotation synthesis) | not charged | 21.2 d |

The gap is the lookup-addition: **294.0 s against 0.45 s, a factor of 653**.

| Per lookup-addition | Paper | Listing |
|---|---:|---:|
| Lookup (`unaryQROMSegCoh`, 128 entries) | 0.17 s | 90.46 s (31%) |
| Unlookup (`ge2021Unlookup`) | not charged | 194.77 s (66%) |
| Runway addition (`gRunwayAdd`, 22 pieces of 139 bits) | 0.28 s | 8.76 s (3%) |
| Window copies | | 0.02 s |

## Inside the gadgets

**A Toffoli waits 34 ms for its state.** `cuccaroMAJ` spans 47.4 ms: the `|CCZ>` request holds for
the machine's 34 ms, then the CCZ's transversal CNOTs (their 731 routes run together), four
syndrome rounds and a decode take 13.4 ms. The paper's Toffoli is reaction-limited at 1 ms, with
states produced in advance by up to 192 factories.

**The lookup's leaves are lattice surgery at 1 ms a round.** 127 internal nodes at 113.5 ms (14.4 s)
and 128 leaves at about 594 ms (76.0 s). A leaf writes a 2,048-bit table entry through one
multi-target CX by surgery (a cat state over 2,049 patches grown in 12 layers of 16.2 ms, then merges
of 27 rounds); the paper's GHZ copies are not implemented ([Inputs](../Inputs/README.md)).

**The unlookup reads its target one wire at a time.**

| Part | Listing |
|---|---:|
| X readout of the 2,048 output qubits: per wire a `|Y+>` request (34 ms) and a surgery Hadamard (27 rounds), the trips one after another | 135.9 s (66.4 ms per wire) |
| Phase leaves: 128 classically controlled transversal CZs, each 729 physical (route 500 µs, CNOT 100 µs) pairs one after another | 56.6 s (442.4 ms per leaf) |
| Unary register and the rest | 2.2 s |

The transversal CZ in a phase leaf is the only place found where a transversal gate's 729 routes
are issued one after another; in `cuccaroMAJ`, `cuccaroUMA`, the lookup and the readout the routes
of a transversal gate run at one time. The phase leaf's gate sits under a `when`; whether that is
why the scheduler serialises it is not established here.

**The runway addition** runs the 22 pieces together; a piece is 137 cells at a pitch of 62.5 ms
(MAJ and UMA, each with a 34 ms state wait, partly overlapped), against the paper's 2 Toffolis of
1 ms per bit.

## Counterfactual compiles

Each is the recipe of [Validation](Validation.md#system-listing-and-vm-verdict) on the stored
`.qec`, with machine inputs changed ([Inputs/Counterfactual_ready_magic](../Inputs/Counterfactual_ready_magic/README.md),
[Inputs/Counterfactual_ready_magic_fast_route](../Inputs/Counterfactual_ready_magic_fast_route/README.md)).
A compile takes about 3 minutes.

| Configuration | Runtime | Per lookup-addition | Lookup | Unlookup | Addition |
|---|---:|---:|---:|---:|---:|
| Listing of record | 3,769.9 d (VM) | 294.0 s | 90.46 s | 194.77 s | 8.76 s |
| States ready within a round (factory and request latency 1 µs) | 2,748.9 d | 215.0 s | 86.14 s | 124.46 s | 4.41 s |
| … and a route of 1 µs instead of 500 µs | 1,702.9 d | 133.1 s | 54.64 s | 74.77 s | 3.64 s |

The second row removes the 34 ms waits: a Toffoli falls to 16.6 ms, a readout wire to 32.4 ms. The
third row shows how much rides on routes issued one at a time: the phase leaves fall from 442 ms to
79 ms (what remains is 729 CNOTs of 100 µs in series). A 1 µs route is not the paper's figure (a
patch-width move is about 500 µs); it measures the serialisation, not a proposal.

## How the factor of 653 divides

| Factor | Share | Whose |
|---|---|---|
| Waiting 34 ms for a magic state at every Toffoli and every readout wire | 1,021 of the 3,770 days | the paper's assumption that states are ready (192 factories); our machine requests them on demand, at an assumed latency |
| The 500 µs route on the path of a two-block operation (the fast-route row, 1,046 days): 592 days in the phase leaves, whose 729 routes per controlled transversal CZ are issued one after another; 401 days in the lookup; 49 days elsewhere | 1,046 of the 3,770 days | the phase leaves' serial routes are ours (the scheduler); a route per two-block gate is the machine model's (the paper's own 500 µs move) |
| Lattice surgery where the paper uses transversal gates and GHZ copies, each merge 27 rounds of 1 ms, and the readout's 2,048 trips not overlapped | most of the remaining 1,703 days | ours: the fan-outs and the readout Hadamards are not transversal in the encoded stage, and the readout loop is scheduled one wire at a time; the paper assumes one syndrome round per transversal gate, which the lowering does not model |
| The unlookup, which the paper does not charge | 66% of the listing's lookup-addition | the paper: GE2021's "quickly uncomputed" has no schedule |

These overlap and are given as the compiles measured them, in the order run.

## Not attributed

- Why a controlled transversal CZ's routes, and the readout loop's trips, are scheduled one after
  another.
- The 21.2 days of the semiclassical readout (rotation synthesis at 1 ms rounds), which the paper
  does not cost.
