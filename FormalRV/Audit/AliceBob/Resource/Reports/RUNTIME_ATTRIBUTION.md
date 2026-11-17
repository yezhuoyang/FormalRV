# AliceBob runtime attribution at the paper's point

[Resource findings](../README.md) · [Validation receipts](Validation.md) · [Layer runtimes](../Runtime/README.md) · [Guide](../../README.md)

This report asks where the distance lies between the listing of the repetition-cat chip on the
machine of the seven-audit standard (23.44 days a run, admitted by the resource VM, finding A11) and
the paper's shot (6.92 hours), per subroutine and per operation, and how much of it is ours
(lowering, compiler, machine model, VM accounting) and how much the paper's (durations it assumes
but does not schedule). The layer-by-layer longest paths, from the paper's estimate down to the
listing, are in [Runtime](../Runtime/README.md).

The point is the paper's Table `tab:algo_parameter_value` ([Inputs/Instance](../Inputs/Instance/README.md)):
22,658 primes of 20 bits, `n_e = 1280`, `w1 = 6`, `w3 = 3`, `w4 = 5`, `κ = 33`, repetition blocks of
distance 15, a 1 µs cycle, a 10 µs reaction time, a `|CxCxX⟩` state every 21 cycles and an `|i⟩`
state every 7. The paper's times are its operation rows at `d = 15` (Eqs. `eq:Tadder`, `eq:Tlookup`,
`eq:phaseup_cost`, the calls of [AuthorModel.json](AuthorModel.json)); the listing's times are the
compiler's derived contracts, which the VM admitted with every guard taken
([Inputs/Standard](../Inputs/Standard/README.md)).

## Result

| | Paper | Listing |
|---|---|---|
| Whole program | 24,926,790,112 cycles, 6.924 h a shot | **2,025,009,740,062,490 ns, 23.44 d** (`RESOURCE_VALIDATED`) |
| The 22,658 primes | 22,658 × 1.0958 s = 6.897 h | 22,658 × 89.369 s = 23.436 d (99.995%) |
| The last pass of ComputeExponent and its phaseups | 0.66 s | 61.5 s (`tailAfterPrimes`) |
| Parity-CNOT gates, preparations and measurements | 98.2 s (`T_other`, Eq. `eq:Tother`) | inside the subroutines |
| Outside the modular exponentiation: the exponent's preparation, the accumulator's readout, the phase gradient and the Fourier readout | not in the shot; the paper's formula gives 1.38 s for the transform | 32.5 s, of which the readout and its gradient 32.1 s (finding A16) |

The gap is the prime: **89.369 s against 1.0958 s, a factor of 81.6**.

## One prime

| Subroutine | Paper | Listing | Factor | Share of the listing |
|---|---:|---:|---:|---:|
| ComputeExponent (`gLoop1`, 214 windows) | 0.5977 s | 48.963 s | ×81.9 | 54.8% |
| ReduceExponent (`abReduce`, 11 steps) | 0.0189 s | 0.406 s | ×21.4 | 0.5% |
| ComputeResidue (`gLoop3`) | 0.1139 s | 7.270 s | ×63.8 | 8.1% |
| AccumulateResidue (`gLoop4`, 4 steps) | 0.0189 s | 1.101 s | ×58.3 | 1.2% |
| the inverse of ComputeResidue (`gUnloop3`) | 0.3273 s | 31.221 s | ×95.4 | 34.9% |
| the inverse of ReduceExponent (`abUnreduce`) | 0.0189 s | 0.406 s | ×21.4 | 0.5% |
| One prime | 1.0958 s | 89.369 s | ×81.6 | |

The subroutines with lookups are 58 to 95 times the paper's; ReduceExponent, which is additions only,
is 21 times.

## One window of ComputeExponent

A window is one lookup on six address bits into a word of 31 bits and one addition on 31 qubits:
2,793 cycles in the paper (1,491 and 1,302). In the listing it is a loop of period 228.80 ms whose
steps run one after another (the first window's offsets):

| Step of the window | Listing | Share | Paper |
|---|---:|---:|---:|
| copying the six exponent qubits into the address register, and back (`cxCascade`, twice) | 28.3 ms | 12.4% | not charged |
| the power products of the address, 57 ANDs (`powerProduct`) | 79.6 ms | 34.8% | 26 cadence slots, 0.546 ms; the other 31 ANDs inside the surgeries below |
| the table writes, 64 entries | 21.9 ms | 9.6% | 63 surgeries of 15 cycles, 0.945 ms |
| the addition (`gidneyAddNoCarry`, 30 cells) | 28.1 ms | 12.3% | 1.302 ms |
| the X readout of the word (`mxDescending`) | 2.9 ms | 1.2% | one cycle |
| the release of the power products, 57 measured uncomputations (`powerProductRelease`) | 68.0 ms | 29.7% | delayed: one phaseup a window for all primes together, 273 cycles once a shot |
| Window | 228.8 ms | | 2.793 ms |

The lookup with its release is 172.4 ms against 1.491 ms, a factor of 116; the addition is 28.1 ms
against 1.302 ms, a factor of 22.

## The operations, layer by layer

The longest path of each unit alone under each layer's services (`export_hierarchy --hrs busy`), and
the listing's contract:

| Operation | Paper | `.prog` | `.qppm` | `.qec` | Listing |
|---|---:|---:|---:|---:|---:|
| an addition on 34 qubits (33 Toffolis) | 1,428 µs | 1,386 µs | 7,752 µs | 3,147 µs | 30,865 µs |
| one bit of it | 42 µs | 42 µs | 235 µs | 95 µs | 935 µs (546 µs to compute, 378 µs to uncompute) |
| a comparison (34 Toffolis) | 1,428 µs | 1,428 µs | 7,947 µs | 3,252 µs | 31,409 µs |
| a lookup on six address bits | 1,491 µs | not listed | not listed | at most 2,840 µs | 168,104 µs |
| the whole program over 22,658 primes | 1.100 s | 0.828 s | 4.366 s | 2.216 s | 89.373 s |

`not listed`: the diagnostic prints the six longest units, and the lookup is not among them at
these two layers.

## Whose the gap is

- **From the paper's shot to the QEC row, ×2.01.** With every service unlimited, the encoded
  program's own dependency graph is 13.949 h. Its bit of an adder is 95 µs where the paper has two
  slots of 21 cycles: the cell is six merges of 15 rounds, each followed by its decode, and two CNOT
  corrections under their records. The paper's 42 cycles rest on preparing the cell's states ahead,
  on measuring several X-parities in one lattice-surgery step, which it cites as in preparation, and
  on choosing the corrections after the fact through Bell pairs
  ([guide](../../README.md), "What the paper's figures rest on"). The lowering here does none of the
  three. This factor is the form of our cell, and the paper's schedule of it is not checked.
- **From the QEC row to the listing, ×40.3.** The staged compiler's schedule on a finite machine: a
  bit of an adder is 935 µs against 95 µs (×9.8), a lookup 168.1 ms against at most 2.84 ms (×59 or more),
  a round 1.4 µs with its routes against 1 µs. The listing runs a window's steps, a lookup's ANDs
  and a cell's merges one after another; the dependency graph orders them only where they share a
  block or a record, and keeps 3.0 blocks busy at a time on average. This factor is ours.
- **How much of it the scheduler's options remove.** With 18 more scheduling options on larger
  service capacities the same stages give 7.99 days, ×0.341
  ([Counterfactual_services](../Inputs/Counterfactual_services/README.md)): a bit of an adder
  204 µs, a lookup 69.1 ms, a prime 30.46 s. That listing is ×13.7 the QEC row; its lookup is still
  ×24 the QEC path's.

## What is not attributed

- The 57 ANDs of a lookup's power products take 79.6 ms, 1.40 ms each, against 546 µs for the cell
  of an adder, and their release 1.19 ms each; the listing's spans inside `powerProduct` and
  `powerProductRelease` are not read here.
- The System row has no split between the machine's finite services (three factories, 1,712
  decoders, the routing bandwidth) and the order the compiler gives independent work; the
  counterfactual point changes both at once.
- The `.qppm` row prices the Toffoli through `|AutoCCZ⟩` and the `.qec` row the cell that the
  lowering option `cat-cells` selects in its place; no installed row is the measurement-level text
  with the cell ([Runtime](../Runtime/README.md), "The stages").
