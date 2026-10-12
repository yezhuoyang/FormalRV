# A compiled program with system resource bounds

The source `ZZmerge.sysprog` measures logical `Z[0] Z[1]` on two Surface-d3 blocks,
then applies the recorded conditional logical X frame on block 1. The declared
witness is `a=0, b=1`; this is a nonempty, 411-operation materialized execution.

## The machine

The `.machine` input and the printed machine declare 9739 qubits, one factory,
one parallel gate, five decoders, 128 bits/us classical bandwidth, and 16 qubits/us
routing bandwidth. Holds are 25 ns for one-qubit gates, 50 ns for two-qubit gates,
550 ns for measurement, 250 ns for reset, 1000 ns for routing, 10000 ns for decode,
135000 ns for magic-state delivery, and 25 ns for frame updates. The cycle metadata
is 1000 ns; explicit instruction times already use ns and are not rescaled.

The original 64 bits/us assumption fails: the final two-bit feedback read during
a 25 ns frame operation requires 80 bits/us under the reservation model. The
example now explicitly assumes 128 bits/us. This is a provisional engineering
choice, not a literature value. No magic request runs in this program.

## What was repaired

R2 previously started distinct parent-code extractions concurrently, solely
because their sites were disjoint. This violated the one-gate machine capacity.
It now places each distinct parent after its predecessor and delays decoding until
all parents finish. Symbolic aliases share the existing distinct-parent prefix
calculation. OCaml controls cover distinct and aliased parents and reject a
return to the previous chronology inversion.

The shared machine binding also accepts positive explicit cycle metadata other
than 1 ns, while rejecting a conflicting printed `cycle_ns`. Instruction holds
remain bound to the machine's nanosecond fields.
