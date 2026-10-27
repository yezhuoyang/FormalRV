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
