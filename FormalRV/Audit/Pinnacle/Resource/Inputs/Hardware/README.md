# Published hardware inputs

**Full-stack implementation milestone completion: 37.5% (3/8), as of
18 October 2026.** See the [shared completion rubric and remaining milestones](../../Reports/Validation.md#completion-percentage).
This is the overall audit status, not this component's proof coverage or a time estimate.

[Resource audit](../../README.md) · [System obligations](../../System/README.md)

[Published.json](Published.json) records the two RSA configurations in
[Pinnacle v2](https://arxiv.org/html/2602.11457v2). The existing OCaml model
`Pinnacle.magic_engine`, `processing_block` and `magic_period` reproduces the
integer footprint and period calculations; the values here are source inputs,
not a new evaluator or a system result.

[Section III.4](https://arxiv.org/html/2602.11457v2) defines reaction time from
the start of a logical measurement to the start of a measurement whose basis
depends on its outcome, and assumes ten code cycles. In contrast,
[`Sysc_machine.decode_latency`](../../../../../../compiler/lib/qec_to_sys/sysc_machine.ml)
measures decoder latency after its input arrives. The machine interface equates
`react` with `decode_syndrome`; the paper's 10-us reaction assumption therefore
does not directly supply that decoder-service value.

[Section IV.1.3](https://arxiv.org/html/2602.11457v2) implements a memory cyclic
shift with two SWAP layers: between adjacent blocks' data and ancillas, then
between data and ancillas within each block. It assumes these fit within a code
cycle, making their additional time negligible. This does not specify a
primitive SWAP duration, zero routing latency, or routing bandwidth.

Primitive timings, decoder services and service capacities required by
[`Machine_decl.require_complete`](../../../../../../compiler/lib/syntax/machine_decl.ml)
remain explicit missing inputs. No complete `.machine` is manufactured from
these aggregate timings.

The magic engine stores multiple logical states in one GB block and performs
joint measurements through bridges. The current factory API admits a complete
encoded output payload with separate workspace and a fixed minimum service
time. Splitting a GB block into independent output blocks would change the
architecture. A nominal 26/18-cycle period also cannot be replaced by a
deterministic rejection-adjusted delay: repeated rejected attempts have no
finite worst-case bound under the paper's stochastic model.

The rejection probabilities are published estimates; the low-error value is
extrapolated in Section V.2.2. The input fidelity and code-distance values remain
published assumptions.
Finite stabilizer and logical-operator checks do not prove either quantity.

The public-evidence check on 18 October 2026 also distinguishes missing
algorithm choices from machine services. Section VI.2.3 gives search ranges
for `s`, `f`, `ell`, `w3`, `w4` and `rho`, but does not identify every winning
parameter tuple in the results table. The relation `w1=k/2` fixes 8/7 for the
selected processing codes; it does not supply the remaining choices, residue
primes, lookup tables or complete schedule. Section V.3 leaves sufficiently
fast real-time decoding outside the paper's scope.

The later [Pinnacle 1.1 release](https://www.iceberg-quantum.com/pinnacle-1-1)
describes hardware compilation of representative adders and further work to
extend it across the algorithm. It is separate evidence, not the missing
full-program specification for the pinned v2 audit.
