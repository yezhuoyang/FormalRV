# Published hardware inputs

[Resource audit](../../README.md) · [System obligations](../../System/README.md)

[Published.json](Published.json) records the two RSA configurations in
[Pinnacle v2](https://arxiv.org/html/2602.11457v2). The existing OCaml model
`Pinnacle.magic_engine`, `processing_block` and `magic_period` reproduces the
integer footprint and period calculations; the values here are source inputs,
not a new evaluator or a system result.

The 1-us code cycle and 10-us reaction time do not determine every physical
instruction or controller service required by `Machine_decl.require_complete`.
No complete `.machine` is manufactured from these aggregate timings.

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
primes, lookup tables or complete schedule. Section V.4 leaves sufficiently
fast real-time decoding outside the paper's scope.

The later [Pinnacle 1.1 release](https://www.iceberg-quantum.com/pinnacle-1-1)
describes hardware compilation of representative adders and further work to
extend it across the algorithm. It is separate evidence, not the missing
full-program specification for the pinned v2 audit.
