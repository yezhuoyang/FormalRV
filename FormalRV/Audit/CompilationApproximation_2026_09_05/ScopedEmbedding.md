# Scoped DJ/Grover proof embedding

`ScopedCalls.inlineCallsScoped` is a companion to the older flat inliner. Each
preparation receives a fresh zero-based ancilla handle. Parameter loops and gadget
bodies remain symbolic. Calls use private ancilla scopes; escaping ancilla ports,
unprepared reads, unsupported placement, capture, varying loop pitch, and exhausted
resolution depth are refused. The original `ToCirc.inlineCalls` remains unchanged.
The VM compiler already assigns separate resource bases to calls (`rules1.ml`);
the new companion makes that scope boundary explicit in the Lean circuit model.

Both `ScopedArtifact.compilation_pin` theorems evaluate this adapter on the actual
parsed `.qppm` file. They prove a successful result and its exact symbolic width.
`ScopedInterpretation.Realizes.denote` connects that result to the existing actual
circuit allocator and its `BaseCom` semantics. It assumes a local `AllocatedAs`
certificate, not the desired whole-program semantic equivalence.

The companion `denoteExact` uses this same interpreter directly on the supported
exact primitive fragment. Only reached calls are resolved. A reached symbolic
rotation is refused, while an unused imported synthesis declaration does not block
DJ. Both controls are checked in `Audit/.../ScopedCalls.lean`. DJ's
`ProgramAllocated.denotes` proves a successful whole-program run through this
interpreter, including the final recorded Z measurement and conditional X frame.

The final program resource rows in DJ/Grover have four additional fields. They
are reproducible by `python scripts/AnnotateScopedEmbedding.py --write` following
stock emission, or checked without mutation using `--check`. Production `progc`
does not yet emit these companion fields. The source `.prog` requirements remain
unchanged. The existing five fields are preserved verbatim.

| Artifact | Fresh ancilla width | Fresh internal record width | Ambient embedding |
| --- | --- | --- | --- |
| DJ | `9*n+3` | `27*n+9` | `38*n+14` |
| Grover | `A=3*n+k*(6*n+84*(n-3)+96)` | `3*A` | `rec+14*n+4*k*(6*n+84*(n-3)+96)+1` |

Natural subtraction is truncated at zero. Both parameter branches reserve space,
including the branch not executed. Source data and source classical records precede
the ancilla region. The fresh internal record region follows it. A final parity
workspace wire completes the physical embedding. The `parity: 1` field is the
reusable workspace of this proof interpreter, not total syndrome/syscall usage.
All VM-visible resource handles remain zero-based within their own scopes.

`ResourceColumn.parseFields` requires exactly all nine fields and rejects duplicate,
unknown, malformed, or missing entries. `ResourceColumn.Correct` gives each field
an explicit meaning. The independent `ResourceUsage.costAt` traverses every real
loop index, and `execution_le_reserved` proves that every outcome control path is
bounded by the reservation. The concrete `CompiledResources` files prove the full
parsed columns, including frame count and zero synthesis error. Admission requires
`ResourceColumn.Fits`, explicitly in addition to the original source precondition.
For example, DJ at `n=1` needs embedding dimension 52; its old bound 20 is insufficient.

These are `.prog` to `.qppm` proofs. They do not establish QEC routing, decoder
bandwidth, factory latency, downstream VM timing, or hardware resource estimates.
The new normalized executable pins use the actual record allocator to resolve
different internal handle spellings; the historical raw AST compilation pins are
not used as evidence for the new endpoint.
