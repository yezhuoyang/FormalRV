# Local gadget resource proofs

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

The compiler scheduler emits `nested_pair.sysprog`: two independent five-level call trees, each containing
16 physical H gates. The concrete schedule takes **1600 ns and 2 physical qubits**. Every gadget
reserves one gate slot for its full call window; the two roots overlap because they borrow
different data qubits and their reservations fit the machine's two gate slots. No internal
idle gap authorizes sharing a borrowed qubit.

`Proofs.lean` first certifies each instantiated root separately. `SourceServices.compileUsing`
then assembles the caller using those saved proofs with fuel **2**, too little to descend into
the five gadget layers. Its registry is indexed by the actual source, bindings, active call
stack and time offset. Missing call proofs refuse. `certifyBlock` checks the caller's immediate
service reservations and private-memory boundaries. The exact source expansion follows from
`Layout.expands`; admission no longer runs a second materializer. The existing canonical finite
physical/protocol certificate independently checks the small example's final result.

`CallProofRegistry.Entry.ofBlock` now infers the lookup key directly from each saved proof's
type. `CallProofRegistry.regions` builds the caller's registry from a list of those entries;
the example no longer hand-writes lookup branches. `assemble_present` proves that every
registered call is found at any positive assembly fuel, including with duplicate keys.
The example also kernel-checks refusal after changing bindings, active stack, offset,
arguments, start value or time unit. This is automatic registration of supplied local proofs,
not automatic synthesis of proofs for arbitrary parameter families. Lookup is linear in the
number of saved entries; it never examines their callee implementations.

`resources_from_local_proofs` also constructs the final canonical physical resource certificate
from the saved local proofs, using the existing call-memory and protocol composition rules.
The independent whole-program interpreter certificate is not a premise of that theorem.
`Bounds.lean` proves that every admitted retiming of the same instructions needs at least
1600 ns (3200 gate-ns of work divided by two gate slots) and at least the two persistent data
qubits. The concrete schedule attains both bounds for this small program.

Every callee proof still includes all six service quantities (gate slots, factories, decoders,
classical bandwidth, routing bandwidth and ancilla bandwidth), borrowed/private ownership and
returned allocations. Source admission alone is not a complete quantum or resource theorem:
the canonical physical/protocol, completion and declaration obligations remain required.

The OCaml scheduler now caches summaries by `(gadget name, actual scalar arguments)` within a
single analysis. The machine, factory specification and contracts are fixed for that cache.
Time offsets are applied at each occurrence. Transitive callee names are retained so cached
summaries cannot hide recursion under a new ancestor. Distinct argument tuples, changed
contracts and changed machines do not reuse a stale summary. Each callee has its own traversal
budget; repeated calls no longer spend that budget on their children's instructions again.

`large_nested_pair.sysprog` has 19 gadget definitions and denotes **524288 H gates** in two
independent roots. The scheduler analyzes each of its two distinct leaves once. Its intended
observation is 2 qubits and 26214400 ns; this larger artifact is a scheduler scale fixture,
not a completed Lean/VM resource certificate. The small artifact is independently audited by
`ftq_vm/test_local_gadget_scaling.py`, including deliberately invalid shared-qubit, capacity and
deadline mutations. The existing `CallMemory/SymbolicPrepareScale.lean` supplies a separate
complete 100000-call file theorem without unrolling its proof.

Current limits: the registry does not automatically invent parametric gadget proofs. Finite
caller construction still enumerates immediate loop trips unless given a proved loop-family
region. Scheduler caching applies to identical concrete argument tuples; arbitrary rebasing
families and symbolic scheduling remain separate work. The scheduler retains bounded search
limits and is heuristic, not a proof of optimality. Paper-scale R2 compilation and the three
complete paper resource theorems must not be inferred from these controls.

R2 maintenance now constructs each local duration at time zero and shifts its endpoints once,
avoiding subtraction of a large inherited clock to recover a local duration. The index folder
also preserves and reuses immutable shared expressions with a bounded weak cache. A separate
OCaml control folds a 26-level shared expression denoting 33554432 leaves in a bounded allocation
and checks arithmetic/overflow behavior. This is an expression-scale control, not a
33554432-instruction quantum resource proof.

The additive normalizer now has a shared-expression path that summarizes repeated subtrees
without expanding their leaves. A 35-level control normalizes 34359738368 represented summands;
1000 generated expressions are compared with the previous tree normalizer, including term
order and subtraction boundaries. Exact syntax comparisons likewise avoid re-expanding shared
prefixes. Shared normalization is enabled in gadget lowering and individual release frames;
an unrestricted cache across the entire release tree was deliberately avoided.

Each clock translation now folds its shared origin once and reuses the canonical Add rules
at every endpoint. The cache is cleared on return or exception; R1 and general source parsing
retain the tree path. Release children are processed before opening the parent's local cache.
Whole-scope completion bounds are computed lazily, only when a last use in a call, loop or
guard needs that fallback. Unknown overlaps still count as possible uses.

[IndexEquality.lean](../../QParamSpecSys/Materialize/IndexEquality.lean) gives a proof-producing additive cancellation procedure.
It preserves alias indicators and truncated differences for **every** parameter and table
valuation. Its separation theorem justifies proving interval disjointness from a positive
reduced difference. Subtraction cancellation and cancellation of a zero multiplication factor
have explicit counterexamples. `IndexCancellation.lean` is generated from **18 actual OCaml
outputs**, checks agreement with the Lean procedure, and derives universal alias/difference
theorems for those outputs. This is a local compiler refinement control, not a proof of the
entire OCaml compiler.

`local_clock_scaling.ml` checks 8100 endpoint comparisons, 1404 symbolic range comparisons,
1000 instructions sharing one shifted origin, and preservation of whole-scope release bounds
when the final use is a call. Its maintenance checks retain operand identity and all six service
weights. Clock-order and representation-size traversals memoize shared nodes; representation
size saturates at `max_int` only as an optimization heuristic, never as a resource bound.

Release search now walks backward to the final possible use; per-position release lists retain
the previous ordering for coincident returns. [LastUse.lean](../../QParamSpecSys/Materialize/LastUse.lean) proves equivalence to
the forward scan, that the result stays in scope, and that no actual use follows it when the
alias predicate is conservative. `LastUseOutputs.lean` checks **64 actual compiler outputs**
against that rule. The OCaml controls exhaust **8188 use patterns**, traverse/rebuild both
left- and right-associated **100001-instruction** spines, and insert **100000 explicit returns**
with the expected count, endpoint and order. The large opaque-call control tests compiler
structure, not resource admission or a quantum algorithm. This proves a source-position rule;
safe release time still depends on the admitted schedule's ordering and lifetime obligations.

Substitution, binder occurrence checks and loop-envelope traversal preserve shared index
subexpressions, with memo tables local to each invocation. Negative occurrence results and
unsupported envelopes are cached too. A 35-level shared-expression control verifies simultaneous
substitution and an exact bound over the loop binder. An independent total-Nat evaluator checks
**56000 envelopes and 56000 substitutions**, including zero division/remainder and table reads.
These are arithmetic regression controls, not a universal proof of the OCaml envelope algorithm.
Already-active clock cache scopes no longer recompute expression sizes just to enable the cache.
Primitive release endpoint folding uses a separate bounded weak cache owned by that release pass.
Whole-scope completion checks retain their own local cache. Nested address checks cannot evict
the primitive clock results.
The folder and overflow rules are unchanged, and exception controls check that the enclosing
cache settings are restored. This cache does not outlive its owning pass.

The Gidney–Ekerå diagnostic with the private primitive clock cache completes both `cuccaroMAJ`
lowering and release (16.219 and 122.250 CPU seconds in that probe) and advances to
`cuccaroUMA` lowering and release. The full probe still reaches its 180-second wall limit during
`cuccaroUMA` release. Whole-scope symbolic completion bounds remain expensive. These timings
are diagnostic, not stable benchmarks or a complete paper compilation. No paper resource
certificate follows. The log is `compiler/_scratch/resource-review/PRIVATE_CLOCK_RELEASE_PROFILE.log`.

The subsequent registered-Cuccaro review constructs loop, surgery-round, factor-ladder and
batched-magic durations at time zero, then shifts their endpoints once. Release completion
likewise factors a common inherited clock when a direct operation or call anchors the scope.
Missing call summaries, out-of-order endpoints or a captured loop binder retain the previous
conservative path. Empty calls still contribute their declared return horizon.

[ClockResidual.lean](../../QParamSpecSys/Core/ClockResidual.lean) proves the additive decomposition for every scalar and table
environment. It also proves `max(t, g*(t+d)) = t+g*d` for an admitted zero-or-one guard, using
the same verified Boolean-bound checker as loop allocation. This keeps a serial conditional
clock additive rather than duplicating its prefix in truncated-subtraction maxima.
`ClockOutputs.lean` checks **169 actual OCaml decomposition results**, including refusals,
with kernel reduction and derives exact evaluation for all their environments. The review
script regenerates and checks this fixture. These are local refinement theorems; they do not
establish general compiler correctness.

Native controls independently check nested-loop endpoints, empty loops, shifted operands and
all six service demands, 120 completion configurations, empty-call return horizons, 560
guarded-maximum comparisons and linear clock size across 256 conditional phases. The latest
integration run also passes surgery semantics, resource lifetimes, guard allocation, six
scheduled extraction cases and symbolic service contracts. The complete native suite passes
on both the clock and final renderer versions (`clock-final-native-suite.log` and
`shared-render-native-suite.log`, exit 0).
The small LP2/CCZ QEC and system artifacts remain byte-identical. The first Cuccaro release
scope improves from about 54 to 10 CPU seconds. The later `ccCtrlModAddConst` release completes
in about 208 CPU seconds, versus 223 in the earlier probe. The public run completes lowering,
scheduling and the driver checks, then spends over 300 CPU seconds in uncached rendering.
Those measurements do not establish complete corpus freshness or a paper resource bound.

System rendering now owns a bounded normalization-cache scope. Name discovery visits each
shared index once per lexical scope, retaining free-name and escaped-binder diagnostics.
The reference renderer remains one implementation with two cache contexts; 484 byte comparisons
check agreement, and a 35-level doubling DAG (over 68 billion represented tree nodes) prints
the same compact term as its explicitly multiplied form. Separate controls cover the same
index moving from a loop/gadget scope to the program scope, and cache restoration after
overflow. The LP2/CCZ artifacts stay byte-identical; extraction/lifetime tests still pass.
The actual Cuccaro render subsequently completed, producing 396,901,271 bytes in 611 CPU
seconds. A renderer-owned physical-node fold cache and persistent normalization summaries
reduce replay of that same saved AST to 119 CPU seconds. The complete outputs have identical
SHA-256 hashes; no arithmetic rule changed. The final native suite passes
(`persistent-render-native-suite.log`). This is a renderer speedup, not a whole-pipeline
benchmark or a completed large-file Lean certificate.
The complete Cuccaro text check then failed at the configured 8 GB Lean memory limit.
The 397 MB artifact remains diagnostic scratch output, not an accepted replacement for
the registered system file. The corpus release checkpoint records the failure explicitly.

With `FORMALRV_PROFILE=1`, setting `FORMALRV_PROFILE_SYS_SNAPSHOT` to a scratch filename writes
the fully lowered system AST before driver checking/rendering. It preserves sharing so those
phases can be diagnosed without repeating lowering. This is trusted local diagnostic data in
the current compiler's runtime format, not a public compiler input or a resource certificate.

Reproduce compiler fixtures from the repository root:

```sh
dune build --root compiler --build-dir _build_call_scope test/resource_schedule.exe test/explicit_maintenance.exe test/local_gadget_scaling.exe test/index_cancellation.exe test/local_clock_scaling.exe
python scripts/vm_audits/audit_local_system_resources.py --output compiler/_scratch/resource-review/LAST_USE_VM_AUDIT.json
python -m unittest ftq_vm.test_local_gadget_scaling ftq_vm.test_scheduling_audit
lake build FormalRV.Examples.LocalGadgetScaling.Bounds FormalRV.Examples.LocalGadgetScaling.IndexCancellation FormalRV.Examples.LocalGadgetScaling.LastUseOutputs FormalRV.Examples.LocalGadgetScaling.ClockOutputs FormalRV.Examples.CallMemory.SymbolicPrepareScale
```

`compiler/test/profile_lowering.ml` reports phase timings without writing paper artifacts.
Set `FORMALRV_PROFILE=1` for per-gadget R2 diagnostics. Its default code, when the input omits a
code declaration, is explicitly reported as diagnostic surface distance 3. The supplied example
machine is not an authenticated specification for any of the audited papers.

## Check this example

The local [Proofs.lean](Proofs.lean) states the checked obligations. From the repository root:

```sh
lake build FormalRV.Examples.LocalGadgetScaling.Proofs
python -m unittest ftq_vm.test_local_gadget_scaling
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
