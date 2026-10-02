# Upper and lower bounds: proof contract

The upper bound is backed by a concrete legal schedule chosen to exploit allowed parallelism.
The lower bound is a theorem about every legal schedule of the same parametric program under the
same machine and gadget contracts. Checking one schedule, or retiming a restrictive abstraction
of that schedule, does not establish the latter theorem.

For a legal parameter valuation p and machine M, the intended statements are:

```
sigma := compile_and_schedule(M, P, p)
Legal(M, P, p, sigma) and completion(sigma) <= U(M, P, p)

for every sigma:
    Legal(M, P, p, sigma) implies L(M, P, p) <= completion(sigma)
```

Thus L <= optimal completion <= U when a legal schedule exists. Feasibility proves the upper-bound
claim; exploiting parallelism improves its quality. A maximal or locally left-justified schedule
does not prove global optimality. Equality L = U proves optimality only when both bounds concern
the same program, machine, gadget contracts, parameters, and execution-path quantifiers.

## What the current implementation actually proves

* `sys_certify_resources` checks the supplied timestamps. It does not optimize a schedule.
* `sys_certify_scheduled_resources` changes event-list order to chronological order, preserving
  timestamps and every named dependency stream. It also does not optimize start times.
* `TextResourceAudit` gives exact observations of admitted concrete executions. The current
  examples establish witness instances, not resource formulas for every parameter valuation.
* `ProgramResourceBounds` and `TextResourceAudit` prove useful duration, work/capacity, and batch
  qubit floors over all independently admitted schedules preserving the instruction multiset.
  This larger scheduling class yields valid but potentially weak lower bounds. These theorems
  do not derive parametric CFG critical paths or loop-carried recurrences.
* `Bounds`/`BoundsProofs` contain reusable critical-path arithmetic over `Schedule.Task`.
  However, their source projection is not interchangeable with the canonical physical execution:
  `loopTask` charges `max trips 1 * printed_period`; `callTask` uses the declared span and a peak
  reservation profile; `guardTask` reserves the enabled body. Their theorems concern legal schedules
  of those fixed tasks. They do not yet prove that every legal CFG schedule maps to such tasks.
  The older scheduling layer also uses resource axes different from `MachineContract`.

`LowerBoundScopeControls.lean` proves a concrete counterexample to promoting that projection:
the existing `empty_loop.sysprog` has an admitted completion of 0 ns, but its legacy projected
critical path is 100 ns. Both calculations are kernel checked. This is a scope mismatch, not a
contradiction in Lean or a failure of the conditional task-level bound theorem.

## Required CFG proof connection

The graph must be derived from the source program and machine/gadget semantics before choosing
start times. Preserve instruction occurrence IDs, call boundaries, parameter binders, loop counts,
and runtime guards. Scheduling choices such as printed `@t` and loop placement periods must not
become mandatory lower-bound latencies. Genuine timed semantic requirements must be represented
separately and retained.

For every legal source execution, prove an occurrence mapping that preserves actual primitive
durations, required work, and each mandatory predecessor relation. Then apply the existing path
and capacity arguments. The graph may omit constraints to obtain a weaker lower bound; adding
an unproved dependency can incorrectly strengthen it. A conservative reservation that is safe
for constructing an upper schedule is not automatically safe for proving a lower bound.

Mandatory constraints include quantum data dependencies and whole-call exclusion required by the
gadget ABI; allocation/preparation before use; route completion before the licensed two-qubit gate;
measurement before decoding and decoding before its actual consumer; and factory production before
the corresponding consumption. Derive these edges from the canonical ownership/protocol semantics.
Do not add an unrelated decoder edge or count a service latency twice merely to serialize a schedule.

Use the canonical `MachineContract` axes and accounting for capacity arguments, including ancilla
preparation, classical traffic, routing, and factory workspace/services. Peak reservation times
duration is necessary work only when that reservation is itself mandatory for every allowed schedule.

## Parametric loops, branches, and gadgets

For a loop, count `max(hi - lo, 0)` actual iterations. A loop-carried dependency can justify a
recurrence such as T(n+1) >= T(n) + delta, and induction can establish a bound without unrolling.
Iteration independence must not be replaced by the emitter's chosen sequential loop period.

For example, n mandatory 100 ns gates in a dependency chain require at least 100*n ns; placing
them consecutively supplies a matching concrete upper schedule. Two independent such gates on
a two-gate machine can finish in 100 ns. Resource capacity, rather than an invented source-order
edge, limits how much independent work can overlap. These are examples of the intended argument;
the arbitrary-n source-to-CFG connection is still to be implemented.

A statement for every runtime path must hold on every feasible path. Taking the longest branch
does not give such a lower bound: a shorter or skipped branch may execute. Worst-case completion
is a different quantifier order and must be identified explicitly. Never count an enabled guarded
body as unconditional work.

A gadget upper-time budget is not a proven minimum duration. Its contract must distinguish a
proved lower runtime/work summary from a feasible upper implementation. If the ABI mandates an
exact whole-call reservation duration, that separate semantic rule can justify a caller-level
duration floor. The inequality "runtime <= budget" alone cannot. Keep exclusive borrowed footprints
and private storage/service reservations at the call boundary in both legal-schedule definitions.

## Implemented source-path connection (2026-09-07)

`CausalLowerBounds.lean` now proves mandatory occupied-qubit deadlines from the canonical lifetime
interpreter, including across intervening releases and reallocations. `SourceScheduleBounds.lean`
connects those deadlines to source occurrence IDs and named-stream-preserving retimings. Its path
cost does not use emitted start times or loop periods. Service-work floors still use the existing
canonical machine checker. Record-specific causal path rules and whole-call ABI paths remain open.

`../SystemScheduling/Proofs.lean` certifies 20 optimized small outputs and matches upper/lower runtime
bounds for six. `../SystemScheduling/ParametricLoop.lean` proves both actual source expansion and
the `n * gate1q_ns` lower bound for every iteration count and every printed loop period. This
supersedes the earlier note that the arbitrary-count connection is entirely missing; the general
symbolic CFG and gadget-contract connection still requires work.

## Remaining implementation order

1. Establish one source-derived occurrence/dependency relation over the canonical materialization
   semantics, with a proof that every legal scheduling preserves mandatory edges. Start with a
   straight-line extraction/decode/consumer chain and preserve call boundaries explicitly.
2. Reuse critical-path arithmetic through that connection and canonical service-work floors.
   Test against padded timestamps, different loop periods, empty loops, disjoint parallel gates,
   and branch bypasses so a schedule choice cannot inflate the lower bound.
3. Lift to parametric loop recurrences and separate gadget lower/upper contracts. Avoid treating
   individual witnessed expansions as universal parameter proofs.
4. Construct a schedule using ready operations and actual finite capacities, then run existing
   canonical admission and the independent VM to certify its upper bound. Sorting alone is not
   this construction. Report the lower/upper gap without calling it a measured optimality gap.

No legacy theorem or certificate is silently reinterpreted by this document. The existing concrete
certificates remain valid in their stated scope; the missing source-to-CFG connection is explicit.
