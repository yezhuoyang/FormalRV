# The fault-tolerant virtual machine and the system-level model

**Status (2026-10-11): the virtual machine of this document is retired.** Its two engines and the
machine declaration (`ftq_vm/backend/`) were deleted by owner decision
([evaluator inventory](../maintenance/EVALUATOR_INVENTORY_2026-10-11.md)): they read a listing
dialect the system language no longer has. Every `ftq_vm/backend/...` path and command below is
history (last present at commit `929effbe`). The Lean side (`FormalRV/System/*.lean`,
`FormalRV/QEC/Kernel/*.lean`) and the frozen listings `ftq_vm/listings/*.sysprog` are unchanged. The
evaluator of record for current `.sysprog` listings is the OCaml VM `ftq_vm/ocaml/resource_vm.ml`.

*A design document for review. Companion to `docs/design/SYSTEM_MODEL_ASSUMPTIONS.md`, which states what is
claimed and what is assumed. This one states what the thing **is** and **how it works**.*

---

## 0. What was built, in one paragraph

A parametric intermediate representation for fault-tolerant quantum programs in which **time is part
of the syntax**; a compiler from the QEC-layer source program into that IR with the schedule
*derived* rather than hand-written; and a virtual machine — two independent engines — that executes
the printed program at fixed parameters and either reports peak resources or names a runtime fault.
The IR is deliberately small (eight opcodes) and knows nothing about what a gate computes. The VM
knows about space, time, ownership, data causality and finite classical service, and nothing else.
The system model turns the VM's counters into engineering quantities (data rates, factory
parallelism, decoder sizing) against a declared machine.

The design constraint throughout: **every guarantee must be checkable, and anything not checkable
must be visibly refused rather than silently assumed.**

---

## 1. The syntax tree

Four layers, each with a reason to exist.

### 1.1 `IdxExpr` — the parametric index/time algebra

```lean
inductive IdxExpr where
  | lit (n : Nat) | var (name : String)
  | add (a b : IdxExpr) | sub (a b : IdxExpr)
  | mul (a b : IdxExpr) | pow (a b : IdxExpr)
```

**What it means.** Every qubit index and every timestamp in the program is one of these, not a
number. `q[R + t]` is a real expression naming a wire; `R` is a free parameter (register width) and
`t` is a loop variable. This is what makes the program *one object* rather than a family: an
RSA-2048 program and a toy one are the **same syntax tree** at different bindings.

**Two semantics facts that matter.**

- `sub` is **truncated**: `a - b` means `max(0, a - b)`, because these are `Nat`. This is not a
  detail — it is why `rotWeight e = 2e - 2` needs a side condition, and why the analyser must prove
  non-negativity before treating a subtraction as affine.
- An **unbound name evaluates to 0**, silently. Lean's `IdxExpr.eval` does this, so the VM's
  evaluator reproduces it exactly — if the two disagreed, cross-checking them would be meaningless.
  Because a silent 0 in an index collapses a whole register band onto offset zero, the VM's
  *front end* rejects unbound parameters (`UnboundParameter`) instead of relying on the default.

**Both were checked against Lean directly**, since a divergence would make the whole cross-check
meaningless. Evaluating the same expressions on both sides at `R=7, t=3`:

| expression | Lean | VM |
|---|---|---|
| `3 - R` | 0 | 0 |
| `R - 3` | 4 | 4 |
| `Z` (unbound) | 0 | 0 |
| `t - R + 5` | 5 | 5 |
| `(3 - R) * R` | 0 | 0 |
| `2 ^ t` | 8 | 8 |

Six cases, zero disagreements.

### 1.2 `Time` — a magnitude **and** a unit

```lean
inductive TimeUnit  | cycles | ns
structure Time where value : IdxExpr ; unit : TimeUnit
```

**Why the unit is in the type.** This repository once carried two contradictory magic-bank
definitions, one quoting `12000` and one quoting `135`, because a bare `Nat` cannot say what it
counts. `Timing.lean` declares the field `periodUs`, so the two are **`12000 µs` and `135 cycles`** —
different quantities that looked like an 89× disagreement. A `Time` cannot be written without
saying which. The printer emits `1080cy`, never `1080`. Conversion is possible only through a
declared `cycleTimeNs`.

⚠ Two admissions. This paragraph itself said "nanoseconds" — off by a factor of 1000 — in a section
arguing that a bare number is not a time; so did `SysProg.lean`'s worked example, twenty lines below
its own correct statement of the same fact. And **`TimeUnit` cannot spell `µs`**: it offers `cycles`
and `ns` only, so the historical magnitude has to be converted at the boundary before it can enter
the syntax at all. That is a real limit — the IR normalises to the two units a schedule and a clock
are stated in — and `unit_mismatch_is_caught` demonstrates the *mechanism* on those two units rather
than transcribing the historical values.

### 1.3 `SysOpKind` — the eight allowed operations

The instruction set is exactly these and nothing else.

| opcode | operand | meaning |
|---|---|---|
| `gate1q g` | gate id | a single-patch operation; no lattice-surgery measurement |
| `gate2q g` | gate id | a two-patch merge — **produces a measurement record** |
| `measure b` | basis | a logical measurement — **produces a record** |
| `transit c` | channel | moving a logical qubit — **produces a record** |
| `requestAncilla` | — | ask the OS for a fresh logical patch |
| `requestMagic f` | factory id | consume one magic state from factory `f` |
| `decodeSyndrome r` | rounds (an `IdxExpr`) | **retire `r` rounds of syndrome** on the named wires |
| `pauliFrameUpdate` | — | classical bookkeeping; no physical operation |

**Why so few.** The IR is a *system-call* language, not a gate set. It is the interface between a
compiled lattice-surgery program and the operating system beneath it. Anything the OS does not need
to arbitrate — which Clifford, which axis — is a bare identifier the VM never interprets.

**The operands are load-bearing, and required.** `decodeSyndrome`'s `rounds` is checked against the
syndrome that actually accumulated; `requestMagic`'s `factory` is checked for double-booking. (Both
were parsed and discarded in an earlier version, which meant `rounds=27` and `rounds=999999` were
the same instruction. That is fixed and is the reason the operand column above exists.)

⚠ Both checks are guarded on the operand being *present*, and the parser used to accept an opcode
with none — so `decode_syndrome [q[0]]` retired 27 accumulated rounds unchallenged on both engines.
An optional operand is not a weaker check, it is **no** check. The grammar now requires them; Lean's
printer always emitted them, and §1.6 puts hand-written listings in scope by design.

⚠ `adaptive` is the same shape and had the opposite failure: the grammar accepts an arbitrary
expression there, `causality.py` tested the **value** and `summary.py` tested only the **presence**
of the key, so `adaptive=0` was a `ReactionViolation` in one engine and clean in the other. Both now
read the value, and a value that varies with a loop variable is refused rather than guessed.

### 1.4 `SysOp` — one instruction

```lean
structure SysOp where
  kind    : SysOpKind
  qubits  : List IdxExpr      -- explicitly named sites
  startAt : Time              -- WHEN, declared not inferred
  adaptive : Bool := false
```

**`qubits` are named, never fungible.** There is no "give me any ancilla". A resource model in which
qubits are interchangeable cannot see that two operations contend, and contention is most of what a
schedule is about.

**`startAt` is a field, not a decoration.** If the program did not declare *when*, the VM would have
to infer it, and the natural inference — laying operations back to back — makes every schedule
trivially conflict-free, so the ownership check proves nothing.
`derived_sequential_time_is_vacuous` proves exactly that, for the **sequential** derivation, over
the Lean trace model (`VM.Occ` / `VM.Trace` / `traceOK`). **The program declares WHEN; the machine
declares HOW LONG; the VM checks OWNERSHIP.**

⚠ Two limits on how much that theorem carries, since it sits next to a design claim. It quantifies
over one derivation rule; it says nothing about ASAP or list scheduling over declared dependences,
which is the standard alternative and is *not* vacuous — so "the only inference available" was
rhetoric next to a theorem citation. And `VM.lean` and `Schedule.lean` never mention `SysProg`:
**no `SysProg → Trace` denotation exists**, so this is a design argument about `SysProg`, not a
theorem about it.

**`adaptive` marks a reaction-limited operation.** Its measurement *basis* comes from a previous
outcome, so it cannot start until that outcome has been collected, decoded and decided — the
control-system reaction time. An operation *not* marked adaptive is Pauli-frame corrected: the
previous outcome is folded into the classical frame and it waits only for the wire. Without this
bit, ordering could be expressed *only* by making one operation hold a wire another wanted, and a
reaction-limited schedule is literally inexpressible.

### 1.5 `SysProg` — the program

```lean
inductive SysProg where
  | skip
  | op (o : SysOp)
  | seq (a b : SysProg)
  | forRange (v : String) (lo hi : IdxExpr) (period : Time) (body : SysProg)
```

**`forRange` carries a `period`.** This is the single most important design decision. The period is
the stride between consecutive trips, and it is what makes an affine schedule expressible without
unrolling. Consequences:

- The printed program is **bounded**: a loop prints its body once, so an RSA-2048 program is the
  same handful of lines as a toy one. This is a fact about the **type** — `SysProg.pretty` takes no
  environment, so the same text serves every binding; `nodes_independent_of_bounds` records that the
  node count does not read the loop bounds. ⚠ It is not a theorem relating the listing's *length*
  to its parameters, and no such theorem exists: `ShorSchedule.lean` says outright that one "would
  reduce to `X = X` and prove nothing".
- It creates a proof obligation — *does the body fit inside its own period?* — which is exactly the
  cross-trip conflict-freedom condition.
- Trip `i` runs at base offset `i · period` using the **absolute** loop index, and `lo`/`hi`/`period`
  are evaluated *before* the loop variable is bound. Both engines reproduce this exactly — except for
  a loop variable that **shadows** an enclosing one, which the summarizer now refuses. ⚠ It used to
  *answer*, wrongly: the iteration space is keyed by name, so the inner bound became `t ≤ t − 1`, the
  domain collapsed, and a three-event program summarised to `events = 0`. A silent under-count, in
  the direction that flatters a resource claim, that `difftest` could not generate because its
  generator drew loop variables only from the names not already in scope. Both are fixed.

### 1.6 The printed form

The audited artifact is text, and it round-trips:

```
# schedule d=27 react=10 factories=1
for j in 0 ..< R every A*(T*1080)cy:
  for a in 0 ..< A every T*1080cy:
    for t in 0 ..< T every 1080cy:
      @0cy  request_magic  factory=0  adaptive=1  [q[j], q[R + T + A + 0]]
      @135cy  request_magic  factory=0  adaptive=1  [q[R + t], q[R + T + A + 1]]
```

That is the head of `shor_compiled.sysprog`, verbatim. ⚠ An earlier version of this document
hand-aligned the columns and quoted stale bands and periods. `SysOp.pretty` emits **exactly two
spaces** between fields and never column-pads; in a section whose whole argument is that the printed
form *is* the audited artifact, a prettified excerpt is the one thing that costs credibility.

Structure comes from **indentation** (a loop owns every more-indented line). An earlier printer put
the body at the same depth as the header, which made "where does the body end" unrecoverable — the
listing could not be parsed back, and a printed form that cannot be read is not an audit artifact.
The parser is written against the *printed form*, not the Lean source, deliberately: a parser
derived from the definitions it checks would be no evidence.

---

## 2. How the virtual machine works

### 2.1 Two engines, and why

| | |
|---|---|
| **expander** (`parametric.py`) | Flattens the program into concrete events — every trip, no shortcut — and simulates. Obviously correct; hopeless at scale. |
| **summarizer** (`summary.py`) | Walks the *program*: time independent of the modexp **trip counts**, and linear in the number of **distinct sites**. ~0.2 s for the modexp limb and ~0.7 s for the whole RSA-2048 program. |

⚠ **"RSA-2048 in milliseconds" was too strong, in a way worth knowing.** `A` and `T` can move four
orders of magnitude at constant cost — that is the real claim, and it holds. `R` cannot: it is
simultaneously the register width and the IQFT's outer trip count, so `_union_size` materialises a
site set that grows with it. Measured on `ge2021-d27-1factory`:

| | R = 4,096 | R = 32,768 | R = 262,144 |
|---|---|---|---|
| `shor_modexp` | 0.20 s | 0.23 s | 0.20 s |
| `shor_full` | 0.67 s | 3.23 s | **REFUSED** (23 s, `MATERIALIZE_CAP`) |

That ceiling is only ~64× above the RSA binding — precisely the "bound that only bites late" that
`crosscheck_scale`'s own header warns about and does not test.

The summarizer is what we must trust at RSA-2048, where nothing can check it — so it is checked
*everywhere else*. `difftest.py` generates random loop nests with random affine indices, periods,
capacities, failure rates, `adaptive` and `factory` operands, runs both, and demands **exact**
agreement on every field and on the fault raised. **2000 cases: 1563 agree, 0 mismatch, 437
refused** — and of those agreements, **173 compare every report field** while 1390 compare only the
fault kind.

⚠ **That split is the honest number.** `one_case` returns `agree` as soon as two fault-kind strings
match, before it reaches the report fields. A shared fault kind says both engines rejected the same
program; only a field-by-field match exercises the counting, profiling and occupancy arithmetic —
the part that must be trusted at RSA-2048. Quoting 1569 as arithmetic evidence overstates it by
about 10×, so `difftest` now prints both lines.

This discipline has repeatedly caught real errors in the summarizer, including four separate
unsoundnesses in a single feature. **It has two structural blind spots, worth stating plainly:**

1. It compares two *engines*, so an error in the shared physics is invisible to it. The syndrome
   model was wrong by a factor of 2,562 for exactly this reason, and reading the paper — not
   testing — found it. (That factor is historical: 2,912 checks/cycle over the 4 patches an
   operation happened to hold, against 7,459,816 over the 10,247 the program allocates. Adding the
   factory bank and routing area later raised the correct figure again, to 7,526,064 on
   `ge2021-d27-1factory`, so nothing the VM prints today equals either number.) The most literal case was `peak_decoder_backlog`, a hardcoded `0` in **both**
   engines that `difftest`'s field-by-field agreement duly certified; it has been removed.
2. **Coverage — one generator cannot reach the tail.** The check order means the early, cheap faults
   mask the later ones: on `--shapes any`, `AliasedSites` (423), `ResourceConflict` (358) and
   `BoardOverflow` (296) fire before distance, syndrome, reaction and magic are ever reached, and
   `RoutingCongestion` — checked last — fires **zero** times in 2000 cases. ⚠ That masking hid a
   **real disagreement**: a `MagicNotReady` the summarizer answered `OK` on, invisible because every
   generated `request_magic` carries a `factory=` operand and `FactoryConflict` fires two checks
   earlier. `--shapes late` builds programs to survive the early checks and reaches the tail —
   7,118 field-by-field agreements over 25,000 cases against 173 over 2,000, and `--shapes
   late-symbolic` adds 3,522 on genuinely affine programs. Both are run, plus
   `tests/test_parametric_faults.py` (55 directed tests with negative controls) and
   `tests/test_parameter_sensitivity.py` (36).

### 2.2 What the summarizer does instead of expanding

Four facts, each **either checked at run time or gated by a checked precondition** — fact 1 rests
on `_lin` refusing non-affine forms and `_range_sign` refusing a trip count that changes sign, with
the summation itself exact rational arithmetic:

1. **Counts are closed forms.** Events, syscalls, wall clock and occupancy·time are sums or maxima
   of affine functions over the iteration space. For a *triangular* nest (the inverse QFT) that
   space is not a box, so counting uses nested symbolic summation with exact rational coefficients —
   `Σᵢ Σₖ (2i−2k−2) = (R³−3R²+2R)/3`.
2. **Occupancy repeats.** When a loop's period is at least its body's span the trips are
   time-disjoint translates, so the peak is the body's peak *whatever the trip count* — which is why
   `n = 10¹⁰` costs the same as `n = 3`. ⚠ This used to claim a second mechanism, a clamped backlog
   recurrence iterated to a fixed point. That code existed and was never reached from `summarize`;
   it is deleted. Since the syndrome load became constant (charged on every *allocated* patch, and
   the IR has no alloc/free), the decoder needs no recurrence at all — it is one comparison.
3. **Ownership is small integer feasibility.** Two operations conflict iff some binding makes their
   qubit indices equal *and* their intervals overlap: an affine system over bounded integers, whose
   size depends on loop **depth**, not on trip counts. Solved by `solver.py` (unit-coefficient
   elimination → difference substitution → interval propagation → bounded DFS).

⚠ The occupancy profile counts `len(op.qubits)` per event, which is why one profile serves every
trip even though the qubit *identities* differ. That is sound **only because** the conflict check
has already established that time-overlapping events hold disjoint qubits. The conflict pass
therefore runs first, and not only to report faults.

4. **The iteration space is a POLYHEDRON, not a box.** `k < i` is a fact about every binding and
   `solver.Domain` carries it. Without it `2i − 2k − 2` is a truncated subtraction that might go
   negative and the engine must refuse; with it the sign is decided at once. This is the whole
   difference between pricing the inverse QFT and refusing it.

**Exact or refuse.** Anything the method cannot decide exactly raises `Unsupported` and the caller
falls back to the expander. A refusal is never an answer. Refusal rate: 22% on adversarial random
programs, **0% on the checked-in listings *against the machine each was written for***.
⚠ `shor_full_28factories.sysprog` does not price on the 1-factory preset: it is a hard
**`ScheduleMismatch`**, because the listing declares `factories=28`. On the 28-factory preset it is
a **refusal** — 62 states delivered per 312-cycle repeat against 8 consumed, so the buffer climbs to
the declared capacity and this engine will not carry an unclamped running total. An earlier draft
attributed one reason to both, and called a fault a refusal.

⚠ **And it now PRICES on `unconstrained`, where it used to refuse.** That preset declares no bank,
and `factory_period` is derived (`⌈latency/count⌉`), so an undeclared count leaves the supply ledger
with nothing to enforce. The change is a consequence of removing the second model of the delivery
period, not a relaxation aimed at this listing; it is recorded because a documented refusal
disappearing silently is exactly the drift this pair of documents exists to catch.

### 2.3 What the VM checks — the fault table

*Space, time, ownership*
- `ZeroDuration` — an operation of length 0 (the classic way to hide a conflict)
- `AliasedSites` — one operation names the same wire twice, i.e. two operands are one wire
- `ResourceConflict` — two operations overlap in time and share a wire
- `BoardOverflow` — required patches exceed the declared device

*Data causality* — the VM's answer to "where did this data come from?"
- `DecodeOfNothing` — a decode with no undecoded syndrome to retire
- `RoundsMismatch` — declared `rounds=r` ≠ what actually accumulated
- `DecodeOverdue` — syndrome accumulating faster than it is decoded, **or** a program that ends
  with syndrome still undecoded (two raise sites, one name). Both are gated on a declared
  `max_undecoded_rounds`, so a machine declaring none accepts a program that never decodes.
- `MergeTooShort` — a measured operation shorter than the rounds ITS OWN GADGET needs
  (`rounds_per_logical_op`, defaulting to `distance`). ⚠ It used to read `distance` outright, which
  hard-codes lattice surgery as a universal law and rejected Cain–Xu 2026's own shipped, costed
  architecture (`τ_s ≈ 2d_p/3` = 14 cycles at `d_p = 20`) as unsound.
- `ReactionViolation` — an adaptive operation starting before its predecessor's outcome resolves

*Supply*
- `MagicNotReady` — a magic state consumed before the bank could make it
- `FactoryConflict` — one factory booked by two requests at once
- ⚠ `FactoryStarved` **no longer exists**. It compared peak concurrent requests against the bank
  size, and became unreachable once membership was enforced: concurrent requests carry distinct
  indices from a set of size `F`, so exceeding `F` is impossible. A check that cannot fire is a
  claim, not a check — the same rule this document applies to the classical-service gates.

*Classical service and routing*
- `SyndromeOverflow` — readout rate exceeds the declared link (`link_bits_per_s × readout_lanes`)
- `DecoderOverflow` — the backlog passes the decoder queue **inside the program's horizon**.
  ⚠ It used to fire on `arrivals > service` alone and read `decoder_queue` only inside its own
  message — which named the cycle `Q // rate + 1` while faulting whether or not the run reached it.
  Honouring the horizon makes the queue decide something and is strictly **more permissive**;
  `decoder_queue = None` reads as zero and reproduces the old behaviour.
- `RoutingCongestion` — more lattice-surgery corridors open at once than the machine declares
  channels. ⚠ A count of **merges**, not a geometry and not transport: whether a corridor *reaches*
  a patch is not expressible in this IR.

*Provenance and the bank*
- `ScheduleMismatch` — the listing declares `# schedule d=… react=… factories=…` and the machine
  disagrees. ⚠ A schedule's spacing and periods are *literals*; without this, a d=27 schedule was
  priced as a d=51 schedule. Asymmetric on the bank size: fewer factories than declared is
  conservative and allowed.
- `FactoryOutOfRange` — a `factory=` operand names a position the declared bank does not have.
  ⚠ Double-booking was checked and membership was not, so `factory=999` passed both engines.
  ⚠ `FactoryStarved` was **deleted**: with membership and no-double-booking both enforced,
  concurrent requests carry distinct indices from a set of size `F`, so exceeding `F` is
  unreachable. A check that cannot fire is a claim, not a check.

*Front end*
- `ParseError` — the listing is not in the printed form: an unknown opcode, an operand the opcode
  does not accept, a **required operand missing**, a site not written `q[expr]`, or a time in the
  wrong unit. ⚠ This is where §1.2's unit discipline is actually enforced.
- `BadMachine` — the machine record names no known preset or is missing a required field (a missing
  duration would otherwise read as 0)
- `BadProgram` — the program is not a well-formed node list
- `UnboundParameter` — the listing reads a name with no binding (which would silently be 0). ⚠ This
  used to scan indices and start times but **not operands**, so `adaptive=ZZ` with `ZZ` unbound read
  as 0 and silently switched the reaction obligation *off*, and `rounds=ZZ` made a decode retire an
  unchecked count.
- `Unsupported` — the summarizer refuses; fall back to the expander

### 2.3b Every fault in that table has been exhibited

A fault that cannot be triggered is worse than a missing one: it reads as a guarantee and is not.
Each was raised by a concrete program, and each is now a **regression** in
`tests/test_parametric_faults.py` (55 tests) rather than a table someone typed once.

⚠ **Five of them need a machine record built for the purpose**, and the table gives this away — "a
machine declaring `gate1q: 0`", "`syndrome_bandwidth = 1`", "`decoder_service = 1`", "`gate2q: 1`
at `d = 27`". No *pricing* preset declares a zero duration or a merge shorter than `d`
(`durations['gate2q'] == distance` exactly), so `ZeroDuration` and `MergeTooShort` cannot fire on
one. The code's own rule — *a check no preset enables is a claim, not a check* — applies to those.
The classical-service gates were in the same position and no longer are: `ge2021-d27-derived`
declares a link and a decoder derived from its own `ReactionModel`, and overflows both.

| fault | how it was triggered |
|---|---|
| `ZeroDuration` | a machine declaring `gate1q: 0` |
| `AliasedSites` | `gate2q [q[0], q[0]]` |
| `ResourceConflict` | two `gate2q` one cycle apart sharing `q[0]` |
| `BoardOverflow` | the same program against a 100-physical-qubit device |
| `DecodeOfNothing` | `decode_syndrome rounds=27 [q[0]]` with nothing measured |
| `RoundsMismatch` | a 27-round merge followed by `rounds=99` |
| `DecodeOverdue` | 40 merges on one wire, never decoded |
| `MergeTooShort` | a machine declaring `gate2q: 1` at `d = 27` |
| `ReactionViolation` | an `adaptive=1` request 30 cycles after one that resolves at 39 |
| `MagicNotReady` | a request at cycle 0 against a cold bank delivering every 500 cycles |
| `FactoryConflict` | two requests one cycle apart both naming `factory=0` |
| `FactoryOutOfRange` | `request_magic factory=999` against a one-factory bank |
| `ScheduleMismatch` | a listing declaring `d=27` run on a `d=51` machine |
| `SyndromeOverflow` | `syndrome_bandwidth = 1` |
| `DecoderOverflow` | `decoder_service = 1, decoder_queue = 10` |
| `UnboundParameter` | a listing reading `q[Z]` with no `-P Z=…` |
| `Unsupported` | `q[3 - i]` — a subtraction that truncates on part of the loop range |

⚠ One negative result worth recording, because it shows where the boundary actually is: `q[3 - R]`
with `R` a bound parameter does **not** refuse. The subtraction is constant there, so the analyser
decides it exactly. Only a subtraction whose sign varies *across the iteration space* is refused.

### 2.4 The causality model

A surface-code patch emits one round of syndrome per cycle for as long as an operation holds it, and
that syndrome must be collected and decoded or the patch is unprotected. So:

- every cycle an operation holds a wire adds one **round** to that wire's undecoded backlog;
- `decode_syndrome rounds=r` retires exactly `r` from each named wire, and **`r` must equal what
  accumulated**;
- retiring zero is a fault; exceeding `max_undecoded_rounds` is a fault.

⚠ **Self-decoding operations.** `request_magic`, `request_ancilla`, `gate1q` and
`pauli_frame_update` leave no lattice-surgery measurement record (`PRODUCES_RECORD = {measure,
gate2q, transit}`), so they accumulate no decode obligation. For `gate1q` and `pauli_frame_update`
that is a fact about the operation. For `request_magic` it is a **modelling choice** and should be
attacked as one: an injection does involve a measured merge, and its reaction is modelled as a
*resolve delay* rather than as a decode obligation. If it should carry an obligation, the Shor
figures change — every shipped listing is `request_magic`.

⚠ The reason given here used to be different and false: that `request_magic`'s duration is
`d + 2 + reaction + magic wait` and therefore already contains its decode. It is `d + 2`; the
reaction lives in the separate `resolve_extra` field. That formula had been deleted from the code
two refactors earlier and survived in two docstrings as the *justification* for a modelling choice,
which is worse than no justification because it reads as a derivation.

⚠ **And the backlog model contradicts the rate model, deliberately.** The backlog above charges only
the cycles an operation *holds* a wire, while §3.1's syndrome rate charges every *allocated* patch
on the ground that a patch is measured every round regardless. So `DecodeOverdue` cannot fire on an
idle patch even while that patch is counted in `peak_syndrome_per_cycle`. Reconciling them would
mean charging idle patches a per-cycle obligation, which no shipped listing would survive.

**Magic supply.** A factory bank runs *continuously*, banking states before any system call asks for
one. The machine declares a delivery period, an initial (warm-start) buffer and a capacity;
`request_magic` consumes, and finding the buffer empty is a fault, not a wait. Distillation is
probabilistic: with success probability `p` the effective interval is the **mean** attempts-to-
success, `⌈period/p⌉`, deterministic so both engines stay comparable.

⚠ This was described as the *conservative* model, "every `⌈1/p⌉`-th attempt assumed to succeed".
That names a different and genuinely pessimistic formula, `period·⌈1/p⌉`: at `p = 9/10` and
`period = 135` it gives 270 where the code gives 150, and they coincide only when `1/p` is an
integer. A mean-rate model is *optimistic* relative to it. **Variance is not modelled** either, and
every shipped preset now **declares** `factory_success = 1/1`, so `p = 1` is a written-down
choice rather than an absence — which is what made the parameter inert before. ⚠ It is still `p = 1`:
nothing here models a factory that discards.

---

## 3. How the system-level model works

### 3.1 The machine is one declared record — `SystemParams`

Everything about the hardware is declared **once**, in `ftq_vm/backend/system_params.py`.
`parametric.Machine` and `reaction.ReactionModel` are **derived views** of it: `SystemParams.machine`
is how every shipped preset is built, and `Machine.params` points back at the declaration.

⚠ **They used to be two records describing different computers**, 29 fields and 8, with the same
physical quantity appearing in both and converted by hand. That is this repository's most expensive
recurring defect and the register is long: a **894×** decoder discrepancy (`decoder_checks_per_s`,
the plant *one merge's reaction* gets, against `decoder_service`, what the *whole board* must
retire), **140 vs 135** on the factory latency (`period × count` re-multiplying a rounded quotient),
**1404 vs 728** checks per patch per round across the Lean/Python boundary, and a `request_magic`
duration that was the bank's *delivery period* used as a wire hold.

**If a quantity is computable, it is a `@property`, not a field.** Nothing below is stored twice:

| declared | derived from it |
|---|---|
| `qubits_per_block` (n), `logical_per_block` (k) | `qubits_per_logical = ⌈n/k⌉`, `physical_for` |
| `checks_per_block` | `checks_per_round = ⌈checks_per_block/k⌉`, `checks_for` |
| `factory_latency`, `factory_count` | `factory_period = ⌈latency/count⌉` |
| `link_bits_per_s`, `bits_per_check`, `readout_lanes` | `syndrome_bandwidth` |
| `decoder_throughput`, `decoder_instances` | `decoder_service` |
| `trigger_ns`, `propagation_ns`, `decide_ns`, `patches_per_merge` | the `Reaction` breakdown |
| `assumed_reaction_ns`, `derive_reaction` | the per-opcode `resolve` delay = `⌈ns/cycle_ns⌉` |
| `rounds_per_logical_op`, `distance` | `op_rounds` |

The rest are genuine declarations: `cycle_ns`, the per-opcode `op_cycles` hold table,
`physical_qubits`, `routing_tiles`, `routing_channels`, `decoder_queue`, `factory_tiles_each`,
`factory_initial`, `factory_capacity`, `factory_success_num/den`, `max_undecoded_rounds`.

**And every one of them binds.** `tests/test_parameter_sensitivity.py` perturbs each field alone
across nine probe machines and four programs and requires a reported figure to move or a fault to
appear or disappear. 31 of 31 non-identity fields bind, all at the strong grade (a fault moves);
`INERT_ALLOWED` holds one entry, `name`. Five fields failed that test when it was written — see
`docs/design/SYSTEM_MODEL_ASSUMPTIONS.md` A13–A15 for what each was given instead of a docstring.

⚠ **`None` means NOT DECLARED, and that is not the same as infinite.** These once defaulted to
`10**9` "to be generous", and the diagnostic then printed *"decoder utilisation 0.0003%"* — a
percentage whose denominator had been invented in the same file. A capacity nobody has sourced now
reads as undeclared, the ratio is skipped, and the corresponding gate is reported inactive.

⚠ **The rule is one-sided.** An undeclared *capacity* skips its check; an undeclared *demand* term
is charged as **zero**. `bank_tiles` returns 0 when either factory field is `None`, and
`ge2021-d27-1factory` — the preset every reported figure is produced on — declares no
`routing_tiles` and no `physical_qubits`, so the third term of the three-term board is silently 0
there. The diagnostic now prints the three terms and names the undeclared ones. `_surface` also
*supplies* four causality defaults nobody declared (`max_undecoded_rounds = d`, `factory_period`,
`factory_initial`, `factory_capacity`); those are deliberate and defended in the code, but they are
defaults, not declarations.

**Space is charged on three terms**, because the paper's board has three: the program's own patches,
the distillation bank (`factory_count × factory_tiles_each`), and the routing/fixup area. Counting
only the first made a bank of 1 and a bank of 28 cost the same board.

⚠ **Routing was area and syndrome, never contention** — yet in GE2021's layout the routing region is
the contended thing, and Lean already declared the capacity (`Machine.routingBandwidth`, "corridors
open at once", pinned to 1 by `SystemGaps.routing_is_serial`) with no VM counterpart.
`routing_channels` closes that. ⚠ **And its first version counted `transit` operations, which no
shipped listing contains** — all seventeen are `request_magic` or `measure`/`decode_syndrome` — so
the gate was tested code no reported figure depended on. `parametric.routing_load` now charges one
corridor to every `transit` **and to every `gate2q`/`measure`/`request_magic` that names more than
one site**, because a multi-patch operation is a lattice-surgery merge and a merge joins its patches
through the routing region. The demand is a reported field (`Report.peak_routing`), so a capacity can
be sized against it. It is a **count of merges**, not a geometry and not transport: nothing *moves* a
patch unless the program says `transit`, and whether a corridor can *reach* a given patch is not
expressible in this IR.

**And the machine is no longer surface-only.** Every preset used to be built by `_surface`, so a
check that read `distance` where it meant *rounds per logical operation* could not be told apart
from a correct one — and `MergeTooShort` was exactly that check. `cainxu-lp-d20` ships as a
non-surface machine (Cain–Xu 2026's lp₂₀^{3,5} = [[1122, 148, ≤20]], `τ_s = 14` cycles, a **1 ms**
cycle) built by a constructor that is not `_surface`, so surface is now an instance rather than the
model. ⚠ It declares no link, no decoder and **no reaction**, because its source paper states none —
which means `ReactionViolation` cannot fire on it, a real loss of coverage reported as one.

**Syndrome is charged on every allocated patch, not the busy ones.** A patch is measured every round
whether or not an operation names it. Since the IR has no alloc/free the allocated set is constant,
which collapses the decoder analysis from a segment integration to one comparison — and is why there
is no *peak backlog* to report: a constant arrival rate against a constant service either never
backlogs or diverges without bound, and the divergent case is `DecoderOverflow`.

### 3.2 Reaction time is **derived**, not assumed

Both Gidney papers assume a 10 µs control-system reaction time and let it carry the runtime of a
reaction-limited computation. GE2021 defines it operationally as: *trigger* the measurement,
*collect* the result, *error-correct* it, *decide* the next basis. Two of those four are not
constants — collecting and decoding both move `d · (d²−1) · patches` checks, i.e. they scale as
**d³** — and the paper itself flags that its estimate does not account for the reaction time staying
constant as `d` changes.

`reaction.py` therefore derives it:
`trigger + propagation + volume/bandwidth + volume/throughput + decide`, from a declared readout link
and decoder throughput. On a deliberately generous loop (100 Gbit/s readout, 10¹⁰ checks/s decoder):
**d=27 → 4.72 µs**, d=51 → 29.57 µs, d=101 → 227.04 µs. Run backwards, it yields the classical
performance the 10 µs *silently requires* — **8.19 Gbit/s and 8.19 Gcheck/s at d=27** — a number
neither paper states.

⚠ **`volume/throughput` is a lower bound only for a decoder that starts after the last round.** A
merge's syndrome is *produced* over `d` rounds (27 µs at d=27) and a streaming/sliding-window decoder
consumes it as it arrives, so its post-measurement latency is one *window*, not the merge. Measured
against the merge's own duration, `collect + correct` is 0.16× at d=27 and 0.57× at d=51 — so in
that regime the derivation is an **upper** bound, and this document previously asserted the opposite
direction as "the honest one". The discipline-independent statement is the **streaming threshold**:
this loop cannot ship-and-decode one merge in real time from **d = 68**.

⚠ **And the d³ is conditional on fixed classical hardware.** Per unit device area the requirement is
nearly d-independent (`(d−1)/(2(d+1)) → ½`). With per-physical-qubit rates anchored at d=27
(`reaction.area_scaled`), d=51 lands at **8.86 µs — under the assumed 10** — and the 10 µs crossing
moves from **d=36 to d=58**. ⚠ The fixed-hardware crossing is d=36, not d=51: d=51 is merely the
first *sampled* distance that exceeds 10 µs, so quoting "51 → 58" understates the concession. "d=27 is defensible" and "d=101 is over" survive both readings; **"d=51 is 3.0× over" does
not.**

⚠ The `2` in `d·(d²−1)·patches` is `ReactionModel.patches_per_merge`, sourced to this repo's own
routing convention (`RoutingContract.lean`), not to either paper — and it *excludes* the highway tile
its own comment named, so it is a floor. At 3 the figures rise ~1.5× (6.89 / 44.16 / 340.37 µs;
12.29 Gbit/s implied).

⚠ `transit_ns` was declared, documented as kept in a separate field "so that it cannot hide inside a
headline", and then omitted from the total, from `parts()` and from the backwards budget. A term
kept separate and never summed is *dropped* from the headline, and it moved both quoted directions
the way that flattered the papers: the forward figure was 200 ns low (4.52 µs was quoted), and the
backwards figures were computed against a budget 200 ns larger than the model's own parts allow.

⚠ **And the two halves of the machine used to describe different computers.** The reaction
derivation shipped syndrome over `link_bits_per_s` while `Machine.syndrome_bandwidth` — the field
the *board* check reads — was `None` on every shipped preset, so `SyndromeOverflow` and
`DecoderOverflow` could not fire on any checked-in configuration. One `ReactionModel` now feeds both
(`reaction.classical_service`). The consequence is a finding, not a bug: 100 Gbit/s is 100,000
checks/cycle at a 1 µs cycle, and the headline board of 12,276 tiles produces 8,936,928 — **89×
over**. The pricing presets still declare no control loop, which is the papers' own posture.

⚠ **That finding rests on equating two different notions of "the decoder", now declared rather than
silent.** `derive` reads the declared rates as the plant *one merge's reaction* gets;
`classical_service` turns the same numbers into a *board-wide steady-state* rate. The two readings
differ by 894× at d=27 and 12,522× at d=101. `board_plant_multiple` names the choice and ships at 1,
so every figure is unchanged — but the assumption producing the headline is now attackable.

### 3.3 The diagnosis layer

`diagnose.py` turns the VM's counters into engineering quantities: device occupancy, peak
transmission rate, total syndrome volume, decoder throughput required, factory concurrency and
Little's-law sizing, per-opcode breakdown. It is deliberately separate from the engines — the VM
core must not learn what a "T factory" is — and every place an assumption enters (bits per check,
Little's law) is labelled at the point of use.

⚠ **Being separate is also how it went stale.** Its SYNDROME section still described a *busy-only*
model the engines had stopped using: it annotated the peak rate "= peak N live sites × 728", then
re-derived an all-allocated figure below and warned the gate was "optimistic by Nx" — which, once
the engines already charged every allocated patch, computed to **1×** and printed as such beside a
number it had itself produced. `difftest` structurally cannot catch this: it compares two engines,
and the diagnosis is neither. The section now reports the decomposition — program sites + factory
bank + routing — and names which terms are undeclared.

---

## 4. The compiler: from source program to schedule

`FormalRV/System/Compile.lean` — `sched (d react F : Nat) : QecProgS → SysProg`, where `F` is the
factory count feeding `strideF d react F = max (stride d react) ⌈135/F⌉`. `F` is load-bearing:
without it the compiler was **bank-blind** and emitted a schedule drawing 8 magic states per 312
cycles from a bank that makes 2.

Structure-preserving: `seq ↦ seq` with the second operand **shifted** past the first;
`forRange ↦ forRange` with the same variable, the same symbolic bounds, and a **period derived from
the body's own span**. A hand-written schedule can declare any period and the VM merely checks it; a
compiled one cannot declare a period the body does not fit in.

**Triangular nests.** A `forRange` has one period for all its trips, so a body whose span varies
with the loop variable (the IQFT: `rotWeight (i−k)`) needs a period that **dominates** every trip.
`spanCap` builds one syntactically — a variable becomes its bound, `a − b` becomes `a` since `Nat`
subtraction only decreases — and the result is an **upper bound**: the schedule is correct and may be
slower than optimal.

⚠ `pow` is not monotone in its exponent over `Nat` (`0⁰ = 1 > 0 = 0¹`), so exponents are left alone
and the soundness proof carries a side condition.

**14 theorems, `#verify_clean`.** The two that matter:

```
sched_matches_compiled : ∀ p env,
    progSyscalls env (sched d react F p) = progMagic env (compileK L dE p)
sched_period_dominates (hok : powOK v (spanE d react F body)) : ∀ i ≤ hi,
    (spanE d react F body).eval (upd env v i) ≤ (the period sched emits).eval env
```

The first says the schedule draws exactly the magic states the lattice-surgery lowering draws — ∀
program, layout, distance, parameters. The second discharges the compiler's central design claim,
and is stated over the expression `sched` *actually puts in the period field*
(`sched_period_is_the_bound`), not a reconstruction of it. `powOK` is the `pow` side condition above;
nothing discharges it for `shorI`, which satisfies it because none of its loop bounds is a `pow` —
inspection, not proof.

⚠ **The chain from that to "no cross-trip conflict" has three joints, and only one is a theorem.**

1. `sched_period_is_the_bound` pins the bound to the period field of a **top-level** `forRange`.
   `shorI` is a `seq`, so `(sched d react F shorI).periodOf = none` by definition, and every loop of
   `shorI` is *nested* — where `schedIn` emits `spanCapAll` over the whole enclosing context, not
   `spanCapCore`. That only makes the period larger, and no theorem states it. ⚠ "Larger is safe"
   holds only *for that loop*: `seq` used to shift its successor by `spanE`, which is SMALLER than
   the emitted period under nesting, so a statement after a nested loop was placed inside it.
   `emitSpan` now shifts by the emitted extent and `emitSpan_nil` proves the top level is
   unchanged — the shipped listing is byte-identical.
2. The period is derived from the **compiler's** duration model while the VM checks against the
   **machine's**. They agree at d=27 and nothing checks that they do — `_durations` carries the
   comment "⚠ THIS MUST MATCH `ShorSchedule.blockCyclesF` IN LEAN" precisely because nothing else
   does.
3. ✅ **CLOSED for a statement body.** `toTrace` denotes the compiled program as a `Trace` — the
   function that did not exist — and `compiled_body_no_cross_trip_conflict` applies the existing
   `body_fits_no_cross_trip_conflict` to it: no op of one trip conflicts with any op of the next, on
   the object `sched` emits, with no side condition. `schedStmt_ops_fit_span` discharges the
   hypothesis and `magicCCZ_ops_end_at` pins the tight value (974 of 1080 at d=27/F=1). The nested-`forRange` case is closed too: `toTrace`'s loop arm expands trips at the
   VM's own absolute offset and `forRange_trace_fits` bounds every trip by `hi · P`, at any depth.
   ⚠ Fixing that spec first exposed a latent under-count — offsets are absolute, so the extent is
   `hi · P`, not the `(hi − lo) · P` that `spanE` computed. And `opHold` versus `Machine.durations`
   (seam 2) is now checked at every run via the listing's `# holds` header.
4. **`spanCap`'s over-approximation.** Every runtime figure is an upper bound on *this schedule*,
   not a lower bound on the algorithm. Measurably so: the IQFT is ~6.0× padded, because `period` is
   a *field* of the loop and so cannot vary with the loop variable. Anyone reading these as
   algorithmic lower bounds is misreading, and the document should be blamed if that is easy to do.
5. **The `None` asymmetry (§3.1).** Undeclared demand is charged as zero, on the very preset the
   reported figures are produced on.
6. **The backlog/rate contradiction (§2.4 vs §3.1).** `DecodeOverdue` cannot fire on an idle patch
   that the syndrome rate is nevertheless charging.
7. **`board_plant_multiple = 1`.** The 89× classical-service finding is produced by asserting that
   the board's whole decoder plant is no bigger than one merge's slice. Both readings are
   defensible; the figure depends on which.
8. **The compiled block names one data wire; the hand-written one names three** (§4, seam 5). Not a
   5-tile difference: the two artifacts report 10,242 vs 10,247 distinct sites *and* **33.2×10¹² vs
   17.3×10¹² qubit-cycles — 1.92× on the occupancy integral**, which is the total syndrome volume
   the diagnosis reports. A modelling question moves a headline classical-side figure by a factor of
   two. Until it is settled, the hand-written listing is the authority for reported figures and the
   compiled one for the compiler theorems.

## 7. Reproducing

```
lake build FormalRV.System.Compile             # 14 theorems, #verify_clean
lake env lean --run scripts/DumpListings.lean  # emit the listings from shorI
python -m ftq_vm.backend.crosscheck_scale      # both engines + a LIVE run of estimate_costs.py
python -m ftq_vm.backend.roundtrip             # Lean prints -> parser -> VM
python -m ftq_vm.backend.crosscheck_shor       # VM vs the Lean figures
python -m ftq_vm.backend.difftest --cases 2000 # random-program differential test
python -m ftq_vm.backend.difftest --shapes late --cases 25000   # and the LATE checks
python -m pytest ftq_vm/backend/tests -q       # 309 tests; 55 fault table, 36 parameter sensitivity
python scripts/checks/check_layering.py
```

⚠ **Pin a commit before quoting any of these numbers.** Three headline figures in an earlier draft
of this document went stale while the tree moved under it, and a reviewer who runs the commands and
gets different numbers cannot tell "stale" from "wrong". The figures above were regenerated together
after the last code change.

⚠ Note what the pytest line did **not** used to cover: before `tests/test_parametric_faults.py`, all
188 tests exercised the *legacy* engine (`simulator.py`, `loader.py`, `factory.py`) and not one
imported `parametric`, `summary`, `causality` or `parse_listing`. Listing it under "Reproducing"
implied coverage of the parametric VM that did not exist.
