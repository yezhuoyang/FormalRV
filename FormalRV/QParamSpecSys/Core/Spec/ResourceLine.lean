import FormalRV.QParamSpecSys.Core.Spec.Invariants

/-!
# The `.sysprog` spec language: the `resource` line, bounds and the machine

The `resource` line read off the same text (`parseResource`); the three blocks, three questions
with one declaration mechanism (`specKeys`, `specSpecOK`, `specKeysPresent`); bounds `k_min` /
`k_max` beside every exact key, with the derived magic-supply floor (`magicSupplyFloorNs`,
`specFloors`, `specBoundsOK`, `scheduleIsVacuous`); the supply side as a `Machine` record
(`machineFits`, `paramsOfMachine`, `machineSupply`); every tunable read from the file, and the
refusal of one it ignores (`machineTunables`, `missingTunables`, `tunableConflicts`,
`specOfFile`); and the checks and printers (`specSysCostOK`, `resourceKeysPresent`, `renderSpec`,
`renderResource`).
-/

namespace FormalRV.QParamSpecSys

open FormalRV.System.SysProg FormalRV.QParamSys FormalRV.QParamSys.Parser
open FormalRV.QEC.Parametric

/-! ## §5. The `resource` line, read off the same text. -/

private def noComment (s : String) : String := (s.splitOn "#").headD s

/-- `<kw> { k: v, … }` — one reader for all three declaration blocks.  Tolerant of a block spanning
lines.

Generalised from `parseResource` rather than copied.  `resource`, `spec` and `machine` have the
same shape and three readers for one shape is how three blocks come to disagree about what a
trailing brace means. -/
def parseBlockKV (kw : String) (src : String) : List (String × Nat) :=
  if kw == "machine" then (parseMachineUnits src).toOption.getD [] else
  if kw == "spec" then (parseNamedResourceSpecs src).toOption.getD [] else
  let ls : List String := (src.splitOn "\n").filter (fun l => l.startsWith kw)
    |>.map (fun l => tr (noComment l))
  let bodies : List String := ls.filterMap (fun l =>
    if l.startsWith kw then
      let r := tr (drp kw.length l)
      let r := if r.startsWith "{" then tr (drp 1 r) else r
      let r := if r.endsWith "}" then tr (dpe 1 r) else r
      some r
    else none)
  (bodies.flatMap (fun b => b.splitOn ",")).filterMap (fun kv =>
    match kv.splitOn ":" with
    | [k, v] => ((tr v).toNat?).map (fun n => (tr k, n))
    | _      => none)

def parseResource (src : String) : List (String × Nat) := parseBlockKV "resource" src

/-- Look up a declared key. -/
def declared (rs : List (String × Nat)) (k : String) : Option Nat :=
  (rs.find? (fun p => p.1 == k)).map Prod.snd

/-! ## §5b. The three blocks — three questions, one declaration mechanism.

    resource { ops: 2049, gate2q: 912, … }        how much work?      counted, extensive
    spec     { peak_qubits: 44, runtime_us: … }   how big a machine?  computed, peaks
    machine  { qubits: 2048, decoders: 4, … }     what have we got?   given, the supply

**`resource` and `spec` are different kinds and must not share a block.**  Both are derived from
the parse, so folding the peaks into `resource` would have been one fewer production — but the two
answer different questions and a reader who adds them, or compares one file's `ops` against
another's `peak_qubits`, is making a category error the syntax should not permit.  A total is
additive across composition; a peak is a maximum.

**And `machine` is the only block that is not derived.**  It is an input — the assumption half,
exactly as `assumes`/`ensures` split at every layer above.  The obligation is then two-sided and
both sides are checked:

    spec = computed(listing)         ⇐ the listing does not misstate its own demand
    spec ≤ machine                   ⇐ the demand fits the supply

A listing with no `machine` block states no target and the second half passes vacuously.  That is
the same absent-declaration vacuity `resourceKeysPresent` exists for, and it is reported the same
way. -/

/-- The six spec columns as declarable keys.  `d` and `env` are the listing's own — a peak
computed at a different distance or parameter point is a number about a different schedule. -/
def specKeys (P : SysParams) (env : String → Nat) (p : SysProg) : List (String × Nat) :=
  let s := specOf P env p
  [("bandwidth_bits_us", s.bandwidth), ("runtime_ns", s.runtimeNs),
   ("peak_qubits", s.peakQubits), ("peak_width", s.peakWidth),
   ("peak_decoders", s.peakDecode), ("peak_factories", s.peakMagic),
   ("peak_routes", s.peakRoute),
   ("peak_gates", s.peakGates),
   -- The companion travels in the block, not in a comment.  `overlap: 0` beside
   --   `peak_decoders: 1` is what says the second is a claim about one instruction.
   ("overlap", s.overlap)]

def specKeyNames : List String :=
  ["bandwidth_bits_us", "runtime_ns", "peak_qubits", "peak_width", "peak_decoders",
   "peak_factories", "peak_routes", "peak_gates", "overlap"]

/-- **Every `spec` key the listing writes must equal what the walks compute.**

A key the listing does not write is not checked, so a listing writing nothing passes.  That is the
same absent-declaration vacuity `resourceKeysPresent` exists for, and `specKeysPresent` below is the
companion that makes it visible. -/
def specSpecOK (P : SysParams) (env : String → Nat) (p : SysProg) (ss : List (String × Nat)) :
    Bool :=
  (specKeys P env p).all (fun kv =>
    match declared ss kv.1 with
    | some dv => dv == kv.2
    | none    => true)

/-- **Which spec keys the listing actually writes — the anti-vacuity companion for `specSpecOK`.**

**It was missing, and it is the one companion this block did not have.**  The resource block has
`resourceKeysPresent`, the machine block has `machineKeysPresent`, and both are printed on every
build precisely so a green verdict cannot be read as "checked" when it means "compared nothing".
The `spec` block — the six quantities a machine is sized by — had no such companion, so
`specSpecOK … [] = true` and the build line still printed a confident `SPEC:` row computed from
the walk.  An empty declaration and a fully-checked one were indistinguishable in the report.

`specOf` is not consulted here.  Presence is a property of the text, and computing it from the
walk would make the companion agree with the thing it exists to audit. -/
def specKeysPresent (ss : List (String × Nat)) : List String :=
  specKeyNames.filter (fun k => (declared ss k).isSome)

/-! ## §5b′. Bounds — `k_min` / `k_max` beside every exact key.

**The nine `spec` keys are equalities, and an equality is a measurement of one schedule.**
`specSpecOK` compares `dv == kv.2`, so `runtime_ns: 6000` says *this listing, scheduled exactly as
written, has makespan 6000 ns*.  It cannot say "this program takes at most 6000 ns" (a claim a
different, worse schedule could still honour) and it cannot say "this program takes at least
4000 ns" (a claim about every schedule).  Those are the two directions a bound has, and neither was
writable.

So every column `k` gains two optional companions, **the direction in the name**:

| declared | asserts | checked against |
|---|---|---|
| `k: N`     | `N = quantity` | the walk's computed column (unchanged) |
| `k_max: N` | `quantity ≤ N` | the walk's computed column |
| `k_min: N` | `N ≤ quantity` | a **schedule-invariant floor**, never the computed column |

A listing may declare any subset of `{k, k_min, k_max}`; declaring none of them leaves the column
unchecked exactly as today, and `specBoundKeysPresent` is what says so out loud.

**Why the two directions are not symmetric — this is the whole point of the section.**

An upper bound is honestly witnessed by the listing's own schedule: this schedule exists and runs in
`runtimeNs`, so `runtimeNs ≤ N` really does establish "the program can be run in ≤ N".  The witness
is the artifact.

A lower bound is not.  `N ≤ (this listing's makespan)` says only that this arrangement is no faster
than `N` — reorder the instructions, overlap them, and the same program on the same machine beats
it.  Checked that way `runtime_ns_min` would be a statement about a text dressed as a statement
about a computation, and it would PASS on every listing whose author padded the start times.  That
is the vacuity this layer keeps re-learning (`specKeysPresent`, `Not_found -> Lit 0`), and it would
be the worst instance yet because the number would look like physics.

So a `k_min` is checked against a quantity that no reordering can change, and for `runtime_ns`
there is exactly one such quantity at this layer: **the magic-supply floor.**  The factories deliver
`factories` states every `magic_state_latency_ns`; a program drawing `magic` of them cannot finish
before they have been produced, in any order, at any width.

`magicSupplyFloorNs` below is `ceil(n / count) * period` (`magicSupplyUs` in
`FormalRV/QEC/Parametric/ResourceLayers.lean`), in nanoseconds, read off a `.sysprog`.  Nothing
here is proved about `SysProg` executions — this
layer has no `Exec`, so a `k_min` verdict is a `#guard`-grade computation over the parse, not a
theorem.  Said here so a green build line cannot be quoted as one.

And for the other eight columns there is no such floor, so `k_min` **refuses** on them.  A
schedule-invariant lower bound on `peak_qubits` would need a liveness argument no walk here makes
(reordering shortens lifetimes); on `peak_decoders`/`peak_routes`/`peak_gates`/`overlap` a fully
serial schedule drives every one of them to its minimum.  Inventing a floor to make the key "work"
would produce precisely the meaningless-but-green number this section exists to prevent, so the
table says `.error` and the checker names the column. -/

/-- **The magic-supply floor, in nanoseconds** — `ceil(magic / factories) * request_magic_ns`.

`magic` states drawn from `factories` factories, each taking `requestMagicNs` to produce one, take
at least this long to exist.  No schedule of this program on this machine can finish sooner,
whatever order it runs in and however wide it is: the bound mentions no start time and no width.

Total at `factories = 0`, where it answers `0`.  That is Lean's `n / 0 = 0`, not a floor, and it
is why `magicSupplyFloorOf` refuses on a zero factory count rather than calling this. -/
def magicSupplyFloorNs (magic factories requestMagicNs : Nat) : Nat :=
  ((magic + factories - 1) / factories) * requestMagicNs

/-- **The floor of a listing, or the name of what is missing.**

`magic` is the program's own draw count — the same `(costOf p).magic` that the
`resource { … magic: N … }` column is held equal to by `specSysCostOK`, so this is the listing's
declared magic count and not a second opinion about it.  `factories` and `magic_state_latency_ns`
come from the listing's own `machine { … }` block.

**The `Except` is the point.**  A listing with no `machine` block, or one missing either key, has
no floor — and a `runtime_ns_min` checked against a missing floor must refuse, never pass.  Every
arm below names the key it could not find, so the refusal is actionable. -/
def magicSupplyFloorOf (p : SysProg) (ms : List (String × Nat)) : Except String Nat :=
  match declared ms "factories", declared ms "magic_state_latency_ns" with
  | none,   _      => .error "the `machine { … }` block declares no `factories`"
  | some 0, _      => .error
    "the `machine { … }` block declares `factories: 0` — no supply, no floor"
  | _,      none   => .error "the `machine { … }` block declares no `magic_state_latency_ns`"
  | some F, some L => .ok (magicSupplyFloorNs (costOf p).magic F L)

/-- **The schedule-invariant floor of each spec column — the only quantity a `k_min` may be checked
against.**  One row per column, `.error` where no such floor exists at this layer.

The `.error` rows are not placeholders to be filled in later with the computed column.  Filling
one in that way would silently turn `k_min` into "N ≤ this schedule's own peak", which is the
statement §5b′ exists to forbid. -/
def specFloors (p : SysProg) (ms : List (String × Nat)) : List (String × Except String Nat) :=
  specKeyNames.map (fun k =>
    if k == "runtime_ns" then (k, magicSupplyFloorOf p ms)
    else (k, .error s!"no SCHEDULE-INVARIANT floor is defined for `{k}` at this layer — a serial \
                       reordering of this program drives that column to its minimum, so a bound \
                       checked against the computed value would be a claim about ONE schedule"))

/-- The bound keys a `spec` block may name — two per column, direction in the name. -/
def specBoundKeyNames : List String :=
  specKeyNames.flatMap (fun k => [k ++ "_min", k ++ "_max"])

/-- **The timing walk vanished while the program did not.**

`windows` skips a `forRange` whose trip count evaluates to `0`.  A listing whose loop bounds are
symbolic and which declares no `witness` grounds every variable to `0`, so every loop is skipped
and the whole program disappears from the timing walk — while `costOf` still counts its
instructions.  Measured on `Grover.sysprog`: `makespan = 0` with **31560** resolved ops, and no
`witness` line at all.

That makes every `k_max` trivially true.  `peak_qubits_max: 0`, `runtime_ns_max: 1` — anything at
all is `≥ 0`, so the bound is satisfied by a schedule that does not exist.  This is precisely the
vacuity `specKeysPresent` was written for, one layer down: not "compared nothing" but "compared
against nothing".  A bound adjudicated on an empty walk is not a weak bound, it is not a bound.

So a degenerate walk refuses every declared bound rather than satisfying it.  The two halves are
checked together deliberately: `runtimeNs = 0` alone is legitimate (`primer`'s body really is
`skip`, and `Pins.lean:44` says so), and `0 < ops` alone is the normal case.  It is the conjunction
— instructions that take no time — that says the walk lost the program. -/
def scheduleIsVacuous (P : SysParams) (env : String → Nat) (p : SysProg) : Bool :=
  (specOf P env p).runtimeNs == 0 && 0 < (costOf p).ops

/-- **Every declared bound that fails or cannot be evaluated** — `(key, why)`.  `[]` is the passing
verdict, and a failure names the gap rather than reporting a bare `false`.

A bound that cannot be evaluated is in this list.  It is a refusal, not a skip: the `none` arm
below (a key the listing does not write) is the only silent pass this mechanism has, and it stays
confined to keys the listing chose not to declare. -/
def specBoundFailures (P : SysParams) (env : String → Nat) (p : SysProg)
    (ms ss : List (String × Nat)) : List (String × String) :=
  let computed := specKeys P env p
  let floors := specFloors p ms
  -- The vacuity gate, before any direction is adjudicated.  See `scheduleIsVacuous`.
  if scheduleIsVacuous P env p then
    specBoundKeyNames.filterMap (fun bk =>
      (declared ss bk).map (fun _ =>
        (bk, "REFUSED — this listing's timing walk is EMPTY (makespan 0) while it resolves to               non-zero instructions, so no bound can be adjudicated against it.  Its loop bounds               are symbolic and no `witness` grounds them, so every loop is skipped.  Declare a               `witness` that binds the loop parameters, then the bound becomes meaningful.")))
  else
  specKeyNames.flatMap (fun k =>
    let upper : List (String × String) :=
      match declared ss (k ++ "_max") with
      | none => []
      | some n =>
        match (computed.find? (fun q => q.1 == k)).map Prod.snd with
        | some c =>
          if c ≤ n then []
          else [(k ++ "_max", s!"declares {k} ≤ {n}; this listing's own schedule computes {c}")]
        | none => [(k ++ "_max", s!"`{k}` is not a spec column")]
    let lower : List (String × String) :=
      match declared ss (k ++ "_min") with
      | none => []
      | some n =>
        match (floors.find? (fun q => q.1 == k)).map Prod.snd with
        | some (.ok fl) =>
          if n ≤ fl then []
          else [(k ++ "_min", s!"declares {n} ≤ {k}, but the SCHEDULE-INVARIANT floor is only \
                                 {fl} — the listing's own makespan is NOT admissible evidence here")]
        | some (.error e) => [(k ++ "_min", s!"CANNOT BE EVALUATED — {e}")]
        | none => [(k ++ "_min", s!"`{k}` is not a spec column")]
    upper ++ lower)

/-- **Every `k_min`/`k_max` the listing writes must hold.**  True when the listing declares no
bound at all — `specBoundKeysPresent` is the companion that makes that visible. -/
def specBoundsOK (P : SysParams) (env : String → Nat) (p : SysProg)
    (ms ss : List (String × Nat)) : Bool :=
  (specBoundFailures P env p ms ss).isEmpty

/-- **Which bound keys the listing actually writes — the anti-vacuity companion for
`specBoundsOK`.**

The same companion `specKeysPresent` is, for the same reason and with one extra edge.  Read that
docstring first: it exists because `specSpecOK … [] = true` printed a confident `SPEC:` row for a
listing that declared nothing, so "checked everything" and "compared nothing" were the same green.
A bound block is worse in that respect, because `specBoundsOK … [] = true` is the state of every
listing in the corpus today — no shipped `.sysprog` declares a single bound — so an unreported empty
verdict would read as "all bounds hold" on nine columns of nothing.

Presence is a property of the text.  `specFloors` is not consulted here, for the same reason
`specKeysPresent` does not consult `specOf`. -/
def specBoundKeysPresent (ss : List (String × Nat)) : List String :=
  specBoundKeyNames.filter (fun k => (declared ss k).isSome)


/-- The supply keys a `machine` block may name, each paired with the demand it bounds.

The pairing is the whole content of this table and it is written once.  A per-key `if` scattered
through the checker is how `decoders` comes to be compared against the bandwidth. -/
def supplyPairs (P : SysParams) (env : String → Nat) (p : SysProg) : List (String × Nat) :=
  let s := specOf P env p
  -- `decoders`, `bandwidth` and `routes` are gone — see the note above `machineSupply`.  Their
  --   Demand is still computed and still reported by `specKeys`; what is retired is comparing it
  --   against a ceiling this repository invented.
  [("qubits", s.peakQubits), ("factories", s.peakMagic),
   -- The control limit.  Demand is `peak_gates`; supply is what the hardware can drive at once.
   ("max_parallel_gates", s.peakGates)]

def machineKeyNames : List String :=
  ["qubits", "factories", "max_parallel_gates"]

/-- **The demands that do not fit** — key, supplied, demanded.  `[]` is the passing verdict, and a
failure names the gap rather than reporting a bare `false`. -/
def overSupply (P : SysParams) (env : String → Nat) (p : SysProg) (ms : List (String × Nat)) :
    List (String × Nat × Nat) :=
  (supplyPairs P env p).filterMap (fun kv =>
    match declared ms kv.1 with
    | some have_ => if kv.2 ≤ have_ then none else some (kv.1, have_, kv.2)
    | none => none)

def machineFits (P : SysParams) (env : String → Nat) (p : SysProg) (ms : List (String × Nat)) :
    Bool :=
  (overSupply P env p ms).isEmpty

/-- Which supply keys the listing actually declares.  The anti-vacuity companion for `machineFits`
— an empty list means the fit check compared nothing. -/
def machineKeysPresent (ms : List (String × Nat)) : List String :=
  machineKeyNames.filter (fun k => (declared ms k).isSome)

/-! ### The supply side is a `Machine`, not a set of numbers in a text file.

**This is the consolidation.**  `System/Machine.lean` has declared `maxPatches`,
`decoderService`, `factoryCount`, `syndromeBandwidth` and `routingBandwidth` all along — and nothing
read a `.sysprog`, so the system layer grew 46 superseded modules re-modelling those same quantities
with numbers that contradict each other (rival device totals 22 071 129 vs 19 248 768, rival factory
counts 1093 vs 28).  A `machine { … }` block whose numbers were invented here would be the
forty-seventh.

⇒ The block is the projection of a `Machine` record, and `Pins` holds the text and the record equal.
A listing that names a machine is naming one that exists in Lean. -/

/-- **The timing parameters of a `Machine`, total — no `Option`, no default.**

Every field is a projection, not a choice.  `decoderLatencyNs` is the machine's own
`reactionNs`; `magicLatencyNs` is `factoryPeriodCycles` at the machine's own cycle, so a preset that
changes its clock changes its distillation latency and the two cannot drift; `frameUpdateNs` is one
single-qubit gate, since a Pauli frame update is a classical bookkeeping step costed at that.

This is the bridge `paramsOf` could not be.  `paramsOf` reads a text and must return `Option`
because a text can under-declare; a `Machine` record cannot, so this one is total. -/
def paramsOfMachine (M : FormalRV.System.Machine.Machine) : SysParams :=
  { gate1qNs := M.gate1qNs, gate2qNs := M.gate2qNs, measureNs := M.measureNs,
    resetNs := M.resetNs, routeLatencyNs := M.routeLatencyNs,
    decoderLatencyNs := M.reactionNs,
    magicLatencyNs := M.factoryPeriodCycles * M.cycleTimeNs,
    frameUpdateNs := M.gate1qNs }

/-! ### Three `Machine` fields are not supply keys

`decoderService`, `syndromeBandwidth` and `routingBandwidth` each carry the same annotation on their
own declaration in `Machine.lean`:

    /-- ours, not the papers': checks per cycle the decoder retires. -/
    /-- ours: checks per cycle the readout link carries. -/
    /-- ours: corridors open at once. -/

They are this repository's quantities, not ones either paper states, so the `machine { … }` block
carries only the supply the papers name and a listing is not judged against them.

What this costs.  `machineFits` compares three axes, not six, so a listing oversubscribing the
decoder farm or the readout link is not refused — it is not asked.  `Schedule.capOf` returns
`none` for those axes, so `Schedule.unboundedAxes` reports 3, and the area half of
`Bounds.lowerBound` uses two of five constraints.  A lower bound over fewer axes is still a lower
bound (it can only get smaller), so it is weaker, not unsound, and `unboundedAxes` says by how
much.

The `Machine` fields remain; other modules read them.  Only their projection into the artifact is
absent. -/

/-- The supply a `Machine` offers, in the `machine { … }` block's own keys.

`runtime_us` is not a machine field and is deliberately absent: a machine does not impose a
deadline, a mission does.  A listing wanting one declares it in its own block, and `overSupply`
checks whatever is declared. -/
def machineSupply (M : FormalRV.System.Machine.Machine) : List (String × Nat) :=
  [("qubits", M.maxPatches), ("factories", M.factoryCount),
   ("max_parallel_gates", M.maxParallelGates)]

/-- **The machine's tunables** — the knobs that are not supply bounds but still parameterise every
check: the code distance, the reaction budget, the clock, and the factory latency.

They were scattered: `d`/`react`/`factories` in a `#` comment, the clock in a `#` comment nothing
parsed, and the distillation period as a Lean constant (`distillPeriod := 135`) no listing could
override.  A tunable that lives in the checker is not tunable.

`overSupply` looks up only the keys `supplyPairs` names, so these ride in the same block without
being read as ceilings — one block, one place a reader looks for "what machine is this", and no
second syntax for the half of a machine that is not a bound. -/
def machineTunables (M : FormalRV.System.Machine.Machine) : List (String × Nat) :=
  -- **`d` is gone from this block.**  A code distance is a QEC-layer parameter and the system
  --    layer knows hardware latencies and service capacities, not codes.  It was here only because
  --    `Compile.opHold` priced every duration in surface-code rounds; `opHoldNs` replaced that with
  --    atomic nanoseconds and nothing below needs a distance any more.
  [-- Atomic hardware, in nanoseconds — what a datasheet quotes.  The surface-code cycle is
   --   Derived from these (`Machine.derivedCycleNs`) and is deliberately not a key: a cycle is a
   --   Consequence of the hardware, not a knob, and declaring it would let a listing assert a cycle
   --   its own gate times contradict.
   ("gate1q_ns", M.gate1qNs), ("gate2q_ns", M.gate2qNs),
   ("measure_ns", M.measureNs), ("reset_ns", M.resetNs),
   -- Tunable constant latencies, in nanoseconds.
   -- `route_latency_ns` is constant in the operand count by design — see `Machine.routeLatencyNs`
   --   and the conflict it declares with `Compile.routeHold`'s affine `d + 3n`.
   ("route_latency_ns", M.routeLatencyNs),
   ("decoder_latency_ns", M.reactionNs),
   ("magic_state_latency_ns", M.factoryPeriodCycles * M.cycleTimeNs)]

/-- Render a `Machine` as the block a listing declares — so the text is generated from the record
and the two cannot drift.

`runtime_us` is gone.  A deadline is a property of a mission, not of a machine, and carrying it
here made `renderMachine` take an argument that had nothing to do with the record. -/
def renderMachine (M : FormalRV.System.Machine.Machine) : String :=
  "machine { " ++ String.intercalate ", "
    ((machineSupply M ++ machineTunables M).map
      (fun kv => kv.1 ++ ": " ++ toString kv.2 ++ " " ++
        (machineUnit kv.1).getD "UNSUPPORTED")) ++ " }"

/-! ### Every tunable is read from the file — the accessors, and the refusal.

**A tunable the listing declares and the checker ignores is worse than one it never declared.**
It reads as a knob and it is a decoration.  This layer shipped four of them:

| tunable | was | now |
|---|---|---|
| `d` | `f.header.d.getD 27` in `Spec`, `getD 3` in `Pins` — two defaults for one parameter | `dOf`, one accessor |
| cycle duration | written `# cycle = 1000 ns` in every listing, **parsed by nothing**; `.us` hard-coded | `cycleNsOf` |
| distillation period | `distillPeriod : Nat := 135`, a Lean constant | `distillOf`, from `machine { }` |
| `react`, `factories` | read from the header only | `reactOf` / `factoriesOf`, machine block first |

The machine block is consulted first AND the `#` header is the fallback, because the block is the
projection of a `Machine` record and the header is prose that predates it.  Where both are present
they must agree — `#sys_resource` refuses otherwise, which is the control that makes having two
places to write a number safe rather than merely convenient. -/

/-- `none` means the listing did not declare it.  Callers must refuse rather than default — a
default is how a listing gets priced at a distance it never named. -/
def tunable (f : SysFile) (ms : List (String × Nat)) (key : String) (fromHeader : Option Nat) :
    Option Nat :=
  match declared ms key with
  | some v => some v
  | none   => fromHeader

def dOf (f : SysFile) (ms : List (String × Nat)) : Option Nat :=
  tunable f ms "d" f.header.d
def reactOf (f : SysFile) (ms : List (String × Nat)) : Option Nat :=
  tunable f ms "decoder_latency_ns" f.header.react
def factoriesOf (f : SysFile) (ms : List (String × Nat)) : Option Nat :=
  tunable f ms "factories" f.header.factories
def cycleNsOf (f : SysFile) (ms : List (String × Nat)) : Option Nat :=
  tunable f ms "gate2q_ns" none
/-- No header fallback — the distillation period was never in the `#` lines.  It was the Lean
constant `distillPeriod := 135`, quoted from `Compile.strideF`; a listing on a machine with a
different factory latency could not say so. -/
def distillOf (f : SysFile) (ms : List (String × Nat)) : Option Nat :=
  declared ms "magic_state_latency_ns"

/-- **The tunables a listing must declare**, with what it declared.  `none` names the omission, so
a refusal can say which knob is missing rather than reporting a default that looked fine. -/
def missingTunables (f : SysFile) (ms : List (String × Nat)) : List String :=
  (([("decoder_latency_ns", reactOf f ms), ("factories", factoriesOf f ms),
     ("gate2q_ns", cycleNsOf f ms), ("magic_state_latency_ns", distillOf f ms)]).filter
      (fun kv => kv.2.isNone)).map Prod.fst

/-- Where a tunable is written twice, the two must agree.  Returns the disagreements as
`(key, header, machine block)`. -/
def tunableConflicts (f : SysFile) (ms : List (String × Nat)) : List (String × Nat × Nat) :=
  -- `("d", …)` appeared here twice and both rows were dead: `d` left `machineTunables` when
  --   the system layer stopped caring about code distance, so `declared ms "d"` is always `none`
  --   and neither row could ever fire.  A duplicate dead row is two ways to read a check as
  --   covering something it does not.
  ([("decoder_latency_ns", f.header.react), ("factories", f.header.factories)]).filterMap (fun kv =>
    match kv.2, declared ms kv.1 with
    | some hv, some mv => if hv == mv then none else some (kv.1, hv, mv)
    | _, _ => none)

/-- **The spec of a file, at its own declared distance and parameter point.**

This is the function every theorem must use.  Writing `specOf 3 f.env (resolved f)` in a theorem
hard-codes a machine parameter into a statement about a listing — the number `3` is then part of the
claim rather than read from the artifact, and the theorem stays true if the listing's `d` changes.
`dflt` is supplied by the caller, which is refusing on `missingTunables` before it gets here. -/
def specOfFile (f : SysFile) (ms : List (String × Nat)) (dflt : SysParams) : SysSpec :=
  specOf ((paramsOf ms).getD dflt) f.env (resolved f)

/-- **The spec of a file, read entirely from its own parse.**

This is the form a theorem must use.  It mentions no machine constant at all: the distance comes
from the listing's `# schedule d=…`, the parameter point from its `witness`, and the program from
its text.  A theorem written as `specOf 3 f.env (resolved f)` puts the number `3` into the claim —
it stays true if the listing's declared distance changes, which makes it a statement about an
arithmetic expression rather than about the artifact.

The `getD` is unreachable on any checked listing.  `#sys_resource` refuses a file whose tunables
are not declared (`missingTunables`), so by the time a theorem is stated about a corpus member the
`Option` is `some`.  Pin `f.header.d = some k` beside any use so a reader can see which distance
the figure is at — the value is in the artifact, not in the theorem. -/
def specOfHeader (f : SysFile) (P : SysParams) : SysSpec :=
  specOf P f.env (resolved f)

/-- The same, for the demand/supply verdict — supply from the machine block, distance from the
header, both parsed. -/
def machineFitsFile (f : SysFile) (P : SysParams) (ms : List (String × Nat)) : Bool :=
  machineFits P f.env (resolved f) ms

/-- Render the computed `spec` line, so a listing's declaration is derived from its own parse.

**It emits the nine exact keys and no `k_min`/`k_max`, deliberately.**  A rendered bound would be
this walk's own number wearing an inequality — `runtime_ns_max: <the makespan>` is the equality
again, and `runtime_ns_min: <the makespan>` is the schedule-measured lower bound §5b′ forbids.  A
bound is a claim the author makes and the checker adjudicates, so it is written by hand or not at
all.  `renderSpecFloor` is the one bound that can be derived, and it is a separate function so
that nothing pastes it into this line by accident. -/
def renderSpec (P : SysParams) (env : String → Nat) (p : SysProg) : String :=
  "spec { " ++ String.intercalate ", "
    ((specKeys P env p).map (fun kv => kv.1 ++ ": " ++ toString kv.2)) ++ " }"

/-- **The one bound a listing can be handed rather than asked for** — `runtime_ns_min` at the
magic-supply floor, or the refusal saying why there is none.

It is the strongest `runtime_ns_min` this layer can adjudicate, not the true one: the floor is
the magic arm alone, and a real program is also bounded below by its critical path, its decoder
service and its routing.  A listing that pastes this in is claiming exactly what `specBoundFailures`
can check and nothing more. -/
def renderSpecFloor (p : SysProg) (ms : List (String × Nat)) : String :=
  match magicSupplyFloorOf p ms with
  | .ok fl  => s!"runtime_ns_min: {fl}"
  | .error e => s!"# no runtime_ns_min is derivable — {e}"

/-- Every countable key, paired with what the program says.

The last three are the classical volume, and they are the point of this layer.  `decode_bits`
is the total width of the bands the decodes declare they ingest — read off the listing, not
recomputed from `rounds × patches × checks`.  `System/SysProg.lean` records what the recomputed
version was worth: *"the VM's syndrome figure was invariant to an 8× swing in decode volume"*.
Once the listing states it, a wrong program yields a wrong number and the two can disagree.

`bands_declared` travels with them and must be quoted alongside: `decode_bits: 0` is what a
listing declaring nothing looks like, and it is indistinguishable from a listing that genuinely
decodes nothing unless the band count is beside it.

Evaluated at `litEnv`.  Sound because the listings carry no free index — `hasFreeIndex` is the
control for exactly that, and `Pins.lean` runs it. -/
def countedKeys (p : SysProg) : List (String × Nat) :=
  let c := costOf p
  let v := volumeOf (fun _ => 0) p
  [("ops", c.ops), ("measures", c.measures), ("decodes", c.decodes), ("magic", c.magic),
   ("gate1q", c.gate1q), ("gate2q", c.gate2q), ("transits", c.transits),
   ("ancillas", c.ancillas), ("allocs", c.allocs), ("routes", c.routes),
   ("frame_updates", c.frameUpds), ("syscalls", c.syscalls),
   ("decode_bits", v.readBits), ("record_bits", v.writeBits), ("bands_declared", v.declaring),
   -- The level, as a number.  A listing that calls itself system-level and reports
   --   `physical_ops: 0` is contradicting itself in its own resource line.
   ("logical_ops", logicalOps p), ("physical_ops", physicalOps p)]

/-- **The structure keys — how much of this listing is gadget.**

These exist because every key above is taken on the resolved program, and resolution is exactly
what erases the distinction between a listing that keeps its structure and one that was written out
flat.  `ops: 4104` says the same thing about both.  `gadgets`/`call_sites`/`nodes` are what tell
them apart — and `nodes` is the one that has to stay small: it is the number that made `sys_def`
unable to bind `GE2021` at all, and the property `SysProg.pretty` was built to guarantee.

`nodes` is the size of the text, `ops` the size of the computation.  A listing whose two figures
are within a constant factor of each other is a listing that has been inlined. -/
def structureKeys (f : SysFile) : List (String × Nat) :=
  [("gadgets", f.gadgets.length),
   ("call_sites", Parser.countCallsOf f.body),
   ("nodes", f.body.nodes + (f.gadgets.map (fun g => g.body.nodes)).foldl (· + ·) 0)]

/-- Every countable key of a file: the resource of its resolved program, plus its structure. -/
def countedKeysOf (f : SysFile) : List (String × Nat) :=
  countedKeys (resolved f) ++ structureKeys f

/-- The key names, independent of any program. -/
def keyNames : List String :=
  ["ops", "measures", "decodes", "magic", "gate1q", "gate2q", "transits", "ancillas", "allocs",
   "routes", "frame_updates", "syscalls", "decode_bits", "record_bits", "bands_declared",
   "logical_ops", "physical_ops", "gadgets", "call_sites", "nodes"]

/-- **Every key the listing writes must equal what the program counts.**

A key the listing does not write is not checked, so a listing writing nothing passes.  That is
why `resourceKeysPresent` exists and why no listing may be called checked without it. -/
def specSysCostOK (p : SysProg) (rs : List (String × Nat)) : Bool :=
  (countedKeys p).all (fun kv =>
    match declared rs kv.1 with
    | some dv => dv == kv.2
    | none    => true)

/-- **The file-level obligation** — the resource of the resolved program plus the structure keys.
Use this, not `specSysCostOK` on `f.body`: the latter prices a listing whose gadgets are empty. -/
def specSysFileOK (f : SysFile) (rs : List (String × Nat)) : Bool :=
  (countedKeysOf f).all (fun kv =>
    match declared rs kv.1 with
    | some dv => dv == kv.2
    | none    => true)

/-- Which countable keys the listing actually writes.  The anti-vacuity companion. -/
def resourceKeysPresent (rs : List (String × Nat)) : List String :=
  keyNames.filter (fun k => (declared rs k).isSome)

/-- Render the counted resource line — so a listing's declaration can be derived from its own
parse rather than from an emitter's private bookkeeping.  `QParamSpecQEC` records why that matters:
its emitter computed the line from its own counters and was wrong on two keys. -/
def renderResource (p : SysProg) : String :=
  "resource { " ++ String.intercalate ", "
    ((countedKeys p).map (fun kv => kv.1 ++ ": " ++ toString kv.2)) ++ " }"

/-- The counted resource line of a file — resolved resource and structure. -/
def renderResourceOf (f : SysFile) : String :=
  "resource { " ++ String.intercalate ", "
    ((countedKeysOf f).map (fun kv => kv.1 ++ ": " ++ toString kv.2)) ++ " }"

end FormalRV.QParamSpecSys
