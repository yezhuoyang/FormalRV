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

`machine` and `spec` blocks are read by `parseMachineUnits` and `parseNamedResourceSpecs`. -/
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

**`resource` and `spec` are different kinds and must not share a block.**  Both are computed from
the parsed program, but a total is additive across composition; a peak is a maximum.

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

`specSpecOK` accepts a listing that declares no key, so this list tells how much was checked.
`resourceKeysPresent` and `machineKeysPresent` do the same for the other two blocks.

`specOf` is not consulted here.  Presence is a property of the text, and computing it from the
walk would make the companion agree with the thing it exists to audit. -/
def specKeysPresent (ss : List (String × Nat)) : List String :=
  specKeyNames.filter (fun k => (declared ss k).isSome)

/-! ## §5b′. Bounds — `k_min` / `k_max` beside every exact key.

The nine `spec` keys are equalities about this listing's schedule: `runtime_ns: 6000` says that the
listing, scheduled as written, has makespan 6000 ns. A bound on the program is a different claim, so
every column `k` has two optional companion keys:

| declared | asserts | checked against |
|---|---|---|
| `k: N`     | `N = quantity` | the walk's computed column (unchanged) |
| `k_max: N` | `quantity ≤ N` | the walk's computed column |
| `k_min: N` | `N ≤ quantity` | a **schedule-invariant floor**, never the computed column |

A listing may declare any subset of `{k, k_min, k_max}`; declaring none of them leaves the column
unchecked, which `specBoundKeysPresent` reports.

The two directions are checked differently. The listing's own schedule is a witness for an upper
bound: it runs in `runtimeNs`, so `runtimeNs ≤ N` shows that the program can be run in at most `N`.
It is no witness for a lower bound, because another order of the same instructions may be faster. A
`k_min` is therefore checked against a quantity that does not depend on the schedule. For
`runtime_ns` this is the magic-supply floor.  The factories deliver `factories` states every
`magic_state_latency_ns`; a program drawing `magic` of them cannot finish before they have been
produced, in any order, at any width.

`magicSupplyFloorNs` below is `ceil(n / count) * period` (`magicSupplyUs` in
`FormalRV/QEC/Parametric/ResourceLayers.lean`), in nanoseconds, read off a `.sysprog`.  A `k_min`
verdict is a computation over the parsed listing. No theorem about `SysProg` executions is proved
here.

For the other eight columns no such floor is defined, and a `k_min` on them is refused. A lower
bound on `peak_qubits` would need a liveness argument, and a serial schedule brings `peak_decoders`,
`peak_routes`, `peak_gates` and `overlap` to their minimum. -/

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

A listing with no `machine` block, or one missing either key, has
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

The `.error` rows must not be replaced by the computed column, which would turn `k_min` into a
statement about this listing's schedule only. -/
def specFloors (p : SysProg) (ms : List (String × Nat)) : List (String × Except String Nat) :=
  specKeyNames.map (fun k =>
    if k == "runtime_ns" then (k, magicSupplyFloorOf p ms)
    else (k, .error s!"no SCHEDULE-INVARIANT floor is defined for `{k}` at this layer — a serial \
                       reordering of this program drives that column to its minimum, so a bound \
                       checked against the computed value would be a claim about ONE schedule"))

/-- The bound keys a `spec` block may name — two per column, direction in the name. -/
def specBoundKeyNames : List String :=
  specKeyNames.flatMap (fun k => [k ++ "_min", k ++ "_max"])

/-- The timing walk is empty although the program has instructions.

`windows` skips a `forRange` whose trip count evaluates to `0`. In a listing with symbolic loop
bounds and no `witness` every variable reads as `0`, so the loops are skipped and the makespan is
`0`, while `costOf` still counts the instructions. Every `k_max` would then hold trivially, so
`specBoundFailures` refuses every declared bound in this case.

Both conditions are needed: a makespan of `0` alone is legitimate for a program whose body is
`skip`. -/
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

`specBoundsOK` is true for a listing that declares no bound, so this list tells how much was
checked.

Presence is a property of the text.  `specFloors` is not consulted here, for the same reason
`specKeysPresent` does not consult `specOf`. -/
def specBoundKeysPresent (ss : List (String × Nat)) : List String :=
  specBoundKeyNames.filter (fun k => (declared ss k).isSome)

/-- The supply keys a `machine` block may name, each paired with the demand it bounds.

The pairing is the whole content of this table and it is written once.  A per-key `if` scattered
through the checker is how `decoders` comes to be compared against the bandwidth. -/
def supplyPairs (P : SysParams) (env : String → Nat) (p : SysProg) : List (String × Nat) :=
  let s := specOf P env p
  -- `decoders`, `bandwidth` and `routes` have no supply (see the note above `machineSupply`);
  -- `specKeys` reports their demand.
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

The quantities are those that `System/Machine.lean` declares: `maxPatches`, `decoderService`,
`factoryCount`, `syndromeBandwidth` and `routingBandwidth`.

`renderMachine` writes the block of a `Machine` record. -/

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

A deadline is not a property of a machine and is not a key here. -/
def machineSupply (M : FormalRV.System.Machine.Machine) : List (String × Nat) :=
  [("qubits", M.maxPatches), ("factories", M.factoryCount),
   ("max_parallel_gates", M.maxParallelGates)]

/-- **The machine's tunables** — the knobs that are not supply bounds but still parameterise every
check: the code distance, the reaction budget, the clock, and the factory latency.

`overSupply` looks up only the keys `supplyPairs` names, so these keys can stand in the same block
without being read as bounds. -/
def machineTunables (M : FormalRV.System.Machine.Machine) : List (String × Nat) :=
  -- The code distance is not a key here: it belongs to the QEC layer.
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

/-- Render a `Machine` as the `machine { … }` block a listing declares. -/
def renderMachine (M : FormalRV.System.Machine.Machine) : String :=
  "machine { " ++ String.intercalate ", "
    ((machineSupply M ++ machineTunables M).map
      (fun kv => kv.1 ++ ": " ++ toString kv.2 ++ " " ++
        (machineUnit kv.1).getD "UNSUPPORTED")) ++ " }"

/-! ### Every tunable is read from the file.

The accessors are `dOf`, `reactOf`, `factoriesOf`, `cycleNsOf` and `distillOf`. The first three read
the machine block and fall back on the `#` header, the last two read the machine block only. Where
the decoder latency or the factory count is written in both places, `tunableConflicts` lists the
disagreements. -/

/-- `none` means the listing did not declare it.  Callers must refuse in that case and not use a
default. -/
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
/-- The distillation period, read from the machine block. There is no fallback on the header. -/
def distillOf (f : SysFile) (ms : List (String × Nat)) : Option Nat :=
  declared ms "magic_state_latency_ns"

/-- **The tunables a listing must declare**, with what it declared.  The result lists the missing
keys, so a refusal can name them. -/
def missingTunables (f : SysFile) (ms : List (String × Nat)) : List String :=
  (([("decoder_latency_ns", reactOf f ms), ("factories", factoriesOf f ms),
     ("gate2q_ns", cycleNsOf f ms), ("magic_state_latency_ns", distillOf f ms)]).filter
      (fun kv => kv.2.isNone)).map Prod.fst

/-- Where a tunable is written twice, the two must agree.  Returns the disagreements as
`(key, header, machine block)`. -/
def tunableConflicts (f : SysFile) (ms : List (String × Nat)) : List (String × Nat × Nat) :=
  -- Only keys written in both places are compared.
  ([("decoder_latency_ns", f.header.react), ("factories", f.header.factories)]).filterMap (fun kv =>
    match kv.2, declared ms kv.1 with
    | some hv, some mv => if hv == mv then none else some (kv.1, hv, mv)
    | _, _ => none)

/-- The spec of a file at its own parameter point, with the timing parameters of its machine block.

`dflt` is used when the block does not give all of them, so a caller first refuses a file with
missing keys. A theorem about a listing should use this form, which reads the parameters from the
file and does not write them into the statement. -/
def specOfFile (f : SysFile) (ms : List (String × Nat)) (dflt : SysParams) : SysSpec :=
  specOf ((paramsOf ms).getD dflt) f.env (resolved f)

/-- The spec of a file at its own parameter point, with the timing parameters `P` given by the
caller. -/
def specOfHeader (f : SysFile) (P : SysParams) : SysSpec :=
  specOf P f.env (resolved f)

/-- The same, for the demand/supply verdict — supply from the machine block, distance from the
header, both parsed. -/
def machineFitsFile (f : SysFile) (P : SysParams) (ms : List (String × Nat)) : Bool :=
  machineFits P f.env (resolved f) ms

/-- Render the computed `spec` line, so a listing's declaration is derived from its own parse.

It emits the nine exact keys and no `k_min`/`k_max`. A bound is a claim the author makes and the
checker decides, so it is written by hand. `renderSpecFloor` prints the one bound that can be
derived. -/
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

The last three are the classical volume. `decode_bits` is the total width of the bands the decodes
declare they read. It is taken from the listing and not recomputed from `rounds × patches × checks`,
so a wrong program gives a wrong number.

`bands_declared` travels with them and must be quoted alongside: `decode_bits: 0` is what a
listing declaring nothing looks like, and it is indistinguishable from a listing that genuinely
decodes nothing unless the band count is beside it.

The volume is evaluated with every variable at `0`, which is sound only for a listing without a free
index. `hasFreeIndex` decides that. -/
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
