import FormalRV.QParamSpecSys.Core.Spec

/-!
# Parallelism model of a system schedule

This module states, over the text of a `.sysprog` alone, that its schedule could not have been tighter.
It reads each line as a task (`Task`, with resource axes `Res`), derives dependences (`depBetween`,
`releaseOf`) and the seeded background of idle extraction, and defines feasibility against all other
tasks (`fitsAt`, `scheduleFeasible`) and tightness, under which no instruction could start earlier
(`tightAt`, `scheduleTight`). It builds tasks region by region (`regionsOf`, `loopRegionsOf`) and gives
the file-level verdicts (`scheduleReport`, `scheduleTightFile`, `scheduleWitness`).

A `.sysprog` records where each instruction was placed, not how, so "the emitter ran list scheduling"
is not a property of the artifact. The obligation is stated over the text: an instruction starts at
the release time of its dependences, or every instant in between was infeasible. `tightAt` re-derives
the dependence graph and the resource load from the parse and never consults the scheduler, so an
emitted listing and a hand-written one are held to the same condition.

Tightness is local: it is the classical active-schedule ("no left shift") condition, that no node
could start earlier while every other node stays fixed. It does not say the makespan is minimal, since
an earlier greedy choice can consume the axis a later critical node needed.

Three details keep the predicate from holding of everything. A task is not counted in its own load
(`others`); otherwise the site test compares a task with itself, feasibility fails for every op that
names a qubit, and tightness holds vacuously. The load is tested over the whole window, since another task may start inside
`[t, t+dur)` (`fitsAt` sweeps the breakpoints). `capOf` returns `none` for an axis the machine block
declares no ceiling for, so that axis can never block a task; `unboundedAxes` counts such axes.
-/

namespace FormalRV.QParamSpecSys

-- `FormalRV.QEC.Parametric` first: there are two `IdxExpr`s in scope on this rail and
--   `SysProg` is built on the Parametric one.  Without this the `.call` arm and every
--   `lo`/`hi` binder pick up the wrong type and the errors point at the use, not the open.
open FormalRV.QEC.Parametric
open FormalRV.System.SysProg FormalRV.QParamSys FormalRV.QParamSys.Parser

/-! ## §1. The resource axes — a list, never an index. -/

/-- The constrained axes a schedule must fit inside.

**An `inductive`, not a position in a `List Nat`.**  A positional encoding read with `getD`
reports zero demand on a short vector, and every tightness certificate for that axis then passes for
the wrong reason.  There is no index arithmetic anywhere in this file.

`qubits` is deliberately absent.  A qubit's lifetime runs `alloc_ancilla` → `consumes`, spanning
many windows, so it is not an instantaneous additive weight and `loadAt` cannot express it.
`peakLive ≤ machine.qubits` remains a separate `machineFits` column, checked post-hoc.  The direction
matters: removing an axis removes possible blocking witnesses, so tightness becomes harder to
satisfy, never easier — safe here, and not safe for feasibility, which is why `machineFits` is still
required alongside. -/
inductive Res where
  | gates | routes | decoders | factories | bandwidth
  deriving DecidableEq, Repr

def Res.all : List Res := [.gates, .routes, .decoders, .factories, .bandwidth]

/-- The `machine { … }` key each axis is bounded by.  Written once, here. -/
def Res.key : Res → String
  | .gates     => "max_parallel_gates"
  | .routes    => "routes"
  | .decoders  => "decoders"
  | .factories => "factories"
  | .bandwidth => "bandwidth"

/-- **The demand of one instruction on one axis.**

Every arm is the same function `specOf` already uses.  A resource the scheduler models but the
spec layer does not compute is one nobody can audit, and two weightings of "how many decoders" is
exactly the rival-model shape this layer spent forty-six modules learning to avoid. -/
def demandOf (P : SysParams) (env : String → Nat) (o : SysOp) : Res → Nat
  | .gates     => wGate o
  | .routes    => wRoute o
  | .decoders  => wDecodeAt env o
  | .factories => wMagicAt env o
  | .bandwidth => opSyndromeRate P env o

/-- **The ceiling on one axis, read from the listing's own `machine` block.**

`Option`, not `Nat`, and the caller must destructure it.  `none` means the block declares no
ceiling for this axis — so it can never witness a block, and every tightness certificate that would
have rested on it passes for free.  A `getD 0` here would silently make every axis saturated and a
`getD` of anything large would silently make none of them; both read as a green check.
`unboundedAxes` is the companion, and it must be quoted beside any tightness verdict. -/
def capOf (ms : List (String × Nat)) (r : Res) : Option Nat := declared ms r.key

/-- The companion.  How many axes the `machine` block leaves unbounded — i.e. how many of the five
ways this schedule could have been blocked are not being checked at all. -/
def unboundedAxes (ms : List (String × Nat)) : Nat :=
  (Res.all.filter (fun r => (capOf ms r).isNone)).length

/-! ## §2. The task — one scheduling node, read off one line. -/

/-- A site key: the register and the evaluated index.

The index must be **evaluated**.  `d[9*Qbase]` at `Qbase = 0` and `d[0]` are the same physical
qubit and must collide; comparing the printed `IdxExpr` would make them different and the dependence
edge between them would never be drawn. -/
abbrev SiteKey := Reg × Nat

/-- An evaluated record band, half-open: `(base, len)` covers `[base, base+len)`. -/
abbrev BandIv := Nat × Nat

/-- **One scheduling node.**  An op, a call, or a whole loop — the three things that occupy time. -/
structure Task where
  /-- Position in the region's `seq`-spine walk.  The order is the tie-break and the only thing
  that makes the dependence relation antisymmetric. -/
  idx      : Nat
  /-- **Read from the text, never computed here.**  This file checks a schedule; the moment it
  computes one, the obligation is comparing the checker against itself. -/
  start    : Nat
  /-- How long it occupies the resource axes. -/
  dur      : Nat
  /-- How long it occupies its sites.  `≥ dur`, and strictly greater only for a `route`, which must
  hold the corridor it opened until the operation it licensed has run. -/
  siteHold : Nat
  sites    : List SiteKey
  writes   : List BandIv
  reads    : List BandIv
  adaptive : Bool
  isDecode : Bool
  demand   : Res → Nat

def Task.fin     (a : Task) : Nat := a.start + a.dur
def Task.siteFin (a : Task) : Nat := a.start + a.siteHold

/-! ## §3. The dependence model — the crux, and the only place ordering comes from. -/

/-- Why `a` precedes `b`.  Three reasons, and no opcode appears in any of them. -/
inductive DepKind where
  | site | record | reaction
  deriving DecidableEq, Repr

/-- Half-open band overlap. -/
def bandsOverlap (x y : BandIv) : Bool := x.1 < y.1 + y.2 && y.1 < x.1 + x.2

/-- **The edge relation.**

**(D1) site, λ = 0.** Any shared `SiteKey`.  There is no commuting analysis at this layer: `SysOp`
has one undifferentiated `qubits` list with no per-site mode, so raw, war and WAW are
indistinguishable and every op on a qubit must be treated as read-modify-write.  Conservative, and
the conservative direction is the safe one — it can only over-serialize.

**(D2) record, λ = 0.** Overlapping evaluated bands in the single `s[..]` space, in all three
directions.  This is the first time `->` / `<-` have been load-bearing: nothing in this repo read
`SysOp.writes` as a dependency before, so the annotations were decoration that `resource` counted.
Under the single-assignment record discipline WAW and war should never fire; `wawEdges` below is
therefore a defect counter, not merely a companion.

**(D3) reaction, λ = `P.decoderLatencyNs`.** An `adaptive` instruction after any earlier decode.
Deliberately the conservative quantifier — "any earlier decode", not "the decode it reads" —
because `decode_syndrome` declares no verdict band, so there is no way to say which decode a branch
conditions on.  Narrowing it would need a grammar change. -/
def depBetween (P : SysParams) (a b : Task) : Option (DepKind × Nat) :=
  if a.idx ≥ b.idx then none
  else if b.sites.any (fun s => a.sites.contains s) then some (.site, 0)
  else if b.reads.any  (fun r => a.writes.any (bandsOverlap r))
       || b.writes.any (fun w => a.writes.any (bandsOverlap w))
       || b.writes.any (fun w => a.reads.any  (bandsOverlap w)) then some (.record, 0)
  else if b.adaptive && a.isDecode then some (.reaction, P.decoderLatencyNs)
  else none

/-- A site edge releases at `siteFin`, every other edge at `fin`.  This is the one place the route
guard enters the timing model: a corridor held past the routing op's own duration delays the next
claimant of those qubits and nothing else. -/
def relEnd : DepKind → Task → Nat
  | .site, a => a.siteFin
  | _,     a => a.fin

/-- **The earliest instant `b` could legally start, ignoring resources.**  `0` when `b` has no
predecessor — which is the correct answer and not a failure. -/
def releaseOf (P : SysParams) (ts : List Task) (b : Task) : Nat :=
  ts.foldl (fun acc a =>
    match depBetween P a b with
    | some (k, lam) => max acc (relEnd k a + lam)
    | none          => acc) 0

/-- The defect counter.  Record WAW/war edges, which the single-assignment discipline says cannot
exist.  A non-zero count is a bug in the EMITTER's band allocation, reported rather than absorbed. -/
def wawEdges (ts : List Task) : Nat :=
  (ts.flatMap (fun b => ts.filter (fun a =>
    a.idx < b.idx && (b.writes.any (fun w => a.writes.any (bandsOverlap w))
                      || b.writes.any (fun w => a.reads.any (bandsOverlap w)))))).length

/-! ## §4. The background — `idle_extract` is seeded, never scheduled. -/

/-- **Idle extraction is a constant load on the decoder, in every region.**

This is what makes region-local scheduling sound.  `idle_extract` runs at `@0` for the whole
makespan and consumes `patches` decoder lanes continuously, but a gadget body contains no
`idle_extract` — so a region scheduled against the machine's full `decoders` and then called under
the program's background would exceed the cap.  Effective capacity is `cap − background`, uniformly.

It is excluded from `Task` entirely, exactly as `occsOf` excludes it from occupancy: it is the
background service, not a claim on a site. -/
def backgroundOf (P : SysParams) (env : String → Nat) (f : SysFile) : Res → Nat :=
  -- **The `let` is before the match, and that is not style — it is the difference between
  --   Terminating and not.**  Written as `| .decoders => … resolved f …`, the whole file is
  --   Re-resolved on every application; `loadAt` applies this once per axis per instant per
  --   candidate, so a region of n tasks resolved the program O(n³) times and the check never
  --   returned.  Computing it once and closing over the `Nat` removes that work.
  -- It is not the whole performance story, and I first wrote that it was.  The
  --   whole-corpus probe completes the same three listings inside 900 s before and after
  --   this change — identical output, identical timeout — so there is no measurement
  --   showing it helped.  The remaining cost is `releaseOf` (quadratic in the region) times
  --   `candidates` (one entry per breakpoint below the start, which on a serial listing is
  --   almost every breakpoint).  Pin on one named region until that is addressed.
  let dec := ((windows P env (resolved f)).filterMap (fun w =>
                match w.2.2.kind with
                | .idleExtract p _ => some (p.eval env)
                | _ => none)).foldl (· + ·) 0
  fun r => match r with
           | .decoders => dec
           | _ => 0

/-- The zero background — for a region checked on its own, with the caller's load supplied
separately.  Using this where a background exists is the unsoundness; it is named so that a reader
can see which it is. -/
def noBackground : Res → Nat := fun _ => 0

/-! ## §5. Feasibility — whole-window, against all other tasks. -/

/-- **`b` is excluded from its own load.**  Without this line the site conjunct compares `b`
against itself and `scheduleFeasible` is identically false on every op that names a qubit; the
demand is also double-counted.  One line, and it is the difference between a check and a constant. -/
def others (ts : List Task) (b : Task) : List Task := ts.filter (fun a => a.idx != b.idx)

/-- Total demand on one axis at instant `u`, background included. -/
def loadAt (bg : Res → Nat) (ts : List Task) (u : Nat) (r : Res) : Nat :=
  bg r + ((ts.filter (fun a => a.start ≤ u && u < a.fin)).map (fun a => a.demand r)).foldl (· + ·) 0

/-- The instants at which the load or the site occupancy can jump.  Both are piecewise-constant, so
sweeping these is exact and finite. -/
def breaks (ts : List Task) : List Nat :=
  sortBy (fun a b => decide (a ≤ b)) (ts.flatMap (fun a => [a.start, a.fin, a.siteFin])).eraseDups

/-- **Could `b` run over `[t, t + b.dur)` without violating anything?**

Whole-window, not single-instant.  `others` may contain a task that starts inside `b`'s window, so
the load is not maximal at `t` and testing `t` alone would certify a placement that oversubscribes
halfway through.  Finite because the load only jumps at `breaks`.

`bks` is the region's breakpoints, computed once and passed in.

Recomputing `breaks (others ts b)` inside every call would be an O(n log n) sort per candidate per
task, i.e. O(n³ log n) per region, and the whole-corpus probe would not return.
Using the full region's breakpoints instead of `others`' is not an approximation: the load being
swept is over `others`, and it does not jump at `b`'s own boundaries, so the extra instants are
redundant — same answer, one sort instead of n. -/
def fitsAtB (bg : Res → Nat) (cap : Res → Option Nat) (bks : List Nat)
    (ts : List Task) (b : Task) (t : Nat) : Bool :=
  let C  := others ts b
  let us := t :: bks.filter (fun u => t < u && u < t + b.dur)
  us.all (fun u =>
    Res.all.all (fun r =>
      match cap r with
      | none   => true
      | some c => loadAt bg C u r + b.demand r ≤ c))
  && C.all (fun a => decide (a.siteFin ≤ t) || decide (t + b.siteHold ≤ a.start)
                     || b.sites.all (fun s => !a.sites.contains s))

/-! ## §6. The obligation. -/

/-- The instants worth testing for an earlier start: the release, plus every breakpoint above it. -/
def candidatesB (bks : List Nat) (b : Task) (rel : Nat) : List Nat :=
  rel :: bks.filter (fun u => rel < u && u < b.start)

/-- Legacy shapes, kept so the `bks`-free spelling still reads.  Each recomputes the sort. -/
def candidates (ts : List Task) (b : Task) (rel : Nat) : List Nat :=
  candidatesB (breaks (others ts b)) b rel

/-- **Local tightness.**  `b` starts at its release, or every candidate instant in between was
infeasible.

This is the whole claim.  "We maximised parallelism" is this predicate holding at every
instruction, and nothing else.  It is a no-left-shift condition: no node could start earlier holding
every other node fixed. -/
def tightAtB (P : SysParams) (bg : Res → Nat) (cap : Res → Option Nat) (bks : List Nat)
    (ts : List Task) (b : Task) : Bool :=
  let rel := releaseOf P ts b
  -- `List.all` short-circuits on the first feasible instant, so a slack instruction is cheap and
  --   only a genuinely tight one pays for the whole sweep.  That is the right way round: the corpus
  --   is mostly slack today.
  b.start == rel || (candidatesB bks b rel).all (fun t => !fitsAtB bg cap bks ts b t)

def tightAt (P : SysParams) (bg : Res → Nat) (cap : Res → Option Nat)
    (ts : List Task) (b : Task) : Bool :=
  tightAtB P bg cap (breaks ts) ts b

def fitsAt (bg : Res → Nat) (cap : Res → Option Nat) (ts : List Task) (b : Task) (t : Nat) : Bool :=
  fitsAtB bg cap (breaks ts) ts b t

/-- **The soundness half** — every task starts no earlier than its release and fits where it is.
Checked separately from tightness so a failure says which half broke: an infeasible schedule and a
merely lazy one are different defects with different repairs. -/
def scheduleFeasible (P : SysParams) (bg : Res → Nat) (cap : Res → Option Nat)
    (ts : List Task) : Bool :=
  let bks := breaks ts
  ts.all (fun b => decide (releaseOf P ts b ≤ b.start) && fitsAtB bg cap bks ts b b.start)

def scheduleTight (P : SysParams) (bg : Res → Nat) (cap : Res → Option Nat)
    (ts : List Task) : Bool :=
  let bks := breaks ts
  ts.all (tightAtB P bg cap bks ts)

/-- **The negative control's instrument: push one instruction later.**

A tightness predicate that holds of everything is worthless, and the control that used to prove this
one could fail — "it refuses the shipped serial corpus" — **expired the moment the scheduler landed**.
The corpus is tight now, so a check pinned against its slackness proves nothing about the check.

This is the replacement, and it cannot expire: take the schedule as shipped, delay one instruction,
and the predicate must refuse it.  It is a property of `tightAt`, not of the artifact, so it stays a
control however good the emitter gets.

Delay the last instruction.  Delaying an earlier one pushes its successors' releases past their
starts, which fails the feasibility half and would let the tightness control pass for the wrong
reason — a control that fires for the wrong reason is not a control. -/
def delayBy (k δ : Nat) (ts : List Task) : List Task :=
  ts.map (fun t => if t.idx == k then { t with start := t.start + δ } else t)

/-- The last instruction of a region, by emission order — the one with no successors. -/
def lastIdx (ts : List Task) : Nat := ts.foldl (fun acc t => max acc t.idx) 0

/-- The failure names the instruction: `(idx, release, start)`.  A bare `false` on a 38 000-node
program is not a diagnosis. -/
def slackOps (P : SysParams) (bg : Res → Nat) (cap : Res → Option Nat)
    (ts : List Task) : List (Nat × Nat × Nat) :=
  let bks := breaks ts
  (ts.filter (fun b => !tightAtB P bg cap bks ts b)).map
    (fun b => (b.idx, releaseOf P ts b, b.start))

/-- And the infeasible ones, likewise named. -/
def unfitOps (P : SysParams) (bg : Res → Nat) (cap : Res → Option Nat)
    (ts : List Task) : List (Nat × Nat × Nat) :=
  let bks := breaks ts
  (ts.filter (fun b => !(decide (releaseOf P ts b ≤ b.start) && fitsAtB bg cap bks ts b b.start))).map
    (fun b => (b.idx, releaseOf P ts b, b.start))


/-! ## §7. Building the tasks — one region at a time. -/

namespace Sched

/-- Site keys of an op: `qubits` and `consumes`.

This is a **superset** of what `occsOf` uses, deliberately, and the direction is load-bearing.
`occsOf` (`Spec.lean`) maps `qubits` alone; disjointness on supersets implies it on subsets, so a
schedule this file calls feasible is one `siteExclusive` also accepts.  It is not "the same predicate
reused" and must not be documented as such. -/
def siteKeys (env : String → Nat) (o : SysOp) : List SiteKey :=
  (operandKeysAt env o ++ o.consumes.flatMap (siteKeysAt env 1)).eraseDups

def bandIvs (env : String → Nat) (bs : List RecordBand) : List BandIv :=
  bs.map (fun b => (b.base.eval env, b.lenOf env))

def isDecodeOp (o : SysOp) : Bool :=
  match o.kind with | .decodeSyndrome _ | .decodeSyndromeInput _ _ => true | _ => false

def isIdleOp (o : SysOp) : Bool :=
  match o.kind with | .idleExtract _ _ => true | _ => false

/-- One instruction becomes one task.

`siteHold := dur`.  **The route guard is not modelled here**, and the honest reason is that no
`licenses [...]` clause exists in the grammar, so a corridor's licence window cannot be read off the
line.  In practice (D1) covers the common case — a route names the qubits it brings together and the
CNOT it licenses names them too, so a site edge orders them — but a third instruction could still be
scheduled between them without the corridor being held.  Stated, not silently assumed away. -/
def taskOfOp (P : SysParams) (env : String → Nat) (i off : Nat) (o : SysOp) : Task :=
  let d := opHoldNs P o.kind
  { idx := i, start := off + Time.toNs env o.startAt, dur := d, siteHold := d
  , sites := siteKeys env o
  , writes := bandIvs env o.writes, reads := bandIvs env o.reads
  , adaptive := o.adaptive, isDecode := isDecodeOp o
  , demand := demandOf P env o }

/-- **A call is one task, and the callee is not inlined.**

The text keeps its `call` line; nothing is unrolled.  The citation rule holds because `.call`
represents and `resolve` costs is this layer's own identity — the same one `Check.lean` uses.

- **Duration** is the declared `spans`, which `gadgetSpanOK` already refuses when short (`≤`).
- **Demand** is the callee's own peak per axis, resolved once at this call site's actual arguments.
  Two concurrent calls therefore demand `peak(A) + peak(B)`, an over-estimate since peaks need not
  align.  It can only over-serialize, never admit an infeasible schedule.
- **Footprint is flattened in time**: the call holds every site it will ever touch for its whole
  span.  Conservative, and the price of not inlining.  It is also what makes a gadget's reuse of a
  fixed ancilla base across trips discovered as a serializing dependence rather than surviving by
  luck.

An unknown callee is `none`, not a zero-cost task.  Pricing an unresolvable call at zero is how a
whole gadget disappears from a cost with the check still green. -/
def callTask (P : SysParams) (env : String → Nat) (G : List SysGadget)
    (nm : String) (args : List IdxExpr) (t : Time) (i off : Nat) : Option Task :=
  match G.find? (fun g => g.name == nm) with
  | none   => none
  | some g =>
    -- **`resolve`, not `resolveStep` — one level is not the callee.**  `resolveStep`
    --   substitutes a single level and `windows` drops a residual `.call`, so a gadget that calls
    --   another gadget contributed nothing: no sites, no bands, zero demand on all five axes.
    --   Measured before the fix: 151 of `DJ`'s 162 call statements became wholly inert tasks
    --   (132/142 on `primer`, 218/234 on `Grover`).  Only the two hand-written listings were
    --   clean, because their callees are leaves — which is why this was invisible.
    -- It was wrong in both directions.  `scheduleFeasible` went permissive (an inert task fits
    --   anywhere, so unbounded concurrent extraction on one qubit would be accepted) and
    --   `scheduleTight` went over-strict (`releaseOf = 0` against a correct `start`, refusing
    --   serialisation the emitter had correctly imposed).  `loopTask` seventeen lines below always
    --   used the fixed point; this file contradicted itself about the same question.
    let bws := (windows P env (resolve G (resolveFuel G) (.call nm args ⟨.lit 0, .ns⟩))).filter
                 (fun w => !isIdleOp w.2.2)
    -- **The call's own arguments must be substituted into the span, and they were not.**
    --   `Spec.callEnds` does exactly this (`substIdx (g.formals.zip args) g.span.value`); this
    --   path read `g.span` raw.  A gadget's span is symbolic in its own formals — after the R2
    --   clock repair `mxDescending` declares `spans W*294200 ns`, and `W` is its first formal,
    --   which no `witness` can bind.  Evaluated at the file's `env` an unbound name is 0, so
    --   Every call task for a parametric callee had `dur = siteHold = 0`.
    -- That is the same defect the emitter was just repaired for, one rail over: a call costing
    --   nothing makes `scheduleFeasible` permissive, `scheduleTight` over-strict, and every
    --   `Bounds.lowerBound` critical path short by the whole call tree.
    let sp := Time.toNs env ⟨substIdx (g.formals.zip args) g.span.value, g.span.unit⟩
    some { idx := i, start := off + Time.toNs env t, dur := sp, siteHold := sp
         , sites := (bws.flatMap (fun w => siteKeys env w.2.2)).eraseDups
         , writes := bws.flatMap (fun w => bandIvs env w.2.2.writes)
         , reads  := bws.flatMap (fun w => bandIvs env w.2.2.reads)
         , adaptive := bws.any (fun w => w.2.2.adaptive)
         , isDecode := bws.any (fun w => isDecodeOp w.2.2)
         , demand := fun r => peakOf (fun o => demandOf P env o r) bws }

/-- **The earliest instant any instruction of this body runs.**

**`windows` cannot answer this, AND using it here was a real defect I introduced today.**
`Spec.windows` deliberately visits a nested `forRange` only at its last trip, offset by
`(n-1) * period` — its own docstring says so, and that is exact for a maximum (the makespan) and
wrong for a minimum.  When I gave `loopTask` a real start by taking `min` over the body's windows,
a loop whose earliest statement is a call into a loop-bearing gadget got its start over-read by that
callee's last-trip offset.

Measured, and it is the whole of the residual: `DJLegacy.sysprog:249` is
`@2703575 + i*29575 ns  call extractP1R3(…)`, and `extractP1R3` (`:134`) is
`for 0 ≤ r < 3 every 6525 ns`.  So the start was over-read by `(3-1) * 6525 = 13050` — the exact
gap `slackOps` reported at idx 28 and the exact `boundGap` on three listings.
The number `2716625` appears **zero times** in either listing.  The emitter placed that loop at
`@2703575`, which is precisely the release the checker itself computes; the slack was invented by
the checker.  A grep is what settles "is this the artifact or my model" — not an argument.

This walks the body directly rather than adding a trip-selection flag to `windows`: `windows.go`
  is what `BoundsProofs`' non-degeneracy proofs induct over, and changing its shape to fix a
  minimum would put three verified theorems at risk to save one function. -/
def firstStartOf (env : String → Nat) : SysProg → Option Nat
  | .skip => none
  | .op o => if Sched.isIdleOp o then none else some (Time.toNs env o.startAt)
  | .call _ _ t => some (Time.toNs env t)
  -- The first trip, so offset zero.  This is the one line `windows` gets right for its purpose
  --   and wrong for this one.
  | .forRange _ _ _ _ b => firstStartOf env b
  | .guard _ b => firstStartOf env b
  | .seq a b =>
    match firstStartOf env a, firstStartOf env b with
    | some x, some y => some (min x y)
    | some x, none   => some x
    | none,   some y => some y
    | none,   none   => none

/-- A `forRange` is one macro-task: `trips × period` long, demanding the body's own peak.
Guarded by `periodCoversBody` and `loopSitesTripInvariant`, which are separate obligations because
each fails for a different reason and a conjunction would not say which. -/
def loopTask (P : SysParams) (env : String → Nat) (G : List SysGadget)
    (lo hi : IdxExpr) (period : Time) (b : SysProg) (i off start : Nat) : Task :=
  let n   := hi.eval env - lo.eval env
  let bws := (windows P env (resolve G (resolveFuel G) b)).filter (fun w => !isIdleOp w.2.2)
  let sp  := (max n 1) * Time.toNs env period
  -- **A loop's start is its body's earliest window, not zero.**  `SysProg.forRange` carries no
  --   start field, so this used to be handed a literal `0` — while the emitter folds the loop's
  --   greedy placement into the printed body times (`@1958875 + i*186175 ns`).  Every loop task in
  --   the corpus therefore claimed to start at 0: 13/13 on `DJ`, 10/10 on `primer`, all of
  --   them.  `releaseOf ≤ b.start` then failed by construction and `scheduleFeasible` was false
  --   Independent of any cap.
  -- That falsifies the diagnosis this file carried: `feasible=false` on `DJ`/`DJLegacy` was
  --   read as the idle-extraction background overrunning `surface_d3`'s decoders.  It was not a cap
  --   violation at all.  It was this zero.
  -- `firstStartOf`, not `min` over `windows` — see its docstring: `windows` visits a nested
  --   loop at its last trip, which inflates a minimum by that callee's `(n-1)*period`.
  let base := (firstStartOf env (resolve G (resolveFuel G) b)).getD 0
  { idx := i, start := off + start + base, dur := sp, siteHold := sp
  , sites := (bws.flatMap (fun w => siteKeys env w.2.2)).eraseDups
  , writes := bws.flatMap (fun w => bandIvs env w.2.2.writes)
  , reads  := bws.flatMap (fun w => bandIvs env w.2.2.reads)
  , adaptive := bws.any (fun w => w.2.2.adaptive)
  , isDecode := bws.any (fun w => isDecodeOp w.2.2)
  , demand := fun r => peakOf (fun o => demandOf P env o r) bws }

/-- Reserve a runtime-guarded block as one macro task, including the records enabling it.
The body is audited as its own region. This reserves the enabled branch; it does not claim
that the guarded quantum operations execute on every runtime outcome. -/
def guardTask (P : SysParams) (env : String → Nat) (G : List SysGadget)
    (records : List RecordBand) (body : SysProg) (i : Nat) : Task :=
  let resolvedBody := resolve G (resolveFuel G) body
  let bws := (windows P env resolvedBody).filter (fun w => !isIdleOp w.2.2)
  let start := (firstStartOf env resolvedBody).getD 0
  let span := max 1 (makespan P env resolvedBody G - start)
  { idx := i, start := start, dur := span, siteHold := span
  , sites := (bws.flatMap (fun w => siteKeys env w.2.2)).eraseDups
  , writes := bws.flatMap (fun w => bandIvs env w.2.2.writes)
  , reads := bandIvs env records ++ bws.flatMap (fun w => bandIvs env w.2.2.reads)
  , adaptive := true
  , isDecode := bws.any (fun w => isDecodeOp w.2.2)
  , demand := fun r => peakOf (fun o => demandOf P env o r) bws }

/-- The straight-line statement list of one region, in `seq`-spine order.
`.forRange` and `.call` are leaves here — they are their own tasks, and a loop's body is its own
region. -/
def stmtsOf : SysProg → List SysProg
  | .skip => []
  | .op o => [.op o]
  | .seq a b => stmtsOf a ++ stmtsOf b
  | .call n args t => [.call n args t]
  | .forRange v lo hi pd b => [.forRange v lo hi pd b]
  | .guard records body => [.guard records body]

end Sched

open Sched in
/-- **The tasks of one region.**  `idle_extract` is dropped — it is the background (§4), and giving
it a task would make it collide with everything it protects. -/
def tasksOfRegion (P : SysParams) (env : String → Nat) (G : List SysGadget)
    (p : SysProg) : List Task :=
  (Sched.stmtsOf p).zipIdx.filterMap (fun si =>
    match si.1 with
    | .op o => if Sched.isIdleOp o then none else some (Sched.taskOfOp P env si.2 0 o)
    | .call nm args t => Sched.callTask P env G nm args t si.2 0
    | .forRange _ lo hi pd b => some (Sched.loopTask P env G lo hi pd b si.2 0 0)
    | .guard records body => some (Sched.guardTask P env G records body si.2)
    | _ => none)

/-- **A region's schedule is relative, so rebase it to its own zero.**

A loop body's instructions carry absolute times.  `regionsOf` enumerates each `forRange` body
as its own region, but the emitter folds the loop's placement into the printed body times
(`@1958875 + i*186175 ns`), so those tasks start deep in the program while the region's dependence
releases start at 0.  Every region-local quantity computed on them is then wrong by the offset.

Measured before this fix, on `DJ`: the `<program>:for i` region reported a lower bound of 186 175
against an "achieved" makespan of **2 145 050** — an 11.5× gap that is entirely the loop's absolute
base, not a schedule that is 11.5× too slow.  `patchRound` likewise: 16 525 against 262 000.

Subtracting the minimum start is sound because every quantity this layer computes per region is
translation-invariant: `depBetween` compares indices and sites, `releaseOf` and `chainStart` are
differences, and `achievedMakespan` is a span.  Shifting a whole region changes none of them. -/
def rebaseTasks (ts : List Task) : List Task :=
  let base := (ts.map (fun t => t.start)).min?.getD 0
  ts.map (fun t => { t with start := t.start - base })

/-- The companion: calls this region could not resolve.  A non-empty list means `tasksOfRegion`
silently dropped work, and every verdict computed from it is about a smaller program than the text. -/
def unresolvedCallsOf (G : List SysGadget) (p : SysProg) : List String :=
  (Sched.stmtsOf p).filterMap (fun st =>
    match st with
    | .call nm _ _ => if (G.find? (fun g => g.name == nm)).isSome then none else some nm
    | _ => none)

/-! ## §8. The regions of a file.

**Tightness is checked per region, never on `resolved f`.**  Three reasons, all fatal to the
alternative:
 1. A gadget called from two hundred sites cannot be tight at all of them — the claim is about the
    gadget's own body, once.
 2. `Grover` resolves to ~39 000 ops and `releaseOf` is quadratic; the check would not terminate.
 3. A loop body's `startAt` is trip-relative and `env` sends the loop variable to `0`, which is
    exactly right at base 0 and wrong at any other offset. -/

/-- The loop bodies nested inside one region, each labelled by its enclosing region. -/
def loopRegionsOf (nm : String) : SysProg → List (String × SysProg)
  | .seq a b => loopRegionsOf nm a ++ loopRegionsOf nm b
  | .forRange v _ _ _ b => (nm ++ ":for " ++ v, b) :: loopRegionsOf nm b
  | .guard _ b => (nm ++ ":when", b) :: loopRegionsOf nm b
  | _ => []

/-- Every straight-line region of a file: each gadget body, the program body, and every loop body at
its own zero base. -/
def regionsOf (f : SysFile) : List (String × SysProg) :=
  let tops := f.gadgets.map (fun g => (g.name, g.body)) ++ [("<program>", f.body)]
  tops ++ tops.flatMap (fun r => loopRegionsOf r.1 r.2)

/-- **A loop's period covers its body.**

The first thing on this rail to discharge the cross-trip obligation `windows` explicitly
disclaims.  `windows` visits only the last trip, so a period shorter than the body silently overlaps
trips that no column ever compares. -/
def periodCoversBody (P : SysParams) (env : String → Nat) (G : List SysGadget) : SysProg → Bool
  | .seq a b => periodCoversBody P env G a && periodCoversBody P env G b
  | .guard _ b => periodCoversBody P env G b
  | .forRange _ _ _ pd b =>
    makespan P env (resolve G (resolveFuel G) b) ≤ Time.toNs env pd
      && periodCoversBody P env G b
  | _ => true

/-- The loops whose period is short, named with both numbers. -/
def badPeriods (P : SysParams) (env : String → Nat) (G : List SysGadget) :
    SysProg → List (String × Nat × Nat)
  | .seq a b => badPeriods P env G a ++ badPeriods P env G b
  | .guard _ b => badPeriods P env G b
  | .forRange v _ _ pd b =>
    let need := makespan P env (resolve G (resolveFuel G) b)
    let hav  := Time.toNs env pd
    (if hav < need then [(v, hav, need)] else []) ++ badPeriods P env G b
  | _ => []

/-- **A loop body's site footprint must not depend on the trip**, or it cannot be one macro-node.

True on this corpus for an accidental reason — the ancilla base carries a patch term and no round
term while the record base carries the round — so a hand-written refusing control is required before
this may be quoted as checked. -/
def loopSitesTripInvariant (env : String → Nat) (G : List SysGadget) : SysProg → Bool
  | .seq a b => loopSitesTripInvariant env G a && loopSitesTripInvariant env G b
  | .guard _ b => loopSitesTripInvariant env G b
  | .forRange v _ _ _ b =>
    let at0 := ((opsOf (resolve G (resolveFuel G) (substProg [(v, .lit 0)] (.lit 0) b))).flatMap
                 (Sched.siteKeys env)).eraseDups
    let at1 := ((opsOf (resolve G (resolveFuel G) (substProg [(v, .lit 1)] (.lit 0) b))).flatMap
                 (Sched.siteKeys env)).eraseDups
    at0.length == at1.length && at0.all (fun s => at1.contains s)
      && loopSitesTripInvariant env G b
  | _ => true

/-! ## §9. The file-level verdicts. -/

/-- **Everything about A file's schedule, from one pass over its regions.**

The four file-level functions below each rebuild `tasksOfRegion` for every region.  A probe
that asks for the witness, feasibility, tightness and the slack list — which is every probe, because
a verdict without its companion is not reportable — pays for that four times.  And it is not a cheap
rebuild: `callTask` runs `windows` over `resolve G (resolveFuel G) …` at every call site, which is
the dominant cost in the whole check.

The tasks are built once here and every column is derived from the same list — which also means
the columns cannot disagree with each other, a failure mode this layer has had twice.
The four functions are kept: they are what `Check.lean` and `Laws.lean` cite, and a report is not
  a substitute for a predicate that can be pinned. -/
structure SchedReport where
  regions   : Nat
  tasks     : Nat
  /-- The companion: axes the `machine` block leaves unbounded, i.e. ways this schedule could
  have been blocked that nobody is checking. -/
  unbounded : Nat
  /-- The defect counter, per region then summed — never over a flattened list, because `idx` is
  region-local and flattening invented hundreds of phantom edges once already. -/
  waw       : Nat
  feasible  : Bool
  tight     : Bool
  slack     : List (String × Nat × Nat × Nat)
  unfit     : List (String × Nat × Nat × Nat)
  deriving Repr

/-- **One region's four verdicts, with `releaseOf` computed once per task.**

Sharing `tasksOfRegion` was the wrong consolidation, and the measurement said so.  I predicted
4x and measured none: the same 3 of 7 listings in ~880 s before and after.  Building the tasks is
cheap next to analysing them — `releaseOf` is O(n) per task, so O(n²) per region, and it was being
recomputed six times per task (`scheduleFeasible`, `scheduleTight`, then again inside `slackOps` and
`unfitOps` — each of which calls it once in its filter and once in its map).

`rels` is computed once and every column reads it.  `breaks` likewise.
The `getD 0` is sound only because `idx` is unique within a region — which is not an assumption:
  `BoundsProofs.tasksOfRegion_idx_nodup` discharges it for every region this pipeline builds.  On a
  hand-built list with duplicate indices a task would read another's release, so callers building
  their own `ts` must keep that property. -/
private def regionVerdict (P : SysParams) (bg : Res → Nat) (cap : Res → Option Nat)
    (ts : List Task) : Bool × Bool × List (Nat × Nat × Nat) × List (Nat × Nat × Nat) :=
  let bks  := breaks ts
  let rels := ts.map (fun b => (b.idx, releaseOf P ts b))
  let rel  : Task → Nat := fun b => ((rels.find? (fun q => q.1 == b.idx)).map Prod.snd).getD 0
  let unfitL := ts.filter (fun b =>
    !(decide (rel b ≤ b.start) && fitsAtB bg cap bks ts b b.start))
  let slackL := ts.filter (fun b =>
    !(b.start == rel b || (candidatesB bks b (rel b)).all (fun t => !fitsAtB bg cap bks ts b t)))
  (unfitL.isEmpty, slackL.isEmpty,
   slackL.map (fun b => (b.idx, rel b, b.start)),
   unfitL.map (fun b => (b.idx, rel b, b.start)))

def scheduleReport (P : SysParams) (f : SysFile) (ms : List (String × Nat)) : SchedReport :=
  let bg  := backgroundOf P f.env f
  let cap := capOf ms
  let rs  := regionsOf f
  -- **`rebaseTasks`, because A region's schedule is relative.**  `regionsOf` enumerates each
  --   `forRange` body as its own region, but the emitter folds the loop's placement into the
  --   Printed body times, so those tasks start deep in the program while the region's dependence
  --   releases start at 0.  Every task is then `start > release` by the offset, and the whole
  --   region is slack by construction.
  -- Measured: with the `13050` defect fixed, `DJ`'s first slack row became
  --   `(<program>:for i, idx 0, release 0, start 1958875)` — release zero against a start deep in
  --   the program, which is this and nothing else.  `_ProbeBounds` already rebased; this walk did
  --   not, so the two probes were measuring different things and only one of them was right.
  -- Sound because every per-region quantity here is translation-invariant: `depBetween` compares
  --   indices and sites, `releaseOf`/`chainStart` are differences, `achievedMakespan` is a span.
  let per := rs.map (fun r => (r.1, rebaseTasks (tasksOfRegion P f.env f.gadgets r.2)))
  -- Each region analysed exactly once.
  let vs := per.map (fun q => (q.1, q.2.length, wawEdges q.2, regionVerdict P bg cap q.2))
  { regions   := rs.length
  , tasks     := (vs.map (fun v => v.2.1)).foldl (· + ·) 0
  , unbounded := unboundedAxes ms
  , waw       := (vs.map (fun v => v.2.2.1)).foldl (· + ·) 0
  , feasible  := vs.all (fun v => v.2.2.2.1)
  , tight     := vs.all (fun v => v.2.2.2.2.1)
  , slack     := vs.flatMap (fun v => v.2.2.2.2.2.1.map (fun t => (v.1, t.1, t.2.1, t.2.2)))
  , unfit     := vs.flatMap (fun v => v.2.2.2.2.2.2.map (fun t => (v.1, t.1, t.2.1, t.2.2))) }


/-- **Is every region of this file tight?** -/
def scheduleTightFile (P : SysParams) (f : SysFile) (ms : List (String × Nat)) : Bool :=
  -- `bg` and `cap` hoisted out of the fold for the same reason as above.
  let bg := backgroundOf P f.env f
  let cap := capOf ms
  (regionsOf f).all (fun r =>
    scheduleTight P bg cap (rebaseTasks (tasksOfRegion P f.env f.gadgets r.2)))

/-- The anti-vacuity report, all four companions at once: regions checked, tasks checked, axes the
machine block leaves unbounded, and record WAW/war edges that should not exist. -/
def scheduleWitness (P : SysParams) (f : SysFile) (ms : List (String × Nat)) :
    Nat × Nat × Nat × Nat :=
  let rs := regionsOf f
  let per := rs.map (fun r => tasksOfRegion P f.env f.gadgets r.2)
  -- **`wawEdges` per region, then summed**, not over one flat list across every region: `idx` is
  --   Region-local (`tasksOfRegion` zips from 0 in each), so a flat `a.idx < b.idx` would compare
  --   instructions from different gadget bodies.  Compounding it, a gadget's formals are free in
  --   its body and `bandIvs env` sends them to 0, collapsing every gadget's record space onto one
  --   origin.  The 216/269/115 "write-after-write edges on a single-assignment record space" a
  --   flat count reports are an artifact of the flattening, not an emitter defect.
  (rs.length, (per.map List.length).foldl (· + ·) 0, unboundedAxes ms,
   (per.map wawEdges).foldl (· + ·) 0)

end FormalRV.QParamSpecSys
