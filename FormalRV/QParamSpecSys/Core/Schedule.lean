/-
  FormalRV/QParamSpecSys/Schedule.lean — ★★★ **THE PARALLELISM MODEL.**

  ## §0. WHAT THIS FILE CLAIMS, AND WHAT IT DOES NOT

  Every other column in this layer is a QUANTITY: how many decoders at once, how many bits per µs,
  how long altogether.  This file is about a different kind of statement — **that the schedule could
  not have been tighter** — and that is a claim about instants the listing does NOT contain.

  ⚠⚠⚠ **"WE RAN A GREEDY ALGORITHM" IS NOT A PROPERTY OF AN ARTIFACT.**  A `.sysprog` records where
  each instruction was placed, not how.  If the obligation were "the emitter used list scheduling"
  then nothing in the text could witness it, and a hand-written listing could never satisfy it.  So
  the obligation is stated over the TEXT ALONE:

      an instruction starts at the release time of its dependences,
      **or** every instant in between was infeasible.

  `tightAt` is that predicate.  It re-derives the dependence graph and the resource load from the
  parse and never consults the scheduler.  A listing the emitter produced and a listing a human wrote
  are held to exactly the same thing.

  ★ IT IS A *LOCAL* PROPERTY — "no left shift", the classical ACTIVE-SCHEDULE condition.  It says no
  node could start earlier **holding every other node fixed**.  It does NOT say the makespan is
  minimal: an earlier greedy choice can consume the axis a later critical node needed.  A reader who
  takes "maximally parallel" away from `scheduleTight` is taking away more than is proved, and §9 of
  `SYSTEM_SCHEDULE_PLAN.md` says so at length.

  ## §0b. THE ANTI-VACUITY POSITION, STATED UP FRONT

  ⚠⚠ A TIGHTNESS PREDICATE THAT HOLDS OF EVERYTHING IS WORTHLESS, AND THIS ONE IS EASY TO WRITE THAT
  WAY.  Three traps, all of which this file has to dodge and two of which the competing design fell
  into:

  1. **Counting a task in its own load.**  If the load at `b.start` includes `b`, then the site
     conjunct compares `b` against itself and `scheduleFeasible` is identically FALSE on any op that
     names a qubit — i.e. every op in the corpus.  `others` is the one line that prevents it.
  2. **Testing one instant instead of the whole window.**  A task may START inside `[t, t+dur)`, so
     the load is not maximal at `t`.  `fitsAt` sweeps the breakpoints.
  3. **An undeclared cap.**  `capOf` returns `Option`, and `none` means the machine block declares no
     ceiling — so that axis can never witness a block and tightness is satisfied by having nothing to
     hit.  `unboundedAxes` is the companion that says how many axes are in that state.

  **THE CONTROL IS THAT `scheduleTight` MUST BE `false` ON THE SHIPPED SERIAL CORPUS.**  Every
  listing here is emitted with a serial clock; if this predicate accepted them it would be broken,
  not satisfied.  `Laws.lean` §11 pins exactly that.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QParamSpecSys.Core.Spec

namespace FormalRV.QParamSpecSys

-- ⚠ `FormalRV.QEC.Parametric` FIRST: there are TWO `IdxExpr`s in scope on this rail and
--   `SysProg` is built on the Parametric one.  Without this the `.call` arm and every
--   `lo`/`hi` binder pick up the wrong type and the errors point at the USE, not the open.
open FormalRV.QEC.Parametric
open FormalRV.System.SysProg FormalRV.QParamSys FormalRV.QParamSys.Parser

/-! ## §1. THE RESOURCE AXES — a list, never an index. -/

/-- The constrained axes a schedule must fit inside.

⚠⚠ **AN `inductive`, NOT A POSITION IN A `List Nat`.**  A positional encoding read with `getD`
reports ZERO demand on a short vector, and every tightness certificate for that axis then passes for
the wrong reason.  There is no index arithmetic anywhere in this file.

⚠ `qubits` IS DELIBERATELY ABSENT.  A qubit's lifetime runs `alloc_ancilla` → `consumes`, spanning
many windows, so it is not an instantaneous additive weight and `loadAt` cannot express it.
`peakLive ≤ machine.qubits` remains a separate `machineFits` column, checked post-hoc.  The direction
matters: removing an axis removes possible BLOCKING WITNESSES, so tightness becomes HARDER to
satisfy, never easier — safe here, and NOT safe for feasibility, which is why `machineFits` is still
required alongside. -/
inductive Res where
  | gates | routes | decoders | factories | bandwidth
  deriving DecidableEq, Repr

def Res.all : List Res := [.gates, .routes, .decoders, .factories, .bandwidth]

/-- ★ The `machine { … }` key each axis is bounded by.  Written once, here. -/
def Res.key : Res → String
  | .gates     => "max_parallel_gates"
  | .routes    => "routes"
  | .decoders  => "decoders"
  | .factories => "factories"
  | .bandwidth => "bandwidth"

/-- **THE DEMAND OF ONE INSTRUCTION ON ONE AXIS.**

★★ EVERY ARM IS THE SAME FUNCTION `specOf` ALREADY USES.  A resource the scheduler models but the
spec layer does not compute is one nobody can audit, and two weightings of "how many decoders" is
exactly the rival-model shape this layer spent forty-six modules learning to avoid. -/
def demandOf (P : SysParams) (env : String → Nat) (o : SysOp) : Res → Nat
  | .gates     => wGate o
  | .routes    => wRoute o
  | .decoders  => wDecodeAt env o
  | .factories => wMagicAt env o
  | .bandwidth => opSyndromeRate P env o

/-- **THE CEILING ON ONE AXIS, READ FROM THE LISTING'S OWN `machine` BLOCK.**

⚠⚠ `Option`, NOT `Nat`, AND THE CALLER MUST DESTRUCTURE IT.  `none` means the block declares no
ceiling for this axis — so it can never witness a block, and every tightness certificate that would
have rested on it passes for free.  A `getD 0` here would silently make every axis saturated and a
`getD` of anything large would silently make none of them; both read as a green check.
★ `unboundedAxes` is the companion, and it must be quoted beside any tightness verdict. -/
def capOf (ms : List (String × Nat)) (r : Res) : Option Nat := declared ms r.key

/-- ⚠ THE COMPANION.  How many axes the `machine` block leaves unbounded — i.e. how many of the five
ways this schedule could have been blocked are not being checked at all. -/
def unboundedAxes (ms : List (String × Nat)) : Nat :=
  (Res.all.filter (fun r => (capOf ms r).isNone)).length

/-! ## §2. THE TASK — one scheduling node, read off one line. -/

/-- A site key: the register AND the evaluated index.

⚠⚠ THE INDEX MUST BE **EVALUATED**.  `d[9*Qbase]` at `Qbase = 0` and `d[0]` are the same physical
qubit and must collide; comparing the printed `IdxExpr` would make them different and the dependence
edge between them would never be drawn. -/
abbrev SiteKey := Reg × Nat

/-- An evaluated record band, half-open: `(base, len)` covers `[base, base+len)`. -/
abbrev BandIv := Nat × Nat

/-- **ONE SCHEDULING NODE.**  An op, a call, or a whole loop — the three things that occupy time. -/
structure Task where
  /-- Position in the region's `seq`-spine walk.  ★ THE ORDER IS THE TIE-BREAK and the only thing
  that makes the dependence relation antisymmetric. -/
  idx      : Nat
  /-- ⚠⚠ **READ FROM THE TEXT, NEVER COMPUTED HERE.**  This file CHECKS a schedule; the moment it
  computes one, the obligation is comparing the checker against itself. -/
  start    : Nat
  /-- How long it occupies the resource axes. -/
  dur      : Nat
  /-- How long it occupies its SITES.  `≥ dur`, and strictly greater only for a `route`, which must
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

/-! ## §3. ★★★ THE DEPENDENCE MODEL — the crux, and the only place ordering comes from. -/

/-- Why `a` precedes `b`.  ⚠ THREE REASONS, AND NO OPCODE APPEARS IN ANY OF THEM. -/
inductive DepKind where
  | site | record | reaction
  deriving DecidableEq, Repr

/-- Half-open band overlap. -/
def bandsOverlap (x y : BandIv) : Bool := x.1 < y.1 + y.2 && y.1 < x.1 + x.2

/-- **THE EDGE RELATION.**

**(D1) SITE, λ = 0.** Any shared `SiteKey`.  There is no commuting analysis at this layer: `SysOp`
has one undifferentiated `qubits` list with no per-site mode, so RAW, WAR and WAW are
indistinguishable and every op on a qubit must be treated as read-modify-write.  Conservative, and
the conservative direction is the safe one — it can only over-serialize.

**(D2) RECORD, λ = 0.** Overlapping evaluated bands in the single `s[..]` space, in all three
directions.  ★ THIS IS THE FIRST TIME `->` / `<-` HAVE BEEN LOAD-BEARING: nothing in this repo read
`SysOp.writes` as a dependency before, so the annotations were decoration that `resource` counted.
⚠ Under the single-assignment record discipline WAW and WAR should NEVER fire; `wawEdges` below is
therefore a DEFECT COUNTER, not merely a companion.

**(D3) REACTION, λ = `P.decoderLatencyNs`.** An `adaptive` instruction after ANY earlier decode.
★ Deliberately the conservative quantifier — "any earlier decode", not "the decode it reads" —
because `decode_syndrome` declares no verdict band, so there is no way to say WHICH decode a branch
conditions on.  Narrowing it would need a grammar change. -/
def depBetween (P : SysParams) (a b : Task) : Option (DepKind × Nat) :=
  if a.idx ≥ b.idx then none
  else if b.sites.any (fun s => a.sites.contains s) then some (.site, 0)
  else if b.reads.any  (fun r => a.writes.any (bandsOverlap r))
       || b.writes.any (fun w => a.writes.any (bandsOverlap w))
       || b.writes.any (fun w => a.reads.any  (bandsOverlap w)) then some (.record, 0)
  else if b.adaptive && a.isDecode then some (.reaction, P.decoderLatencyNs)
  else none

/-- ⚠ A SITE EDGE RELEASES AT `siteFin`, EVERY OTHER EDGE AT `fin`.  This is the one place the route
guard enters the timing model: a corridor held past the routing op's own duration delays the next
claimant of those qubits and nothing else. -/
def relEnd : DepKind → Task → Nat
  | .site, a => a.siteFin
  | _,     a => a.fin

/-- **THE EARLIEST INSTANT `b` COULD LEGALLY START, IGNORING RESOURCES.**  `0` when `b` has no
predecessor — which is the correct answer and not a failure. -/
def releaseOf (P : SysParams) (ts : List Task) (b : Task) : Nat :=
  ts.foldl (fun acc a =>
    match depBetween P a b with
    | some (k, lam) => max acc (relEnd k a + lam)
    | none          => acc) 0

/-- ⚠ THE DEFECT COUNTER.  Record WAW/WAR edges, which the single-assignment discipline says cannot
exist.  A non-zero count is a bug in the EMITTER's band allocation, reported rather than absorbed. -/
def wawEdges (ts : List Task) : Nat :=
  (ts.flatMap (fun b => ts.filter (fun a =>
    a.idx < b.idx && (b.writes.any (fun w => a.writes.any (bandsOverlap w))
                      || b.writes.any (fun w => a.reads.any (bandsOverlap w)))))).length

/-! ## §4. THE BACKGROUND — `idle_extract` is SEEDED, never scheduled. -/

/-- **IDLE EXTRACTION IS A CONSTANT LOAD ON THE DECODER, IN EVERY REGION.**

⚠⚠ THIS IS WHAT MAKES REGION-LOCAL SCHEDULING SOUND.  `idle_extract` runs at `@0` for the whole
makespan and consumes `patches` decoder lanes CONTINUOUSLY, but a GADGET BODY contains no
`idle_extract` — so a region scheduled against the machine's full `decoders` and then called under
the program's background would exceed the cap.  Effective capacity is `cap − background`, uniformly.

★ It is excluded from `Task` entirely, exactly as `occsOf` excludes it from occupancy: it is the
BACKGROUND SERVICE, not a claim on a site. -/
def backgroundOf (P : SysParams) (env : String → Nat) (f : SysFile) : Res → Nat :=
  -- ⚠⚠⚠ **THE `let` IS BEFORE THE MATCH, AND THAT IS NOT STYLE — IT IS THE DIFFERENCE BETWEEN
  --   TERMINATING AND NOT.**  Written as `| .decoders => … resolved f …`, the whole file is
  --   RE-RESOLVED on every application; `loadAt` applies this once per axis per instant per
  --   candidate, so a region of n tasks resolved the program O(n³) times and the check never
  --   returned.  Computing it once and closing over the `Nat` removes that work.
  -- ⚠ IT IS NOT THE WHOLE PERFORMANCE STORY, AND I FIRST WROTE THAT IT WAS.  The
  --   whole-corpus probe completes the SAME three listings inside 900 s before and after
  --   this change — identical output, identical timeout — so there is NO measurement
  --   showing it helped.  The remaining cost is `releaseOf` (quadratic in the region) times
  --   `candidates` (one entry per breakpoint below the start, which on a SERIAL listing is
  --   almost every breakpoint).  Pin on one named region until that is addressed.
  let dec := ((windows P env (resolved f)).filterMap (fun w =>
                match w.2.2.kind with
                | .idleExtract p _ => some (p.eval env)
                | _ => none)).foldl (· + ·) 0
  fun r => match r with
           | .decoders => dec
           | _ => 0

/-- The zero background — for a region checked on its own, with the caller's load supplied
separately.  ⚠ USING THIS WHERE A BACKGROUND EXISTS IS THE UNSOUNDNESS; it is named so that a reader
can see which it is. -/
def noBackground : Res → Nat := fun _ => 0

/-! ## §5. FEASIBILITY — whole-window, against all OTHER tasks. -/

/-- ⚠⚠⚠ **`b` IS EXCLUDED FROM ITS OWN LOAD.**  Without this line the site conjunct compares `b`
against itself and `scheduleFeasible` is identically FALSE on every op that names a qubit; the
demand is also double-counted.  One line, and it is the difference between a check and a constant. -/
def others (ts : List Task) (b : Task) : List Task := ts.filter (fun a => a.idx != b.idx)

/-- Total demand on one axis at instant `u`, background included. -/
def loadAt (bg : Res → Nat) (ts : List Task) (u : Nat) (r : Res) : Nat :=
  bg r + ((ts.filter (fun a => a.start ≤ u && u < a.fin)).map (fun a => a.demand r)).foldl (· + ·) 0

/-- The instants at which the load or the site occupancy can jump.  Both are piecewise-constant, so
sweeping these is exact and finite. -/
def breaks (ts : List Task) : List Nat :=
  sortBy (fun a b => decide (a ≤ b)) (ts.flatMap (fun a => [a.start, a.fin, a.siteFin])).eraseDups

/-- **COULD `b` RUN OVER `[t, t + b.dur)` WITHOUT VIOLATING ANYTHING?**

⚠ WHOLE-WINDOW, NOT SINGLE-INSTANT.  `others` may contain a task that STARTS inside `b`'s window, so
the load is not maximal at `t` and testing `t` alone would certify a placement that oversubscribes
halfway through.  Finite because the load only jumps at `breaks`.

★★ `bks` IS THE REGION'S BREAKPOINTS, COMPUTED ONCE AND PASSED IN.

⚠⚠ IT USED TO BE `breaks (others ts b)`, RECOMPUTED INSIDE EVERY CALL — an O(n log n) sort per
candidate per task, i.e. O(n³ log n) per region, which is why the whole-corpus probe never returned.
★ USING THE FULL REGION'S BREAKPOINTS INSTEAD OF `others`' IS NOT AN APPROXIMATION: the load being
swept is over `others`, and it does not jump at `b`'s own boundaries, so the extra instants are
REDUNDANT — same answer, one sort instead of n. -/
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

/-! ## §6. ★★★ THE OBLIGATION. -/

/-- The instants worth testing for an earlier start: the release, plus every breakpoint above it. -/
def candidatesB (bks : List Nat) (b : Task) (rel : Nat) : List Nat :=
  rel :: bks.filter (fun u => rel < u && u < b.start)

/-- Legacy shapes, kept so the `bks`-free spelling still reads.  ⚠ Each recomputes the sort. -/
def candidates (ts : List Task) (b : Task) (rel : Nat) : List Nat :=
  candidatesB (breaks (others ts b)) b rel

/-- **LOCAL TIGHTNESS.**  `b` starts at its release, or every candidate instant in between was
infeasible.

★★★ THIS IS THE WHOLE CLAIM.  "We maximised parallelism" is this predicate holding at every
instruction, and nothing else.  It is a NO-LEFT-SHIFT condition: no node could start earlier holding
every other node fixed. -/
def tightAtB (P : SysParams) (bg : Res → Nat) (cap : Res → Option Nat) (bks : List Nat)
    (ts : List Task) (b : Task) : Bool :=
  let rel := releaseOf P ts b
  -- ★ `List.all` SHORT-CIRCUITS on the first feasible instant, so a SLACK instruction is cheap and
  --   only a genuinely TIGHT one pays for the whole sweep.  That is the right way round: the corpus
  --   is mostly slack today.
  b.start == rel || (candidatesB bks b rel).all (fun t => !fitsAtB bg cap bks ts b t)

def tightAt (P : SysParams) (bg : Res → Nat) (cap : Res → Option Nat)
    (ts : List Task) (b : Task) : Bool :=
  tightAtB P bg cap (breaks ts) ts b

def fitsAt (bg : Res → Nat) (cap : Res → Option Nat) (ts : List Task) (b : Task) (t : Nat) : Bool :=
  fitsAtB bg cap (breaks ts) ts b t

/-- **THE SOUNDNESS HALF** — every task starts no earlier than its release and fits where it is.
★ CHECKED SEPARATELY FROM TIGHTNESS so a failure says WHICH half broke: an infeasible schedule and a
merely lazy one are different defects with different repairs. -/
def scheduleFeasible (P : SysParams) (bg : Res → Nat) (cap : Res → Option Nat)
    (ts : List Task) : Bool :=
  let bks := breaks ts
  ts.all (fun b => decide (releaseOf P ts b ≤ b.start) && fitsAtB bg cap bks ts b b.start)

def scheduleTight (P : SysParams) (bg : Res → Nat) (cap : Res → Option Nat)
    (ts : List Task) : Bool :=
  let bks := breaks ts
  ts.all (tightAtB P bg cap bks ts)

/-- ⚠⚠⚠ **THE NEGATIVE CONTROL'S INSTRUMENT: PUSH ONE INSTRUCTION LATER.**

A tightness predicate that holds of everything is worthless, and the control that used to prove this
one could fail — "it refuses the SHIPPED SERIAL CORPUS" — **EXPIRED THE MOMENT THE SCHEDULER LANDED**.
The corpus is tight now, so a check pinned against its slackness proves nothing about the check.

★ THIS IS THE REPLACEMENT, AND IT CANNOT EXPIRE: take the schedule as shipped, delay ONE instruction,
and the predicate must refuse it.  It is a property of `tightAt`, not of the artifact, so it stays a
control however good the emitter gets.

⚠ DELAY THE LAST INSTRUCTION.  Delaying an earlier one pushes its successors' RELEASES past their
starts, which fails the FEASIBILITY half and would let the tightness control pass for the wrong
reason — a control that fires for the wrong reason is not a control. -/
def delayBy (k δ : Nat) (ts : List Task) : List Task :=
  ts.map (fun t => if t.idx == k then { t with start := t.start + δ } else t)

/-- The last instruction of a region, by emission order — the one with no successors. -/
def lastIdx (ts : List Task) : Nat := ts.foldl (fun acc t => max acc t.idx) 0

/-- ⚠ THE FAILURE NAMES THE INSTRUCTION: `(idx, release, start)`.  A bare `false` on a 38 000-node
program is not a diagnosis. -/
def slackOps (P : SysParams) (bg : Res → Nat) (cap : Res → Option Nat)
    (ts : List Task) : List (Nat × Nat × Nat) :=
  let bks := breaks ts
  (ts.filter (fun b => !tightAtB P bg cap bks ts b)).map
    (fun b => (b.idx, releaseOf P ts b, b.start))

/-- ⚠ AND THE INFEASIBLE ONES, likewise named. -/
def unfitOps (P : SysParams) (bg : Res → Nat) (cap : Res → Option Nat)
    (ts : List Task) : List (Nat × Nat × Nat) :=
  let bks := breaks ts
  (ts.filter (fun b => !(decide (releaseOf P ts b ≤ b.start) && fitsAtB bg cap bks ts b b.start))).map
    (fun b => (b.idx, releaseOf P ts b, b.start))


/-! ## §7. BUILDING THE TASKS — one region at a time. -/

namespace Sched

/-- Site keys of an op: `qubits` AND `consumes`.

⚠⚠ THIS IS A **SUPERSET** OF WHAT `occsOf` USES, DELIBERATELY, AND THE DIRECTION IS LOAD-BEARING.
`occsOf` (`Spec.lean`) maps `qubits` alone; disjointness on supersets implies it on subsets, so a
schedule this file calls feasible is one `siteExclusive` also accepts.  It is NOT "the same predicate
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

⚠ `siteHold := dur`.  **THE ROUTE GUARD IS NOT MODELLED HERE**, and the honest reason is that no
`licenses [...]` clause exists in the grammar, so a corridor's licence window cannot be read off the
line.  In practice (D1) covers the common case — a route names the qubits it brings together and the
CNOT it licenses names them too, so a site edge orders them — but a THIRD instruction could still be
scheduled between them without the corridor being held.  Stated, not silently assumed away. -/
def taskOfOp (P : SysParams) (env : String → Nat) (i off : Nat) (o : SysOp) : Task :=
  let d := opHoldNs P o.kind
  { idx := i, start := off + Time.toNs env o.startAt, dur := d, siteHold := d
  , sites := siteKeys env o
  , writes := bandIvs env o.writes, reads := bandIvs env o.reads
  , adaptive := o.adaptive, isDecode := isDecodeOp o
  , demand := demandOf P env o }

/-- **A CALL IS ONE TASK, AND THE CALLEE IS NOT INLINED.**

The text keeps its `call` line; nothing is unrolled.  The citation rule holds because `.call`
REPRESENTS and `resolve` COSTS is this layer's own identity — the same one `Check.lean` uses.

- **Duration** is the DECLARED `spans`, which `gadgetSpanOK` already refuses when short (`≤`).
- **Demand** is the callee's own PEAK per axis, resolved ONCE at THIS call site's ACTUAL arguments.
  ⚠ Two concurrent calls therefore demand `peak(A) + peak(B)`, an over-estimate since peaks need not
  align.  It can only over-serialize, never admit an infeasible schedule.
- **Footprint is flattened in time**: the call holds every site it will ever touch for its whole
  span.  Conservative, and the price of not inlining.  It is also what makes a gadget's reuse of a
  fixed ancilla base across trips DISCOVERED as a serializing dependence rather than surviving by
  luck.

⚠⚠ AN UNKNOWN CALLEE IS `none`, NOT A ZERO-COST TASK.  Pricing an unresolvable call at zero is how a
whole gadget disappears from a cost with the check still green. -/
def callTask (P : SysParams) (env : String → Nat) (G : List SysGadget)
    (nm : String) (args : List IdxExpr) (t : Time) (i off : Nat) : Option Task :=
  match G.find? (fun g => g.name == nm) with
  | none   => none
  | some g =>
    -- ⚠⚠⚠ **`resolve`, NOT `resolveStep` — ONE LEVEL IS NOT THE CALLEE.**  `resolveStep`
    --   substitutes a single level and `windows` DROPS a residual `.call`, so a gadget that calls
    --   another gadget contributed NOTHING: no sites, no bands, zero demand on all five axes.
    --   MEASURED before the fix: 151 of `DJ`'s 162 call statements became wholly inert tasks
    --   (132/142 on `primer`, 218/234 on `Grover`).  Only the two HAND-WRITTEN listings were
    --   clean, because their callees are leaves — which is why this was invisible.
    -- ★ IT WAS WRONG IN BOTH DIRECTIONS.  `scheduleFeasible` went PERMISSIVE (an inert task fits
    --   anywhere, so unbounded concurrent extraction on one qubit would be accepted) and
    --   `scheduleTight` went OVER-STRICT (`releaseOf = 0` against a correct `start`, refusing
    --   serialisation the emitter had correctly imposed).  `loopTask` seventeen lines below always
    --   used the fixed point; this file contradicted itself about the same question.
    let bws := (windows P env (resolve G (resolveFuel G) (.call nm args ⟨.lit 0, .ns⟩))).filter
                 (fun w => !isIdleOp w.2.2)
    -- ⚠⚠⚠ **THE CALL'S OWN ARGUMENTS MUST BE SUBSTITUTED INTO THE SPAN, AND THEY WERE NOT.**
    --   `Spec.callEnds` does exactly this (`substIdx (g.formals.zip args) g.span.value`); this
    --   path read `g.span` raw.  A gadget's span is symbolic in its OWN FORMALS — after the R2
    --   clock repair `mxDescending` declares `spans W*294200 ns`, and `W` is its first formal,
    --   which no `witness` can bind.  Evaluated at the file's `env` an unbound name is 0, so
    --   EVERY call task for a parametric callee had `dur = siteHold = 0`.
    -- ★ THAT IS THE SAME DEFECT THE EMITTER WAS JUST REPAIRED FOR, one rail over: a call costing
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

/-- **THE EARLIEST INSTANT ANY INSTRUCTION OF THIS BODY RUNS.**

⚠⚠⚠ **`windows` CANNOT ANSWER THIS, AND USING IT HERE WAS A REAL DEFECT I INTRODUCED TODAY.**
`Spec.windows` deliberately visits a nested `forRange` ONLY AT ITS LAST TRIP, offset by
`(n-1) * period` — its own docstring says so, and that is EXACT FOR A MAXIMUM (the makespan) and
WRONG FOR A MINIMUM.  When I gave `loopTask` a real start by taking `min` over the body's windows,
a loop whose earliest statement is a CALL into a loop-bearing gadget got its start over-read by that
callee's last-trip offset.

★ MEASURED, and it is the whole of the residual: `DJLegacy.sysprog:249` is
`@2703575 + i*29575 ns  call extractP1R3(…)`, and `extractP1R3` (`:134`) is
`for 0 ≤ r < 3 every 6525 ns`.  So the start was over-read by `(3-1) * 6525 = 13050` — the exact
gap `slackOps` reported at idx 28 and the exact `boundGap` on three listings.
★★ THE NUMBER `2716625` APPEARS **ZERO TIMES** IN EITHER LISTING.  The emitter placed that loop at
`@2703575`, which is precisely the release the checker itself computes; the slack was INVENTED by
the checker.  A grep is what settles "is this the artifact or my model" — not an argument.

⚠ THIS WALKS THE BODY DIRECTLY rather than adding a trip-selection flag to `windows`: `windows.go`
  is what `BoundsProofs`' non-degeneracy proofs induct over, and changing its shape to fix a
  minimum would put three verified theorems at risk to save one function. -/
def firstStartOf (env : String → Nat) : SysProg → Option Nat
  | .skip => none
  | .op o => if Sched.isIdleOp o then none else some (Time.toNs env o.startAt)
  | .call _ _ t => some (Time.toNs env t)
  -- ★ THE FIRST TRIP, SO OFFSET ZERO.  This is the one line `windows` gets right for its purpose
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
⚠ Guarded by `periodCoversBody` and `loopSitesTripInvariant`, which are separate obligations because
each fails for a different reason and a conjunction would not say which. -/
def loopTask (P : SysParams) (env : String → Nat) (G : List SysGadget)
    (lo hi : IdxExpr) (period : Time) (b : SysProg) (i off start : Nat) : Task :=
  let n   := hi.eval env - lo.eval env
  let bws := (windows P env (resolve G (resolveFuel G) b)).filter (fun w => !isIdleOp w.2.2)
  let sp  := (max n 1) * Time.toNs env period
  -- ⚠⚠⚠ **A LOOP'S START IS ITS BODY'S EARLIEST WINDOW, NOT ZERO.**  `SysProg.forRange` carries no
  --   start field, so this used to be handed a literal `0` — while the emitter FOLDS the loop's
  --   greedy placement into the printed body times (`@1958875 + i*186175 ns`).  Every loop task in
  --   the corpus therefore claimed to start at 0: 13/13 on `DJ`, 10/10 on `primer`, all of
  --   them.  `releaseOf ≤ b.start` then failed by construction and `scheduleFeasible` was FALSE
  --   INDEPENDENT OF ANY CAP.
  -- ⚠⚠ THAT FALSIFIES THE DIAGNOSIS THIS FILE CARRIED: `feasible=false` on `DJ`/`DJLegacy` was
  --   read as the idle-extraction background overrunning `surface_d3`'s decoders.  It was not a cap
  --   violation at all.  It was this zero.
  -- ★ `firstStartOf`, NOT `min` OVER `windows` — see its docstring: `windows` visits a nested
  --   loop at its LAST trip, which inflates a minimum by that callee's `(n-1)*period`.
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

/-- The straight-line statement list of ONE region, in `seq`-spine order.
★ `.forRange` and `.call` are LEAVES here — they are their own tasks, and a loop's body is its own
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
/-- **THE TASKS OF ONE REGION.**  ⚠ `idle_extract` is DROPPED — it is the background (§4), and giving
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

/-- **★★★ A REGION'S SCHEDULE IS RELATIVE, SO REBASE IT TO ITS OWN ZERO.**

⚠⚠⚠ A LOOP BODY'S INSTRUCTIONS CARRY ABSOLUTE TIMES.  `regionsOf` enumerates each `forRange` body
as its own region, but the emitter folds the loop's placement into the printed body times
(`@1958875 + i*186175 ns`), so those tasks start deep in the program while the region's dependence
releases start at 0.  Every region-local quantity computed on them is then wrong by the offset.

MEASURED before this fix, on `DJ`: the `<program>:for i` region reported a lower bound of 186 175
against an "achieved" makespan of **2 145 050** — an 11.5× gap that is entirely the loop's absolute
base, not a schedule that is 11.5× too slow.  `patchRound` likewise: 16 525 against 262 000.

★ SUBTRACTING THE MINIMUM START IS SOUND because every quantity this layer computes per region is
TRANSLATION-INVARIANT: `depBetween` compares indices and sites, `releaseOf` and `chainStart` are
differences, and `achievedMakespan` is a span.  Shifting a whole region changes none of them. -/
def rebaseTasks (ts : List Task) : List Task :=
  let base := (ts.map (fun t => t.start)).min?.getD 0
  ts.map (fun t => { t with start := t.start - base })

/-- ⚠ THE COMPANION: calls this region could not resolve.  A non-empty list means `tasksOfRegion`
silently dropped work, and every verdict computed from it is about a smaller program than the text. -/
def unresolvedCallsOf (G : List SysGadget) (p : SysProg) : List String :=
  (Sched.stmtsOf p).filterMap (fun st =>
    match st with
    | .call nm _ _ => if (G.find? (fun g => g.name == nm)).isSome then none else some nm
    | _ => none)

/-! ## §8. THE REGIONS OF A FILE.

⚠⚠⚠ **TIGHTNESS IS CHECKED PER REGION, NEVER ON `resolved f`.**  Three reasons, all fatal to the
alternative:
 1. A gadget called from two hundred sites cannot be tight at all of them — the claim is about the
    gadget's own body, once.
 2. `Grover` resolves to ~39 000 ops and `releaseOf` is quadratic; the check would not terminate.
 3. A loop body's `startAt` is TRIP-RELATIVE and `env` sends the loop variable to `0`, which is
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

/-- **A LOOP'S PERIOD COVERS ITS BODY.**

★ THE FIRST THING ON THIS RAIL TO DISCHARGE THE CROSS-TRIP OBLIGATION `windows` EXPLICITLY
DISCLAIMS.  `windows` visits only the last trip, so a period shorter than the body silently overlaps
trips that no column ever compares. -/
def periodCoversBody (P : SysParams) (env : String → Nat) (G : List SysGadget) : SysProg → Bool
  | .seq a b => periodCoversBody P env G a && periodCoversBody P env G b
  | .guard _ b => periodCoversBody P env G b
  | .forRange _ _ _ pd b =>
    makespan P env (resolve G (resolveFuel G) b) ≤ Time.toNs env pd
      && periodCoversBody P env G b
  | _ => true

/-- ⚠ The loops whose period is SHORT, named with both numbers. -/
def badPeriods (P : SysParams) (env : String → Nat) (G : List SysGadget) :
    SysProg → List (String × Nat × Nat)
  | .seq a b => badPeriods P env G a ++ badPeriods P env G b
  | .guard _ b => badPeriods P env G b
  | .forRange v _ _ pd b =>
    let need := makespan P env (resolve G (resolveFuel G) b)
    let hav  := Time.toNs env pd
    (if hav < need then [(v, hav, need)] else []) ++ badPeriods P env G b
  | _ => []

/-- **A LOOP BODY'S SITE FOOTPRINT MUST NOT DEPEND ON THE TRIP**, or it cannot be one macro-node.

⚠⚠ TRUE ON THIS CORPUS FOR AN ACCIDENTAL REASON — the ancilla base carries a patch term and no round
term while the record base carries the round — so a hand-written REFUSING control is required before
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

/-! ## §9. THE FILE-LEVEL VERDICTS. -/

/-- **EVERYTHING ABOUT A FILE'S SCHEDULE, FROM ONE PASS OVER ITS REGIONS.**

⚠⚠⚠ THE FOUR FILE-LEVEL FUNCTIONS BELOW EACH REBUILD `tasksOfRegion` FOR EVERY REGION.  A probe
that asks for the witness, feasibility, tightness and the slack list — which is every probe, because
a verdict without its companion is not reportable — pays for that FOUR TIMES.  And it is not a cheap
rebuild: `callTask` runs `windows` over `resolve G (resolveFuel G) …` at every call site, which is
the dominant cost in the whole check.

★ THE TASKS ARE BUILT ONCE HERE AND EVERY COLUMN IS DERIVED FROM THE SAME LIST — which also means
the columns cannot disagree with each other, a failure mode this layer has had twice.
⚠ The four functions are KEPT: they are what `Check.lean` and `Laws.lean` cite, and a report is not
  a substitute for a predicate that can be pinned. -/
structure SchedReport where
  regions   : Nat
  tasks     : Nat
  /-- ⚠ THE COMPANION: axes the `machine` block leaves unbounded, i.e. ways this schedule could
  have been blocked that nobody is checking. -/
  unbounded : Nat
  /-- ⚠ THE DEFECT COUNTER, per region then summed — never over a flattened list, because `idx` is
  region-local and flattening invented hundreds of phantom edges once already. -/
  waw       : Nat
  feasible  : Bool
  tight     : Bool
  slack     : List (String × Nat × Nat × Nat)
  unfit     : List (String × Nat × Nat × Nat)
  deriving Repr

/-- **ONE REGION'S FOUR VERDICTS, WITH `releaseOf` COMPUTED ONCE PER TASK.**

⚠⚠⚠ SHARING `tasksOfRegion` WAS THE WRONG CONSOLIDATION, AND THE MEASUREMENT SAID SO.  I predicted
4x and measured NONE: the same 3 of 7 listings in ~880 s before and after.  Building the tasks is
cheap next to ANALYSING them — `releaseOf` is O(n) per task, so O(n²) per region, and it was being
recomputed SIX times per task (`scheduleFeasible`, `scheduleTight`, then again inside `slackOps` and
`unfitOps` — each of which calls it once in its filter and once in its map).

★ `rels` IS COMPUTED ONCE AND EVERY COLUMN READS IT.  `breaks` likewise.
⚠ THE `getD 0` IS SOUND ONLY BECAUSE `idx` IS UNIQUE WITHIN A REGION — which is not an assumption:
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
  -- ⚠⚠⚠ **`rebaseTasks`, BECAUSE A REGION'S SCHEDULE IS RELATIVE.**  `regionsOf` enumerates each
  --   `forRange` body as its own region, but the emitter folds the loop's placement into the
  --   PRINTED body times, so those tasks start deep in the program while the region's dependence
  --   releases start at 0.  Every task is then `start > release` by the offset, and the whole
  --   region is slack by construction.
  -- ★ MEASURED: with the `13050` defect fixed, `DJ`'s first slack row became
  --   `(<program>:for i, idx 0, release 0, start 1958875)` — release ZERO against a start deep in
  --   the program, which is this and nothing else.  `_ProbeBounds` already rebased; this walk did
  --   not, so the two probes were measuring different things and only one of them was right.
  -- ★ SOUND because every per-region quantity here is TRANSLATION-INVARIANT: `depBetween` compares
  --   indices and sites, `releaseOf`/`chainStart` are differences, `achievedMakespan` is a span.
  let per := rs.map (fun r => (r.1, rebaseTasks (tasksOfRegion P f.env f.gadgets r.2)))
  -- ★ EACH REGION ANALYSED EXACTLY ONCE.
  let vs := per.map (fun q => (q.1, q.2.length, wawEdges q.2, regionVerdict P bg cap q.2))
  { regions   := rs.length
  , tasks     := (vs.map (fun v => v.2.1)).foldl (· + ·) 0
  , unbounded := unboundedAxes ms
  , waw       := (vs.map (fun v => v.2.2.1)).foldl (· + ·) 0
  , feasible  := vs.all (fun v => v.2.2.2.1)
  , tight     := vs.all (fun v => v.2.2.2.2.1)
  , slack     := vs.flatMap (fun v => v.2.2.2.2.2.1.map (fun t => (v.1, t.1, t.2.1, t.2.2)))
  , unfit     := vs.flatMap (fun v => v.2.2.2.2.2.2.map (fun t => (v.1, t.1, t.2.1, t.2.2))) }


/-- **IS EVERY REGION OF THIS FILE TIGHT?** -/
def scheduleTightFile (P : SysParams) (f : SysFile) (ms : List (String × Nat)) : Bool :=
  -- ★ `bg` and `cap` HOISTED OUT OF THE FOLD for the same reason as above.
  let bg := backgroundOf P f.env f
  let cap := capOf ms
  (regionsOf f).all (fun r =>
    scheduleTight P bg cap (rebaseTasks (tasksOfRegion P f.env f.gadgets r.2)))

/-- ⚠⚠ THE ANTI-VACUITY REPORT, all four companions at once: regions checked, tasks checked, axes the
/-! [!] `badSchedule` AND `scheduleFeasibleFile` WERE DELETED WITH THE `schedule { … }` BLOCK.

They were its two adjudicators - the file-level wrappers `#sys_resource`'s (1g) gate called to
turn a listing's `tight: 1` / `feasible: 1` claim into a verdict.  With the block gone they had
no caller, and an unreachable checker is the shape this layer keeps warning about: it cannot be
told apart from one that passes.  ★ THE THEORY IS UNTOUCHED - `scheduleTight`, `slackOps`,
`unfitOps`, `scheduleFeasible`, `tasksOfRegion` and `regionsOf` all survive and are still
exercised by `Laws.lean` and `Bounds.lean` against hand-built task lists.  What went is the
artifact-level DECLARATION by which a listing opted in. -/

machine block leaves UNBOUNDED, and record WAW/WAR edges that should not exist. -/
def scheduleWitness (P : SysParams) (f : SysFile) (ms : List (String × Nat)) :
    Nat × Nat × Nat × Nat :=
  let rs := regionsOf f
  let per := rs.map (fun r => tasksOfRegion P f.env f.gadgets r.2)
  -- ⚠⚠⚠ **`wawEdges` PER REGION, THEN SUMMED.**  It used to run over ONE FLAT LIST across every
  --   region, but `idx` is REGION-LOCAL (`tasksOfRegion` zips from 0 in each), so `a.idx < b.idx`
  --   compared instructions from different gadget bodies.  Compounding it, a gadget's formals are
  --   free in its body and `bandIvs env` sends them to 0, collapsing every gadget's record space
  --   onto one origin.  The 216/269/115 "write-after-write edges on a single-assignment record
  --   space" this reported were an ARTIFACT OF THE FLATTENING, not an emitter defect — and were
  --   reported as a finding twice before anyone checked.
  (rs.length, (per.map List.length).foldl (· + ·) 0, unboundedAxes ms,
   (per.map wawEdges).foldl (· + ·) 0)

end FormalRV.QParamSpecSys
