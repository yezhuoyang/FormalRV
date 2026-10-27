import FormalRV.QParamSpecSys.Core.Schedule

/-!
# Lower bounds on the makespan of a system program

This module computes, from a `.sysprog` with its start times erased, lower bounds on the makespan any
legal schedule can achieve: the critical path `criticalPath` of the dependence graph (specified by
`chainStart`, computed by `criticalPathFast`) and the area bound `areaBound` of total work over capacity,
combined in `lowerBound`. Comparing the bound with `achievedMakespan` gives `boundGap` and
`isProvablyOptimal`, and `optimalRegions` and `suboptimalRegions` give the file-level readings.
`BoundsProofs` proves that these numbers are bounds.

## §0 The question

`tightAt` (`Schedule.lean`) asks whether any instruction could have started earlier with the others
fixed: a local no-left-shift property that a schedule can meet while far from optimal. This module
asks a global question of the program rather than of a schedule: with the `@t` prefixes erased, what
is the shortest makespan any legal schedule could achieve? A lower bound quantifies over all
schedules, so no run of the emitter, which produces one schedule, can establish it.

## §1 The two bounds

Both are properties of the dependence DAG that `depBetween` already defines, read off the parsed
`.sysprog` instruction lines (shared sites, overlapping record bands, adaptivity) rather than
assumed; a second dependence relation would bound a different program.

- (A) The critical path, a longest-path property: nodes weighted by duration, edges by latency. Every
  schedule lays the longest chain out end to end, and no amount of hardware shortens it.
- (B) The area bound, a capacity property: on axis `r` the total work is `Σ demand_r(i) · dur(i)` and a
  schedule of makespan `M` offers at most `cap_r · M`, so `M ≥ ⌈work_r / cap_r⌉`. It binds even a
  program with no dependences.

`lowerBound` is their maximum, still a lower bound but not the optimum: these are the classic
relaxations and neither sees their interaction (a resource-constrained scheduling optimum can exceed
both). `boundGap` is therefore a distance to the bound, not to the optimum.

## §2 What this buys

    lowerBound  ≤  OPT  ≤  achievedMakespan

When the achieved makespan meets the lower bound, the schedule is provably optimal, with a
certificate checkable from the artifact alone, a strictly stronger statement than `tightAt` makes.
-/

namespace FormalRV.QParamSpecSys

open FormalRV.QEC.Parametric
open FormalRV.System.SysProg FormalRV.QParamSys FormalRV.QParamSys.Parser

/-! ## §3. THE CRITICAL PATH — longest path in the dependence DAG. -/

/-- **THE LONGEST CHAIN THAT MUST COMPLETE BEFORE `b` MAY START.**

Fuel-indexed, and the fuel is the task count — a DAG on `n` nodes has no path longer than `n` edges,
so `chainStart n` is the fixed point.

FUEL, NOT WELL-FOUNDED RECURSION, AND THAT IS DELIBERATE.  A well-founded definition does not
REDUCE, and this layer has already lost a day to exactly that: `resolve` was compiled by WF recursion
by accident and every `decide` on it failed with `Classical.choice` in the axiom list.  Fuel keeps
the whole file kernel-reducible.

THE RECURRENCE IS THE GRAPH PROPERTY.  `chainStart` at `b` is the max over predecessors `a` of
`chainStart a + (a's occupancy under that edge kind) + (the edge's latency)` — which is precisely
"longest path", with node weights `dur`/`siteHold` and edge weights `lam`. -/
def chainStart (P : SysParams) (ts : List Task) : Nat → Task → Nat
  | 0,      _ => 0
  | fuel+1, b =>
    ts.foldl (fun acc a =>
      match depBetween P a b with
      | some (k, lam) =>
        -- THE SAME `relEnd` SPLIT AS `releaseOf`: a SITE edge releases at `siteFin`, every other
        --   edge at `fin`.  A bound computed with a different release rule is a bound on a
        --   different program.
        let occ := match k with | .site => a.siteHold | _ => a.dur
        max acc (chainStart P ts fuel a + occ + lam)
      | none => acc) 0

/-- **THE CRITICAL PATH.**  The longest chain, plus the duration of the node that ends it. -/
def criticalPath (P : SysParams) (ts : List Task) : Nat :=
  ts.foldl (fun acc b => max acc (chainStart P ts ts.length b + b.dur)) 0

/-! ### `chainStart` IS THE SPECIFICATION AND IT IS **EXPONENTIAL**.

It recomputes the entire predecessor subtree at every level: `chainStart (f+1) b` calls
`chainStart f a` for EVERY predecessor `a`, with no sharing.  With fuel = `ts.length` that is
O(n^n).  MEASURED: `surfaceRound` (52 tasks) returns; `primer`'s 600-task file did not finish in
2 000 s.  It is kept because it is the shape the META-THEOREM inducts over — one clean recurrence,
fuel-indexed so it reduces — and a definition that is easy to prove about is worth having even when
it cannot be run.

**THE FAST ONE BELOW IS THE SAME RECURRENCE WITH THE ANSWERS REMEMBERED.**  `depBetween` requires
`a.idx < b.idx`, so a task list built in emission order is ALREADY TOPOLOGICALLY SORTED: one
left-to-right pass suffices, and every predecessor's value is already in the accumulator.

THAT IS A PRECONDITION, NOT A FACT — `idxSorted` states it, and `getD 0` below is sound ONLY
under it.  On an unsorted list a predecessor would silently read as 0 and the "bound" would be too
small, which is the one direction a bound must never fail in. -/
def idxSorted : List Task → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a.idx < b.idx) && idxSorted (b :: rest)

/-- The chain start of every task, in one pass.  Cons-and-reverse, never `acc ++ [x]`: this layer
has already taken a stack overflow from a quadratic append inside a fold. -/
def chainStartsFast (P : SysParams) (ts : List Task) : List (Nat × Nat) :=
  (ts.foldl (fun acc b =>
    let v := ts.foldl (fun m a =>
      match depBetween P a b with
      | some (k, lam) =>
        let occ := match k with | .site => a.siteHold | _ => a.dur
        let ca := ((acc.find? (fun q => q.1 == a.idx)).map Prod.snd).getD 0
        max m (ca + occ + lam)
      | none => m) 0
    (b.idx, v) :: acc) []).reverse

/-- **THE CRITICAL PATH, COMPUTED.**  Equal to `criticalPath` only when `idxSorted ts`; the
agreement is PINNED on a real region in `Laws.lean` rather than assumed. -/
def criticalPathFast (P : SysParams) (ts : List Task) : Nat :=
  let cs := chainStartsFast P ts
  ts.foldl (fun acc b =>
    max acc (((cs.find? (fun q => q.1 == b.idx)).map Prod.snd).getD 0 + b.dur)) 0

/-! ## §4. THE AREA BOUND — total work over capacity. -/

/-- Total axis-nanoseconds of demand on `r`. -/
def workOn (ts : List Task) (r : Res) : Nat :=
  ts.foldl (fun acc a => acc + a.demand r * a.dur) 0

/-- **THE AREA BOUND ON ONE AXIS**, `⌈work / cap⌉`.

CEILING, NOT TRUNCATION.  47 units of work on a capacity of 10 needs 5 instants, not 4; rounding
down would make the "bound" smaller than a value every schedule exceeds, which is not a bound.
`none` ⇒ `0`.  An axis the machine block does not bound imposes no area constraint, and returning
anything else would invent one.  `unboundedAxes` is the companion. -/
def areaBound (cap : Res → Option Nat) (ts : List Task) (r : Res) : Nat :=
  match cap r with
  | none => 0
  | some c => if c == 0 then 0 else (workOn ts r + c - 1) / c

/-- The strongest area bound over all axes. -/
def areaBoundAll (cap : Res → Option Nat) (ts : List Task) : Nat :=
  Res.all.foldl (fun acc r => max acc (areaBound cap ts r)) 0

/-! ## §5. THE BOUNDS, AND THE CERTIFICATE. -/

/-- **THE LOWER BOUND.**  The max of two relaxations, each of which every legal schedule satisfies. -/
def lowerBound (P : SysParams) (cap : Res → Option Nat) (ts : List Task) : Nat :=
  max (criticalPath P ts) (areaBoundAll cap ts)

/-- **THE UPPER BOUND** — what this schedule actually achieved.  Not a bound in the same sense: it
is EXHIBITED by the artifact, so it needs no proof, only a reading. -/
def achievedMakespan (ts : List Task) : Nat :=
  ts.foldl (fun acc b => max acc b.fin) 0

/-! THE FAST PAIR, now that `areaBoundAll` and `achievedMakespan` are in scope. -/
def lowerBoundFast (P : SysParams) (cap : Res → Option Nat) (ts : List Task) : Nat :=
  max (criticalPathFast P ts) (areaBoundAll cap ts)

def isProvablyOptimalFast (P : SysParams) (cap : Res → Option Nat) (ts : List Task) : Bool :=
  achievedMakespan ts == lowerBoundFast P cap ts

/-- THE DISTANCE TO THE BOUND — **NOT** the distance to the optimum.  The optimum lies somewhere in
`[lowerBound, achievedMakespan]`; a non-zero gap means the bound is weak, the schedule is weak, or
both, and this number cannot tell you which. -/
def boundGap (P : SysParams) (cap : Res → Option Nat) (ts : List Task) : Nat :=
  achievedMakespan ts - lowerBound P cap ts

/-- **THE CERTIFICATE OF OPTIMALITY.**  When the achieved makespan MEETS the lower bound, no
schedule of this program can be shorter — the artifact carries its own proof of optimality.

`false` MEANS NOTHING EITHER WAY.  It is not evidence the schedule is bad; the relaxations are not
tight in general.  This is a one-sided certificate and must be quoted as one. -/
def isProvablyOptimal (P : SysParams) (cap : Res → Option Nat) (ts : List Task) : Bool :=
  achievedMakespan ts == lowerBound P cap ts

/-! ## §6. THE FILE-LEVEL READINGS. -/

def boundsOfRegion (P : SysParams) (f : SysFile) (ms : List (String × Nat)) (p : SysProg) :
    Nat × Nat × Nat :=
  let ts := tasksOfRegion P f.env f.gadgets p
  (lowerBound P (capOf ms) ts, achievedMakespan ts, ts.length)

/-- THE REGIONS WHOSE SCHEDULE IS **PROVABLY OPTIMAL**, and the ones that are not, named. -/
def optimalRegions (P : SysParams) (f : SysFile) (ms : List (String × Nat)) : List String :=
  (regionsOf f).filterMap (fun r =>
    let ts := tasksOfRegion P f.env f.gadgets r.2
    if isProvablyOptimal P (capOf ms) ts then some r.1 else none)

def suboptimalRegions (P : SysParams) (f : SysFile) (ms : List (String × Nat)) :
    List (String × Nat × Nat) :=
  (regionsOf f).filterMap (fun r =>
    let ts := tasksOfRegion P f.env f.gadgets r.2
    if isProvablyOptimal P (capOf ms) ts then none
    else some (r.1, lowerBound P (capOf ms) ts, achievedMakespan ts))

end FormalRV.QParamSpecSys
