-- `alloc`, `refusals` and `callRefusals` are compiler functions; the language does not depend on
-- the compiler, so the spec layer imports them explicitly.
import FormalRV.Descent.CoherentPPM
import FormalRV.QParamPPM.File
import FormalRV.Resource.PPMCount

/-!
# Resource claims of `.qppm` programs and their check

This module is the spec language for QParamPPM programs. `specPPMCostOK` elaborates a program at an
environment, lowers it to a ground `PPMProg` (`lowerAt`), counts it with the counters of
`FormalRV/Resource/PPMCount.lean` (`costOf`, `PPMCost`) and compares key by key with the file's
declared `resource` line (`declared`, `declaredAt`); `specPPMCostLE` is the upper-bound form.
`refusalsAt` and `frameRefusals` count what the lowering dropped, and `resourceKeysPresent` lists
the keys a file writes. It is the sibling of `FormalRV/QParamSpec/` as `QParamPPM/` is of `QParam/`:

    spec program:
      requires  0 < n
      resource  { meas: n, correct: n, magicT: 0, magicCCZ: 0 }

The resource line is checked, not declared: a file whose numbers are wrong fails, and a file that
omits a key says nothing about it. The keys are counted by `countMeas` (`meas`, Pauli-product
measurements, the dominant PPM cost), `countCorrect` (`correct`, outcome-conditioned frame
corrections), `countMagicT` (`magicT`, `|T⟩` states consumed), `countMagicCCZ` (`magicCCZ`, `|CCZ⟩`
states consumed) and `List.length` (`stmts`).

## Limitations

- `magicT` under-counts: a depth-`e ≥ 4` rotation emits one `useT` and consumes `e − 3` deeper
  states with no `useT` statement.
- `magicCCZ` has no source anchor: nothing in the lowering to the ground `PPMProg` emits `.useCCZ`,
  so `magicCCZ: 0` holds of every compiled program and such a line in a corpus file is evidence of
  nothing.
- `requires` is carried but not evaluated here; nothing in this module claims a precondition holds.
-/

namespace FormalRV.QParamSpecPPM

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open FormalRV.PPM.Prog FormalRV.Resource

/-- The counted resource of a ground PPM program — every field from a shipped counter. -/
structure PPMCost where
  meas     : Nat
  correct  : Nat
  magicT   : Nat
  magicCCZ : Nat
  stmts    : Nat
  deriving DecidableEq, Repr

/-- **The read-off.**  Nothing here is supplied; every field is counted. -/
def costOf (p : PPMProg) : PPMCost :=
  { meas := countMeas p, correct := countCorrect p, magicT := countMagicT p,
    magicCCZ := countMagicCCZ p, stmts := p.length }

/-- Elaborate a QParamPPM program at an environment and lower it to a ground `PPMProg`.

**This used `QParamPPMAST.events`, which deletes every `.call`.**  `QppmFile.gadgets` was parsed,
stored — and never read, so a `.qppm` that calls a gadget was counted with its calls removed.
Measured on `GadgetLoop.qppm` at `n = 3`: the shipped route lowered the whole program to
**0 statements** (its only statement is a gadget call in a loop) while the file's own `resource`
line correctly claims `meas: n, correct: n`.  Threading `f.gadgets` through `eventsIn` gives
6 statements, `meas = 3`, `correct = 3` — which is what the file says. -/
def lowerAt (f : QppmFile) (env : VarEnv) (dataW : Nat) : PPMProg :=
  (alloc dataW ⟨dataW + 1, 0, [], 0⟩ (QParamPPMAST.eventsIn f.gadgets env [] 0 f.prog)).1

/-! **Three counters are needed and no two of them are sound.**  `refusals` takes a
`List Event`, so anything the elaboration drops is invisible to it — the events never exist to be
counted.  That is how `GadgetLoop.qppm` could lower to the empty program with `refusalsAt = 0`
(unresolved call), and how every Clifford-bearing program in the corpus reports zero today
(dropped `frameC`).  Both fixes are AST walks: `callRefusals`, and `frameRefusals` below. -/

/-- **Clifford frame updates the lowering silently deletes.**

`QParamPPMAST.events`/`eventsIn` both carry the arm `| .frameC _ => []`, and `injectT` turns every
π/4 rotation into a `.frameC`.  A `CNOT` is three π/4 rotations and an `H` is three more, so **every
Clifford in a program vanishes on the way to the ground layer.**  Measured on `DJ.qppm` at
`n = 3`: nine `frameC` in, zero Cliffords out — `eventsIn` returns the measurement skeleton and
nothing else.

And `refusals` cannot see it, for exactly the reason it cannot see a dropped gadget call: it
takes a `List Event`, and a dropped `frameC` produces no event to count.  So this walks the AST,
which is the same fix `callRefusals` already is — `refusals` and `callRefusals` were paired for
this defect class and needed a third member.

"A Clifford is free" means zero cost, not zero effect.  A frame that is dropped rather than
carried is a frame that was never applied, and a resource line computed over the remains prices a
program nobody wrote.  Counting them here makes `specPPMCostOK` refuse rather than answer.

This is a detector, not a fix.  The real repair is to carry the frame and conjugate subsequent
measurement axes by it (`P ↦ F P F†`, closed because a Clifford conjugates a Pauli to a Pauli) —
which needs a ground constructor for a Clifford frame, since `PPMStmt.frame` holds a Pauli. -/
partial def frameRefusals (genv : PPMGadgetEnv) (env : VarEnv) (aenv : ArrEnv) :
    QParamPPMAST → Nat
  | .frameC _ => 1
  -- resolved through calls, exactly as `callRefusals` resolves them: a Clifford inside a callee
  --   is dropped just the same, and a per-body count that stops at the call boundary would miss
  --   every gadget-borne `H` in the corpus.
  | .call nm as m =>
      match genv.find? (fun g => g.name == nm) with
      | none   => 0            -- the call itself is already counted by `callRefusals`
      | some g =>
          let body := QParamPPMAST.substE (g.params.zip as) g.body
          match m with
          | .gen (.var v)           => if v == idxVar then frameRefusals genv env aenv body else 0
          | .gen (.add (.var v) _)  => if v == idxVar then frameRefusals genv env aenv body else 0
          | .gen (.add _ (.var v))  => if v == idxVar then frameRefusals genv env aenv body else 0
          | _ => 0
  | .app a b | .ite _ a b => frameRefusals genv env aenv a + frameRefusals genv env aenv b
  | .cond _ b | .embed _ b => frameRefusals genv env aenv b
  | .condNot _ b => frameRefusals genv env aenv b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b =>
      frameRefusals genv env aenv b
  | _ => 0

def refusalsAt (f : QppmFile) (env : VarEnv) : Nat :=
  refusals (QParamPPMAST.eventsIn f.gadgets env [] 0 f.prog)
    + QParamPPMAST.callRefusals f.gadgets env [] f.prog
    -- The third member: without it a Clifford-bearing program lowered to a measurement skeleton
    --   would report zero refusals and its resource line would be checked against the remains.
    --   See `frameRefusals`.
    + frameRefusals f.gadgets env [] f.prog

/-- Look up a declared key. -/
def declared (f : QppmFile) (k : String) : Option String :=
  f.resource?.bind (fun kvs => (kvs.find? (fun kv => kv.1 == k)).map Prod.snd)

/-- Evaluate a declared key's expression at `env`. -/
def declaredAt (f : QppmFile) (env : VarEnv) (k : String) : Option Nat :=
  (declared f k).bind (fun t =>
    match Parser.parseExpr t with
    | .ok e => some (e.eval env [])
    | .error _ => none)

/-- **The obligation.**  Every key the file writes must equal what the lowered program counts,
and the lowering must have dropped nothing.

A file with no `resource` line passes vacuously — which is why `resourceKeysPresent` below exists
and why a corpus entry without one is not evidence. -/
def specPPMCostOK (f : QppmFile) (env : VarEnv) (dataW : Nat) : Bool :=
  let c := costOf (lowerAt f env dataW)
  let ok (k : String) (actual : Nat) : Bool :=
    match declaredAt f env k with
    | some d => d == actual
    | none   => true          -- not written ⇒ not claimed
  refusalsAt f env == 0
    && ok "meas" c.meas && ok "correct" c.correct
    && ok "magicT" c.magicT && ok "magicCCZ" c.magicCCZ && ok "stmts" c.stmts

/-- **The obligation, with the relation it actually means: `actual ≤ declared`.**

**`specPPMCostOK` above tests `==`, and that is the wrong relation for a compiled figure.**
The emitter derives every `resource` key with `QParamPPMAST.countsWith`, whose `.ite` arm is
`x + y` — **a deliberate resource ceiling**, because which arm of a compile-time branch survives
depends on the parameter point and an allocator that under-counts hands out a wire twice.  The
ground count takes the branch that runs.  So on any program with an `ite` the two differ by
construction, and `==` reports a defect that is not one.

Measured, on `DJLegacy.qppm`, whose oracle is `for i < n: if (a >> i) % 2 = 1: CX(i, n)`:

      ground meas  =  declared meas  −  6 · (n − popcount(a below n))

  attained (gap 0) exactly when every bit of `a` below `n` is set, and loose by `6` per clear bit —
  one skipped `CX`, which is three π/4 rotations at two measurements each.  Eleven points, both
  parameters varied.  `Examples/DJ/PPMResource.lean` carries them.

This is a weakening of the obligation and it is not free.  `≤` alone is satisfied by a declared
figure of any size, so a file could pass by claiming a huge number.  A unit is only meaningfully
checked when it also exhibits a point where the bound is tight — which is why `ExDJResource`
proves attainment at `a = 2^n − 1` rather than only the inequality. -/
def specPPMCostLE (f : QppmFile) (env : VarEnv) (dataW : Nat) : Bool :=
  let c := costOf (lowerAt f env dataW)
  let le (k : String) (actual : Nat) : Bool :=
    match declaredAt f env k with
    | some d => actual <= d
    | none   => true          -- not written ⇒ not claimed
  refusalsAt f env == 0
    && le "meas" c.meas && le "correct" c.correct
    && le "magicT" c.magicT && le "magicCCZ" c.magicCCZ && le "stmts" c.stmts

/-- Which of the five keys the file actually writes.  The anti-vacuity companion to
`specPPMCostOK`: a file claiming nothing satisfies it trivially. -/
def resourceKeysPresent (f : QppmFile) : List String :=
  (["meas", "correct", "magicT", "magicCCZ", "stmts"]).filter (fun k => (declared f k).isSome)

end FormalRV.QParamSpecPPM
