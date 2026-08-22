/-
  FormalRV.QParamSpecPPM.Spec
  ───────────────────────────
  **QParamSpecPPM — THE SPEC LANGUAGE FOR QParamPPM.**

  Sibling of `FormalRV/QParamSpec/` exactly as `QParamPPM/` is of `QParam/`.

      spec program:
        requires  0 < n
        resource  { meas: n, correct: n, magicT: 0, magicCCZ: 0 }

  ## ★★ THE RESOURCE LINE IS CHECKED, NOT DECLARED

  `specPPMCostOK` elaborates the program at an environment, lowers it to a ground `PPMProg`, counts
  it with `FormalRV/Resource/PPMCount.lean`'s shipped counters, and compares — key by key.  A file
  whose numbers are wrong FAILS; a file that omits a key says nothing about it.

  | key | counted by | meaning |
  |---|---|---|
  | `meas` | `countMeas` | Pauli-product measurements — the dominant PPM cost unit |
  | `correct` | `countCorrect` | outcome-conditioned frame corrections |
  | `magicT` | `countMagicT` | `\|T⟩` states consumed |
  | `magicCCZ` | `countMagicCCZ` | `\|CCZ⟩` states consumed |
  | `stmts` | `List.length` | statement count |

  ## ⚠ TWO KEYS ARRIVE COMPROMISED, AND THIS FILE DOES NOT PRETEND OTHERWISE

  * `magicT` **under-counts**: a depth-≥4 rotation consumes further magic with no `.useT`.
  * `magicCCZ` has **no source anchor** — nothing in the `Circ → PPM` arrow emits `.useCCZ`, so
    `magicCCZ: 0` is satisfied by every compiled program and the key is refusal-satisfiable.

  Both are recorded in `REFACTOR_PLAN_LOWER_LAYERS.md` §3.6 D5.  They are accepted here because a
  key that is checked-but-weak is still better than a number in a comment — but a `magicCCZ: 0`
  line in a corpus file is **evidence of nothing**, and a reader must know that.

  ## ⚠ WHAT IS NOT HERE

  `requires` is captured and carried but NOT evaluated: a precondition needs the `SProp` interpreter
  from `QParamSpec/Core/SpecAst.lean`, and wiring it is a separate step.  Nothing here claims a
  precondition holds.
-/
import FormalRV.QParamPPM.File
import FormalRV.Resource.PPMCount

namespace FormalRV.QParamSpecPPM

open FormalRV.Shor.Program.GateLang FormalRV.Descent.CoherentPPM
open FormalRV.PPM.Prog FormalRV.Resource FormalRV.QParamPPM

/-- The counted resource of a ground PPM program — every field from a shipped counter. -/
structure PPMCost where
  meas     : Nat
  correct  : Nat
  magicT   : Nat
  magicCCZ : Nat
  stmts    : Nat
  deriving DecidableEq, Repr

/-- **THE READ-OFF.**  Nothing here is supplied; every field is counted. -/
def costOf (p : PPMProg) : PPMCost :=
  { meas := countMeas p, correct := countCorrect p, magicT := countMagicT p,
    magicCCZ := countMagicCCZ p, stmts := p.length }

/-- Elaborate a QParamPPM program at an environment and lower it to a ground `PPMProg`.

⚠⚠ **THIS USED `PPMSymN.events`, WHICH DELETES EVERY `.call`.**  `QppmFile.gadgets` was parsed,
stored — and never read, so a `.qppm` that CALLS a gadget was counted with its calls removed.
Measured on `40_GadgetLoop.qppm` at `n = 3`: the shipped route lowered the whole program to
**0 statements** (its only statement is a gadget call in a loop) while the file's own `resource`
line correctly claims `meas: n, correct: n`.  Threading `f.gadgets` through `eventsIn` gives
6 statements, `meas = 3`, `correct = 3` — which is what the file says. -/
def lowerAt (f : QppmFile) (env : VarEnv) (dataW : Nat) : PPMProg :=
  (alloc dataW ⟨dataW + 1, 0, [], 0⟩ (PPMSymN.eventsIn f.gadgets env [] 0 f.prog)).1

/-- Statements the lowering would DROP.  ⚠ A resource claim is worthless if the program it counts
was silently truncated, so every check below is paired with this.

⚠⚠ **BOTH COUNTERS ARE NEEDED AND NEITHER ALONE IS SOUND.**  `refusals` takes a `List Event`, so
an UNRESOLVED CALL is invisible to it — the events never exist to be counted.  That is exactly how
`40_GadgetLoop.qppm` could lower to the empty program with `refusalsAt = 0`.  `callRefusals` walks
the AST instead and counts the calls this elaboration dropped. -/
def refusalsAt (f : QppmFile) (env : VarEnv) : Nat :=
  refusals (PPMSymN.eventsIn f.gadgets env [] 0 f.prog)
    + PPMSymN.callRefusals f.gadgets env [] f.prog

/-- Look up a declared key. -/
def declared (f : QppmFile) (k : String) : Option String :=
  f.resource?.bind (fun kvs => (kvs.find? (fun kv => kv.1 == k)).map Prod.snd)

/-- Evaluate a declared key's expression at `env`. -/
def declaredAt (f : QppmFile) (env : VarEnv) (k : String) : Option Nat :=
  (declared f k).bind (fun t =>
    match Parser.parseExpr t with
    | .ok e => some (e.eval env [])
    | .error _ => none)

/-- **★★ THE OBLIGATION.**  Every key the file WRITES must equal what the lowered program COUNTS,
and the lowering must have dropped nothing.

⚠ A file with no `resource` line passes vacuously — which is why `resourceKeysPresent` below exists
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

/-- Which of the five keys the file actually writes.  ★ The anti-vacuity companion to
`specPPMCostOK`: a file claiming nothing satisfies it trivially. -/
def resourceKeysPresent (f : QppmFile) : List String :=
  (["meas", "correct", "magicT", "magicCCZ", "stmts"]).filter (fun k => (declared f k).isSome)

end FormalRV.QParamSpecPPM
