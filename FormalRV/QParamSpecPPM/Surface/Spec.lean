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

open FormalRV.QParam.GateLang FormalRV.QParamPPM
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

The elaboration uses `eventsIn` with the file's gadget table `f.gadgets`, so a gadget call is
counted through its body. -/
def lowerAt (f : QppmFile) (env : VarEnv) (dataW : Nat) : PPMProg :=
  (alloc dataW ⟨dataW + 1, 0, [], 0⟩ (QParamPPMAST.eventsIn f.gadgets env [] 0 f.prog)).1

/-! Three counters are needed. `refusals` takes a `List Event`, so it does not see what the
elaboration drops: an unresolved gadget call, or a `frameC`, produces no event. `callRefusals` and
`frameRefusals` (below) walk the program itself and count these two cases. -/

/-- The number of Clifford frame updates that the lowering drops.

`QParamPPMAST.events` and `eventsIn` map `.frameC _` to `[]`, because `PPMStmt.frame` holds a Pauli
and there is no ground statement for a Clifford frame. A dropped frame was never applied, so a
resource count over what remains would price a different program. `specPPMCostOK` therefore refuses
a program with a nonzero count. The event list does not show the loss, so this function walks the
program. -/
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
    -- Clifford frames that the lowering drops, see `frameRefusals`.
    + frameRefusals f.gadgets env [] f.prog

/-- Look up a declared key. -/
def declared (f : QppmFile) (k : String) : Option String :=
  f.resource?.bind (fun kvs => (kvs.find? (fun kv => kv.1 == k)).map Prod.snd)

/-- Evaluate a declared key's expression at `env`. -/
def declaredAt (f : QppmFile) (env : VarEnv) (k : String) : Option Nat :=
  (declared f k).bind (fun t =>
    match FormalRV.QParamSpec.ProgParser.parseExpr t with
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

/-- The obligation with an inequality: every declared figure is at least the counted one, and the
lowering dropped nothing.

`QParamPPMAST.countsWith`, from which the `resource` keys are derived, adds the two arms of an
`.ite`, while the ground count takes the arm that runs. On a program with an `ite` the declared
figure is therefore an upper bound, and the equality test `specPPMCostOK` fails.

The inequality alone holds for any large enough declared figure, so a file should also show a point
where the bound is attained. `Examples/DJ/PPMResource.lean` does this for `DJLegacy.qppm` at
`a = 2^n − 1`. -/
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
