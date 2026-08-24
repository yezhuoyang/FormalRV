/-
  FormalRV.QParamQEC.FilePins
  ───────────────────────────
  **THE DERIVED CONTROL FLOW, CHECKED — because everything else rests on it.**

  `File.lean` claims two things that are not obvious and, if wrong, would be wrong *quietly*:

  1. `ltI`/`leI`/`eqI`/`notI` are Iverson brackets over TRUNCATED subtraction — they return `1` or
     `0` and nothing else, at every argument.  A bracket that returned `2` somewhere would make
     `if g: A` run the body twice and charge twice, with no error anywhere.
  2. `iteProg` and `callProg` cost what they are supposed to: `cost (if g: A) = g * cost A`, and a
     call costs its body with the formals bound.

  ⚠⚠ **A GUARD THAT IS NEVER SEEN TO REFUSE CHECKS NOTHING.**  Every positive here is paired with
  the negative that would fire if the definition drifted.
-/
import FormalRV.QParamQEC.File
import FormalRV.QEC.Kernel.Resource

namespace FormalRV.QParamQEC.File

open FormalRV.QEC.Parametric FormalRV.QEC.Kernel FormalRV.PPM.Prog

/-! ## §1. ★★ THE TRUTH TABLES, EXHAUSTIVELY OVER A WINDOW.

`decide` over `0 ≤ x, y < 8` is 64 cases per bracket — enough to catch a sign slip, an off-by-one
and a monus mistake, which is every way these can be wrong. -/

private def win : List Nat := [0, 1, 2, 3, 4, 5, 6, 7]
private def E (n : Nat) : String → Nat := fun _ => n
private def ev (e : IdxExpr) (x y : Nat) : Nat :=
  e.eval (fun v => if v == "x" then x else if v == "y" then y else 0)

/-! **`ltI` IS `<`.**  Not "is 0 or 1" — is the actual predicate, at every point of the window. -/
#guard win.all (fun x => win.all (fun y =>
  ev (ltI (.var "x") (.var "y")) x y == (if x < y then 1 else 0)))

/-! **`leI` IS `≤`.** -/
#guard win.all (fun x => win.all (fun y =>
  ev (leI (.var "x") (.var "y")) x y == (if x ≤ y then 1 else 0)))

/-! **`eqI` IS `=`.** -/
#guard win.all (fun x => win.all (fun y =>
  ev (eqI (.var "x") (.var "y")) x y == (if x == y then 1 else 0)))

/-! **`notI` FLIPS A 0/1 GUARD** — and only a 0/1 guard.  `notI 2 = 0`, not `-1`, because monus.
Stated so nobody feeds it a non-guard. -/
#guard (notI (.lit 0)).eval (E 0) == 1 && (notI (.lit 1)).eval (E 0) == 0

/-! ⚠⚠ NEGATIVE CONTROLS.  These are the *wrong* definitions a careless edit would produce, and
they must NOT satisfy the tables above.  A test suite that only ever passes is not a test suite. -/

/-! `y - x` alone is NOT a bracket — it is the difference.  It agrees with `<` only at `y = x + 1`,
so this must be `false`. -/
#guard !(win.all (fun x => win.all (fun y =>
  ev (.sub (.var "y") (.var "x")) x y == (if x < y then 1 else 0))))

/-! ★ AND THE WINDOW REALLY SEES A DISAGREEMENT — the control above could pass by the window being
empty.  At `x = 0, y = 3` the difference is 3 where the bracket is 1. -/
#guard ev (.sub (.var "y") (.var "x")) 0 3 == 3
#guard ev (ltI (.var "x") (.var "y")) 0 3 == 1

/-! Swapping the operands of `ltI` gives `>`, not `<` — so orientation is pinned, not assumed. -/
#guard ev (ltI (.var "y") (.var "x")) 3 0 == 1
#guard ev (ltI (.var "x") (.var "y")) 3 0 == 0

/-! ## §2. ★★ THE COST LAWS — what the desugaring is FOR.

`Resource.progMerges` is used as the witness column: it is a `sumOver` walk, so whatever it does on
these shapes, every other exact column does too. -/

private def oneMerge : QECProg := .stmt (QECStmt.merge PKind.z [.lit 0, .lit 1])

/-! **`cost (if g: A) = g * cost A`** — EXACT, not a ceiling.  At `g = 1` the body is charged once;
at `g = 0` it is charged nothing, and the `else`-less form contributes no node. -/
#guard Resource.progMerges (E 0) (iteProg 1 (.lit 1) oneMerge .skip) == 1
#guard Resource.progMerges (E 0) (iteProg 1 (.lit 0) oneMerge .skip) == 0

/-! **AND WITH AN `else`, EXACTLY ONE BRANCH RUNS** — because `g + (1 - g) = 1` on a 0/1 guard.
Both branches are in the TERM; only one has a positive trip count. -/
#guard Resource.progMerges (E 0) (iteProg 2 (.lit 1) oneMerge oneMerge) == 1
#guard Resource.progMerges (E 0) (iteProg 2 (.lit 0) oneMerge oneMerge) == 1

/-! ⚠ THE NEGATIVE: a guard is not a trip count in general.  If someone wrote the bound as a plain
difference instead of a bracket, `if 3 < 7` would charge FOUR merges.  This pins that the bracket is
what stops it. -/
#guard Resource.progMerges (E 0) (.forRange "#k" (.lit 0) (.sub (.lit 7) (.lit 3)) oneMerge) == 4
#guard Resource.progMerges (E 0) (iteProg 3 (ltI (.lit 3) (.lit 7)) oneMerge .skip) == 1

/-! ## §3. ★★ A CALL COSTS ITS BODY, WITH THE FORMALS BOUND.

`sumOver s 1 f = f s`, so a one-trip loop is a binder and nothing else. -/

/-- A body whose cost is invisible but whose ADDRESSES read the formals — so a mis-binding would
show up as a different merge, not merely a different count. -/
private def bodyPQ : QECProg := .stmt (QECStmt.merge PKind.z [.var "p", .var "q"])

/-! One merge, however the formals are bound: the call adds no cost of its own. -/
#guard Resource.progMerges (E 0) (callProg 4 ["p", "q"] [.lit 3, .lit 5] bodyPQ) == 1

/-! ★★ **AND THE FORMALS REALLY CARRY THE ARGUMENTS.**

⚠⚠ A COUNT CANNOT SEE A MIS-BINDING.  `progMerges` returns `1` whatever the formals are bound to, so
counting merges is a VACUOUS control for capture — the first version of this section did exactly
that and would have passed on a broken `callProg`.  What is needed is a walk that GROUNDS the merge
and reads its patch list back out; `evalStmt` is the repo's own bridge from symbolic to ground, so
the walk below is the `sumOver` recursion with `evalStmt` at the leaf and nothing else. -/

private def mergePatches (env : String → Nat) : QECProg → List (List Nat)
  | .skip => []
  | .stmt s => match evalStmt env s with | .merge ps => [ps] | _ => []
  | .seq a b => mergePatches env a ++ mergePatches env b
  | .forRange v lo hi b =>
      (List.range (hi.eval env - lo.eval env)).flatMap
        (fun k => mergePatches (upd env v (lo.eval env + k)) b)
  -- ★ THE CAPTURE CONTROL READS A **RESOLVED** PROGRAM.  `callProg` is still what it grounds, so
  --   an unresolved `.call` contributes no patches — and the `#guard`s below are unaffected,
  --   because they build their programs with `callProg` directly, which is the point: `callProg`
  --   remains the COST identity even though it is no longer the REPRESENTATION.
  | .call _ _ => []

/-! A call binds each formal to its argument — read back out of the grounded merge. -/
#guard mergePatches (E 0) (callProg 4 ["p", "q"] [.lit 3, .lit 5] bodyPQ) == [[3, 5]]

/-! ⚠⚠ **THE CAPTURE CONTROL — this is why the arguments are SNAPSHOT first.**

The call `g(q, 1)` binds formal `p := q` and formal `q := 1`.  Without the snapshot layer, binding
`p` first and then `q` would leave `p` reading the NEW `q` — i.e. `1` — instead of the caller's.
The caller here has `q = 9`, so the correct expansion grounds to `[[9, 1]]` and a capturing one to
`[[1, 1]]`.  These are DIFFERENT lists, which is the whole point: the count is `1` either way. -/
#guard mergePatches (fun v => if v == "q" then 9 else 0)
         (callProg 5 ["p", "q"] [.var "q", .lit 1] bodyPQ) == [[9, 1]]

/-! ★ AND THE CONTROL IS DISCRIMINATING: the capturing answer is a value this walk really can
produce, so the guard above is not passing because `[[1, 1]]` is unreachable. -/
#guard mergePatches (fun v => if v == "q" then 9 else 0)
         (callProg 6 ["p", "q"] [.lit 1, .lit 1] bodyPQ) == [[1, 1]]

end FormalRV.QParamQEC.File
