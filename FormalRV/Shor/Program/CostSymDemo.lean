/-
  FormalRV.Shor.Program.CostSymDemo
  ==============================================================================
  The parametric resource counter, demonstrated on a gadget with a SYMBOLIC loop bound.

  Pipeline (two steps; only the second is new):

      Circ.expand gidneyGadgets fuel c    -- inline gadget calls, KEEP loops symbolic
      Circ.costSym                        -- walk the AST -> cost AS AN EXPRESSION

  `Circ.instantiate` is deliberately NOT used: it unrolls loops at concrete bounds, which is
  the concreteness we are avoiding.  `expand` needs no environment, so loop bounds survive as
  `GExpr`s and the resulting `CostExpr` is parametric in them.

  ## Scope — stated where it will be read

  * **Loops with symbolic bounds: fully parametric.**  That is what `CostExpr.sum`/`sumDown`
    are for, and it covers the row structure of both Gidney programs.
  * **Recursion at symbolic depth: OUT OF SCOPE, and inherently so.**  `unaryQROM` calls
    itself at `d-1` under `ite (d ≠ 0)`; with `d` symbolic that branch cannot be resolved, so
    `Circ.expand` inlines the self-call until it exhausts fuel and builds an exponentially
    large term.  No finite tree walk can produce a closed form for a recursion whose DEPTH is
    a parameter — that needs a recurrence, or the closed form the repo already proves
    (`tcount_unaryQROMAt = 7 * (2^d - 1)`).

  The two compose the right way round: hand-proved closed forms at recursive leaves,
  machine-derived parametric sums above them.

  The `#guard` below is a real check — it computes the parametric expression, evaluates it at
  concrete parameters, and compares against the CONCRETE walker `Circ.cost?` at the same
  parameters.  `costSym_sound` proves that agreement in general; this pins it on a real gadget,
  so a regression in either walker fails the build.
-/
import FormalRV.Shor.Program.CostSym
import FormalRV.Shor.Program.GidneyPrograms

namespace FormalRV.Shor.Program.CostSymDemo

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.GidneyPrograms

private def v (s : String) : GExpr := .var s

/-- `cxCascade(n, …)` = `for i in 0 ..< n do CX (cBase + cStride*i) (tBase + tStride*i)`.
    One expansion round suffices: its body contains no further `call`. -/
private def cascade : Circ :=
  Circ.expand gidneyGadgets 4
    (.call "cxCascade" [v "n", v "cStride", v "cBase", v "tStride", v "tBase"] MapExpr.idM)

private def cascadeEnv (n : Nat) : VarEnv :=
  [("n", n), ("cStride", 1), ("cBase", 0), ("tStride", 1), ("tBase", 10)]

-- ★ THE POINT: a parametric cost EXISTS with the loop bound still symbolic.
-- `Circ.cost?` cannot run here at all — it needs a value for `n`.
#guard cascade.costSym.isSome

-- ★ AND it agrees with the concrete walker wherever the concrete walker can run.
-- Three different bounds, ONE symbolic expression.
#guard
  match cascade.costSym with
  | some ce =>
      [5, 37, 128].all (fun n =>
        match cascade.cost? (cascadeEnv n) [] with
        | some concrete => ce.eval (cascadeEnv n) [] == concrete
        | none          => false)
  | none => false

-- ADVISORY (`#eval`, not `#guard`) — prints the parametric expression for a human reader.
#eval IO.println <|
  match cascade.costSym with
  | some ce => s!"cxCascade parametric cost = {repr ce}"
  | none    => "no parametric cost"

end FormalRV.Shor.Program.CostSymDemo
