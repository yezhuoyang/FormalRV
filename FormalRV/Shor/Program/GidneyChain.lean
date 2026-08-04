/-
  FormalRV.Shor.Program.GidneyChain — the umbrella that puts the weld chain IN THE BUILD.

  ## Why this file exists

  Every module below carries build-failing `#guard`s and `rfl` welds: 55 `cmp!` gate-for-gate
  welds, ~20 `rfl` welds against repo objects, and the program-level guards on scoping, cost,
  per-prime table threading and lowering. None of it was reachable from `FormalRV.lean`, so
  `lake build` — and therefore CI — never compiled any of it. A weld that CI does not run is a
  weld that has already rotted; the merge that deleted `GateLangX` rewrote `GidneyWeld.lean`
  and left it without an `.olean` for a day, and nothing noticed.

  Importing this module from `FormalRV.lean` makes all of it part of the default target, so a
  broken weld is a broken build.

  ## What is deliberately NOT here

  Nothing. If a module in this layer is worth keeping, it is worth compiling. Modules whose
  guards are known-failing must be fixed or deleted, not quietly excluded — an exclusion list is
  how the chain fell out of the build in the first place.

  ## Layering note (R8)

  `GidneyWeld`, `GE2021Composed` and `Gidney2025Composed` import `FormalRV.Audit.*`, which
  `REFACTOR_PLAN_SPEC_DRIVEN.md:249` (R8) forbids for `Shor/Program/*`: the frozen program layer
  must not depend on proofs, papers or resource modules. `scripts/check_layering.py` DETECTS all
  11 violations and prints them, but `_warn_rules` never reaches the exit code, so the check
  passes. That is an open decision — lift the welds into an `Adapters/` layer that is allowed to
  import `Audit.*`, or amend the plan — and it is recorded here rather than silently tolerated.
  This file does not resolve it; it only stops the chain from being invisible.
-/

-- the language, the lowering, and the frozen programs
import FormalRV.Shor.Program.GateLang
import FormalRV.Shor.Program.GateLangLower
import FormalRV.Shor.Program.GidneyPrograms

-- THE PARAMETRIC RESOURCE COUNTER.  `GateLang.Circ.costN?` walks the AST but takes a concrete
-- `VarEnv` and returns `Nat`s — its `forRange` case folds over `List.range (hi.eval - lo.eval)`,
-- so it cannot run without concrete loop bounds.  `CostSym` walks the SAME AST by the SAME rules
-- and returns a `CostExpr`: the count as an EXPRESSION in the program's parameters, with the
-- loop index bound by `sum`/`sumDown`.  `costSymN_sound` proves the two agree at every
-- environment, so the symbolic counter cannot drift from the concrete one.
import FormalRV.Shor.Program.CostSym
import FormalRV.Shor.Program.CostSymDemo
-- ...and the counter's RULE VALIDATION: 40 per-constructor unit tests, cross-validation
-- against the repo's INDEPENDENT `Gate` counters, and `evalFast` vs `eval`.
import FormalRV.Shor.Program.CostSymTests
-- The PARAMETRIC resource counter: walks the `Circ` AST and returns the cost as an EXPRESSION
-- in the program's parameters, with `costSymN_sound` tying it to the concrete walker.  It was
-- written but reachable from no build root, so its guards never ran.


-- the welds against the repo's own objects
import FormalRV.Shor.Program.GidneyWeld
import FormalRV.Shor.Program.SemiClassicalWeld

-- the paper's OWN cost, as the acceptance criterion any future program must meet
import FormalRV.Shor.Program.Gidney2025PaperCost

-- THE Gidney-2025 program: the paper's eight-row schedule, every row body welded to the repo's
-- paper-faithful `gidney2025RealModexp`, admitted only with its `withinFactor` guard
import FormalRV.Shor.Program.Gidney2025Paper

-- THE GE2021 program: a translation of the repo's paper-faithful `WindowedComposedAt.modExpAt`,
-- welded at all four composition levels, hitting its proven 2,578,993,152 Toffoli exactly
import FormalRV.Shor.Program.GE2021Paper

namespace FormalRV.Shor.Program.GidneyChain

/-- Marker so the module has content and cannot be dropped as vacuous. -/
def chainIsInTheBuild : Bool := true

#guard chainIsInTheBuild

end FormalRV.Shor.Program.GidneyChain
