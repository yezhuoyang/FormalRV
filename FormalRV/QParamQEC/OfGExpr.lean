/-
  FormalRV.QParamQEC.OfGExpr
  ──────────────────────────
  **THE `.qppm` INDEX LANGUAGE, TRANSLATED INTO THE `.qec` ONE — OR REFUSED BY NAME.**

  Definitions only (house rule: spec ⟂ proof).  The pins and the one proof are in
  `OfGExprPins.lean`.

  Two index languages exist, and they are not the same size:

  * `GExpr` (`FormalRV/QParam/GateLang.lean:40-73`) — TEN arms: `var lit add sub mul div pow mod
    idx ifLt`.  Its evaluator (`:78`) takes a variable environment AND an `ArrEnv`
    (`:34`, `List (String × (Nat → Nat))`) — a table environment.
  * `IdxExpr` — the `.qec` index algebra: `lit var add sub mul pow`, and in particular **NO `div`
    and NO `mod`**.  Its evaluator takes `(env : String → Nat)`, and every consumer in the tree
    calls it that way.

    ⚠ CITED BY NAME, NOT BY PATH.  `IdxExpr` is being MOVED, in the working tree as this is
    written, out of `FormalRV/QEC/Parametric/Syntax.lean` and into `FormalRV/QParamQEC/IdxExpr.lean`
    (a zero-import leaf, `namespace FormalRV.QParamQEC` — i.e. THIS namespace).  A line citation
    would be stale either way the move lands, and the `open FormalRV.QEC.Parametric` below is kept
    deliberately: under the new layout `IdxExpr` resolves through this module's own namespace and
    the `open` is a harmless no-op, and under the old one it is what puts the type in scope.  So
    this file compiles in both worlds.

  So the translation is not a formality.  Four of `GExpr`'s ten arms, and one of `GPred`'s three,
  have no image, and this module's job is to say so **out loud, by constructor name**, at the
  exact sub-expression.  The alternative — the thing this module exists to prevent — is the failure
  mode `GExpr.eval` itself already has: an unknown name reads as `0` (`GateLang.lean:79`,
  `.getD 0`), silently, and a wire index is off by a band with no error anywhere.

  ## §A. WHAT HAS AN IMAGE

  `var lit add sub mul pow` map 1:1.  ⚠ `sub` is TRUNCATED on **both** sides (the `.sub` arm of
  `GExpr.eval` and the `.sub` arm of `IdxExpr.eval`), so the translation is exact including at
  `b > a` — the two languages agree on monus.  Neither is a ring, and this module therefore never
  normalises, re-associates or cancels anything: what goes in comes out with the same tree shape.

  `ifLt x y a b` has an image, but a DERIVED one — see §C.

  ## §B. WHAT DOES NOT, AND WHY IT CANNOT BE FAKED

  * **`GExpr.div`** — ⌊a/b⌋ at a SYMBOLIC `b` is not expressible from `lit/var/add/sub/mul/pow`.
    Monus and multiplication give no floor division.  (Sites: `40_Lookup`, `ex_Lookup`, `modmult`,
    `60_GE2021`, `70_Gidney2025`.  ⚠ five of the `60_GE2021` sites are LOOP BOUNDS, two of them
    LOWER bounds — those cannot be evaluated away at a witness point either, because the loop, not
    its trip count, is what has to survive.)
  * **`GExpr.mod`** — `a mod b = a - b*(a/b)` needs `div`, so it falls with it.
  * **`GExpr.idx`** — an ARRAY-VALUED PARAMETER.  ⚠⚠ **THIS ONE IS NOT A MISSING CONSTRUCTOR, IT IS
    A MISSING ENVIRONMENT, AND THAT DISTINCTION IS THE WHOLE REASON IT IS REFUSED RATHER THAN
    TRANSLATED.**  A table read is only worth anything if some consumer can supply the table; a
    `Nat → Nat` has to be threaded through `IdxExpr.eval`, `evalStmt`, `AddrE.at` (`File.lean:69`),
    `RangeE.widthAt` (`File.lean:121`), `QecFile.points` (`File.lean:182`, which is
    `List (String × Nat)` — scalars only, with nowhere to put a table) and every cost column in
    `QEC/Kernel/Resource.lean`.  Until they all do, an unsupplied table reads `0` — the same
    `.getD 0` silence this module exists to prevent, except now in a MAGIC COUNT: `tSynth[e]` is
    the T-count of a synthesised rotation, and `magic |T> x 0` is a program that costs nothing and
    parses perfectly.

    `GateLang.lean:49-51` states why the constructor exists at all — the GE2021 per-window widths
    and the Gidney-2025 RNS tables have NO CLOSED FORM — so there is no closed-form substitute to
    write instead.  (Tables: `tSynth`/`synthAnc`/`synthBits`, `T`/`Tbar`/`Tanf`, `Pm1`/`Pmod`.)

    ⚠ **AND THE REFUSAL IS CONDITIONED ON THE CONSUMERS, NOT ON THE CONSTRUCTOR LIST.**  At the
    time of writing another session has an UNCOMMITTED `IdxExpr.arr (name) (i)` arm in the working
    tree, with `IdxArrEnv` threaded to **zero** call sites and `eval`'s `aenv` DEFAULTED to `[]`.
    An arm alone does not lift this refusal — it makes the silent `0` reachable through a
    well-typed term, which is worse than a refusal, not better.  Lift it when `AddrE.at`,
    `RangeE.widthAt`, the `witness` points and the `Resource` columns carry a table environment;
    the change here is then one arm, `.idx n i ↦ .arr n (← ofGExpr i)`, and §4/§4b of
    `OfGExprPins.lean` already measure the hazard it has to clear.
  * **`GPred.testBit c n`** — IS `(c / 2^n) % 2 = 1`; that is not a paraphrase, it is pinned as
    `testBit_is_shift_mod` (`FormalRV/QParamSpec/Parser.lean:1045`).  `IdxExpr` has `pow` but
    neither `div` nor `mod`, so a `testBit` guard is blocked TWICE.  There is no "keep the shift"
    escape: the surface form `(e >> k) % 2 = 1` is parsed straight to `GPred.testBit`
    (`QParamSpec/Parser.lean:1022-1028`) and no shift constructor exists on either side.

  ⚠ Every one of these refusals is a REPORT, never a repair.  Nothing here returns `.lit 0`, a
  ceiling, an over-approximation or a "close enough" tree.

  ## §C. THE ONE DERIVED ARM — `ifLt`

  `ifLt x y a b` becomes the Iverson-weighted sum `ltI x y * a + (1 - ltI x y) * b`, built from
  `lit/add/sub/mul` alone via the brackets already in `File.lean:129-135`.  `ltI x y` is
  `1 - (1 - (y - x))`, which under monus is `1` exactly when `x < y` and `0` otherwise — for EVERY
  pair, structurally, since `1 - k ∈ {0,1}` always.  So the sum picks exactly one branch and the
  other is multiplied by `0`.  Proved, not spot-checked: `ifLt_image_eval` in `OfGExprPins.lean`.

  ⚠ THE ENCODING DUPLICATES `x` AND `y`.  `ltI x y` appears twice (once under `notI`), so a
  `d`-deep nest of `ifLt`s in GUARD position is `2^d` copies.  The whole corpus has four `ifLt`
  sites, all in `70_Gidney2025.qppm` (lines 173, 178, 1159, 1633), none nested — but a future
  producer that nests them will pay for it in `IdxExpr` size, and `IdxExpr` has no `let`.

  ⚠ AND THE NAIVE INDICATOR DOES NOT WORK.  `[i ≥ n] = (i-(n-1)) - (i-n)` is the encoding
  `FormalRV/QParamSpec/Core/PlacementLimit.lean` §1 refutes; the pins carry it as a negative
  control, wrong already at `n = 0`.  `ltI` is not one of several arrangements of monus that work.

  ## §D. `GPred.isZero` / `GPred.nonzero` ARE DERIVED, NOT BLOCKED

  `isZero e` is `eqI e 0`; `nonzero e` is `ltI 0 e`.  (`notI (eqI e 0)` is the same function —
  pinned — but mentions `e` twice, so the `ltI` form is the one shipped.)  Both land in `{0,1}`,
  which is exactly what `iteProg` (`File.lean:139`) requires of a guard: it uses the guard as a
  LOOP BOUND, so a guard that ever evaluated to `2` would run the body twice and charge twice, with
  no error anywhere.  `ofGPred_is_guard` proves it cannot.

  ## §E. ⚠⚠ THERE IS ALREADY A SECOND `GExpr → IdxExpr` IN THE TREE, AND IT IS THE UNSAFE ONE

  `FormalRV.System.ShorToQec.lowerG` (`FormalRV/System/ShorToQec.lean:64`) is TOTAL —
  `GExpr → IdxExpr`, no `Except` — and it sends `.div`, `.mod` and `.idx` to **`.lit 0`**.  Its own
  docstring says so in terms: *"a REAL lossy arm, not a formality: it is how the multiplier's
  `a^(2^j) mod N` argument is discarded"*, and it is fenced by `lowered_bounds_are_faithful`, which
  pins that the frozen Vanilla-Shor program's LOOP BOUNDS use none of the three.

  That fence is sound for what it fences, and it does not reach here.  This module's inputs are the
  fourteen `.qppm` files, where the same three forms occur in loop bounds (`60_GE2021.qppm:664`,
  and in the LOWER bound at `:1343` and `:1428`), in wire indices (`40_Lookup.qppm:317`), and in
  MAGIC COUNTS (`01_primer.qppm:183`).  Zeroing any of those yields a program that parses, costs
  and prints, and is a different program.

  So the two are not interchangeable and neither subsumes the other: `lowerG` is `Circ → QecProgS`
  machinery on the `ShorIndexed` rail, and `ofGExpr` is the `.qppm → .qec` rail's translation, which
  REFUSES what `lowerG` zeroes.  ⚠ Do not "reuse" `lowerG` to unblock a refusal above — it is the
  shape that would fit, and it would be a silent `0`.  §4b of `OfGExprPins.lean` reproduces its
  arm as a NEGATIVE CONTROL (without importing it — that edge would point at the System layer) and
  measures both what it costs and, worse, when it is undetectable.

  Counts of the blocked forms per file are in the two corpus surveys and are NOT re-derived here.
-/
import FormalRV.QParamQEC.File
import FormalRV.QParam.GateLang

namespace FormalRV.QParamQEC

-- ⚠ KEPT ON PURPOSE, and it is not dead: `IdxExpr` is mid-move (see the header).  Under the new
-- layout it lives in `FormalRV.QParamQEC` — this very namespace — and this `open` is a no-op;
-- under the old one it is what brings the type into scope.  Removing it breaks one of the two.
open FormalRV.QEC.Parametric
-- `leI` is deliberately not opened: `GPred` has no `≤` arm, so nothing here can use it.
open FormalRV.QParamQEC.File (ltI eqI notI)
open FormalRV.Shor.Program.GateLang (GExpr GPred)

/-! ## §1. The refusal.

One wording, one place.  Every message OPENS with the refused constructor, spelled exactly as it is
in `GateLang.lean` (`GExpr.div`, `GExpr.mod`, `GExpr.idx`, `GPred.testBit`), so a consumer can
dispatch on the prefix; and every message carries the offending sub-expression's own printed form so
a human can find it in the `.qppm`. -/

/-- `ofGExpr`/`ofGPred`'s only failure shape: constructor name, reason, offending text.

⚠ THE MESSAGE STARTS WITH THE CONSTRUCTOR NAME, and a consumer should dispatch on that PREFIX, not
by searching the message body: a reason may legitimately mention a *different* constructor (a `mod`
refusal explains that it needs `GExpr.div`, and `testBit` names both).

⚠ THE TEMPLATE SAYS "REFUSED", NOT "has no constructor".  THREE of the four refusals are about a
missing constructor (`div`, `mod`, and `testBit` — which needs both), and ONE is about a missing
ENVIRONMENT (`idx`, §B).  The wording has to stay true if the target type grows an arm, which is
exactly what is happening in the working tree — see the note under `GExpr.idx`.

Not `private`: `OfGExprPins.ofGPred_is_guard` has to unfold it to see that the refused arm really is
an `.error`, and a `private` definition is not unfoldable from another module. -/
def refuse (ctor reason offender : String) : Except String IdxExpr :=
  .error (ctor ++ " REFUSED — " ++ reason ++ ".  At: " ++ offender)

/-! ## §2. `GExpr → IdxExpr`.

⚠ TOTAL OVER ALL TEN CONSTRUCTORS, with no catch-all arm.  A catch-all is what lets a NEW `GExpr`
constructor be silently mistranslated the day it is added; spelling all ten means the equation
compiler fails instead. -/

/-- Translate a `.qppm` index expression into a `.qec` one, or refuse it by name.

Six arms map 1:1, `ifLt` is derived (§C), and `div`/`mod`/`idx` are refused. -/
def ofGExpr : GExpr → Except String IdxExpr
  | .var s   => .ok (.var s)
  | .lit n   => .ok (.lit n)
  | .add a b => do return .add (← ofGExpr a) (← ofGExpr b)
  | .sub a b => do return .sub (← ofGExpr a) (← ofGExpr b)
  | .mul a b => do return .mul (← ofGExpr a) (← ofGExpr b)
  | .pow a b => do return .pow (← ofGExpr a) (← ofGExpr b)
  -- ★ `IdxExpr` GAINED `div`/`mod`, so these translate rather than refuse.  Both are `Nat`'s on
  --   BOTH sides — same truncation, same `x/0 = 0` and `x%0 = x` — so the image is exact, not a
  --   model.  See `OfGExprPins` for the evaluation agreement.
  | .div a b => do return .div (← ofGExpr a) (← ofGExpr b)
  | .mod a b => do return .mod (← ofGExpr a) (← ofGExpr b)
  -- ★ AND `IdxExpr` GAINED `arr`, so a table read translates too.  ⚠ The table must be DECLARED
  --   by the `.qec` file and supplied at each `witness` point; an unbound table reads `0`, exactly
  --   as an unbound `var` does, and it is the PARSER that must refuse the gap — not this function.
  | .idx n i => do return .arr n (← ofGExpr i)
  -- the one carrier: a table maximum is its own image
  | .tableMax n b => do return .tableMax n (← ofGExpr b)
  -- ★ THE DERIVED ARM.  `ltI x y * a + (1 - ltI x y) * b`; see §C and `ifLt_image_eval`.
  | .ifLt x y a b => do
      let x' ← ofGExpr x
      let y' ← ofGExpr y
      let a' ← ofGExpr a
      let b' ← ofGExpr b
      let g := ltI x' y'
      return .add (.mul g a') (.mul (notI g) b')
  -- ⚠⚠ **A RECORD BAND HAS NO IMAGE, AND MUST NOT BE APPROXIMATED.**  `c[lo,hi : s)` is the
  --   LSB-first decoding of a RUN-TIME REGISTER (`00_GRAMMAR.md` §7); `IdxExpr` is an index
  --   algebra over parameters and has no register at all, so there is nothing here to map it to.
  --   The failure mode this whole module exists to prevent is a silent `Lit 0` standing in for a
  --   value nobody supplied — which is exactly what a band read would become.  Refused by name,
  --   at the sub-expression, like the arms that were refused before `div`/`mod`/`idx` gained one.
  --   ★ It costs nothing today: a `recBand` is only ever built by the SPEC dialect's `requires`
  --   reader (`QParamSpec/Parser.lean`), and no `.qec` index comes from there.
  | .recBand lo hi st =>
      refuse "recBand" "a record band read is the decoding of a RUN-TIME REGISTER and `IdxExpr` has no register — approximating it with a literal is the silent-wrong-index failure this module refuses by design"
        (GExpr.pretty (.recBand lo hi st))

/-! ## §3. `GPred → IdxExpr`, as a 0/1 GUARD.

The result is not a `Prop` and not a `Bool`: it is the `IdxExpr` that `iteProg`
(`File.lean:139-143`) uses as a LOOP BOUND.  `1` runs the body once, `0` never, and `notI` flips it
for the `else` branch. -/

/-- Translate a `.qppm` parameter predicate into the 0/1 `IdxExpr` guard `iteProg` wants, or refuse
it by name.  `isZero`/`nonzero` are derived; `testBit` is refused. -/
def ofGPred : GPred → Except String IdxExpr
  | .isZero e  => do return eqI (← ofGExpr e) (.lit 0)
  -- `ltI 0 e` rather than `notI (eqI e 0)`: same function, one copy of `e` instead of two.
  | .nonzero e => do return ltI (.lit 0) (← ofGExpr e)
  -- ★★ `testBit c n` IS `(c / 2^n) % 2 = 1` — pinned as `testBit_is_shift_mod`
  --    (`QParamSpec/Parser.lean:1045`), so this is the DEFINITION unfolded, not a model of it.
  --    Now that `IdxExpr` has `div` and `mod`, the guard is that expression compared to 1.
  -- ⚠ THIS ARM IS WHY `div`/`mod` WERE ADDED AT ALL.  `bit i of a` IS the Deutsch-Jozsa oracle,
  --    so refusing it made the whole DJ family unlowerable — and an index-position census does
  --    NOT reveal that, because `testBit` is a predicate constructor, not an index.
  | .testBit c n => do
      let c' ← ofGExpr c
      let n' ← ofGExpr n
      return eqI (.mod (.div c' (.pow (.lit 2) n')) (.lit 2)) (.lit 1)

/-! ## §4. Convenience: the whole list, or the first refusal.

A lowering translates argument lists, loop bounds and factor indices in bulk; `mapM` in `Except`
already stops at the FIRST refusal and reports it, which is the behaviour wanted — a caller that
saw only "some expression failed" would have to re-walk the tree to find out which. -/

/-- Translate a list of index expressions, stopping at the first refusal. -/
def ofGExprs (es : List GExpr) : Except String (List IdxExpr) := es.mapM ofGExpr

end FormalRV.QParamQEC
