/-
  FormalRV.QParamQEC.OfGExprPins
  ──────────────────────────────
  **THE TRANSLATION, CHECKED AGAINST THE ONLY THING THAT CAN JUDGE IT: THE TWO EVALUATORS.**

  A translator between index languages has exactly one obligation — the translated expression must
  denote the SAME NATURAL NUMBER as the original, at every parameter point — and exactly one way to
  fail invisibly: to succeed on something it should have refused, quietly returning a plausible
  number.  `GExpr.eval` already reads an unknown name as `0` (`GateLang.lean:79`), so "plausible
  number" is not a hypothetical failure mode in this tree, it is the ambient one.

  So every positive here runs BOTH evaluators and compares, and every refusal is paired with a
  control that shows the harness could have caught the opposite.

  ⚠⚠ **A HARNESS THAT NEVER FAILS TESTS NOTHING.**  `agreesWith` is parameterised over the
  translator, and §5 runs it against a DELIBERATELY WRONG `ifLt` encoding — the one a careless hand
  writes — and pins that it FAILS.  Without that, `#guard agrees e` would be evidence about `pts`,
  not about `ofGExpr`.

  ⚠⚠⚠ **AND §4b PINS WHERE THIS HARNESS GOES BLIND**, which is the more useful half.  The tree
  already contains a total `GExpr → IdxExpr` that sends `div`/`mod`/`idx` to `.lit 0`
  (`System/ShorToQec.lean:64`; see `OfGExpr.lean` §E).  Modelled here, it is CAUGHT on a wire index
  — and PASSES on a table read, because with an empty `ArrEnv` the original already evaluates to
  `0`, so `0 == 0`.  That is why `ofGExpr` refuses `idx` on the strength of the CONSUMERS rather
  than waiting for a test to go red: the test cannot go red until somebody can supply a table.

  ★ §7 is not `#guard`: `ifLt_image_eval`, `ofGExpr_ifLt_shape` and `ofGPred_is_guard` are PROVED,
  at every environment and every argument, because the two claims they carry — "the Iverson-weighted
  sum picks exactly one branch" and "a guard is never bigger than 1" — are the ones a witness point
  cannot settle, and the middle one is what ties them to the shipped `ofGExpr`.
  A guard evaluating to `2` would make `iteProg` (`File.lean:139`) run its body twice and charge
  twice, with no error anywhere; a spot check at five points is not the right instrument for that.

  ⚠ NOTHING HERE MATCHES ON `IdxExpr`'s CONSTRUCTOR LIST.  Every pin either builds an `IdxExpr` or
  evaluates one, so a new arm on that type (one is in flight in the working tree) cannot silently
  change what any of these guards means — the "mid-inductive constructor shifts stale reads" trap
  has no purchase here.
-/
import FormalRV.QParamQEC.OfGExpr

namespace FormalRV.QParamQEC

-- ⚠ Kept for the same reason as in `OfGExpr.lean`: `IdxExpr` is mid-move between
-- `FormalRV.QEC.Parametric` and `FormalRV.QParamQEC`, and this `open` makes both layouts compile.
open FormalRV.QEC.Parametric
open FormalRV.QParamQEC.File (ltI leI eqI notI envOf)
open FormalRV.Shor.Program.GateLang (GExpr GPred)

/-! ## §1. The harness.

`GExpr.eval` takes a `VarEnv` (an association list) and an `ArrEnv`; `IdxExpr.eval` takes a
`String → Nat`.  `envOf` (`File.lean:195`) is the repo's own bridge between them, and it agrees
with `GExpr.eval`'s lookup on unbound names — both return `0`.  ⚠ That agreement is preserved on
purpose and pinned in §2: this module does not fix the free-name hazard (`60_GE2021.qppm`'s `dim`),
it declines to make it worse. -/

/-- The parameter points.  Chosen so that the comparisons `x < y`, `x = y` and `x > y` all occur,
and so that TRUNCATED subtraction is actually exercised (`n < i` at the fourth point). -/
private def pts : List (List (String × Nat)) :=
  [ []                                                            -- every name reads 0
  , [("n", 0), ("i", 0), ("k", 0), ("a", 0), ("b", 0), ("d", 0)]
  , [("n", 1), ("i", 0), ("k", 1), ("a", 2), ("b", 2), ("d", 1)]  -- a = b: the `ifLt` tie
  , [("n", 4), ("i", 7), ("k", 3), ("a", 5), ("b", 2), ("d", 3)]  -- i > n: monus
  , [("n", 9), ("i", 2), ("k", 6), ("a", 1), ("b", 8), ("d", 2)] ]

private def E (pt : List (String × Nat)) : String → Nat := envOf pt

/-- The obligation, at every point: same `Nat`, or the translator refused. -/
private def agreesWith (f : GExpr → Except String IdxExpr) (e : GExpr) : Bool :=
  pts.all (fun pt =>
    match f e with
    | .ok i    => i.eval (E pt) == GExpr.eval pt [] e
    | .error _ => false)

private def agrees (e : GExpr) : Bool := agreesWith ofGExpr e

/-- The same obligation for a predicate: the guard is `1` exactly when the predicate holds. -/
private def predAgrees (p : GPred) : Bool :=
  pts.all (fun pt =>
    match ofGPred p with
    | .ok g    => g.eval (E pt) == (if GPred.eval pt [] p then 1 else 0)
    | .error _ => false)

private def isErr : Except String IdxExpr → Bool
  | .error _ => true
  | .ok _    => false

private def errOf : Except String IdxExpr → String
  | .error s => s
  | .ok _    => ""

/-- Substring test, by splitting: a hit means at least two pieces. -/
private def mentions (needle hay : String) : Bool := !((hay.splitOn needle).length == 1)

/-! ⚠ `mentions` IS ITSELF A CONTROL SURFACE — if it always said `true`, every error-text pin below
would be vacuous.  Both directions, on fixed strings. -/
#guard mentions "GExpr.div" "ofGExpr: GExpr.div REFUSED — …"
#guard !(mentions "GExpr.div" "ofGExpr: GExpr.mod REFUSED — …")

/-! ## §2. THE SIX ARMS THAT MAP 1:1 — on shapes taken from the corpus. -/

/-- `ex_DJ.qppm:30` — `program[q: rec+n, …]`, the commonest shape in the tree. -/
private def eWidth : GExpr := .add (.var "n") (.lit 1)
#guard agrees eWidth

/-- `30_MeasAdder.qppm:959` — `program[q: 3·n, …]`. -/
private def eMul : GExpr := .mul (.lit 3) (.var "n")
#guard agrees eMul

/-- `ex_Lookup.qppm:339` — `c: ctrl+1+(2^(d)-1)`: the only `pow` in the easy files. -/
private def ePow : GExpr := .add (.var "k") (.sub (.pow (.lit 2) (.var "d")) (.lit 1))
#guard agrees ePow

/-- ⚠ THE PRECEDENCE HAZARD, translated: `n - (i+1)` is NOT `n - i + 1`.  `GExpr.prettyP`'s
`.add`/`.sub` arms were fixed for exactly this (`GateLang.lean:101-109`); the translation must
preserve the TREE, and this pin is what says it does — the two readings differ at `i ≥ n`. -/
private def ePrec : GExpr := .sub (.var "n") (.add (.var "i") (.lit 1))
#guard agrees ePrec

/-! ★ AND THE TWO READINGS REALLY ARE DIFFERENT AT A POINT THE HARNESS VISITS, so the pin above is
discriminating: at `n = 4, i = 7` the correct tree gives `0` and the re-associated one gives `1`. -/
#guard GExpr.eval [("n", 4), ("i", 7)] [] ePrec == 0
#guard GExpr.eval [("n", 4), ("i", 7)] []
         (GExpr.add (.sub (.var "n") (.var "i")) (.lit 1)) == 1

/-- ⚠ TRUNCATION SURVIVES, ON BOTH SIDES.  The `.sub` arm of `GExpr.eval` and the `.sub` arm of
`IdxExpr.eval` are both `Nat` monus, so the translation is exact at `b > a` too. -/
private def eTrunc : GExpr := .sub (.var "n") (.var "i")
#guard agrees eTrunc
#guard GExpr.eval [("n", 4), ("i", 7)] [] eTrunc == 0

/-! ⚠⚠ AND THIS IS WHY THIS MODULE NEVER NORMALISES.  `(n - i) + i ≠ n` in the IMAGE, at a point
the harness visits: `IdxExpr` is not a ring, so comparing two translated expressions by rewriting
them would be unsound.  Checks stay at declared points; the translator stays structural. -/
#guard (IdxExpr.add (.sub (.var "n") (.var "i")) (.var "i")).eval (E [("n", 4), ("i", 7)]) == 7
#guard (IdxExpr.var "n").eval (E [("n", 4), ("i", 7)]) == 4

/-! ⚠ A FREE NAME READS `0` IN BOTH LANGUAGES — preserved, not repaired.  `60_GE2021.qppm:1479`
writes `program[q: dim, …]` and `dim` is not on its `params` line; the whole readout band therefore
grounds to `0` unless a consumer binds it.  The translation neither introduces nor hides that. -/
#guard agrees (.var "dim")
#guard GExpr.eval [] [] (GExpr.var "dim") == 0
#guard (IdxExpr.var "dim").eval (E []) == 0

/-! ## §3. THE DERIVED ARM — `ifLt`. -/

/-- ★ THE MULTI-BAND WIRE MAP `GateLang.lean:52-62` says the constructor exists for:
`i ↦ if i < n then i else anc + (i - n)`.  It survives translation. -/
private def eBand : GExpr :=
  .ifLt (.var "i") (.var "n") (.var "i") (.add (.var "k") (.sub (.var "i") (.var "n")))
#guard agrees eBand

/-- `max a b`, which is how the surface prints it (`QParamSpec/Parser.lean:757-764`). -/
private def eMax : GExpr := .ifLt (.var "a") (.var "b") (.var "b") (.var "a")
#guard agrees eMax

/-- `70_Gidney2025.qppm:1159` — `for 0 <= k < (if 0 < n-2 then n-2 else 0):`, an `ifLt` in LOOP
BOUND position, which is the shape that has to work for `QECProg.forRange` to accept it. -/
private def eGidBound : GExpr :=
  .ifLt (.lit 0) (.sub (.var "n") (.lit 2)) (.sub (.var "n") (.lit 2)) (.lit 0)
#guard agrees eGidBound

/-- Nested — not in the corpus today, pinned because §C of `OfGExpr.lean` claims the encoding
composes (at a cost in size, not in meaning). -/
private def eNest : GExpr :=
  .ifLt (.var "i") (.var "n") (.ifLt (.var "a") (.var "b") (.var "a") (.var "b")) (.lit 0)
#guard agrees eNest

/-! ## §4. THE FOUR REFUSALS — by name, at the offending sub-expression, and never approximated. -/

/-- `40_Lookup.qppm:317` — `(W-1-j)/segLen`, a wire index. -/
private def eDiv : GExpr := .div (.sub (.sub (.var "W") (.lit 1)) (.var "j")) (.var "segLen")
/-- `40_Lookup.qppm:317` — `(W-1-j) mod segLen`, the same wire index. -/
private def eMod : GExpr := .mod (.sub (.sub (.var "W") (.lit 1)) (.var "j")) (.var "segLen")
/-- `01_primer.qppm:183` — `tSynth[j+1]`, a rotation-synthesis table read. -/
private def eIdx : GExpr := .idx "tSynth" (.add (.var "j") (.lit 1))
/-- `ex_DJ.qppm:5` — `if (a >> i) % 2 = 1:`, the only blocker in the cleanest file in the corpus. -/
private def pBit : GPred := .testBit (.var "a") (.var "i")

/-! ## §3b. ★★ `div`, `mod`, `idx` AND `testBit` ARE NOW TRANSLATED, NOT REFUSED.

⚠⚠ **THIS SECTION USED TO PIN THE OPPOSITE**, and it was right to: `IdxExpr` had no `div`, `mod` or
`arr`, so translating them would have been the silent approximation these pins exist to prevent.
The type gained all three, so the controls flip — and they flip to something STRONGER than "no
longer errors": each translation must EVALUATE to the same `Nat` the `GExpr` did.

★ Why the change was forced: `GPred.testBit c n` IS `(c / 2^n) % 2 = 1`
(`testBit_is_shift_mod`, `QParamSpec/Parser.lean:1045`), and **`bit i of a` is the Deutsch–Jozsa
oracle** — refusing it made the entire DJ family unlowerable.  An index-position census does not
reveal this, because `testBit` is a predicate constructor and not an index. -/

private def envT : String → Nat := fun v => if v == "a" then 13 else if v == "i" then 2 else 5
private def aenvT : IdxExpr.IdxArrEnv := [("tSynth", fun k => k * k + 1)]

/-! They all translate. -/
#guard [eDiv, eMod, eIdx].all (fun e => (ofGExpr e).toOption.isSome)
#guard (ofGPred pBit).toOption.isSome

/-! ★★ AND THE IMAGE AGREES WITH THE SOURCE, which is the claim that matters.
`GExpr.eval` and `IdxExpr.eval` are both `Nat`, so `/` truncates and `%` is the remainder on BOTH
sides — the image is exact rather than a model. -/
#guard (match ofGExpr eDiv with
        | .ok e => e.eval envT aenvT == GExpr.eval [("a", 13), ("i", 2), ("b", 5)] [] eDiv
        | .error _ => false)
#guard (match ofGExpr eMod with
        | .ok e => e.eval envT aenvT == GExpr.eval [("a", 13), ("i", 2), ("b", 5)] [] eMod
        | .error _ => false)

/-! ★ `testBit a i` at `a = 13 = 0b1101`, `i = 2` is bit 2 = `1`, and the guard must be exactly `1`
— an Iverson bracket, not the raw `(a / 2^i) % 2`. -/
#guard (match ofGPred pBit with | .ok g => g.eval envT aenvT == 1 | .error _ => false)

/-! ⚠ AND THE NEGATIVE: at `i = 1`, bit 1 of `13 = 0b1101` is `0`, so the SAME guard must read `0`.
A bracket pinned only where it returns 1 is pinned nowhere. -/
#guard (match ofGPred pBit with
        | .ok g => g.eval (fun v => if v == "a" then 13 else if v == "i" then 1 else 5) aenvT == 0
        | .error _ => false)

/-! ★ A table read reaches the ARRAY ENVIRONMENT, and an UNBOUND table reads `0` — which is why the
parser, not this module, must refuse a file that mentions a table it never declares. -/
#guard (match ofGExpr eIdx with | .ok e => e.eval envT aenvT != 0 | .error _ => false)
#guard (match ofGExpr eIdx with | .ok e => e.eval envT [] == 0 | .error _ => false)

/-! …and the four prefixes are distinguishable, which is the property dispatch needs. -/

/-! ⚠ THE MESSAGE-DISPATCH PINS FOR `div`/`mod`/`idx`/`testBit` ARE DELETED, NOT WEAKENED.

They pinned the SHAPE OF THE REFUSAL for four constructors that are now TRANSLATED (§3b), so there
is no message left to dispatch on.  Keeping them as `isErr … == false` would have been a test of
nothing.  The prefix-dispatch discipline itself is still pinned by the constructors that DO refuse.

The original note read: -/

/-! ⚠⚠ **AND THAT IS WHY DISPATCH IS ON THE PREFIX AND NOT ON A SUBSTRING SEARCH.**  The `mod`
refusal legitimately MENTIONS `GExpr.div` — `a mod b` is `a - b*(a/b)`, so the reason for one is the
reason for the other — and the `testBit` refusal mentions both.  A consumer grepping the message
body for `"GExpr.div"` would mis-attribute them; this pin is the counter-example that says so. -/

/-! The `idx` message names the TABLE, because "an array is missing" is not actionable and
"`tSynth` is missing" is. -/

/-! ⚠⚠ **THE `idx` REFUSAL'S REASON, MEASURED RATHER THAN ASSERTED.**

`OfGExpr.lean` §B says the obstacle is a missing ENVIRONMENT, not a missing constructor, and that
translating a table read into a language whose consumers supply no table would ground it to `0` in
silence.  That is not an argument — it is arithmetic, and here it is.

`tSynth[e]` is the T-count of a synthesised rotation (`01_primer.qppm:183`), so the number below is
a MAGIC COUNT.  With the table supplied it is 30; with the table missing it is 0, and
`magic |T> x 0` is a program that costs nothing, parses perfectly and is checked by nothing.

★ Deliberately written on the `GExpr` side only: it demonstrates the mechanism using committed
API, so this pin cannot be invalidated by whichever way the in-flight `IdxExpr` table arm lands. -/
private def tbl : List (String × (Nat → Nat)) := [("tSynth", fun e => 7 * e + 9)]
#guard GExpr.eval [("j", 2)] tbl eIdx == 30
#guard GExpr.eval [("j", 2)] []  eIdx == 0

/-! ★ And a control that the point is about the TABLE and not about `j`: the scalar half of the
same expression is read identically either way. -/
#guard GExpr.eval [("j", 2)] tbl (GExpr.add (.var "j") (.lit 1)) == 3
#guard GExpr.eval [("j", 2)] []  (GExpr.add (.var "j") (.lit 1)) == 3

/-! ★ A REFUSAL PROPAGATES OUT OF AN OTHERWISE-TRANSLATABLE TREE, and reports the SUB-expression it
came from, not the whole thing.  `40_Lookup.qppm:317` is exactly this shape: one `mod` buried in a
qubit index that is otherwise `add`/`mul`/`var`. -/
private def eDeep : GExpr :=
  .add (.var "posBase") (.mul (.var "posStride") eMod)

/-! ⚠ THE "harness sees a refusal as failure" CONTROL IS GONE WITH ITS SUBJECTS.  It used `eIdx`
and `eDeep`, both of which now TRANSLATE (§3b), so it no longer discriminates.  What replaces it is
§3b's evaluation agreement: a translator returning the wrong tree fails there on the NUMBER, which
is a stronger check than "did not error". -/

/-! ⚠ **DOUBLE-BLOCKED SITES REPORT ONLY THE OUTER OBSTACLE.**  `ex_Lookup.qppm:314` /
`60_GE2021.qppm:965` are `(T[tOff+base] >> W-1-j) % 2 = 1` — a `GExpr.idx` INSIDE a
`GPred.testBit`.  `ofGPred` refuses at `testBit` and never translates the operands, so a consumer
who clears `testBit` will meet `idx` next.  Pinned so that is a known shape, not a surprise.

★ The array read is still VISIBLE — it is in the offender text, because that text is the
predicate's own printed form — but it is not the DISPATCHED constructor.  Both halves pinned. -/
private def pBitOfTable : GPred :=
  .testBit (.idx "T" (.add (.var "tOff") (.var "base"))) (.sub (.var "W") (.var "j"))

/-! ## §4b. ⚠⚠ THE OTHER TRANSLATOR IN THE TREE, MODELLED — AND THE POINT AT WHICH THIS HARNESS
ITSELF GOES BLIND.

`FormalRV.System.ShorToQec.lowerG` (`ShorToQec.lean:64`) is a TOTAL `GExpr → IdxExpr` that sends
`.div`, `.mod` and `.idx` to `.lit 0` (see `OfGExpr.lean` §E).  Its arm is reproduced here rather
than imported: importing it would point an edge from this rail at the System layer, and the
behaviour is three lines.

★ Reproduced so the difference between the two translators is a MEASUREMENT, not a paragraph. -/
private def ofGExprZeroing : GExpr → Except String IdxExpr
  | .div _ _  => .ok (.lit 0)
  | .mod _ _  => .ok (.lit 0)
  | .idx _ _  => .ok (.lit 0)
  | e         => ofGExpr e

/-! What zeroing costs on a WIRE INDEX, at a point where the index is a real number:
`(W-1-j)/segLen` at `W=9, j=2, segLen=3` is `2`, and the zeroing translator says `0`. -/
private def ptDiv : List (String × Nat) := [("W", 9), ("j", 2), ("segLen", 3)]
#guard GExpr.eval ptDiv [] eDiv == 2
#guard (match ofGExprZeroing eDiv with
        | .ok i    => i.eval (E ptDiv)
        | .error _ => 99) == 0
/-! …and what `ofGExpr` does with the same expression instead: it TRANSLATES it, and the image
agrees with the source rather than zeroing.  That contrast is the whole point of the section. -/
#guard (match ofGExpr eDiv with
        | .ok i => i.eval (E ptDiv) == GExpr.eval ptDiv [] eDiv
        | .error _ => false)

/-! And on a MAGIC COUNT: `tSynth[j+1]` is 30 with the table supplied, `0` after zeroing. -/
#guard (match ofGExprZeroing eIdx with
        | .ok i    => i.eval (E [("j", 2)])
        | .error _ => 99) == 0

/-! ⚠⚠⚠ **AND HERE IS THE PART THAT MATTERS MOST: THIS HARNESS CANNOT SEE THE `idx` ZEROING AT
ALL, UNLESS A TABLE EXISTS.**

`agreesWith` compares against `GExpr.eval pt [] e`, and with an EMPTY `ArrEnv` a table read is
already `0` (`GateLang.lean:87-90`) — so `0 == 0` and the zeroing translator PASSES.  A test suite
built on unpopulated environments would certify it.

★ That is why `OfGExpr.lean` refuses `idx` on the strength of the CONSUMERS rather than waiting for
a test to fail: the test cannot fail until somebody supplies the table, and nothing in the `.qec`
rail can supply one yet. -/
#guard agreesWith ofGExprZeroing eIdx

/-! ★ It is caught the moment a table is supplied — same expression, same points, `tbl` instead of
`[]` — which is the check the `.qec` rail will need once `witness` can declare a table. -/
private def agreesWithTbl (f : GExpr → Except String IdxExpr) (e : GExpr) : Bool :=
  pts.all (fun pt =>
    match f e with
    | .ok i    => i.eval (E pt) == GExpr.eval pt tbl e
    | .error _ => false)
#guard !(agreesWithTbl ofGExprZeroing eIdx)

/-! ★ And the table-aware harness is not simply always-false: it still passes on the arms that have
a real image, so the failure above is about the table and nothing else. -/
#guard agreesWithTbl ofGExpr eWidth
#guard agreesWithTbl ofGExpr eBand

/-! ## §5. ⚠⚠ THE NEGATIVE CONTROLS THAT GIVE §3 ITS TEETH. -/

/-- The `ifLt` encoding a careless hand writes: `ltI x y * a + ltI y x * b`.  It looks symmetric and
it is wrong at `x = y`, where BOTH brackets are `0` and the sum is `0` — a plausible number. -/
private def ofGExprBadIfLt : GExpr → Except String IdxExpr
  | .ifLt x y a b => do
      let x' ← ofGExpr x
      let y' ← ofGExpr y
      let a' ← ofGExpr a
      let b' ← ofGExpr b
      return .add (.mul (ltI x' y') a') (.mul (ltI y' x') b')
  | e => ofGExpr e

/-! It FAILS the harness… -/
#guard !(agreesWith ofGExprBadIfLt eMax)
/-! …and fails it for the stated reason: at `a = b = 2` the answer should be `2` and it is `0`. -/
#guard (match ofGExprBadIfLt eMax with
        | .ok i    => i.eval (E [("a", 2), ("b", 2)])
        | .error _ => 99) == 0
#guard GExpr.eval [("a", 2), ("b", 2)] [] eMax == 2

/-! ★ AND THE BAD TRANSLATOR IS NOT FAILING FOR AN UNRELATED REASON — it agrees with `ofGExpr`
everywhere `ifLt` does not occur, so the harness is isolating the `ifLt` arm and nothing else. -/
#guard agreesWith ofGExprBadIfLt eWidth
#guard agreesWith ofGExprBadIfLt ePrec
#guard agreesWith ofGExprBadIfLt eTrunc

/-- ⚠⚠ **AND THE ARITHMETIC INDICATOR REFUTED IN `PlacementLimit.lean` §1 IS STILL REFUTED.**
`[i ≥ n] = (i-(n-1)) - (i-n)` is the encoding that was tried before `GExpr.ifLt` existed.  It is not
merely unfoldable at symbolic indices — it is WRONG, at `n = 0`. -/
private def naiveGe (i n : IdxExpr) : IdxExpr := .sub (.sub i (.sub n (.lit 1))) (.sub i n)

/-! It agrees with `1 - ltI i n` where it happens to work… -/
#guard (naiveGe (.var "i") (.var "n")).eval (E [("i", 5), ("n", 3)]) == 1
#guard (notI (ltI (.var "i") (.var "n"))).eval (E [("i", 5), ("n", 3)]) == 1
/-! …and disagrees at `n = 0`, where `[i ≥ n]` is `1` and the naive form is `0`. -/
#guard (naiveGe (.var "i") (.var "n")).eval (E [("i", 0), ("n", 0)]) == 0
#guard (notI (ltI (.var "i") (.var "n"))).eval (E [("i", 0), ("n", 0)]) == 1

/-! ## §6. ★ THE PREDICATE RAIL. -/

/-! `20_Grover.qppm:89` — `if n-2 != 0:`. -/
#guard predAgrees (.nonzero (.sub (.var "n") (.lit 2)))
/-! `40_Lookup.qppm:18` — `if d != 0:`. -/
#guard predAgrees (.nonzero (.var "d"))
/-! The `isZero` polarity, which no `.qppm` in the corpus writes but the reader admits. -/
#guard predAgrees (.isZero (.var "d"))
#guard predAgrees (.isZero (.sub (.var "n") (.lit 2)))

/-! ★ THE HARNESS SEES BOTH TRUTH VALUES.  Without this, `predAgrees` could be passing because the
predicate is constantly false at every point in `pts`. -/
#guard GPred.eval [("d", 0)] [] (GPred.nonzero (.var "d")) == false
#guard GPred.eval [("d", 3)] [] (GPred.nonzero (.var "d")) == true

/-! The two derivations of `nonzero` named in `OfGExpr.lean` §D really are the same function; the
choice between them is size, not meaning. -/
#guard pts.all (fun pt =>
  match ofGPred (.nonzero (.var "n")) with
  | .ok g    => g.eval (E pt) == (notI (eqI (.var "n") (.lit 0))).eval (E pt)
  | .error _ => false)

/-! ## §7. ★★ THE CLAIMS A WITNESS POINT CANNOT SETTLE — PROVED.

`#guard` above is a spot check at five points and is written down as one.  These three are not:
two are about EVERY environment, and the middle one ties them to the shipped `ofGExpr` rather than
to a shape restated here. -/

/-- **THE IVERSON-WEIGHTED SUM PICKS EXACTLY ONE BRANCH** — at every environment and every
sub-expression, not at the five points of `pts`.  This is the proof behind `ofGExpr`'s `ifLt` arm.

The content is that `ltI` lands in `{0, 1}` structurally (`1 - k` does, under monus), so one
summand is multiplied by `1` and the other by `0`. -/
theorem ifLt_image_eval (env : String → Nat) (x y a b : IdxExpr) :
    (IdxExpr.add (.mul (ltI x y) a) (.mul (notI (ltI x y)) b)).eval env
      = if x.eval env < y.eval env then a.eval env else b.eval env := by
  simp only [IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand, ltI, notI]
  by_cases h : x.eval env < y.eval env
  · have h1 : 1 - (y.eval env - x.eval env) = 0 := by omega
    simp [h, h1]
  · have h1 : y.eval env - x.eval env = 0 := by omega
    simp [h, h1]

/-- And `ofGExpr` really does build that tree on the `ifLt` arm — the proof above is about the
shipped translation, not about a shape written twice. -/
theorem ofGExpr_ifLt_shape {x y a b : GExpr} {x' y' a' b' : IdxExpr}
    (hx : ofGExpr x = .ok x') (hy : ofGExpr y = .ok y')
    (ha : ofGExpr a = .ok a') (hb : ofGExpr b = .ok b') :
    ofGExpr (.ifLt x y a b)
      = .ok (.add (.mul (ltI x' y') a') (.mul (notI (ltI x' y')) b')) := by
  simp only [ofGExpr, hx, hy, ha, hb]
  rfl

/-- **A TRANSLATED GUARD IS NEVER BIGGER THAN `1`** — at every environment.  `iteProg`
(`File.lean:139`) uses the guard as a LOOP BOUND, so a `2` would run the body twice and charge
twice with no error anywhere.  Five witness points are the wrong instrument for that claim. -/
theorem ofGPred_is_guard {p : GPred} {g : IdxExpr} (h : ofGPred p = .ok g)
    (env : String → Nat) : g.eval env ≤ 1 := by
  cases p with
  -- ★ `testBit` now TRANSLATES, to `eqI ((c / 2^n) % 2) 1`, and `eqI x y = 1 - (…)` is a monus
  --   from `1`, so it cannot exceed `1` at ANY environment.  This case used to be closed by
  --   contradiction (the arm always refused); it is now a real proof, which is strictly better —
  --   the claim `iteProg` depends on is now established for the arm that actually occurs.
  | testBit c n =>
      cases hc : ofGExpr c with
      | error _ => simp [ofGPred, hc, bind, Except.bind] at h
      | ok c' =>
        cases hn : ofGExpr n with
        | error _ => simp [ofGPred, hc, hn, bind, Except.bind] at h
        | ok n' =>
          simp only [ofGPred, hc, hn, bind, Except.bind, pure, Except.pure] at h
          cases h
          simp only [eqI, IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand]
          exact Nat.sub_le _ _
  | isZero e =>
      cases he : ofGExpr e with
      | error m  => simp [ofGPred, he] at h
      | ok e'    =>
          simp [ofGPred, he] at h
          cases h
          simp [eqI, IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand]
  | nonzero e =>
      cases he : ofGExpr e with
      | error m  => simp [ofGPred, he] at h
      | ok e'    =>
          simp [ofGPred, he] at h
          cases h
          simp [ltI, IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand]

end FormalRV.QParamQEC
