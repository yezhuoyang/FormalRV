/-
  FormalRV.QParamSpec.Core.WireCensus — THE CENSUS, AS CHECKED FACTS.
  ═══════════════════════════════════════════════════════
  `FormalRV/QParamSpec/Core/Disjoint.lean` §0 states counts.  A count in a comment is a CLAIM; this file makes
  it a `#guard`.  It walks every wire-position `GExpr` in the five programs and the transitive
  gadget closure of each, classifies it, and asserts the totals.  If a gadget body changes, the
  guard fails and the design note stops being true silently.

  THE WIRE/VALUE SEPARATION IS COMPUTED, NOT ASSUMED.  A call argument is a WIRE argument iff the
  callee uses that parameter in a wire position — transitively.  `wireParams` is the least fixpoint
  of that condition over the call graph, so `cAddModN(bits, q, N, c, ctrl, flag)` correctly reports
  `[bits, q, ctrl, flag]` and not `[N, c]`.  (`bits` survives because `compareConst` puts it in the
  wire `q+2·bits`.)

  CLASSIFICATION.  Each wire expression is classified jointly in the enclosing loop binders AND the
  owning gadget's parameters.  Including the parameters is what makes the verdict survive inlining:
  a call substitutes an expression in the caller's loop variable for the parameter, and affine ∘
  affine is affine only when both links are affine.
-/
import FormalRV.QParamSpec.Programs
import FormalRV.Shor.Program.Gadgets

namespace FormalRV.QParamSpec.Core.WireCensus

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-- Oracles + the Gidney library + the vanilla-Shor gadgets — the environment the five programs
    resolve against (identical to `FormalRV.QParamSpec.GadgetLibrary.fullEnv`, restated to avoid importing the emitter,
    whose top-level `#eval` rewrites the `.qprog` files). -/
def fullEnv : GadgetEnv :=
  FormalRV.QParamSpec.Oracles.exerciseGadgets
    ++ GidneyPrograms.gidneyGadgets
    ++ Gadgets.shorGadgets

/-! ## §1. Call graph -/

private def directCalls : Circ → List String
  | .call n _ _ => [n]
  | .cif _ b | .ctrl _ b | .embed _ b | .cifPar _ _ _ _ b => directCalls b
  | .ite _ a b | .seq a b => directCalls a ++ directCalls b
  | .forRange _ _ _ b | .forRangeH _ _ _ b => directCalls b
  | .forRangeDown _ _ b => directCalls b
  | _ => []

/-- Transitive gadget closure.  ⚠ MARK BEFORE RECURSING — `unaryQROMSeg` is genuinely recursive.

    ★ A REVERSED call (`!rev!g`) reaches the SAME gadget as `g`.  Resolving the marker here is
    what keeps this a census of GADGETS rather than of call spellings: without it `mcz`'s forward
    and reversed `andChain` would count as two, and the reversed one would then resolve to nothing
    and silently truncate the walk at that branch. -/
partial def closure (env : GadgetEnv) (c : Circ) : List String :=
  let rec visit (seen : List String) (n0 : String) : List String :=
    let n := if isRev n0 then dropRev n0 else n0
    if seen.contains n then seen
    else
      let seen := seen ++ [n]
      match env.find? (fun d => d.name == n) with
      | none   => seen
      | some d => (directCalls d.body).foldl visit seen
  (directCalls c).foldl visit []

/-! ## §2. Wire positions and the wire/value fixpoint -/

def fv : GExpr → List String
  | .var s => [s]
  | .lit _ => []
  | .add a b | .sub a b | .mul a b | .div a b | .pow a b | .mod a b => fv a ++ fv b
  | .idx _ i => fv i
  | .tableMax _ i => fv i
  | .ifLt x y a b => fv x ++ fv y ++ fv a ++ fv b
  -- ★ A RECORD BAND'S THREE INDEX EXPRESSIONS ARE ORDINARY TERMS; the reserved register key it
  --   also reads is an `ArrEnv` name, not a variable, so it is `arrSyms`' business and not this
  --   function's (`GateLang.lean`, `GExpr.recBand`).
  | .recBand lo hi st => fv lo ++ fv hi ++ fv st

/-- Wire-position expressions of a body, EXCLUDING call arguments (handled by the fixpoint).
    `Rz`'s angle index `k`, `measure`'s classical slot and `cif`'s condition are NOT wires.

    ⚠ 2026-08-18 — that exclusion is now LOAD-BEARING, not a de-duplication.  A record index is a
    second index space: `Circ.runAt` reads it out of `s.c` (a qubit comes from `s.q`) and the
    canonical lowering does NOT shift it by the `embed` offset, so it is not placed and not
    `@map`-able.  Admitting it here would mix two index spaces inside one disjointness claim. -/
def wireExprsLocal : Circ → List GExpr
  | .X q | .H q => [q]
  | .Rz q _ => [q]
  | .CX a b => [a, b]
  | .CCX a b c => [a, b, c]
  | .measure q _ => [q]
  | .ctrl c b => c :: wireExprsLocal b
  | .cif _ b | .embed _ b | .cifPar _ _ _ _ b => wireExprsLocal b
  | .ite _ a b | .seq a b => wireExprsLocal a ++ wireExprsLocal b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => wireExprsLocal b
  | _ => []

/-- ★ THE CALLEE NAME IS RESOLVED, NOT SPELLED.  A reversed call (`!rev!g`) passes exactly the
    arguments `g` does and places exactly the wires `g` places, so for a census keyed on gadgets it
    IS a call to `g`.  Without this the wire/value fixpoint looks up a name no gadget carries,
    contributes nothing, and Grover silently loses the `anc` argument of `mcz`'s uncompute — a
    wire expression that is really there.  (Measured: `groverH` 29 → 28 before this line.) -/
def callSites : Circ → List (String × List GExpr)
  | .call n args _ => [(if isRev n then dropRev n else n, args)]
  | .cif _ b | .ctrl _ b | .embed _ b | .cifPar _ _ _ _ b => callSites b
  | .ite _ a b | .seq a b => callSites a ++ callSites b
  | .forRange _ _ _ b | .forRangeH _ _ _ b => callSites b
  | .forRangeDown _ _ b => callSites b
  | _ => []

abbrev WireParamMap := List (String × List String)

def stepWP (env : GadgetEnv) (m : WireParamMap) : WireParamMap :=
  env.map fun d =>
    let direct := (wireExprsLocal d.body).flatMap fv
    let viaCalls := (callSites d.body).flatMap fun (n, args) =>
      match env.find? (fun e => e.name == n), m.find? (fun p => p.1 == n) with
      | some callee, some (_, wps) =>
          (callee.params.zip args).flatMap fun (p, a) => if wps.contains p then fv a else []
      | _, _ => []
    (d.name, d.params.filter (fun p => (direct ++ viaCalls).contains p))

def fixWP (env : GadgetEnv) : Nat → WireParamMap → WireParamMap
  | 0, m => m
  | k+1, m => let m' := stepWP env m; if m' == m then m else fixWP env k m'

def wireParams : WireParamMap := fixWP fullEnv 40 (fullEnv.map (fun d => (d.name, [])))

/-! ## §3. Affine classification -/

inductive Aff where
  /-- the variable does not occur -/
  | cst
  /-- affine with a LITERAL coefficient `c ≠ 0` -/
  | lit (c : Int)
  /-- affine, but the coefficient mentions variables (`posStride·x`) -/
  | sym
  /-- not affine (`x` under `div`/`mod`/`pow`/array index, or `x·y`) -/
  | non
deriving Repr, DecidableEq, BEq, Inhabited

def Aff.add : Aff → Aff → Aff
  | .non, _ | _, .non => .non
  | .sym, _ | _, .sym => .sym
  | .cst, x => x
  | x, .cst => x
  | .lit a, .lit b => if a + b == 0 then .cst else .lit (a + b)

def Aff.neg : Aff → Aff
  | .lit c => .lit (-c)
  | x => x

def asLit : GExpr → Option Int
  | .lit n => some (n : Int)
  | .add a b => match asLit a, asLit b with | some x, some y => some (x + y) | _, _ => none
  | .sub a b => match asLit a, asLit b with | some x, some y => some (max 0 (x - y)) | _, _ => none
  | .mul a b => match asLit a, asLit b with | some x, some y => some (x * y) | _, _ => none
  | _ => none

/-- ⚠ `sub` is treated as ℤ-subtraction here.  Over `Nat` it TRUNCATES, so this classification is
    the ℤ affine form, valid only where that form is non-negative — precisely the side condition
    `AP.nonNegOn` carries in `Disjoint.lean` §7. -/
def affOf (x : String) : GExpr → Aff
  | .var s => if s == x then .lit 1 else .cst
  | .lit _ => .cst
  | .add a b => (affOf x a).add (affOf x b)
  | .sub a b => (affOf x a).add ((affOf x b).neg)
  | .mul a b =>
      match affOf x a, affOf x b with
      | .cst, .cst => .cst
      | .cst, .lit c => (match asLit a with
                         | some k => (if k * c == 0 then .cst else .lit (k * c)) | none => .sym)
      | .lit c, .cst => (match asLit b with
                         | some k => (if k * c == 0 then .cst else .lit (k * c)) | none => .sym)
      | .cst, .sym | .sym, .cst => .sym
      | _, _ => .non
  | .div a b => if (fv a ++ fv b).contains x then .non else .cst
  | .mod a b => if (fv a ++ fv b).contains x then .non else .cst
  | .pow a b => if (fv a ++ fv b).contains x then .non else .cst
  | .idx _ i => if (fv i).contains x then .non else .cst
  -- ★ A CONDITIONAL IS NOT AFFINE, and the census must say so rather than approximate it.  `ifLt`
  --   exists for the multi-band wire map, whose whole point is that it is NOT one affine form.
  | .tableMax _ i => if (fv i).contains x then .non else .cst
  -- ★ A CONDITIONAL IS NOT AFFINE, and the census must say so rather than approximate it.  `ifLt`
  --   exists for the multi-band wire map, whose whole point is that it is NOT one affine form.
  | .ifLt x' y' a b =>
      if (fv x' ++ fv y' ++ fv a ++ fv b).contains x then .non else .cst
  -- ★ A RECORD BAND IS NOT AFFINE IN ANYTHING — its value is a decoded REGISTER, which no
  --   coefficient in `x` describes.  Constant in `x` only when `x` does not reach it at all.
  | .recBand lo hi st =>
      if (fv lo ++ fv hi ++ fv st).contains x then .non else .cst

/-- Does `e` leave Presburger arithmetic — `div`, `mod`, `pow`, an array parameter, or a product of
    two non-literals? -/
def hasNonLin : GExpr → Bool
  | .var _ | .lit _ => false
  | .add a b | .sub a b => hasNonLin a || hasNonLin b
  | .mul a b => hasNonLin a || hasNonLin b || ((asLit a).isNone && (asLit b).isNone)
  | .div _ _ | .pow _ _ | .mod _ _ | .idx _ _ | .tableMax _ _ => true
  -- ⚠ A comparison is not Presburger-linear as a TERM: it is a case split.  Reported as non-linear
  --   so no downstream decision procedure treats a banded wire as affine.
  | .ifLt _ _ _ _ => true
  -- ⚠ AND NEITHER IS A RECORD BAND: it is a decoded register, reported non-linear so no
  --   downstream decision procedure treats it as a term it can solve for.
  | .recBand _ _ _ => true

/-- Does `e` use `Nat` subtraction anywhere (⟹ a truncation side condition)? -/
def hasSub : GExpr → Bool
  | .var _ | .lit _ => false
  | .sub _ _ => true
  | .add a b | .mul a b | .div a b | .pow a b | .mod a b => hasSub a || hasSub b
  | .idx _ i => hasSub i
  | .tableMax _ i => hasSub i
  | .ifLt x y a b => hasSub x || hasSub y || hasSub a || hasSub b
  -- ⚠ THE BAND WIDTH `hi - lo` IS ITSELF A MONUS, inside `decodeRecBand`, so a band read carries
  --   a truncation side condition whatever its three sub-expressions do.
  | .recBand _ _ _ => true

/-! ## §4. The walk -/

structure Hit where
  owner   : String
  binders : List String
  pos     : String
  e       : GExpr

partial def walk (env : GadgetEnv) (wp : WireParamMap) (owner : String)
    (bs : List String) : Circ → List Hit
  | .skip | .prim _ _ => []
  | .X q => [⟨owner, bs, "X.q", q⟩]
  | .H q => [⟨owner, bs, "H.q", q⟩]
  | .Rz q _ => [⟨owner, bs, "Rz.q", q⟩]
  | .CX a b => [⟨owner, bs, "CX.a", a⟩, ⟨owner, bs, "CX.b", b⟩]
  | .CCX a b c => [⟨owner, bs, "CCX.a", a⟩, ⟨owner, bs, "CCX.b", b⟩, ⟨owner, bs, "CCX.c", c⟩]
  | .measure q _ => [⟨owner, bs, "measure.q", q⟩]
  | .ctrl c b => ⟨owner, bs, "ctrl.c", c⟩ :: walk env wp owner bs b
  | .cif _ b => walk env wp owner bs b
  | .cifPar v _ _ _ b => walk env wp owner (v :: bs) b
  | .embed o b => ⟨owner, bs, "embed.off", o⟩ :: walk env wp owner bs b
  | .ite _ a b | .seq a b => walk env wp owner bs a ++ walk env wp owner bs b
  | .forRange v _ _ b | .forRangeH v _ _ b | .forRangeDown v _ b =>
      walk env wp owner (v :: bs) b
  -- ★ a REVERSED call places the same wires as the forward one — resolve the marker, or the
  --   lookup misses and the site contributes nothing.  See `callSites` above.
  | .call n0 args _ =>
      let n := if isRev n0 then dropRev n0 else n0
      match env.find? (fun e => e.name == n), wp.find? (fun p => p.1 == n) with
      | some d, some (_, wps) =>
          (d.params.zip args).filterMap fun (p, a) =>
            if wps.contains p then some ⟨owner, bs, "call:" ++ n0 ++ "." ++ p, a⟩ else none
      | _, _ => []

/-- Classification variables: enclosing loop binders AND the owning gadget's parameters. -/
def clsVars (h : Hit) : List String :=
  h.binders ++ (match fullEnv.find? (fun d => d.name == h.owner) with
                | some d => d.params | none => [])

inductive Cls | nonAffine | symStride | strided | unit | const
deriving Repr, DecidableEq, BEq, Inhabited

def clsOf (h : Hit) : Cls :=
  let rs := (clsVars h).map (fun b => affOf b h.e)
  if rs.any (· == .non) then .nonAffine
  else if rs.any (· == .sym) then .symStride
  else if rs.all (· == .cst) then .const
  else if rs.all (fun r => match r with | .lit c => c == 1 || c == -1 | _ => true) then .unit
  else .strided

/-- Every wire expression of one program: the program term plus its whole gadget closure. -/
def hitsOf (c : Circ) (label : String) : List Hit :=
  let names := closure fullEnv c
  let defs := names.filterMap (fun n => fullEnv.find? (fun d => d.name == n))
  walk fullEnv wireParams ("PROGRAM " ++ label) [] c
    ++ defs.flatMap (fun d => walk fullEnv wireParams d.name [] d.body)

def count (hs : List Hit) (k : Cls) : Nat := (hs.filter (fun h => clsOf h == k)).length

def djH     : List Hit := hitsOf FormalRV.QParamSpec.Programs.dj "DJ"
def groverH : List Hit := hitsOf FormalRV.QParamSpec.Programs.grover "Grover"
def maH     : List Hit := hitsOf FormalRV.QParamSpec.Programs.measAdder "MeasAdder"
def lookupH : List Hit := hitsOf FormalRV.QParamSpec.Programs.lookup "Lookup"
def shorH   : List Hit := hitsOf FormalRV.QParamSpec.Programs.shor "Shor"
def allH    : List Hit := djH ++ groverH ++ maH ++ lookupH ++ shorH

/-! ## §5. THE ASSERTED CENSUS

⚠ These are the numbers `Disjoint.lean` §0 quotes.  They are checked here, not asserted there. -/

-- gadget closure sizes: the `.qprog` listings report 1, 3, 11, 2, 25.
#guard (closure fullEnv FormalRV.QParamSpec.Programs.dj).length        == 1
#guard (closure fullEnv FormalRV.QParamSpec.Programs.grover).length    == 3
#guard (closure fullEnv FormalRV.QParamSpec.Programs.measAdder).length == 11
#guard (closure fullEnv FormalRV.QParamSpec.Programs.lookup).length    == 2
#guard (closure fullEnv FormalRV.QParamSpec.Programs.shor).length      == 25

-- ★ the five closures are PAIRWISE DISJOINT (42 distinct gadgets), so the per-program wire counts
--   below add up with no double counting.
#guard (closure fullEnv FormalRV.QParamSpec.Programs.dj
        ++ closure fullEnv FormalRV.QParamSpec.Programs.grover
        ++ closure fullEnv FormalRV.QParamSpec.Programs.measAdder
        ++ closure fullEnv FormalRV.QParamSpec.Programs.lookup
        ++ closure fullEnv FormalRV.QParamSpec.Programs.shor).eraseDups.length == 42

/-! ⚠★ **RE-COUNTED 2026-08-14 — the MeasAdder column moved because the PROGRAM was corrected.**

The three carry-release cells (`gidneyMeasLastRev`, `gidneyMeasInteriorRev`, `gidneyMeasFirstRev`)
used to end in `Circ.mz c` — a COMPUTATIONAL-BASIS measure-and-reset.  They now end in Gidney's
X-basis measured AND-uncompute, `H c ⨾ measure c c ⨾ cif c ((X t ⨾ CZ r t ⨾ X t) ⨾ X c)`
(`GidneyPrograms.lean` §2.0).  The delta is arithmetic, not a mystery:

    OLD cell   `measure c c ⨾ cif c (X c)`               → `measure.q`, `X.q`                  = 2 hits
    NEW cell   `H c ⨾ measure c c ⨾ cif c (…)`           → `H.q`, `measure.q`, `X.q`(t),
                                                            `ctrl.c`, `Rz.q`, `X.q`(t), `X.q`(c) = 7 hits

so **+5 per cell × 3 cells = +15**, and every one of the fifteen new hits is `3i`/`3i+1`/`3i+2`:
+10 `strided` (the two parametric cells) and +5 `const` (`gidneyMeasFirstRev`, which is written at
the literal wires `0,1,2`).  `unit` is UNCHANGED at 161 and — the load-bearing invariant — so are
`nonAffine = 1` and `symStride = 0`.  ⇒ The correction did not cost the census its headline: the
corrected program is still affine everywhere except the one Lookup expression.

The `ite (nonzero i)` truncation guards added to `gidneyLast`/`gidneyMeasLastRev` contribute NO
hits (`walk` on `.ite` is `walk a ++ walk b`, and the `skip` arm is empty), which is why the
gadget-closure sizes and `subExprs` below are untouched.

    OLD → NEW      maH 48 → 63 · allH 251 → 266 · strided 45 → 55 · const 44 → 49 · maStrided 28 → 38

★★ SECOND MOVE, 2026-08-16 — LOOKUP'S RELEASE.  `Exercise/programs/Lookup.qprog` was repointed from
`unaryQROM` / `unaryQROMSeg` (Z-basis `Circ.mz` release, which MEASURES THE ADDRESS BIT — see
`FormalRV/QParamSpec/Lookup.lean` §10a-bis) to `unaryQROMCoh` / `unaryQROMSegCoh` (Gidney's X-basis
measured AND-uncompute).  The corrected release adds five wire expressions per node
(`H(anc)`, `H(addr)` twice, the `CX(ctrl, addr)` pair, `X(anc)`), all of them `unit` class, and the
sole non-affine expression is now owned by `unaryQROMSegCoh`.

    OLD → NEW      lookupH 46 → 51 · allH 266 → 271 · unit 161 → 166 · subExprs 20 → 23
                   theException owner `unaryQROMSeg` → `unaryQROMSegCoh`

⚠ `nonAffine`, `symStride`, `strided` and `const` are UNCHANGED — the repair is Clifford-only in the
wire-expression census too, and the load-bearing "exactly one non-affine expression in the corpus"
number did not move.

★★★ THIRD MOVE, 2026-08-18 — **THE RECORD RAIL.  THE CENSUS SHRANK, AND IT SHRANK FOR THE RIGHT
REASON.**  `GateLangLower` used to DISCARD `Circ.measure`'s record index (`.measure q _ ⇒
Com.meas (off + q)`) and `cif c` RE-MEASURED wire `c`, so an outcome only survived while it sat on
the qubit it came from — which is why `Circ.classicalOK` demanded the alias `q == c`.  The lowering
now writes the outcome to the record slot for real (`Com.meas q (embedU (X c)) cskip`, records start
at 0 so one write is an assignment), and `classicalOK` checks write-once + read-after-write instead.

DOES THAT MEAN RECORD INDICES SHOULD NOW BE COUNTED AS WIRES?  **No — and the answer got STRONGER,
not weaker.**  `wireExprsLocal` has always excluded `measure`'s slot and `cif`'s condition.  Under
the aliased lowering that exclusion was merely a de-duplication (the slot WAS `q`, already counted).
It is now load-bearing: a record index lives in a genuinely different index space — `Circ.runAt`
reads `rd s.c` where a qubit reads `rd s.q`, and (deliberately) the lowering does NOT shift the
record index by the `embed` offset `off` while it does shift the qubit.  So a record index is not a
wire, is not placed by `@map`, and must NOT enter a census whose consumers (`Disjoint.lean`'s
disjointness and `AP` non-negativity obligations) are statements about QUBIT indices.  Counting them
would put two different index spaces into one disjointness claim.

Two of the five programs therefore lost wire expressions, both from the same source — the
copy-out `CX` that `Circ.mzRecord` needed only because the record could not be written directly:

    OLD  `mzRecord q r`  = `measure q q ⨾ cif q (CX q r ⨾ X q)`  → measure.q, CX.a, CX.b, X.q = 4
    NEW  `mzInto   q r`  = `measure q r ⨾ cif r (X q)`           → measure.q,             X.q = 2

  · DJ and Grover inline that tail in the PROGRAM (`.prog` `measure i -> c[rec+i]`): −2 each.
  · Shor calls `measurePhase`, so it loses −2 in the gadget body AND −1 more at the call site:
    with the `CX(base+i, rec+i)` gone, `rec` occurs in NO wire position of `measurePhase`, so the
    wire/value fixpoint demotes it to a VALUE parameter (`wireParams "measurePhase"` is now
    `["base"]`, was `["base","rec"]`) and `walk` stops emitting a hit for the argument.  That is the
    fixpoint doing its job: `rec` really is a record base now, not a wire base.  −3 total.
  · MeasAdder and Lookup are UNCHANGED.  Their release cells (`measANDNRelease … s`, and Lookup's
    `measure ancBase+(d-1) -> c[cb+(d-1)]`) moved only the record slot and the `cif` condition, and
    the census never read either.  `scStage`'s real defect fix (it measured into its own wire while
    its `cphaseC` rungs read `cb+j` that nothing wrote) likewise touches no wire position.

    OLD → NEW      djH 11 → 9 · groverH 29 → 27 · shorH 117 → 114 · allH 271 → 264
                   unit 166 → 160 · const 49 → 48
                   maH 63 · lookupH 51 · nonAffine 1 · symStride 0 · strided 55 · subExprs 23 — all
                   UNCHANGED, and the headline "exactly one non-affine wire expression" still holds.
-/

-- wire-expression totals
--   ⚠ RE-MEASURED 2026-08-18 (record rail).  DJ 11→9, Grover 29→27, Shor 117→114.  See the
--   "THIRD MOVE" note above: the deleted hits are the `CX(q, rec+i)` copy-out that `Circ.mzRecord`
--   needed and `Circ.mzInto` does not, plus `measurePhase`'s `rec` argument, which is no longer a
--   WIRE argument at all.  MeasAdder (63) and Lookup (51) did NOT move: their release cells changed
--   only the record slot and the `cif` condition, and neither is a wire position.
#guard djH.length     == 9
#guard groverH.length == 27
#guard maH.length     == 63
#guard lookupH.length == 51
#guard shorH.length   == 114
#guard allH.length    == 264

-- ★ THE LOAD-BEARING NUMBER: exactly ONE wire expression in the whole corpus is not affine.
--   ⚠ `nonAffine`, `symStride` and `strided` did NOT move across the record rail — the six lost
--   `unit` hits and the one lost `const` hit are the whole delta.
#guard count allH .nonAffine == 1
#guard count allH .symStride == 0
#guard count allH .strided   == 55
#guard count allH .unit      == 160   -- was 166: −2 DJ, −2 Grover, −2 Shor (the `mzInto` copy-out)
#guard count allH .const     == 48    -- was 49:  −1, the dropped `measurePhase(…, rec)` argument

-- and it belongs to Lookup alone
#guard count djH .nonAffine     == 0
#guard count groverH .nonAffine == 0
#guard count maH .nonAffine     == 0
#guard count lookupH .nonAffine == 1
#guard count shorH .nonAffine   == 0

-- only two literal strides above 1 occur in the whole corpus: 3 (MeasAdder) and 2 (Shor).
#guard count maH .strided   == 38
#guard count shorH .strided == 17

/-- The one non-affine expression, isolated by name so a rename cannot hide it. -/
def theException : List Hit := allH.filter (fun h => clsOf h == .nonAffine)
#guard theException.length == 1
#guard (theException.map (·.owner)) == ["unaryQROMSegCoh"]
#guard (theException.map (·.pos)) == ["CX.b"]
#guard (theException.map (fun h => GExpr.pretty h.e))
        == ["posBase+segStride·((W-1-j)/segLen)+posStride·((W-1-j) mod segLen)"]

/-! ★ It is ALSO the only wire expression in the corpus that leaves Presburger arithmetic.
    Every other wire index is a `+`/`-`/literal-`·` combination of variables — which is exactly
    the fragment `AP` models and `omega` decides. -/
#guard (allH.filter (fun h => hasNonLin h.e)).length == 1

/-! ## §6. TRUNCATED `Nat` SUBTRACTION

23 distinct wire expressions use `-`.  Each carries a non-truncation side condition; `Disjoint.lean`
§7 is the guard, §8.3 is the one place in the corpus where the condition FAILS. -/

def subExprs : List String :=
  (allH.filter (fun h => hasSub h.e)).map (fun h => h.owner ++ " / " ++ h.pos ++ " : "
    ++ GExpr.pretty h.e) |>.eraseDups

#guard subExprs.length == 23

/-! The truncating family: `3·(i-1)+2`, whose ℤ form is `⟨-1, 3, n⟩` and which at `i = 0`
    collapses onto `3·i+2 = 2`.  Four gadgets carry it; in `gidneyInterior` and
    `gidneyMeasInteriorRev` the caller's guard (`i ≠ 0`, resp. `i = n-2-k` with `k < n-2`) keeps
    `i ≥ 1`, so only `gidneyLast` and `gidneyMeasLastRev` — both called at `i = n-1` — can reach
    `i = 0`, and they do so exactly at `n = 1`. -/
#guard (allH.filter (fun h => GExpr.pretty h.e == "3·(i-1)+2")).map (·.owner)
        == ["gidneyInterior", "gidneyLast", "gidneyMeasLastRev", "gidneyMeasInteriorRev"]

/-! ## §7. THE DEFECT, INSTANTIATED

Not a claim about the ℤ model: the aliasing is exhibited in the SHIPPED term. -/

/-- Gates whose wire arguments are not pairwise distinct. -/
partial def aliases : Circ → List String
  | .CX a b => if a == b then [s!"CX({GExpr.pretty a}, {GExpr.pretty b})"] else []
  | .CCX a b c =>
      if a == b || a == c || b == c then
        [s!"CCX({GExpr.pretty a}, {GExpr.pretty b}, {GExpr.pretty c})"] else []
  | .ctrl c b =>
      (match b with
       | .X q | .H q | .Rz q _ => if c == q then [s!"ctrl({GExpr.pretty c},{GExpr.pretty q})"] else []
       | _ => []) ++ aliases b
  | .cif _ b | .embed _ b | .cifPar _ _ _ _ b => aliases b
  | .ite _ a b | .seq a b => aliases a ++ aliases b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => aliases b
  | _ => []

/-- Leaf-gate count, the `.call` count, and the Toffoli count — the three numbers that distinguish
    "clean because expanded and genuinely alias-free" from "clean because `aliases` never saw a
    gate".  `aliases` returns `[]` on an unexpanded `.call`, so `callCount = 0` is what makes the
    `== []` pins below load-bearing. -/
private partial def gateCount : Circ → Nat
  | .X _ | .H _ | .Rz _ _ | .CX _ _ | .CCX _ _ _ | .measure _ _ | .prim _ _ => 1
  | .skip => 0
  | .call _ _ _ => 0
  | .ctrl _ b | .cif _ b | .embed _ b | .cifPar _ _ _ _ b => gateCount b
  | .ite _ a b | .seq a b => gateCount a + gateCount b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => gateCount b

private partial def callCount : Circ → Nat
  | .call _ _ _ => 1
  | .ctrl _ b | .cif _ b | .embed _ b | .cifPar _ _ _ _ b => callCount b
  | .ite _ a b | .seq a b => callCount a + callCount b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => callCount b
  | _ => 0

private partial def ccxCount : Circ → Nat
  | .CCX _ _ _ => 1
  | .ctrl _ b | .cif _ b | .embed _ b | .cifPar _ _ _ _ b => ccxCount b
  | .ite _ a b | .seq a b => ccxCount a + ccxCount b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => ccxCount b
  | _ => 0

private def instAdder (n : Nat) : Circ :=
  Circ.instantiate GidneyPrograms.gidneyGadgets [] 256 [("n", n), ("cb", 100)]
    (Circ.call "gidneyAddMeasured" [.var "n", .var "cb"] MapExpr.idM)

/-! ⚠★ **THE DEFECT THIS SECTION RECORDED IS NOW FIXED — 2026-08-14.**

What stood here: "LIVE DEFECT IN A SHIPPED GADGET. `gidneyAddMeasured 1` emits `CX(2,2)` — a CNOT
whose control IS its target, the exact term `LANGUAGE.md` §3 records as accepted by all five
shipped guards and proved not reversible.  Cause: `3·(i-1)+2` truncates to `2` at `i = 0`."

That was true and is no longer.  `gidneyLast` and `gidneyMeasLastRev` — the only two carriers of
`3·(i-1)+2` that are reached at `i = 0`, both being called at `i = n-1` — now wrap the chained-carry
`CX` in `ite (nonzero i)`.  This is not a symptom patch: at `i = 0` there is genuinely no incoming
carry (`c₀ = 0`), so `gidneyForward 1` is correctly the bare `CCX(0,1,2)`, and for every `i ≥ 1` the
emitted list is byte-identical to before (which is why the `gidneyForward` welds at n = 5/12/24 did
not move).  The ℤ-model refusal `AP.nonNegOn ⟨-1,3,1⟩ = false` is now a statement about a guarded
branch, i.e. about a term the program no longer emits at `i = 0`.

⚠ `== []` on its own would be satisfied by a BLIND detector as easily as by a clean program, so the
control below comes first: `aliases` is shown to FIRE on the superseded unguarded term at `i = 0`
and to be SILENT on it at `i = 1`.  Only then is the `== []` on the shipped program evidence. -/

/-- ⚠ NEGATIVE CONTROL — the SUPERSEDED unguarded chained-carry `CX`, the term `gidneyLast` and
    `gidneyMeasLastRev` emitted unconditionally before the fix.  Called by nothing; it exists so
    the pins below are attributable. -/
private def truncatedChainCxOLD : Circ :=
  Circ.CX (.add (.mul (.lit 3) (.sub (.var "i") (.lit 1))) (.lit 2))
          (.add (.mul (.lit 3) (.var "i")) (.lit 2))

private def instAt (i : Nat) (c : Circ) : Circ :=
  Circ.instantiate GidneyPrograms.gidneyGadgets [] 64 [("i", i)] c

-- ★ CONTROL (a) — the detector FIRES on the superseded term at the truncating index …
#guard (aliases (instAt 0 truncatedChainCxOLD)) == ["CX(2, 2)"]
-- ★ CONTROL (b) — … and is SILENT on the very same term one index up, so it is reading the WIRES
--   and not merely reacting to the syntactic shape.
#guard (aliases (instAt 1 truncatedChainCxOLD)) == []

-- ★ ANTI-VACUITY — `aliases` returns `[]` on an unexpanded `.call`, so a fuel-starved instantiation
--   would pass the pins below for the wrong reason.  Pin that `instAdder 1` really is fully
--   expanded and really is a circuit.  16 leaf gates, of which exactly ONE Toffoli — the single
--   carry — which is also the check that the Clifford correction did not disturb the cost headline:
--     forward `CCX(0,1,2)` 1 + `finalCxCascade 1` 1 + `gidneyMeasLastRev 0` 6 (guard ⇒ `skip`)
--     + `gidneyMeasFirstRev` 8 (two chain `CX` + the 6-gate release) = 16.
--   ⚠ The two releases are BOTH of wire 2: at `n = 1` the ripple has one rung, so
--   `gidneyMeasLastRev 0` and `gidneyMeasFirstRev` are the same cell.  That degeneracy PRE-DATES
--   this correction and is recorded, not repaired, here.
#guard (gateCount (instAdder 1), callCount (instAdder 1), ccxCount (instAdder 1)) == (16, 0, 1)

-- ★ THE PROGRAM IS CLEAN AT EVERY WIDTH, `n = 1` INCLUDED (it was the only failing width).
#guard (aliases (instAdder 1)) == []
#guard (aliases (instAdder 2)) == []
#guard (aliases (instAdder 3)) == []
#guard (aliases (instAdder 8)) == []

private def instMcz (n anc : Nat) : Circ :=
  Circ.instantiate FormalRV.QParamSpec.Oracles.exerciseGadgets [] 256 [("n", n), ("anc", anc)]
    (Circ.call "mcz" [.var "n", .var "anc"] MapExpr.idM)

/-! The Grover placement precondition `anc ≥ n` is REAL: below it the multi-controlled Z aliases.
    `Disjoint.lean` §8.4 (`grover_inputs_anc`) is exactly this condition, proved for every `n`. -/
#guard (aliases (instMcz 4 0)).length == 2
#guard (aliases (instMcz 4 1)).length == 4
#guard (aliases (instMcz 4 2)).length == 3
#guard (aliases (instMcz 4 4)) == []
#guard (aliases (instMcz 8 8)) == []

end FormalRV.QParamSpec.Core.WireCensus
