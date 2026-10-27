/-
  scripts/lean_checks/ProbeSpecPreflight.lean — ★★★★★ **THE SPEC PRE-FLIGHT.**

  ## WHY THIS FILE EXISTS

  Owner, 2026-08-25: *"'The spec line was wrong three times'  Yes, this can happen, so I suggest
  that you do some Numerical test first and make sure the spec is correct."*

  THREE TIMES a `resource` line in a shipped, ACCEPTED `.prog` was simply WRONG, and each was found
  only after someone had spent hours trying to PROVE it:

    1. `256e8a20` — seven `cliff*` defines priced a CZ at ONE Clifford where `crzCost 0` is three
       (CZ = H·CX·H).  A FLAT `2 × releases` gap at every width.  It blocked NINETEEN columns.
    2. `cbb0902d` — `gGradientPrep`'s `rot:` billed a gate its own `t:` line ALSO charged.  `t` and
       `clifford` were CORRECT; only `rot` was wrong.  A single-key check would have said "matches".
    3. `50b5e466` — `cosetPrepFromZero` charged `bits` controlled adders where only `cm` wires are
       non-|0⟩ — identity gates, billed.

  In all three the cheap measurement would have found it in minutes.  This makes that measurement
  SYSTEMATIC instead of accidental: given a `.prog`, every `spec` block carrying a `resource` line
  is priced against the circuit the SAME file parses to, at points its OWN `requires` admits.

  ## THE FIVE STEPS (and each one is a defect this campaign already paid for)

  1. **PARSE THROUGH `parseChecked`** — the door `prog_def` uses.  A bare `parseFile` reports green
     on a file `checkFile` refuses (`emitter-read-the-prog-through-the-wrong-door`).
  2. **FILTER BY `requires`, MECHANICALLY.**  ⚠⚠ `gLoop2Step` was once measured at `cl=2,
     modulus=7`, violating its own `modulus < 2^cl`; `2^n − md·2^(n−cl)` went NEGATIVE, ℕ-monus
     clamped it to `0`, and the line "disagreed by 2" for a reason having nothing to do with the
     circuit.  That was two keystrokes from being published as a finding.  So every conjunct is
     EVALUATED at every candidate point and failing points are DISCARDED and COUNTED.
  3. **PRICE THE ELABORATED CALL** at a fuel that makes the elaborate GROUND (`hasCall = false`),
     and check the price is STABLE in fuel — `Circ.cost?` is `none` on any surviving `.call`, so a
     `none` is a fuel problem, not a divergence, and the two must never be reported the same way.
  4. **COMPARE ALL FIVE `specCostOK`-CONSTRAINED KEYS SEPARATELY** (`toffoli t clifford rot meas`).
     Defect 2 above is exactly a block that is half-right.
  5. **REPORT THE GAP AS A FUNCTION OF THE WIDTH.**  Defect 1's gap was `2 × releases` at EVERY
     width — that FLATNESS is what identified it as a leaf price rather than an exponent.

  ## ⚠⚠ THE INSTRUMENT IS A SECOND IMPLEMENTATION, SO IT IS CALIBRATED BEFORE IT IS BELIEVED

  `SExpr.evalF` is ℂ-valued and `noncomputable`; nothing can `#eval` it.  §1 below is a ℚ shadow of
  it, arm for arm.  ★ ℚ and not ℤ: `evalF`'s `.div` is EXACT division in ℂ and only `toI` floors, so
  an integer shadow would round at every intermediate `/` — and ℕ would monus a negative to `0`,
  the exact trap step 2 records.  Every arm `evalF` sends to ℝ/ℂ proper (`sqrt log2 exp sin cos pi
  omega iota amp appFun`) and `bandRead` (which needs a register model this harness does not have)
  return `none` — a LOUD "cannot decide", never a silent `0`.

  ★ THE CALIBRATION IS `--controls`: the columns this campaign has already PROVED AND WELDED, i.e.
  every `<g>_R_count_parsed_holds` in the three `Audit/*/ResourceProof.lean` files.  There the spec
  side and the circuit side are equal BY THEOREM, so a `DIVERGES` there is the HARNESS's defect and
  nothing else.  ⚠ Plus a NEGATIVE control: one key of one already-agreeing block is perturbed by
  `+1` IN MEMORY and the run must go red on THAT KEY AND NO OTHER.  Two controls in this campaign
  were "refused" for a SYNTAX error, never reached the check under test, and printed green — so the
  negative control asserts on WHICH key fired, not merely that something did.

  ## HOW TO RUN

      lake env lean --run scripts/lean_checks/ProbeSpecPreflight.lean --controls
      lake env lean --run scripts/lean_checks/ProbeSpecPreflight.lean FormalRV/Audit/Gidney2025/Gidney2025.prog
      lake env lean --run scripts/lean_checks/ProbeSpecPreflight.lean <file.prog> --only gGradientPrep,gLoop2Step
      lake env lean --run scripts/lean_checks/ProbeSpecPreflight.lean <file.prog> --points 5

  ⚠ NOT IN THE BUILD GRAPH, and it imports NOTHING from `FormalRV/Audit/` — it re-reads the `.prog`
  files itself, so it never contends with the agents that own `ResourceProof.lean`.
-/
import FormalRV.QParam.Elab
import FormalRV.QParamSpec.Parser
import FormalRV.QParamSpec.QParam.QParamParser
import FormalRV.QParamSpec.Core.SourceLoad

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 20000

open FormalRV.QParam (elabAt)
-- ⚠ `Circ`/`Cost`/`GExpr`/`ArrEnv` live HERE, not in `FormalRV.QParam` — `GateLang.lean` is
--   misfiled under `Shor/`.  Without this `open` every name below elaborates as an autoImplicit.
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec

namespace SpecPreflight

/-! ## §1 ★★★ THE ℚ SHADOW OF `SExpr.evalF` — arm for arm against `QParamExpr.lean:380`

⚠ `Option Rat`, not `Rat`.  An arm `evalF` sends into ℝ/ℂ proper has no rational shadow, and the
honest answer is "I cannot decide this", not a number.  A sentinel integer would be compared like
any other and would manufacture a `DIVERGES`. -/

structure QCtx where
  vars : List (String × Rat) := []
  arrs : List (String × (Nat → Rat)) := []
  deriving Inhabited

def QCtx.look (c : QCtx) (s : String) : Rat :=
  match c.vars.find? (fun p => p.1 == s) with | some p => p.2 | none => 0

def QCtx.lookArr (c : QCtx) (nm : String) (j : Nat) : Rat :=
  match c.arrs.find? (fun p => p.1 == nm) with | some p => p.2 j | none => 0

def QCtx.wv (c : QCtx) (v : String) (x : Rat) : QCtx := { c with vars := (v, x) :: c.vars }

/-- `toI` on the ℚ side: `evalF`'s `toI z = ⌊z.re⌋`.  Exact for a rational (`den > 0`). -/
def qFloor (q : Rat) : Int := Int.fdiv q.num (q.den : Int)

/-- `toN` on the ℚ side: `(toI z).toNat` — a CLAMP at zero, mirrored exactly. -/
def qToN (q : Rat) : Nat := (qFloor q).toNat

/-- `evalF`'s `.pow` is `a ^ (toI b)`, i.e. a ℤ power.  Lean's `0 ^ (negative)` is `0` because
    `0⁻¹ = 0`; mirrored rather than special-cased away. -/
def qzpow (a : Rat) (e : Int) : Rat :=
  if 0 ≤ e then a ^ e.toNat
  else if a == 0 then 0 else (1 / a) ^ (-e).toNat

/-! ### ★★★ `b^e mod m` WITHOUT BUILDING `b^e`

⚠⚠ **THIS IS NOT A NEW SEMANTICS AND NOT AN APPROXIMATION.**  For non-negative integers it is
EQUAL, value for value, to the `(.pow b e)` -> `.mod` path directly below; `natModPow_agrees`
in `--controls` checks that on a grid before anything else runs, because a "fast path" that
disagrees with the slow one is a second implementation of arithmetic and this file already carries
one of those.

★ IT EXISTS BECAUSE `gOnePrime` CANNOT BE MEASURED WITHOUT IT.  Its `requires` carries a Fermat
check `powMod(gpAt(i), pAt(i) - 1, pAt(i)) = 1`, and the file defines
`powMod(b, ex, md) = b^ex % md`, so the shadow was asked to BUILD `gpAt(i) ^ 35596` — a
ten-thousand-digit integer — once per candidate point.  Measured: **234 s of CPU on a single
`--only gOnePrime` run, with no verdict reached.**  An `UNPRICEABLE` that takes half an hour to
print is indistinguishable from a hang, and this harness exists to give answers in minutes. -/

def natModPowGo (m : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0,     _, _, acc => acc
  | (f+1), b, e, acc =>
      if e == 0 then acc
      else natModPowGo m f (b * b % m) (e / 2) (if e % 2 == 1 then acc * b % m else acc)

/-- ⚠ The fuel is `log2 e + 2` — enough for EVERY `e`, since the exponent halves each step.  A
    fixed fuel would silently truncate a large exponent to a plausible wrong residue. -/
def natModPow (b e m : Nat) : Nat :=
  if m ≤ 1 then 0 else natModPowGo m (Nat.log2 e + 2) (b % m) e 1

/-- `cmpHolds` — ⚠ `evalF`'s version compares ℂ DIRECTLY (`=`/`≠`, and `.re` for the orders); it
    does NOT floor.  Only `SProp'.holds`'s `.cmp` arm floors, through `toI`.  Keeping the two apart
    is not pedantry: `.iteCmp` sits inside `resource` lines and a floored comparison there would
    silently choose the wrong branch. -/
def qcmpRaw : CmpOp → Rat → Rat → Bool
  | .eq, x, y => x == y
  | .ne, x, y => x != y
  | .lt, x, y => x < y
  | .le, x, y => x ≤ y
  | .gt, x, y => y < x
  | .ge, x, y => y ≤ x

/-- `CmpOp.rel` — the FLOORED comparison `SProp'.holds` uses. -/
def qcmpFloored (op : CmpOp) (x y : Rat) : Bool :=
  let a := qFloor x
  let b := qFloor y
  match op with
  | .eq => a == b
  | .ne => a != b
  | .lt => a < b
  | .le => a ≤ b
  | .gt => b < a
  | .ge => b ≤ a

/-- ⚠ A quantifier whose bound is enormous is not checkable here; saying so is the point. -/
def quantCap : Nat := 4096

def evalQ (de : DefEnv) : Nat → QCtx → SExpr → Option Rat
  | _, c, .var s        => some (c.look s)
  | _, _, .lit n        => some (n : Rat)
  | f, c, .neg a        => (evalQ de f c a).map (fun x => -x)
  | f, c, .add a b      =>
      match evalQ de f c a, evalQ de f c b with | some x, some y => some (x + y) | _, _ => none
  | f, c, .sub a b      =>
      match evalQ de f c a, evalQ de f c b with | some x, some y => some (x - y) | _, _ => none
  | f, c, .mul a b      =>
      match evalQ de f c a, evalQ de f c b with | some x, some y => some (x * y) | _, _ => none
  -- ★ EXACT division, kept exact.  This is the whole reason the shadow is ℚ.
  | f, c, .div a b      =>
      match evalQ de f c a, evalQ de f c b with | some x, some y => some (x / y) | _, _ => none
  | f, c, .fdiv a b     =>
      match evalQ de f c a, evalQ de f c b with
      | some x, some y =>
          let xi := qFloor x; let yi := qFloor y
          some (if yi = 0 then 0 else ((Int.fdiv xi yi : Int) : Rat))
      | _, _ => none
  -- ★ `b^e % m` takes the MODULAR path when every operand is a non-negative integer, and the
  --   ORIGINAL path otherwise.  ⚠ The guard is the whole safety argument: a rational base, a
  --   negative base, or a negative exponent falls through to `qzpow` exactly as before.
  | f, c, .mod a b      =>
      match evalQ de f c b with
      | none => none
      | some y =>
        let yi := qFloor y
        if yi = 0 then some 0 else
        let slow : Option Rat :=
          (evalQ de f c a).map (fun x => ((Int.emod (qFloor x) yi : Int) : Rat))
        match a with
        | .pow bb ee =>
            match evalQ de f c bb, evalQ de f c ee with
            | some bv, some ev =>
                let bi := qFloor bv; let ei := qFloor ev
                if bv.den == 1 && ev.den == 1 && bi ≥ 0 && ei ≥ 0 && yi > 0 then
                  some ((natModPow bi.toNat ei.toNat yi.toNat : Nat) : Rat)
                else slow
            | _, _ => none
        | _ => slow
  | f, c, .pow a b      =>
      match evalQ de f c a, evalQ de f c b with
      | some x, some y => some (qzpow x (qFloor y))
      | _, _ => none
  | f, c, .shr a b      =>
      match evalQ de f c a, evalQ de f c b with
      | some x, some y => some ((Int.fdiv (qFloor x) (2 ^ qToN y) : Int) : Rat)
      | _, _ => none
  | f, c, .max a b      =>
      match evalQ de f c a, evalQ de f c b with
      | some x, some y => some (if x ≤ y then y else x) | _, _ => none
  | f, c, .min a b      =>
      match evalQ de f c a, evalQ de f c b with
      | some x, some y => some (if x ≤ y then x else y) | _, _ => none
  | f, c, .xor a b      =>
      match evalQ de f c a, evalQ de f c b with
      | some x, some y => some ((Nat.xor (qToN x) (qToN y) : Nat) : Rat)
      | _, _ => none
  | f, c, .sum v bd bo  =>
      match evalQ de f c bd with
      | none => none
      | some bv =>
          let n := qToN bv
          if n > quantCap then none else
          (List.range n).foldl
            (fun acc k => match acc, evalQ de f (c.wv v ((k : Nat) : Rat)) bo with
                          | some x, some y => some (x + y) | _, _ => none) (some 0)
  | f, c, .prod v bd bo =>
      match evalQ de f c bd with
      | none => none
      | some bv =>
          let n := qToN bv
          if n > quantCap then none else
          (List.range n).foldl
            (fun acc k => match acc, evalQ de f (c.wv v ((k : Nat) : Rat)) bo with
                          | some x, some y => some (x * y) | _, _ => none) (some 1)
  | f, c, .isqrt a      => (evalQ de f c a).map (fun x => ((Nat.sqrt (qToN x) : Nat) : Rat))
  | f, c, .ilog2 a      => (evalQ de f c a).map (fun x => ((Nat.log 2 (qToN x) : Nat) : Rat))
  | f, c, .floorE a     => (evalQ de f c a).map (fun x => ((qFloor x : Int) : Rat))
  | f, c, .idx nm i     => (evalQ de f c i).map (fun x => c.lookArr nm (qToN x))
  | f, c, .iteCmp op l r a b =>
      match evalQ de f c l, evalQ de f c r with
      | some lv, some rv => if qcmpRaw op lv rv then evalQ de f c a else evalQ de f c b
      | _, _ => none
  -- ⚠ THE ONLY FUEL-CONSUMING ARM, exactly as in `evalF`: a `define` may be recursive.
  | 0,     _, .app _ _  => none
  | (f+1), c, .app nm args =>
      match de.find? (fun p => p.1 == nm) with
      -- ⚠ `evalF` returns `0` for an undeclared name.  The shadow returns `none` DELIBERATELY:
      --   here that state means "this harness was handed the wrong `DefEnv`", which must be loud.
      | none => none
      | some (_, d) =>
          let ovals := args.map (fun a => evalQ de f c a)
          if ovals.any (fun o => o.isNone) then none
          else
            let vals := ovals.map (fun o => o.getD 0)
            evalQ de f { c with vars := (d.params.zip vals) ++ c.vars } d.body
  -- ⚠ EVERY REMAINING ARM IS ANALYTIC (`sqrt log2 exp sin cos pi omega iota amp appFun`) or is
  --   `bandRead`, which needs a classical-register model this harness does not have.  `none` is
  --   the honest answer and it is reported as `UNPRICEABLE`, never as a number.
  | _, _, _             => none

/-- Kleene conjunction — an undecidable conjunct must not turn a FALSE point into an admissible
    one, and must not turn a TRUE one into a rejection either. -/
def kAnd : Option Bool → Option Bool → Option Bool
  | some false, _ => some false
  | _, some false => some false
  | some true, some true => some true
  | _, _ => none

def kOr : Option Bool → Option Bool → Option Bool
  | some true, _ => some true
  | _, some true => some true
  | some false, some false => some false
  | _, _ => none

def holdsQ (de : DefEnv) : Nat → QCtx → SProp' → Option Bool
  | _, _, .tt          => some true
  | _, _, .ff          => some false
  | f, c, .cmp op l r  =>
      match evalQ de f c l, evalQ de f c r with
      | some x, some y => some (qcmpFloored op x y)
      | _, _ => none
  | f, c, .not p       => (holdsQ de f c p).map (fun b => !b)
  | f, c, .and l r     => kAnd (holdsQ de f c l) (holdsQ de f c r)
  | f, c, .or  l r     => kOr  (holdsQ de f c l) (holdsQ de f c r)
  | f, c, .imp l r     => kOr ((holdsQ de f c l).map (fun b => !b)) (holdsQ de f c r)
  | f, c, .iff l r     =>
      match holdsQ de f c l, holdsQ de f c r with
      | some x, some y => some (x == y) | _, _ => none
  | f, c, .allLt v bd bo =>
      match evalQ de f c bd with
      | none => none
      | some bv =>
          let n := qToN bv
          if n > quantCap then none else
          (List.range n).foldl
            (fun acc k => match acc with
                          | some false => some false          -- short-circuit; these get hot
                          | _ => kAnd acc (holdsQ de f (c.wv v ((k : Nat) : Rat)) bo))
            (some true)
  | f, c, .exLt v bd bo =>
      match evalQ de f c bd with
      | none => none
      | some bv =>
          let n := qToN bv
          if n > quantCap then none else
          (List.range n).foldl
            (fun acc k => match acc with
                          | some true => some true
                          | _ => kOr acc (holdsQ de f (c.wv v ((k : Nat) : Rat)) bo))
            (some false)
  -- ⚠ `∀α .` quantifies an AMPLITUDE FAMILY.  A finite witness cannot decide it.
  | _, _, .allAmp _ _  => none

/-! ## §2 CONJUNCTS — a `requires` is reported PER CONJUNCT, because "requires failed" is not a
    diagnostic.  The rejecting conjunct is what tells you whether the point or the line is wrong. -/

def conjuncts : SProp' → List SProp'
  | .and l r => conjuncts l ++ conjuncts r
  | p        => [p]

/-- Cheap conjuncts first.  A quantified conjunct costs O(bound^depth) and most points are killed
    by an unquantified inequality, so ordering is worth real time in the grid loop. -/
def isQuantified : SProp' → Bool
  | .allLt _ _ _ | .exLt _ _ _ | .allAmp _ _ => true
  | .not p => isQuantified p
  | .and l r | .or l r | .imp l r | .iff l r => isQuantified l || isQuantified r
  | _ => false

def orderedConjuncts (p : SProp') : List SProp' :=
  let cs := conjuncts p
  cs.filter (fun c => !isQuantified c) ++ cs.filter isQuantified

/-- Every name an expression mentions.  ⚠ An OVER-approximation — binders are not subtracted —
    and that is the safe direction here: its only use is deciding which FILE-LEVEL `params` a
    block needs bound, and binding one too many is harmless where binding one too few is the
    `GExpr.eval` reads-an-unbound-name-as-0 defect. -/
partial def sexprVars : SExpr → List String
  | .var s => [s]
  | .lit _ | .pi | .iota => []
  | .neg a | .sqrt a | .log2 a | .exp a | .sin a | .cos a | .isqrt a | .ilog2 a | .floorE a =>
      sexprVars a
  | .add a b | .sub a b | .mul a b | .div a b | .fdiv a b | .mod a b | .pow a b | .shr a b
  | .max a b | .min a b | .xor a b | .omega a b => sexprVars a ++ sexprVars b
  | .sum v bd bo | .prod v bd bo => sexprVars bd ++ (sexprVars bo).filter (· != v)
  | .idx nm i | .amp nm i => nm :: sexprVars i
  | .app _ as => (as.map sexprVars).flatten
  | .appFun _ as x => (as.map sexprVars).flatten ++ sexprVars x
  | .bandRead _ lo hi st => sexprVars lo ++ sexprVars hi ++ sexprVars st
  | .iteCmp _ l r a b => sexprVars l ++ sexprVars r ++ sexprVars a ++ sexprVars b

partial def spropVars : SProp' → List String
  | .tt | .ff => []
  | .cmp _ l r => sexprVars l ++ sexprVars r
  | .not p => spropVars p
  | .and l r | .or l r | .imp l r | .iff l r => spropVars l ++ spropVars r
  | .allLt v bd bo | .exLt v bd bo => sexprVars bd ++ (spropVars bo).filter (· != v)
  | .allAmp _ bo => spropVars bo

/-- ★ Verdict of the whole `requires` at a point, the INDEX of the first conjunct that REFUSED, and
    the INDICES OF EVERY CONJUNCT THAT COULD NOT BE DECIDED.

    ⚠⚠ **THE UNDECIDED INDICES ARE THE WHOLE POINT OF THE `UNPRICEABLE` TAXONOMY.**  "no admissible
    point" conflates three states that need three different responses: the grid missed a reachable
    point (more trials / a pin), the harness cannot represent one (a code change — LIMIT 1 was
    exactly this), or the `requires` is not EVALUABLE here at all (an analytic leaf, `∀α`, a band
    read, or a quantifier bound past `quantCap`).  Only the first is fixed by trying harder, and a
    harness that says `UNPRICEABLE` without saying which sends the reader to try the wrong one. -/
def requiresVerdict (de : DefEnv) (fuel : Nat) (c : QCtx) (cs : List SProp') :
    Option Bool × Option Nat × List Nat :=
  let rec go (i : Nat) (und : List Nat) : List SProp' → Option Bool × Option Nat × List Nat
    | [] => (if und.isEmpty then some true else none, none, und)
    | p :: rest =>
        match holdsQ de fuel c p with
        | some false => (some false, some i, und)
        | some true  => go (i + 1) und rest
        | none       => go (i + 1) (und ++ [i]) rest
  go 0 [] cs

/-! ## §3 THE GRID — a NAME-PRIOR, and then a search that the `requires` arbitrates

⚠ THE PRIOR IS A PRIOR, NOT A CLASSIFICATION.  `a`/`b`/`cin` are wire indices in `cuccaroMAJ` and
`a` is an ADDRESS VALUE in `lookupPP`; `d` is a QROM depth in `unaryQROMSegCoh` and a CONSTANT
ADDEND in `prepConst`.  No naming rule gets both right, so the prior only ORDERS each parameter's
candidate pool and the block's own `requires` is the arbiter. -/

inductive Role where | offs | strd | konst | size
  deriving DecidableEq, Repr

/-- ★ Offsets are laid out in DISJOINT ZONES, `zoneW` apart.  Wire indices do not affect `cost?`
    at all — only `requires` — so the zone may be enormous, and being enormous is what makes every
    `A + width ≤ B` and every `A + st*i ≠ B + st*j` conjunct hold by construction at the FIRST
    candidate point.  Without it a random search essentially never satisfies a disjointness line. -/
def zoneW : Nat := 4096

def containsSub (hay needle : String) : Bool := (hay.splitOn needle).length > 1

def offsetMarks : List String :=
  ["base", "wire", "zone", "off", "idx", "anc", "anz", "rec", "addr", "ctrl"]

def offsetExact : List String :=
  ["cb", "qa", "qb", "qz", "qx", "qc", "qm", "qcat", "a", "b", "cin", "pplow", "pphigh",
   "top", "flag", "mb", "s", "j"]

/-- ⚠ CASE-SENSITIVE on purpose: `N` is a modulus and `n` is a width, and they differ by nothing
    else.  `d` is deliberately NOT here — it is a QROM DEPTH in `unaryQROMSegCoh` and a `2^d` loop
    bound, so drawing `33` for it would build a circuit with eight billion cells. -/
def konstExact : List String := ["N", "Ninv", "cst", "cstInv", "modulus", "p", "P"]

def roleOf (nm : String) : Role :=
  let l := nm.toLower
  if konstExact.contains nm then .konst
  else if l == "st" || containsSub l "stride" then .strd
  else if offsetMarks.any (fun m => containsSub l m) || offsetExact.contains l then .offs
  else .size

/-- Candidate pools, MOST-LIKELY FIRST.  `pool .offs k` is the zone ladder for the `k`-th offset
    parameter — its own zone first, then its neighbours, so a search can still separate two
    offsets the prior happened to give the same role. -/
def pool (r : Role) (k : Nat) : List Nat :=
  match r with
  -- ⚠ 24 ZONES, NOT 8.  `cainxu2026` lays out NINE base parameters, and a modulus of 8 wrapped the
  --   ninth back onto the first — two registers at the same address, and the layout predicate
  --   refused every point for a reason that was the harness's, not the artifact's.
  | .offs  => (List.range 24).map (fun i => ((k + i) % 24) * zoneW)
  | .strd  => [1, 2, 3]
  -- ⚠ BOUNDED BY 6.  Several sizes are EXPONENTS (`2^n`, `2^d`, `2^kL`); a pool reaching 33 would
  --   ask `cost?` to fold a loop of 8·10⁹ cells and the harness would simply never return.
  | .size  => [2, 3, 4, 1, 5, 6, 0]
  | .konst => [3, 5, 7, 9, 11, 15, 1, 2, 4, 21, 33]

/-- The role-flip fallback pool: everything, size-ish first.  Used only after the prior-ordered
    search has failed, and the fact that it was needed is REPORTED. -/
def poolWide (k : Nat) : List Nat :=
  pool .size k ++ pool .strd k ++ pool .konst k ++ pool .offs k

def nextRand (s : Nat) : Nat := (s * 1103515245 + 12345) % 2147483648

/-- A cheap two-argument hash.  ⚠ Two rounds, NOT an `n`-fold iteration: an earlier draft iterated
    `nextRand` `t*31 + i*7` times, which is thousands of multiplications per parameter per trial
    and turns a 400-trial search into a minute. -/
def hash2 (a b : Nat) : Nat := nextRand (nextRand (a * 2654435761 + b * 40503 + 7))

/-! ## §4 THE CIRCUIT SIDE -/

def fuelLadder : List Nat := [24, 48, 96, 160, 240]

inductive PriceResult where
  | ok      (fuel : Nat) (c : Cost)
  | ungroun                                   -- no fuel in the ladder peeled every `.call`
  | refused (fuel : Nat)                      -- GROUND, but `cost?` still `none`
  | unstable (f1 f2 : Nat)                    -- the tally moved when fuel grew
  | freeName (fuel : Nat) (names : List String)

/-- ★ Price the elaborate, and DISTINGUISH THE FOUR WAYS IT CAN FAIL.

    ⚠ `Circ.cost?` is `none` on any surviving `.call`, so a `none` at low fuel is a FUEL problem and
    reporting it as a divergence would be a fabricated finding — the two must never print the same.

    ⚠⚠ AND `costN?`'s `.ite` arm decides its predicate with `GExpr.eval`, and every loop bound is
    an `eval` too — where an UNBOUND name reads as `0`, silently, producing a PLAUSIBLE wrong
    number.  So the elaborate's OWN `Circ.freeVars` is checked against the environment: this is an
    exact test, not the heuristic "does the answer move if I supply the environment", which cannot
    see a name whose true value happens to be 0.

    ⚠⚠⚠ **AND `Circ.hasCall = false` IS NOT A SUFFICIENT GROUNDNESS TEST — MEASURED HERE, NOT
    ASSUMED.**  `qclaCtrlInPlace(4, 2, …)` elaborates CALL-FREE at fuel 24 and still carries a free
    loop variable `r`; at fuel 48 it is clean.  So an intermediate fuel can peel every `.call` while
    leaving a name un-substituted, and `Circ.cost?` would then price that name as `0` — a plausible
    wrong number from a circuit that passes every `hasCall` guard in the tree.  The ladder therefore
    climbs past a call-free-but-free-named elaborate instead of pricing it. -/
def priceAt (genv : GadgetEnv) (aenv : ArrEnv) (env : VarEnv) (subject : Circ) :
    List Nat → PriceResult
  | [] => .ungroun
  | f :: rest =>
      let el := elabAt genv aenv f env subject
      if el.hasCall then priceAt genv aenv env subject rest
      else
        let free := (el.freeVars (env.map (·.1))).eraseDups
        if !free.isEmpty then
          -- ⚠ KEEP CLIMBING.  This is a FUEL state, not a defect in the artifact — reporting it as
          --   `UNPRICEABLE` at the first rung would have called two PROVED columns unmeasurable.
          (match priceAt genv aenv env subject rest with
           | .ungroun => .freeName f free
           | r => r)
        else
        match Circ.cost? env aenv el with
        | none => .refused f
        | some c =>
            let el2 := elabAt genv aenv (f + 16) env subject
            match Circ.cost? env aenv el2 with
            | none => .unstable f (f + 16)
            | some c2 => if c2 == c then .ok f c else .unstable f (f + 16)

def fiveKeys : List (ResKey × String) :=
  [(.toffoli, "toffoli"), (.t, "t"), (.clifford, "clifford"), (.rot, "rot"), (.meas, "meas")]

def costKey : Cost → ResKey → Int
  | cst, .toffoli  => (cst.toff : Int)
  | cst, .t        => (cst.t : Int)
  | cst, .clifford => (cst.cliff : Int)
  | cst, .rot      => (cst.rot : Int)
  | cst, .meas     => (cst.meas : Int)
  | _,   _         => 0

/-! ## §5 ONE BLOCK, MEASURED -/

structure Point where
  /-- parameter name ↦ value, in the gadget's declaration order -/
  vals    : List (String × Nat)
  /-- the block's own `∀`-prefix binders, at the values the search chose -/
  binders : List (String × Nat)
  /-- was this found by the prior-ordered search, or only by the role-flip fallback? -/
  wide    : Bool
  /-- ⚠ CONJUNCT INDICES THAT WERE **NOT ENFORCED** at this point because they are undecidable in
      ℚ.  Empty unless `--relax-undecidable` was passed.  Never empty and silent: every consumer
      of a `Point` prints these, because a verdict at a point whose `requires` was only partly
      checked is a WEAKER statement and must not read like the strict one. -/
  skipped : List Nat := []
  deriving Inhabited

/-- per-key outcome at one point: `none` = the spec side could not be evaluated in ℚ. -/
structure KeyRow where
  key   : String
  spec  : Option Int
  circ  : Int
  deriving Inhabited

structure PointRow where
  pt   : Point
  fuel : Nat
  rows : List KeyRow
  deriving Inhabited

def showPoint (p : Point) : String :=
  String.intercalate " " ((p.vals.map (fun q => s!"{q.1}={q.2}"))
    ++ (p.binders.map (fun q => s!"∀{q.1}={q.2}")))

/-! ### ★★★★ THE ARRAY WITNESSES — AND THE TWO WAYS A TABLE LIES

The array witnesses are DELIBERATELY NOT EQUAL to each other: two tables that agree cannot reveal a
`resource` line that reads the wrong one.

★ `--table zero` (formerly `--zerotables`) is a CONTROL, not a default.  Several columns are welded
against `fun _ => 0`, and a `resource` line can be right at the all-zero table and wrong at a real
one — so when a gap appears, re-running with `--table zero` says whether the gap is about the TABLE
or about the CIRCUIT.

⚠⚠ **LIMIT 2, MEASURED AND FIXED HERE — A SHORT-PERIOD TABLE HIDES A STRUCTURAL OFFSET AND THE
`AGREES` LOOKS EXACTLY THE SAME.**  The default table is `(7j + 3 + 5k) % 8`, of PERIOD 8.  Every
window `cxTable` sums in `gUnloop3` is `2^(2·w3)` CONSECUTIVE rows — at `w3 = 2` that is 16 rows,
i.e. TWO WHOLE PERIODS — so *any two such windows have equal sums*, and the `+ WB` offset that
distinguishes `gUnloop3HalfB`'s cube block from `HalfA`'s is invisible.  An agent shipped a control
asserting the two blocks differ and `decide` proved it FALSE.  ★ THE POINT IS NOT THAT THE DEFAULT
TABLE IS BAD — it is that in that configuration an `AGREES` carries NO INFORMATION about
table-dependence, and the harness said nothing.  So two things are added:
  * `--table coarse` = `(j / 64 + 5k) % 8`, MEASURED PERIOD 512, which separates them; and
  * a WARNING, printed whenever a summed window width is a whole multiple of the ACTIVE table's
    period — `sumWindowWarnings` below.  A silent blind spot in a checker is the defect class this
    campaign exists to catch.

⚠⚠ **LIMIT 1, FIXED HERE — `--pin` COULD NOT SEED AN ARRAY.**  `--pin` parses into
`List (String × Nat)`: SCALARS ONLY.  `gOnePrime`'s `requires` says `Pmod[i] = pAt(i)` with `pAt` a
FIVE-DIGIT PRIME, while every default table entry lies in `[0, 8)` — so no pin, of any value, could
make that conjunct true, and the block reported `12000 tried / 12000 DISCARDED`.  ⚠ That was first
written up as a *search* limit; it was a HARNESS limit.  `--arr` is the fix. -/

inductive TableKind where | fine | coarse | zero
  deriving DecidableEq, Repr, Inhabited

def TableKind.tag : TableKind → String
  | .fine => "fine" | .coarse => "coarse" | .zero => "zero"

def TableKind.formula : TableKind → String
  | .fine => "(7j + 3 + 5k) % 8" | .coarse => "(j/64 + 5k) % 8" | .zero => "0"

/-- `k` is the array's column index, so no two arrays of a file carry the same table. -/
def tableFn : TableKind → Nat → Nat → Nat
  | .fine,   k, j => (7 * j + 3 + 5 * k) % 8
  | .coarse, k, j => (j / 64 + 5 * k) % 8
  | .zero,   _, _ => 0

/-- ★ THE PERIOD IS **MEASURED**, NEVER DECLARED.  A declared period is one more number that can
    drift away from the function beside it, and the whole point of the warning is that it fires on
    the table that is ACTUALLY loaded — including one supplied by `--arr`, whose period nobody
    wrote down.  ⚠ This is a measurement over a finite probe window and says so: `none` means "no
    period ≤ `periodCap` over the probe", not "aperiodic". -/
def periodCap : Nat := 1024
/-- ⚠ STRICTLY GREATER THAN `periodCap`, so that even the largest accepted candidate is checked
    over `periodProbe - periodCap = 3072` rows — three full periods — rather than zero. -/
def periodProbe : Nat := 4096

/-- ⚠⚠⚠ **THE PROBE WINDOW IS FIXED, NOT SCALED TO THE CANDIDATE — AND GETTING THAT WRONG MADE
    THE WARNING FIRE ON EVERYTHING.**

    The first version probed candidate `p` over `min (4*p) 1024` rows, reasoning that four periods'
    worth is enough evidence.  It is not, and `--table coarse` is the counterexample that was
    sitting in the flag's own documentation: `(j / 64 + 5k) % 8` is CONSTANT on `[0, 64)`, so
    candidate `p = 1` was tested on rows 0,1,2,3 — all equal — and **accepted.  The table whose
    whole purpose is a period of 512 was reported as period 1.**

    ★ The consequence was not a cosmetic misprint.  Period 1 divides EVERY window, so
    `sumWindowWarnings` fired on every summed window in the file under `--table coarse` — the exact
    flag the warning tells you to switch to.  Between this and the fuel bug in `collectSums`, the
    table-blindness check was silent where it should have spoken and deafening where it should have
    been silent: it had never once given a correct answer.

    ⚠ You cannot decide "is `p` a period?" from `4p` samples of a function whose structure lives at
    a larger scale.  Every candidate is now checked over the SAME full window. -/
def measuredPeriod (f : Nat → Nat) : Option Nat :=
  (List.range periodCap).findSome? (fun i =>
    let p := i + 1
    if (List.range (periodProbe - p)).all (fun j => f j == f (j + p)) then some p else none)

/-- ⚠ An `--arr` generator is `evalQ`'d, which is not free; a table read inside `Circ.cost?`'s loop
    folding would pay for it once per cell.  Memoised over the probe window. -/
def memoTable (n : Nat) (f : Nat → Nat) : Nat → Nat :=
  let a : Array Nat := (Array.range n).map f
  fun j => if j < a.size then a[j]! else f j

/-- What `--arr NAME=…` can bind.  ★ `gen` is the one that matters: `--arr Pmod=pAt` binds the
    array to the FILE'S OWN `define`, so `Pmod[i] = pAt(i)` becomes true BY CONSTRUCTION rather
    than by a search that cannot reach a five-digit value. -/
inductive ArrSpec where
  | gen  (defName : String) (off : Int)     -- `pAt`, `pAt-1`, `pAt+3`
  | lits (vs : List Nat)                    -- `35597,44071,…`, read CYCLICALLY
  deriving Repr, Inhabited

def ArrSpec.render : ArrSpec → String
  | .gen d o => if o == 0 then s!"{d}(j)" else if o < 0 then s!"{d}(j) - {-o}" else s!"{d}(j) + {o}"
  | .lits vs => s!"cycle{vs}"

/-- `Pmod=pAt`, `Pm1=pAt-1`, `Pmod=35597,44071,46103`. -/
def parseArrSpec (s : String) : Option (String × ArrSpec) :=
  match s.splitOn "=" with
  | [nm, rhs] =>
      if rhs == "" then none
      else if (rhs.splitOn ",").all (fun t => t != "" && (t.toNat?).isSome) then
        some (nm, .lits ((rhs.splitOn ",").filterMap (·.toNat?)))
      else
        -- `<define>` with an optional `±k` suffix
        match rhs.splitOn "-" with
        | [d, k] => (k.toNat?).map (fun n => (nm, .gen d (-(n : Int))))
        | _ =>
          match rhs.splitOn "+" with
          | [d, k] => (k.toNat?).map (fun n => (nm, .gen d (n : Int)))
          | _ => some (nm, .gen rhs 0)
  | _ => none

structure TableInfo where
  name   : String
  fn     : Nat → Nat
  period : Option Nat
  src    : String

/-- ⚠ AN `--arr` THAT NAMES NOTHING MUST BE LOUD.  A generator that is missing, arity-wrong, or
    unevaluable in ℚ would otherwise fall back to `0` and the block would be measured against an
    all-zero array while printing that it had been seeded — the "green and dead" signal again. -/
def buildTables (de : DefEnv) (kind : TableKind) (ovr : List (String × ArrSpec))
    (names : List String) : Except String (List TableInfo) := do
  let mut out : List TableInfo := []
  for (nm, k) in names.zipIdx do
    match ovr.find? (fun p => p.1 == nm) with
    | none =>
        let f := tableFn kind k
        out := out ++ [{ name := nm, fn := f, period := measuredPeriod f
                       , src := s!"default `--table {kind.tag}` = {kind.formula}" }]
    | some (_, .lits vs) =>
        if vs.isEmpty then throw s!"--arr {nm}: empty value list"
        let a := vs.toArray
        let f := fun (j : Nat) => a[j % a.size]!
        out := out ++ [{ name := nm, fn := f, period := measuredPeriod f
                       , src := s!"--arr {nm}={ArrSpec.render (.lits vs)}" }]
    | some (_, .gen d off) =>
        match de.find? (fun p => p.1 == d) with
        | none => throw s!"--arr {nm}={d}: the file declares no `define {d}` — nothing was seeded"
        | some (_, dd) =>
            if dd.params.length != 1 then
              throw s!"--arr {nm}={d}: `define {d}` takes {dd.params.length} parameter(s); an \
array generator must take exactly ONE (the index)"
            let raw := fun (j : Nat) =>
              match evalQ de 48 {} (.app d [.lit j]) with
              | none => 0
              | some q => (qFloor q + off).toNat
            -- ⚠ ANTI-VACUITY: `evalQ` returning `none` reads as `0` above, so the generator is
            --   PROBED before it is trusted.  Silently seeding an array with zeros is exactly the
            --   failure this flag exists to remove.
            let bad := (List.range 32).filter (fun j =>
              (evalQ de 48 {} (.app d [.lit j])).isNone)
            if !bad.isEmpty then
              throw s!"--arr {nm}={d}: `{d}(j)` is NOT EVALUABLE in ℚ at j ∈ {bad.take 4} — it \
reaches an analytic leaf; seeding would have written 0 and said nothing"
            let neg := (List.range 32).filter (fun j =>
              match evalQ de 48 {} (.app d [.lit j]) with
              | some q => qFloor q + off < 0
              | none   => false)
            if !neg.isEmpty then
              throw s!"--arr {nm}={d}{off}: NEGATIVE at j ∈ {neg.take 4}; an `ArrEnv` is ℕ-valued \
and the clamp would be silent"
            let f := memoTable periodProbe raw
            out := out ++ [{ name := nm, fn := f, period := measuredPeriod f
                           , src := s!"--arr {nm}={ArrSpec.render (.gen d off)}" }]
  -- ⚠ AND AN `--arr` NAMING AN ARRAY THE FILE DOES NOT DECLARE IS A TYPO, NOT A NO-OP.
  let unknown := ovr.filter (fun p => !names.contains p.1)
  if !unknown.isEmpty then
    throw s!"--arr named array(s) {unknown.map (·.1)} that this `.prog` does not declare; \
it declares {names}"
  return out

def aenvOf (ts : List TableInfo) : ArrEnv := ts.map (fun t => (t.name, t.fn))

def arrsOf (ts : List TableInfo) : List (String × (Nat → Rat)) :=
  ts.map (fun t => (t.name, fun j => ((t.fn j : Nat) : Rat)))

/-- Build the ℚ context for a point: the unit's own parameters, `dim`, and the block's binders. -/
def ctxOfPoint (arrs : List (String × (Nat → Rat))) (dim : Nat) (p : Point) : QCtx :=
  { vars := (p.binders.map (fun q => (q.1, ((q.2 : Nat) : Rat))))
              ++ (p.vals.map (fun q => (q.1, ((q.2 : Nat) : Rat))))
              ++ [("dim", ((dim : Nat) : Rat))]
  , arrs := arrs }

/-! ### The rejecting conjunct, in the corpus's own notation

⚠ "conjunct #5 refused 5480 points" sends the reader counting `∧`s down a twenty-line `requires`.
The conjunct itself says which equation is unsatisfiable, and derived `Repr` prints
`SProp'.cmp (CmpOp.lt) (SExpr.lit 2) (SExpr.var "pieceLen")` for `2 < pieceLen` — technically the
parse, practically unreadable.  ★ This renders the PARSED node, so it cannot drift from what was
actually evaluated; it is a printer, not a second reading. -/

def ppCmp : CmpOp → String
  | .eq => "=" | .ne => "≠" | .lt => "<" | .le => "≤" | .gt => ">" | .ge => "≥"

partial def ppS : SExpr → String
  | .var s => s
  | .lit n => toString n
  | .neg a => s!"-{ppS a}"
  | .add a b => s!"({ppS a} + {ppS b})"
  | .sub a b => s!"({ppS a} - {ppS b})"
  | .mul a b => s!"({ppS a}*{ppS b})"
  | .div a b => s!"({ppS a}/{ppS b})"
  | .fdiv a b => s!"({ppS a}//{ppS b})"
  | .mod a b => s!"({ppS a}%{ppS b})"
  | .pow a b => s!"{ppS a}^{ppS b}"
  | .shr a b => s!"({ppS a} >> {ppS b})"
  | .max a b => s!"max({ppS a}, {ppS b})"
  | .min a b => s!"min({ppS a}, {ppS b})"
  | .xor a b => s!"({ppS a} ⊕ {ppS b})"
  | .sum v bd bo => s!"Σ {v} < {ppS bd} . {ppS bo}"
  | .prod v bd bo => s!"Π {v} < {ppS bd} . {ppS bo}"
  | .sqrt a => s!"sqrt({ppS a})"   | .log2 a => s!"log2({ppS a})"
  | .exp a => s!"exp({ppS a})"     | .sin a => s!"sin({ppS a})"
  | .cos a => s!"cos({ppS a})"     | .pi => "pi"   | .iota => "ι"
  | .isqrt a => s!"isqrt({ppS a})" | .ilog2 a => s!"ilog2({ppS a})"
  | .floorE a => s!"floor({ppS a})"
  | .omega k n => s!"ω({ppS k}, {ppS n})"
  | .idx nm i => s!"{nm}[{ppS i}]"
  | .amp nm i => s!"{nm}({ppS i})"
  | .app f as => s!"{f}({String.intercalate ", " (as.map ppS)})"
  | .appFun f as x => s!"{f}({String.intercalate ", " (as.map ppS)})({ppS x})"
  | .bandRead sp lo hi st =>
      s!"{if sp == Space.q then "q" else "c"}[{ppS lo}, {ppS hi} : {ppS st})"
  | .iteCmp op l r a b => s!"(if {ppS l} {ppCmp op} {ppS r} then {ppS a} else {ppS b})"

partial def ppP : SProp' → String
  | .tt => "true" | .ff => "false"
  | .cmp op l r => s!"{ppS l} {ppCmp op} {ppS r}"
  | .not p => s!"¬({ppP p})"
  | .and l r => s!"({ppP l} ∧ {ppP r})"
  | .or l r => s!"({ppP l} ∨ {ppP r})"
  | .imp l r => s!"({ppP l} → {ppP r})"
  | .iff l r => s!"({ppP l} ↔ {ppP r})"
  | .allLt v bd bo => s!"∀ {v} < {ppS bd} . {ppP bo}"
  | .exLt v bd bo => s!"∃ {v} < {ppS bd} . {ppP bo}"
  | .allAmp a bo => s!"∀{a} . {ppP bo}"

def showConjunct (p : SProp') : String := ppP p

/-! ### ★★★★ **THE TABLE-PERIOD BLIND SPOT — DETECTED, NOT ASSUMED AWAY**

⚠⚠ MEASURED: `cxTable(a, W, tOff) = Σ s < 2^a . popCountBelow(W, Tanf[tOff + s])` sums `2^a`
CONSECUTIVE rows starting at `tOff`.  If `2^a` is a whole multiple of the table's period then
**every window of that width has the same sum**, whatever `tOff` is — so a `resource` line that
reads the WRONG `tOff` is indistinguishable from one that reads the right one, and `AGREES` is
consistent with a structurally wrong offset.  That is precisely the state `gUnloop3` sits in at
`w3 = 2` under the default table: window `2^(2·w3) = 16`, period `8`.  An agent shipped a control
asserting `gUnloop3HalfA`'s and `HalfB`'s cube blocks differ; `decide` proved it FALSE.

★ SO THE HARNESS SAYS SO.  This walks the `resource` expressions — THROUGH the `define`s, since
`cxTable` sits three levels inside `cliffU3` — finds every `Σ` whose body indexes an array at an
index that MOVES WITH THE BINDER, evaluates the bound at the admissible point, and compares it
against the ACTIVE table's MEASURED period.  ⚠ It is a warning, never a verdict: a table-blind
`AGREES` is not a wrong `resource` line, it is an `AGREES` that carries no information about the
offset — and the fix is `--table coarse`, not an edit to the artifact. -/

/-- Arrays this expression reads at an index that moves with one of the TAINTED names.  ⚠ The taint
    is propagated THROUGH `define` calls (`cliffU3 → cliffU3Step → cliffLk → cxTable`): an
    argument that mentions a tainted name taints the corresponding formal.  Without that the walk
    stops at the first `.app` and sees nothing. -/
partial def hitsArrays (de : DefEnv) (fuel : Nat) (tn : List String) : SExpr → List String
  | .idx nm i =>
      (if (sexprVars i).any (fun x => tn.contains x) then [nm] else [])
        ++ hitsArrays de fuel tn i
  | .amp _ i => hitsArrays de fuel tn i
  | .var _ | .lit _ | .pi | .iota => []
  | .neg a | .sqrt a | .log2 a | .exp a | .sin a | .cos a | .isqrt a | .ilog2 a | .floorE a =>
      hitsArrays de fuel tn a
  | .add a b | .sub a b | .mul a b | .div a b | .fdiv a b | .mod a b | .pow a b | .shr a b
  | .max a b | .min a b | .xor a b | .omega a b =>
      hitsArrays de fuel tn a ++ hitsArrays de fuel tn b
  | .sum v bd bo | .prod v bd bo =>
      hitsArrays de fuel tn bd ++ hitsArrays de fuel (tn.filter (· != v)) bo
  | .iteCmp _ l r a b =>
      hitsArrays de fuel tn l ++ hitsArrays de fuel tn r
        ++ hitsArrays de fuel tn a ++ hitsArrays de fuel tn b
  | .bandRead _ lo hi st =>
      hitsArrays de fuel tn lo ++ hitsArrays de fuel tn hi ++ hitsArrays de fuel tn st
  | .appFun _ as x => (as.map (hitsArrays de fuel tn)).flatten ++ hitsArrays de fuel tn x
  | .app nm as =>
      let here := (as.map (hitsArrays de fuel tn)).flatten
      if fuel == 0 then here
      else match de.find? (fun p => p.1 == nm) with
        | none => here
        | some (_, d) =>
            let tn' := (d.params.zip as).filterMap (fun q =>
              if (sexprVars q.2).any (fun x => tn.contains x) then some q.1 else none)
            if tn'.isEmpty then here else here ++ hitsArrays de (fuel - 1) tn' d.body

/-- `(array, window width)` for every summed window in `e`, at the point `c`.

    ⚠⚠⚠ **THE FUEL IS SPENT ONLY ON `define` EXPANSION — AND GETTING THAT WRONG SILENTLY DISARMED
    THE WHOLE WARNING.**  The first version of this walk decremented on EVERY arm, structural ones
    included.  `spec gUnloop3`'s clifford key is `cliffU3(…)`, whose body is an eleven-term `+`
    chain, and each `.add` ate a unit; the walk ran dry inside `cliffU3Step`'s own ten-term chain
    and NEVER REACHED `cxTable`, the only `Σ` over `Tanf` in the file.  So on the block LIMIT 2 is
    entirely about — a `2^(2*w3) = 16`-row window over a period-8 table — `sumWindowWarnings`
    returned `[]` and the report printed a clean `AGREES` with no warning at all.

    ★ A WARNING THAT CANNOT FIRE IS WORSE THAN NO WARNING, because it is READ AS EVIDENCE OF
    ABSENCE.  Fuel bounds RECURSIVE DEFINE EXPANSION and nothing else — exactly as in `evalQ`,
    whose only fuel-consuming arm is `.app`.  Structural arms recurse on strict subterms of a
    finite `SExpr` and need no bound. -/
partial def collectSums (de : DefEnv) (fuel : Nat) (c : QCtx) : SExpr → List (String × Nat)
  | .sum v bd bo =>
      let here := match evalQ de 48 c bd with
                  | some q => (hitsArrays de 12 [v] bo).eraseDups.map (fun nm => (nm, qToN q))
                  | none   => []
      here ++ collectSums de fuel c bd ++ collectSums de fuel (c.wv v 0) bo
  | .prod v bd bo =>
      collectSums de fuel c bd ++ collectSums de fuel (c.wv v 0) bo
  | .var _ | .lit _ | .pi | .iota => []
  | .neg a | .sqrt a | .log2 a | .exp a | .sin a | .cos a | .isqrt a | .ilog2 a | .floorE a =>
      collectSums de fuel c a
  | .add a b | .sub a b | .mul a b | .div a b | .fdiv a b | .mod a b | .pow a b | .shr a b
  | .max a b | .min a b | .xor a b | .omega a b =>
      collectSums de fuel c a ++ collectSums de fuel c b
  | .idx _ i | .amp _ i => collectSums de fuel c i
  | .iteCmp _ l r a b =>
      collectSums de fuel c l ++ collectSums de fuel c r
        ++ collectSums de fuel c a ++ collectSums de fuel c b
  | .bandRead _ lo hi st =>
      collectSums de fuel c lo ++ collectSums de fuel c hi ++ collectSums de fuel c st
  | .appFun _ as x =>
      (as.map (collectSums de fuel c)).flatten ++ collectSums de fuel c x
  -- ⚠ THE ONLY FUEL-CONSUMING ARM.  A `define` may be recursive; nothing else here can diverge.
  | .app nm as =>
      if fuel == 0 then [] else
      let here := (as.map (collectSums de fuel c)).flatten
      match de.find? (fun p => p.1 == nm) with
      | none => here
      | some (_, d) =>
          let ovals := as.map (fun a => evalQ de 48 c a)
          if ovals.any (fun o => o.isNone) then here
          else
            let vals := ovals.map (fun o => o.getD 0)
            here ++ collectSums de (fuel-1) { c with vars := (d.params.zip vals) ++ c.vars } d.body

/-- ★ THE WARNING ITSELF.  Fires when a summed window is a whole multiple of the active table's
    MEASURED period — the configuration in which an `AGREES` carries no information about which
    window the line reads. -/
def sumWindowWarnings (de : DefEnv) (ts : List TableInfo) (b : SpecBlock) (c : QCtx) :
    List String :=
  let ws := ((b.resource.map (fun r => collectSums de 14 c r.2)).flatten).eraseDups
  ws.filterMap (fun w =>
    match ts.find? (fun t => t.name == w.1) with
    | none   => none
    | some t =>
      match t.period with
      | none   => none
      | some p =>
          if w.2 > 0 && w.2 % p == 0 then
            some s!"⚠ TABLE-BLIND: the `resource` side sums `{w.1}` over a window of {w.2} \
CONSECUTIVE rows, and `{w.1}` has MEASURED PERIOD {p} ({t.src}). {w.2} is a whole multiple of \
{p}, so EVERY window of that width has the SAME sum — a `resource` line reading the WRONG offset \
into `{w.1}` is INDISTINGUISHABLE here, and this verdict says nothing about table-dependence. \
Re-run with `--table coarse`."
          else none)

/-- Values pinned on the command line (`--pin N=9,ehD=6`).  ★ THE HOOK FOR A BLOCK NO SEARCH CAN
    REACH: a whole-program `requires` with `ehRootEq`/`cxLayout` predicates over 26 parameters is a
    constraint system, and a lane that knows the paper's configuration can hand it over.  ⚠ A pin
    does NOT bypass the filter — the pinned point is still checked against the whole `requires`, and
    a pin that makes it false is reported as a rejection like any other. -/
abbrev Pins := List (String × Nat)

/-! ### ★★★ THE ZONE ORDER IS READ OFF THE `requires`, NOT OFF THE DECLARATION LINE

⚠⚠ **MEASURED, AFTER A DECLARATION-ORDER LAYOUT REFUSED 18 000 POINTS IN A ROW.**  `cainxu2026`
declares `params … pBase, wBase, accBase, addBase … addrZone, ancZone, expWire, recBase …` but its
`cxLayout` predicate demands

    pBase < wBase < ancZone < addrZone < accBase < addBase < expWire < recBase < ctrlWire

— `ancZone` before `addrZone`, and both before `accBase`.  Numbering the zones by DECLARATION order
therefore violated the layout at two edges, and no amount of random perturbation recovers a nine-way
ordering (9! = 362 880).  ★ So the order is DERIVED: every conjunct `A + … ≤ B` whose two sides
mention exactly one offset parameter each is an EDGE, and the zones are assigned along the longest
path.  A cycle or a missing edge degrades to declaration order, which is what every gadget in the
three papers already satisfies. -/

def offsetEdges (params : List String) (cs : List SProp') : List (String × String) :=
  cs.filterMap (fun c =>
    match c with
    | .cmp .le l r | .cmp .lt l r =>
        let pick := fun (e : SExpr) =>
          ((sexprVars e).eraseDups).filter (fun v => params.contains v && roleOf v == Role.offs)
        (match pick l, pick r with
         | [x], [y] => if x != y then some (x, y) else none
         | _, _ => none)
    | _ => none)

/-- Longest-path relaxation; `n` rounds settle any acyclic graph on `n` nodes. -/
def relaxRanks (edges : List (String × String)) : Nat → List (String × Nat) → List (String × Nat)
  | 0, r => r
  | (n+1), r =>
      let r' := edges.foldl (fun (acc : List (String × Nat)) e =>
        let rx := ((acc.find? (fun p => p.1 == e.1)).map (·.2)).getD 0
        let ry := ((acc.find? (fun p => p.1 == e.2)).map (·.2)).getD 0
        if ry ≤ rx then acc.map (fun p => if p.1 == e.2 then (p.1, rx + 1) else p) else acc) r
      relaxRanks edges n r'

/-- name ↦ zone slot, distinct for every offset parameter. -/
def zoneSlots (params : List String) (cs : List SProp') : List (String × Nat) :=
  let offs := params.filter (fun p => roleOf p == Role.offs)
  let ranks := relaxRanks (offsetEdges params cs) offs.length (offs.map (fun o => (o, 0)))
  -- ⚠ TIE-BROKEN BY DECLARATION INDEX, so two unordered offsets still get DIFFERENT zones — a
  --   shared zone is two registers at one address and every disjointness conjunct refuses.
  let keyed := offs.zipIdx.map (fun q =>
    (q.1, (((ranks.find? (fun p => p.1 == q.1)).map (·.2)).getD 0, q.2)))
  let sorted := (keyed.toArray.qsort (fun a b =>
    a.2.1 < b.2.1 || (a.2.1 == b.2.1 && a.2.2 < b.2.2))).toList
  sorted.zipIdx.map (fun q => (q.1.1, q.2))

/-- Choose the parameter values at trial `t`, with `primary` pinned to `pv` when it is named. -/
def samplePoint (zs : List (String × Nat)) (params : List String) (primary : Option String)
    (pv : Nat) (t : Nat) (wide : Bool) : List (String × Nat) :=
  let roles := params.map roleOf
  let offIdx : List Nat := params.map (fun p => ((zs.find? (fun q => q.1 == p)).map (·.2)).getD 0)
  (params.zipIdx.map (fun (q : String × Nat) =>
    let nm := q.1
    let i  := q.2
    let r  := roles.getD i Role.size
    let k  := offIdx.getD i 0
    let pl := if wide then poolWide k else pool r k
    if primary == some nm then (nm, pv)
    else if t == 0 then (nm, pl.headD 2)
    else
      -- ⚠ trial 0 IS the zone layout; later trials perturb it.  Early trials perturb FEW
      --   parameters, because a `requires` is usually one conjunct away from being satisfied.
      let seed := hash2 t i
      let keepDefault := (seed / 64) % 4 != 0 && t < 64
      if keepDefault then (nm, pl.headD 2)
      else (nm, pl.getD (seed % pl.length) 2)))

/-- Binder values: `0` first (it satisfies almost every corpus `requires`), then small. -/
def sampleBinders (bs : List (String × Option SExpr)) (t : Nat) : List (String × Nat) :=
  bs.zipIdx.map (fun q =>
    if t == 0 then (q.1.1, 0)
    else
      (q.1.1, (hash2 (t + 991) q.2) % 4))

/-- ⚠ A BINDER BOUND IS PART OF ADMISSIBILITY.  `∀ u < 2^n .` is not decoration: `underBinders`
    only quantifies `u` BELOW the bound, so a point with `u ≥ 2^n` is outside the block's claim
    exactly as a point failing `requires` is. -/
def bindersInRange (de : DefEnv) (fuel : Nat) (c : QCtx) (bs : List (String × Option SExpr))
    (vals : List (String × Nat)) : Option Bool :=
  bs.foldl (fun acc b =>
    match b.2 with
    | none    => acc                       -- `∀α .` — no numeric bound to check
    | some bd =>
        match evalQ de fuel c bd with
        | none    => kAnd acc none
        | some bv =>
            let v := ((vals.find? (fun q => q.1 == b.1)).map (·.2)).getD 0
            kAnd acc (some ((v : Int) < qFloor bv))) (some true)

/-! ## §6 THE SEARCH -/

structure Search where
  found     : List Point
  tried     : Nat
  rejected  : Nat
  undecided : Nat
  /-- how often each conjunct index was the FIRST to refuse -/
  hist      : List (Nat × Nat)
  /-- how often each conjunct index was UNDECIDABLE — the (a)/(c) discriminator -/
  uhist     : List (Nat × Nat)

def bumpHist (h : List (Nat × Nat)) (i : Nat) : List (Nat × Nat) :=
  if h.any (fun p => p.1 == i) then h.map (fun p => if p.1 == i then (p.1, p.2 + 1) else p)
  else h ++ [(i, 1)]

def bumpAll (h : List (Nat × Nat)) (is : List Nat) : List (Nat × Nat) :=
  is.foldl bumpHist h

/-! ### ★★★ SOLVE, DO NOT GUESS

⚠⚠ A WHOLE-PROGRAM `requires` IS A SYSTEM OF EQUATIONS, NOT A BOX OF INDEPENDENT RANGES.
`CainXu2026`'s program block writes

    tSize = 2^W  ∧  numWinMul = ceilDiv(pieceCount(bits,gSep)*pieceLen, wMul)
    ∧ recSlots = measLaChain(wExp,wMul,W,numMults,numWinMul) + numMults*wExp + regWidth(…)
    ∧ nA = ehL + ehM  ∧  numMults*wExp − nA = ehL

`recSlots` is a five-argument `define` of four other parameters.  No grid, of any size, guesses it.
But every one of those conjuncts has the shape `x = e` with `x` a parameter that does not occur in
`e` — so `x` is DETERMINED, and the harness computes it instead of sampling it.  ★ This is not a
weakening of the `requires` filter: the solved point is then checked against the WHOLE `requires`
exactly like any other, and a bad solve is simply rejected. -/

/-- One pass: rewrite every parameter a conjunct `x = e` determines. -/
def solvePass (de : DefEnv) (arrs : List (String × (Nat → Rat))) (dim : Nat)
    (params : List String) (cs : List SProp') (binders : List (String × Nat))
    (vals : List (String × Nat)) : List (String × Nat) :=
  cs.foldl (fun acc c =>
    match c with
    | .cmp .eq l r =>
        let try1 : Option (String × SExpr) :=
          match l with
          | .var x => if params.contains x && !(sexprVars r).contains x then some (x, r) else none
          | _ => none
        let try2 : Option (String × SExpr) :=
          match r with
          | .var x => if params.contains x && !(sexprVars l).contains x then some (x, l) else none
          | _ => none
        (match (try1.orElse (fun _ => try2)) with
         | none => acc
         | some (x, e) =>
             let ctx := ctxOfPoint arrs dim { vals := acc, binders := binders, wide := false }
             match evalQ de 48 ctx e with
             | none => acc
             | some q =>
                 let z := qFloor q
                 -- ⚠ a NEGATIVE solution is discarded, not clamped.  ℕ-monus silently turning a
                 --   negative into `0` is the exact trap `gLoop2Step` was measured inside of.
                 if z < 0 then acc
                 else acc.map (fun p => if p.1 == x then (p.1, z.toNat) else p))
    | _ => acc) vals

/-- ★★ The parameters some conjunct DETERMINES.  ⚠⚠ THIS IS NOT DECORATION — IT IS THE FIX FOR A
    DEFECT THAT COST AN AFTERNOON.  The width sweep pins its primary parameter to a LADDER of
    values, and it did so AFTER the solver ran — so when the primary happened to be a determined
    parameter (`numWinMul`, `recSlots`), the sweep OVERWROTE the solution with `2, 3, 4` and the
    block's own `numWinMul = ceilDiv(…)` then refused every point.  The symptom pointed at the
    artifact; the cause was here.  A determined parameter is not a free width and must never be
    swept. -/
def determinedIn (params : List String) (cs : List SProp') : List String :=
  cs.filterMap (fun c =>
    match c with
    | .cmp .eq (.var x) r => if params.contains x && !(sexprVars r).contains x then some x else none
    | .cmp .eq l (.var x) => if params.contains x && !(sexprVars l).contains x then some x else none
    | _ => none)

/-- Two passes, so a chain (`numWinMul` then `recSlots`) resolves. -/
def solveEqs (de : DefEnv) (arrs : List (String × (Nat → Rat))) (dim : Nat)
    (params : List String) (cs : List SProp') (binders : List (String × Nat))
    (vals : List (String × Nat)) : List (String × Nat) :=
  let v1 := solvePass de arrs dim params cs binders vals
  let v2 := solvePass de arrs dim params cs binders v1
  solvePass de arrs dim params cs binders v2

/-- Search for ONE admissible point with `primary` pinned to `pv`.  Structural on `budget`.

    ⚠⚠ `relax` ACCEPTS A POINT WHOSE UNDECIDABLE CONJUNCTS WERE NOT ENFORCED, and records exactly
    which ones in `Point.skipped`.  It is OFF by default and it is NOT used by the controls: the
    `gLoop2Step` trap (a point violating its own `modulus < 2^cl`, ℕ-monus clamping the gap, and a
    "disagreement" that was about nothing) is what a `requires` filter exists to stop.  Relaxing an
    UNDECIDABLE conjunct is a different act from relaxing a FALSE one — a false conjunct still
    rejects here — but it is still weaker, so every point carries its skip list into the report. -/
def searchGo (de : DefEnv) (arrs : List (String × (Nat → Rat))) (dim : Nat)
    (params : List String) (bs : List (String × Option SExpr)) (cs : List SProp')
    (primary : Option String) (pv : Nat) (wide : Bool) (pins : Pins) (relax : Bool) :
    Nat → Nat → Search → Search
  | 0,          _, s => s
  | (budget+1), t, s =>
      -- ⚠ EACH SAMPLE IS TRIED TWICE: once SOLVED and once RAW.  A solve can overshoot (two
      --   conjuncts may determine each other, e.g. `nA = ehL + ehM` beside
      --   `numMults*wExp − nA = ehL`), so the raw point must remain reachable.
      let applyPins := fun (v : List (String × Nat)) =>
        v.map (fun q => match pins.find? (fun p => p.1 == q.1) with
                        | some p => (q.1, p.2) | none => q)
      let raw  := applyPins (samplePoint (zoneSlots params cs) params primary pv (t / 2) wide)
      let bvs  := sampleBinders bs (t / 2)
      let solved := applyPins ((solveEqs de arrs dim params cs bvs raw).map (fun q =>
        if primary == some q.1 then (q.1, pv) else q))
      let vals := if t % 2 == 0 then solved else raw
      let pt   : Point := { vals := vals, binders := bvs, wide := wide }
      let c    := ctxOfPoint arrs dim pt
      let s    := { s with tried := s.tried + 1 }
      match bindersInRange de 48 c bs bvs with
      | some false =>
          searchGo de arrs dim params bs cs primary pv wide pins relax budget (t+1)
            { s with rejected := s.rejected + 1 }
      | bOK =>
        match requiresVerdict de 48 c cs with
        | (some true, _, _) =>
            if bOK == some true then { s with found := s.found ++ [pt] }
            else searchGo de arrs dim params bs cs primary pv wide pins relax budget (t+1)
                   { s with undecided := s.undecided + 1 }
        | (some false, some i, und) =>
            searchGo de arrs dim params bs cs primary pv wide pins relax budget (t+1)
              { s with rejected := s.rejected + 1, hist := bumpHist s.hist i
                     , uhist := bumpAll s.uhist und }
        | (some false, none, und) =>
            searchGo de arrs dim params bs cs primary pv wide pins relax budget (t+1)
              { s with rejected := s.rejected + 1, uhist := bumpAll s.uhist und }
        | (none, _, und) =>
            -- every DECIDABLE conjunct held; only undecidable ones are outstanding
            if relax && bOK != some false then
              { s with found := s.found ++ [{ pt with skipped := und }]
                     , uhist := bumpAll s.uhist und }
            else
            searchGo de arrs dim params bs cs primary pv wide pins relax budget (t+1)
              { s with undecided := s.undecided + 1, uhist := bumpAll s.uhist und }

/-- ★ THE WIDTH SWEEP.  ⚠⚠ ONE POINT CANNOT TELL A CONSTANT OFFSET FROM A WRONG COEFFICIENT FROM A
    WRONG EXPONENT — they look identical there.  So the primary size parameter is pinned to a
    LADDER of widths and the search is run once per rung; a gap that is FLAT across the rungs is a
    leaf-price defect (that flatness is exactly what identified the CZ defect), and one that DRIFTS
    is a coefficient or an exponent. -/
def widthLadder : List Nat := [2, 3, 4, 5, 6, 1]

/-- The first genuinely size-like parameter — the one the sweep pins.  `konst` is excluded: a
    modulus is not a width, and sweeping it produces three points of the same size. -/
def primaryOf (pins : Pins) (cs : List SProp') (params : List String) : Option String :=
  -- ⚠ a PINNED parameter cannot also be the swept one — pinning it would collapse the ladder to
  --   one width, and one point cannot tell a constant offset from a wrong exponent.
  -- ⚠⚠ nor can a DETERMINED one — see `determinedIn`.
  let det := determinedIn params cs
  (params.find? (fun p => roleOf p == Role.size && !pins.any (fun q => q.1 == p)
                          && !det.contains p))

def collectPoints (de : DefEnv) (arrs : List (String × (Nat → Rat))) (dim : Nat)
    (params : List String) (bs : List (String × Option SExpr)) (cs : List SProp')
    (want : Nat) (trials : Nat) (pins : Pins) (relax : Bool) : Search :=
  let prim := primaryOf pins cs params
  let rungs := match prim with
               | none   => [0]                     -- no size parameter: the cost is a constant
               | some _ => widthLadder.take (want + 2)
  let s0 : Search := { found := [], tried := 0, rejected := 0, undecided := 0, hist := []
                     , uhist := [] }
  let narrow := rungs.foldl (fun s pv =>
      if s.found.length ≥ want then s
      else searchGo de arrs dim params bs cs prim pv false pins relax trials 0 s) s0
  if narrow.found.length ≥ 1 then narrow
  else
    -- ⚠ THE ROLE-FLIP FALLBACK.  The name prior is a prior; when it is wrong for this gadget the
    --   zone layout puts an address value at wire 8192 and every conjunct refuses.  Retrying from
    --   the union pool is what keeps `a` in `lookupPP` reachable — and the fact that it was needed
    --   is printed, because it means the prior misread this signature.
    rungs.foldl (fun s pv =>
      if s.found.length ≥ want then s
      else searchGo de arrs dim params bs cs prim pv true pins relax (trials * 2) 0 s) narrow

/-! ## §7 THE REPORT -/

def specKeyAt (de : DefEnv) (b : SpecBlock) (k : ResKey) (c : QCtx) : Option (Option Int) :=
  (b.resource.find? (fun p => p.1 == k)).map (fun p => (evalQ de 48 c p.2).map qFloor)

/-- The five keys at one admissible point. -/
def rowsAt (de : DefEnv) (b : SpecBlock) (c : QCtx) (cost : Cost) : List KeyRow :=
  fiveKeys.filterMap (fun q =>
    match specKeyAt de b q.1 c with
    | none      => none                       -- key ABSENT from the block; reported separately
    | some sv   => some { key := q.2, spec := sv, circ := costKey cost q.1 })

/-! ### ★★★★ `UNPRICEABLE` IS NOT ONE VERDICT — THE HARNESS MUST SAY **WHICH**

⚠ Three states were printed identically and they need three different responses:

  (a) `GRID`  — the search did not reach a point the `requires` admits, but one EXISTS in the
      harness's representation.  More `--points`/`--trials`, or a `--pin`, may fix it.
  (b) `REPR`  — the harness CANNOT REPRESENT an admissible input, or cannot price the circuit at
      one.  No number of trials helps; this needs a CODE CHANGE.  **LIMIT 1 was exactly this and
      was mis-filed as (a) for a whole session**: `--pin` takes `List (String × Nat)`, so no
      invocation could make `Pmod[i] = pAt(i)` true.  `--arr` is the code change.
  (c) `EVAL`  — the `requires` or the priced key is NOT EVALUABLE in the ℚ shadow: an analytic
      leaf, a `∀α`, a classical band read, or a quantifier bound past `quantCap`.  A verdict is
      simply not available; `--relax-undecidable` buys a WEAKER one, named as such.

⚠⚠ **AND NONE OF THE THREE MEANS THE LINE IS WRONG.**  `UNPRICEABLE` is a statement about this
harness meeting this artifact, never about the artifact.  Symmetrically `AGREES` never means a
column is PROVED — `gApproxModexp` is `AGREES` and completely unproved. -/

inductive Why where
  | grid  (detail : String)
  | repr  (detail : String)
  | eval  (detail : String)

def Why.tag : Why → String
  | .grid _ => "(a) GRID — a point may exist; try more --points/--trials or a --pin"
  | .repr _ => "(b) NOT-REPRESENTABLE — no number of trials helps; this needs a CODE CHANGE"
  | .eval _ => "(c) NOT-EVALUABLE — the ℚ shadow cannot decide it here"

def Why.detail : Why → String
  | .grid d | .repr d | .eval d => d

inductive Verdict where
  | agrees
  | diverges (keys : List String)
  | unpriceable (why : Why)

structure BlockReport where
  unit    : String
  verdict : Verdict
  points  : List PointRow
  missing : List String            -- constrained keys the block does not carry
  tried   : Nat
  rejected : Nat
  undecided : Nat
  usedWide : Bool
  /-- the parameter the width sweep pinned — what the gap is reported AS A FUNCTION OF -/
  prim    : Option String := none
  /-- ★ conjuncts NOT ENFORCED at the kept points (`--relax-undecidable` only) -/
  relaxed : List String := []
  /-- ★ summed windows that are a whole multiple of the active table's period -/
  warns   : List String := []

def verdictTag : Verdict → String
  | .agrees => "AGREES"
  | .diverges ks => s!"DIVERGES [{String.intercalate ", " ks}]"
  | .unpriceable w => s!"UNPRICEABLE {w.tag} — {w.detail}"

/-- ★ THE GAP, AS A FUNCTION OF THE WIDTH — not "mismatch".  A per-trip CONSTANT gap is a LEAF
    PRICE defect; a DRIFTING one is a coefficient or an exponent.  Printing the shape is what makes
    the difference readable without a second run. -/
def gapLine (prim : Option String) (key : String) (rs : List PointRow) : String :=
  let gs := rs.filterMap (fun pr =>
    match (pr.rows.find? (fun r => r.key == key)) with
    | some r => match r.spec with
                | some sv => some (((prim.bind (fun p => (pr.pt.vals.find? (fun q => q.1 == p)).map (·.2))).getD 0), r.circ - sv)
                | none    => none
    | none => none)
  if gs.isEmpty then s!"     {key}: (no evaluable point)"
  else
    let shape :=
      if gs.all (fun g => g.2 == (gs.headD (0,0)).2) then
        if (gs.headD (0,0)).2 == 0 then "ZERO" else "FLAT — a LEAF-PRICE defect"
      else "DRIFTS — a coefficient or an exponent"
    s!"     {key}: gap(circuit − spec) = "
      ++ String.intercalate ", " (gs.map (fun g => s!"[{(prim.getD "·")}={g.1}]→{g.2}"))
      ++ s!"   {shape}"

/-! ## §8 THE DRIVER — one `.prog`, every `resource`-carrying block -/

open Exercise.Parser

/-- What a block is ABOUT: a gadget call, or a whole program body. -/
inductive Subject where
  | subj (circ : Circ)
  | absent

/-- ★★ **THE UNIT'S OWN FORMALS — the names that become `Circ.call` ARGUMENTS.**  Empty for a
    `program` block, whose parameters arrive through the elaboration `VarEnv` instead. -/
def ownParamsOf (f : ProgFile) (unit : String) : Option (List String) :=
  match f.gadgets.find? (fun g => g.name == unit) with
  | some g => some g.params
  | none =>
      if (f.programs.any (fun p => p.name == unit)) || unit == f.progName then some []
      else none

/-- ⚠⚠ **A GADGET MAY READ A FILE-LEVEL `params` ENTRY, AND `scatterBand()` READS ONLY THOSE.**
    `gadget scatterBand[q: accBase + 3*maskBits + 2]():` takes NO formals: its width, its loop bound
    and its whole `requires` are file-level parameters.  A harness that bound only the formals gave
    `maskBits = 0`, so `0 < maskBits` refused every point AND the loop would have costed `0` — a
    green zero.  `gQftMeasure`'s `base + w ≤ top` is the same shape with `top`.

    ★ So the searchable set is the formals PLUS every file-level `params` entry the block's own
    `requires`/`resource` mentions, and the latter are supplied as the elaboration `VarEnv`. -/

def extraParamsOf (f : ProgFile) (b : SpecBlock) (own : List String) : List String :=
  let mentioned := (spropVars b.requires ++ (b.resource.map (fun r => sexprVars r.2)).flatten
                    ++ (b.binders.map (fun q => (q.2.map sexprVars).getD [])).flatten).eraseDups
  f.params.filter (fun p => mentioned.contains p && !own.contains p)


def paramsOfUnit (f : ProgFile) (b : SpecBlock) : Option (List String) :=
  (ownParamsOf f b.unit).map (fun own => own ++ extraParamsOf f b own)


def subjectOf (f : ProgFile) (unit : String) (own : List String) (vals : List (String × Nat)) :
    Subject :=
  match f.gadgets.find? (fun g => g.name == unit) with
  | some _ =>
      .subj (Circ.call unit (own.map (fun p =>
            GExpr.lit (((vals.find? (fun q => q.1 == p)).map (·.2)).getD 0))) MapExpr.idM)
  | none =>
      match f.programs.find? (fun p => p.name == unit) with
      | some p => .subj p.body
      | none   => if unit == f.progName then .subj f.prog else .absent

structure Opts where
  points : Nat := 3
  /-- ⚠ each sample is tried TWICE (solved / raw), so this is a budget of `trials/2` samples. -/
  trials : Nat := 800
  pins   : Pins := []
  /-- ⚠ `zero` is a CONTROL: several columns are welded at the all-zero table.  `coarse` is the
      long-period table that separates windows the `fine` one cannot. -/
  table  : TableKind := .fine
  /-- ★ LIMIT 1's fix: bind a named array to a `define` or to a literal cycle. -/
  arrOvr : List (String × ArrSpec) := []
  /-- ⚠ OFF by default and NEVER used by the controls — see `searchGo`. -/
  relax  : Bool := false
  deriving Inhabited


/-- ★★★★ MEASURE ONE BLOCK.  `override` lets the NEGATIVE CONTROL feed a PERTURBED copy of the
    parsed block through the very same path — the perturbation is done IN MEMORY, never on the
    corpus, because editing a `.prog` to test it and editing it back is how a corpus acquires an
    edit nobody meant to keep. -/
def measureBlock (f : ProgFile) (de : DefEnv) (tables : List TableInfo) (b : SpecBlock)
    (o : Opts) : BlockReport :=
  let aenv := aenvOf tables
  let arrs := arrsOf tables
  match ownParamsOf f b.unit with
  | none => { unit := b.unit,
              verdict := .unpriceable (.repr "no `gadget`/`program` of this name in the file"),
              points := [], missing := [], tried := 0, rejected := 0, undecided := 0,
              usedWide := false }
  | some own =>
    let params := own ++ extraParamsOf f b own
    let nOff := (params.filter (fun p => roleOf p == Role.offs)).length
    let dim  := (nOff + 2) * zoneW
    let cs   := orderedConjuncts b.requires
    let srch := collectPoints de arrs dim params b.binders cs o.points o.trials o.pins o.relax
    let missing := fiveKeys.filterMap (fun q =>
      if (b.resource.any (fun r => r.1 == q.1)) then none else some q.2)
    if srch.found.isEmpty then
      -- ★ THE TOP THREE, not just the worst.  Half the trials are the un-solved fallback, so a
      --   single winner is usually the conjunct the SOLVER already handles — reporting one would
      --   send the reader to pin something that is already determined.
      let showTop := fun (h : List (Nat × Nat)) =>
        ((h.toArray.qsort (fun a bb => a.2 > bb.2)).toList.take 3).map (fun p =>
          let txt := match cs[p.1]? with | some c => showConjunct c | none => "?"
          s!"{p.2}× [{txt}]")
      let top  := showTop srch.hist
      let utop := showTop srch.uhist
      -- ⚠⚠ THE (a)/(c) SPLIT IS DECIDED BY WHICH HISTOGRAM DOMINATES, NOT BY A GUESS.  A block
      --   whose every candidate died on a conjunct the ℚ shadow cannot evaluate is state (c) and
      --   `--points 500` will never help it; one that died on a FALSE conjunct is state (a).
      let why : Why :=
        if srch.undecided > srch.rejected then
          .eval s!"no admissible point in {srch.tried} tries; every candidate had an UNDECIDABLE \
conjunct — most often {String.intercalate " ; " utop}.  The ℚ shadow returns `none` on an analytic \
leaf, a `∀α`, a classical band read, or a quantifier bound past quantCap={quantCap}.  \
`--relax-undecidable` buys a WEAKER verdict that names what it did not enforce"
        else
          .grid (s!"no admissible point in {srch.tried} tries; refused most often by \
{String.intercalate " ; " top}"
            ++ (if srch.uhist.isEmpty then "" else s!" — and {String.intercalate " ; " utop} was \
UNDECIDABLE, so even a point satisfying the rest would not be accepted without \
--relax-undecidable"))
      { unit := b.unit, verdict := .unpriceable why, points := [], missing := missing,
        tried := srch.tried, rejected := srch.rejected, undecided := srch.undecided,
        usedWide := false, prim := primaryOf o.pins cs params }
    else
      let usedWide := srch.found.any (·.wide)
      let priced : List (Except String PointRow) := srch.found.map (fun pt =>
        match subjectOf f b.unit own pt.vals with
        | .absent => .error "no subject"
        | .subj circ =>
            -- ★ the unit's OWN formals ride in the call arguments; everything else — the
            --   file-level `params` the block mentions — is the elaboration environment.
            let penv : VarEnv := pt.vals.filter (fun q => !own.contains q.1)
            (match priceAt f.env aenv penv circ fuelLadder with
             | .ok fu c => .ok { pt := pt, fuel := fu, rows := rowsAt de b (ctxOfPoint arrs dim pt) c }
             | .ungroun => .error "the elaborate never went GROUND (`hasCall` true at fuel 240) \
— a FUEL problem, not a divergence"
             | .refused fu => .error s!"GROUND at fuel {fu} but `cost?` = none — a `prim`, or a \
`measure` under a control, refuses to price"
             | .unstable a bb => .error s!"the tally MOVED between fuel {a} and {bb} — the \
elaborate is not settled"
             | .freeName fu ns => .error s!"at fuel {fu} the GROUND elaborate still reads UNBOUND \
name(s) {ns} — `GExpr.eval` would price them as 0, which is a plausible wrong number, so no \
comparison is made"))
      let oks := priced.filterMap (fun e => match e with | .ok r => some r | .error _ => none)
      let errs := priced.filterMap (fun e => match e with | .error m => some m | .ok _ => none)
      -- ★ conjuncts that were NOT ENFORCED at the kept points, in the corpus's own notation.
      let relaxedTxt := ((srch.found.map (·.skipped)).flatten).eraseDups.map (fun i =>
        match cs[i]? with | some c => showConjunct c | none => "?")
      if oks.isEmpty then
        -- ⚠ EVERY pricing failure is (b): a longer ladder, a `cost?` arm, or a substitution the
        --   elaborator does not do.  None of them is fixed by drawing more points.
        { unit := b.unit, verdict := .unpriceable (.repr (errs.headD "unknown")), points := [],
          missing := missing, tried := srch.tried, rejected := srch.rejected,
          undecided := srch.undecided, usedWide := usedWide, prim := primaryOf o.pins cs params,
          relaxed := relaxedTxt }
      else
        let bad := fiveKeys.filterMap (fun q =>
          if oks.any (fun pr => match pr.rows.find? (fun r => r.key == q.2) with
                                | some r => match r.spec with
                                            | some sv => sv != r.circ
                                            | none    => false
                                | none => false)
          then some q.2 else none)
        let unev := oks.any (fun pr => pr.rows.any (fun r => r.spec.isNone))
        let v := if !bad.isEmpty then Verdict.diverges bad
                 else if unev then
                   Verdict.unpriceable (.eval "a constrained key's spec side is ANALYTIC \
(ℂ-valued `Σ`, `sqrt`/`exp`/`ω`, or an amplitude) — `evalF` is noncomputable there")
                 else Verdict.agrees
        let warns := match oks.head? with
                     | some pr => sumWindowWarnings de tables b (ctxOfPoint arrs dim pr.pt)
                     | none    => []
        { unit := b.unit, verdict := v, points := oks, missing := missing,
          tried := srch.tried, rejected := srch.rejected, undecided := srch.undecided,
          usedWide := usedWide, prim := primaryOf o.pins cs params, relaxed := relaxedTxt,
          warns := warns }

def printReport (r : BlockReport) : IO Unit := do
  let prim := r.prim
  let wideNote := if r.usedWide then "  ⚠ needed the ROLE-FLIP fallback" else ""
  let relaxNote := if r.relaxed.isEmpty then "" else
    s!"   ⚠⚠ {r.relaxed.length} UNENFORCED conjunct(s) — this verdict is WEAKER than a strict one"
  IO.println s!"── {r.unit}   {verdictTag r.verdict}{relaxNote}"
  IO.println s!"   grid: {r.tried} tried, {r.rejected} DISCARDED for failing `requires`, \
{r.undecided} undecidable, {r.points.length} kept{wideNote}"
  -- ⚠ LOUD, ALWAYS: a relaxed verdict that reads like a strict one is worse than no verdict.
  for c in r.relaxed do
    IO.println s!"   ⚠ NOT ENFORCED (undecidable in ℚ): {c}"
  for w in r.warns do
    IO.println s!"   {w}"
  if !r.missing.isEmpty then
    let ms := String.intercalate ", " r.missing
    IO.println s!"   ⚠ the block omits constrained key(s): {ms} — `specCostOK` is VACUOUS on an \
absent key, so that is a silent claim of nothing"
  for pr in r.points do
    IO.println s!"   point  {showPoint pr.pt}   (fuel {pr.fuel}, GROUND, fuel-stable)"
    for row in pr.rows do
      match row.spec with
      | none    => IO.println s!"     {row.key}: spec = ANALYTIC (not evaluable in ℚ)   circuit={row.circ}"
      | some sv =>
          let tick := if sv == row.circ then "✓" else "✗ DIVERGE"
          IO.println s!"     {row.key}: spec={sv}  circuit={row.circ}   {tick}"
  match r.verdict with
  | .diverges ks => for k in ks do IO.println (gapLine prim k r.points)
  | _ => pure ()

/-! ## §9 LOADING A FILE, AND THE TWO CONTROLS -/


structure Loaded where
  file : ProgFile
  de   : DefEnv
  /-- ★ THE RESOLVED TABLES — generator, MEASURED period, and where each came from. -/
  tables : List TableInfo
  blocks : List SpecBlock          -- ONLY those carrying a `resource` line


/-- ⚠ `o` is taken here because an `--arr` generator is a `define` of THIS file: the tables cannot
    be resolved before the `DefEnv` exists, and resolving them twice (once per side) is how the two
    sides of a comparison drift apart. -/
def load (path : String) (o : Opts) : IO (Except String Loaded) := do
  let src ← try FormalRV.QParamSpec.Core.SourceLoad.loadProg path
            catch e => pure s!"\x00{e}"
  if src.startsWith "\x00" then return .error s!"SOURCE UNREADABLE — {(src.drop 1).take 160}"
  -- ★ `parseChecked`, the door `prog_def` goes through.  A bare `parseFile` would report green on
  --   a file `checkFile` refuses.
  match parseChecked src with
  | .error e => return .error s!"parseChecked REFUSED — {e.take 200}"
  | .ok f =>
    match FormalRV.QParamSpec.QParamSpec.Parser.parseSpecFile src with
    | .error e => return .error s!"parseSpecFile REFUSED — {e.take 200}"
    | .ok sf =>
        match buildTables sf.defenv o.table o.arrOvr f.arrays with
        | .error e => return .error s!"TABLES REFUSED — {e}"
        | .ok ts =>
          return .ok { file := f, de := sf.defenv, tables := ts
                     , blocks := sf.specs.filter (fun b => !b.resource.isEmpty) }

def printTables (ts : List TableInfo) : IO Unit := do
  for t in ts do
    let per := match t.period with
               | some p => s!"measured period {p}"
               | none   => s!"NO period ≤ {periodCap} over a {periodProbe}-row probe"
    IO.println s!"   table {t.name}: {t.src}   [{per}]"

/-- ★★★ **CALIBRATE THE FAST PATH BEFORE ANYTHING USES IT.**  `natModPow` is a SECOND
    implementation of `b^e % m`, and this file's opening argument is that a second implementation
    is believed only after it is checked against the first.  So: every `b, e, m` in a small grid,
    fast path against `(b^e) % m` computed the long way.  ⚠ The grid deliberately includes `m = 1`
    (the `≤ 1` early return), `e = 0` (the `b^0 = 1` convention), `b = 0`, and `b > m`. -/
def natModPowAgrees : Except String Unit := do
  for b in List.range 12 do
    for e in List.range 12 do
      for m in List.range 12 do
        if m > 1 then
          let slow := (b ^ e) % m
          let fast := natModPow b e m
          if slow != fast then
            throw s!"natModPow {b} {e} {m} = {fast} but ({b}^{e}) % {m} = {slow}"
  -- ⚠ AND ONE AT THE SCALE THAT MOTIVATED IT: the slow side here is a 10,700-digit integer, so a
  --   fast path that agrees only on small inputs would prove nothing about the case in hand.
  let p := 35597
  if natModPow 2 (p - 1) p != (2 ^ (p - 1)) % p then
    throw s!"natModPow disagrees at the Fermat scale (b=2, e={p-1}, m={p})"
  -- Fermat itself, as an independent oracle: 35597 is prime, so 2^(p-1) ≡ 1.
  if natModPow 2 (p - 1) p != 1 then
    throw s!"natModPow 2 {p-1} {p} = {natModPow 2 (p-1) p}, but Fermat says 1"
  return ()

/-- ★★★ **CALIBRATE `measuredPeriod` AGAINST PERIODS THAT ARE KNOWN.**  ⚠ This control is the one
    that would have caught the `4p`-probe bug immediately: `coarse` has period 512 BY CONSTRUCTION
    and the old probe called it 1.  A measurement with no known-answer test beside it is a number
    nobody has ever checked.

    ⚠⚠ THE PLATEAU CASE IS THE POINT.  `stair` below is constant on `[0, 100)` — precisely the
    shape that fools a probe scaled to the candidate — so it is here on purpose, not for coverage. -/
def measuredPeriodAgrees : Except String Unit := do
  let cases : List (String × (Nat → Nat) × Option Nat) :=
    [ ("fine",   tableFn .fine 0,                       some 8)
    , ("fine@k3", tableFn .fine 3,                      some 8)
    , ("coarse", tableFn .coarse 0,                     some 512)
    , ("coarse@k3", tableFn .coarse 3,                  some 512)
    , ("zero",   tableFn .zero 0,                       some 1)
    , ("cycle5", fun j => #[3,1,4,1,5][j % 5]!,         some 5)
    , ("stair",  fun j => (j / 100) % 7,                some 700)
    , ("pAt-ish", fun j => #[35597,44071,46103,53719,55819,65171][j % 6]!, some 6) ]
  for (nm, f, want) in cases do
    let got := measuredPeriod f
    if got != want then
      throw s!"measuredPeriod {nm} = {got}, expected {want}"
  return ()

/-- ⚠⚠ **THE NEGATIVE CONTROL.**  Perturb ONE key of ONE already-agreeing block by `+1`, in a
    COPY of the parsed structure, and require the harness to report `DIVERGES` on THAT KEY AND NO
    OTHER.  A checker that cannot fail proves nothing — and asserting only that "something went
    red" is not enough either: two controls in this campaign were refused for a SYNTAX error, never
    reached the check under test, and printed green.  So this asserts on WHICH key fired. -/
def perturb (b : SpecBlock) (k : ResKey) : SpecBlock :=
  { b with resource := b.resource.map (fun p => if p.1 == k then (p.1, .add p.2 (.lit 1)) else p) }

def runOneNegative (l : Loaded) (o : Opts) (agreeing : List (SpecBlock × BlockReport))
    (key : ResKey) (keyName : String) : IO Bool := do
  -- pick the first AGREEING block that actually carries the key we intend to move
  let target := agreeing.find? (fun p => p.1.resource.any (fun r => r.1 == key))
  match target with
  | none =>
      IO.println s!"  ✗ no agreeing block carries a `{keyName}` key — the control CANNOT RUN, and \
that is a failure of the control, not a pass"
      return false
  | some (b, _) =>
      let b' := perturb b key
      -- ⚠ ANTI-VACUITY ON THE PERTURBATION ITSELF: it must have LANDED — the entry must now be an
      --   `.add … (.lit 1)` node.  "the key exists" is not the same statement and would pass over
      --   a no-op edit.
      let changed := match b'.resource.find? (fun r => r.1 == key) with
                     | some (_, .add _ (.lit 1)) => true
                     | _ => false
      if !changed then
        IO.println s!"  ✗ THE `{keyName}` PERTURBATION DID NOT APPLY — this proves nothing"
        return false
      IO.println s!"  perturbing `{keyName}` of `{b.unit}` by +1, IN MEMORY (the corpus is untouched)"
      let r' := measureBlock l.file l.de l.tables b' o
      match r'.verdict with
      | .diverges ks =>
          if ks == [keyName] then do
            IO.println s!"  ✔ DIVERGES on exactly [{keyName}] — and on no other key"
            IO.println (gapLine r'.prim keyName r'.points)
            -- and the gap must be exactly −1 at every width (we added 1 to the SPEC side)
            let allMinusOne := r'.points.all (fun pr =>
              match pr.rows.find? (fun x => x.key == keyName) with
              | some x => match x.spec with | some sv => x.circ - sv == -1 | none => false
              | none => false)
            if allMinusOne then
              IO.println "  ✔ and the gap is exactly −1 at EVERY width — the harness is reading \
the perturbed line, not a cached one"
              return true
            else do
              IO.println "  ✗ it fired, but the gap is not −1 — the harness is not reading the \
number it thinks it is"
              return false
          else do
            IO.println s!"  ✗ fired on {ks} — a +1 on `{keyName}` must move `{keyName}` and \
NOTHING ELSE"
            return false
      | v => do
          IO.println s!"  ✗ expected DIVERGES, got {verdictTag v} — the comparison is not reading \
the `resource` line at all"
          return false

/-- ★ TWO KEYS, NOT ONE.  A harness that reported `DIVERGES` on whichever key it happened to look
    at first would pass a single-key control; running `clifford` and `toffoli` and demanding that
    each fires ALONE is what makes the per-key claim load-bearing. -/
def runNegativeControl (l : Loaded) (o : Opts) (agreeing : List (SpecBlock × BlockReport)) :
    IO Bool := do
  IO.println ""
  IO.println "════ NEGATIVE CONTROL — a checker that cannot FAIL proves nothing ════"
  let a ← runOneNegative l o agreeing .clifford "clifford"
  let b ← runOneNegative l o agreeing .toffoli "toffoli"
  IO.println (if a && b then "  ✔✔ both single-key perturbations fired on their OWN key alone"
              else "  ✗✗ THE NEGATIVE CONTROL FAILED — nothing above it can be trusted")
  return (a && b)

/-! ## §10 THE POSITIVE CONTROLS — the columns already PROVED AND WELDED

★ THE LIST IS DERIVED, NOT INVENTED: it is every `<g>_R_count_parsed_holds` theorem in the three
`FormalRV/Audit/*/ResourceProof.lean` files as of 2026-08-25 — the WELDED form, i.e. `∃ cost,
Circ.cost? … = some cost ∧ specCostOK …`, which is the shape that carries the witness and is
therefore the shape a `none` cannot satisfy.  For every one of these the spec side and the circuit
side are equal BY THEOREM, so a `DIVERGES` here is THIS FILE's defect and nothing else.

⚠ To re-derive after the papers move:
    rg -n "^theorem (\w+)_R_count_parsed_holds" FormalRV/Audit -r '$1' -o | sort -u
⚠ AND THE LIST IS CHECKED FOR PRESENCE.  A control name that no longer names a `resource`-carrying
spec block is reported as MISSING, never silently skipped — a control that does not run is the
"green and dead" signal this whole campaign exists to avoid. -/

def controlsG25 : List String :=
  ["cxCascade", "scatterBand", "mxDescending", "mzDescending", "ventCorrectAt", "gGradientPrep",
   "gidneyCompare", "gidneyModAddBack", "gLoop2Step", "gUnloop2Step", "gLoop2", "gUnloop2",
   "gQftMeasure"]

def controlsGE : List String :=
  ["hadamards", "holdCtrl", "copyWindowTo", "gExpAllMeasure", "readout", "gRunwayAdd",
   "powerProduct", "maskedPhaseFlips", "mulInPlaceConst", "unaryQROMSegCoh", "mulFromLowConst",
   "cosetPrepFromZero", "gIdealIQFT"]

def controlsCX : List String :=
  ["qclaInitG", "qclaInitP", "hadamards", "qclaSumOut", "qclaSumIn", "qclaNotB", "qclaMask",
   "cuccaroMAJ", "cuccaroUMA", "qclaFanout", "cxExpMeasure", "relocAdder", "cPrepConst",
   "cPrepMasked", "qclaFanoutInv", "qclaCarry", "qclaCarryInv", "qclaCompute", "qclaComputeInv",
   "qclaOutOfPlace", "qclaOutOfPlaceStd", "qclaInPlace", "qclaInPlaceStd", "qclaPieceAdd",
   "qclaPieceAddC", "qclaCtrlInPlace", "qclaCtrlInPlaceStd", "qclaRunwayAdd", "qclaRunwayAddC",
   "mulInPlaceConst", "cosetPrepFromZero", "cainxu2026"]

/-! ### ★★★★ THE CONTROL LIST IS **DERIVED FROM THE PROOFS**, NOT FROZEN BESIDE THEM

⚠⚠ THE LISTS ABOVE WERE CORRECT ON 2026-08-25 AND STALE BY **SIXTEEN COLUMNS** ONE DAY LATER.
They freeze 58; `rg "^theorem (\w+)_R_count_parsed_holds" FormalRV/Audit` now returns **74**.  The
papers closed `gLoop1`, `gLoop3`, `gLoop4`, `gLoop3Step`, `gLoop4Step`, `gUnloop3`, `gUnloop3Step`,
`gLookupPP`, `tailAfterPrimes`, `ge2021Ideal`, `ge2021Unlookup`, `gLaRunwayAt`, `gLaRwAtLoaded`,
`gModExpIdealLoaded`, `gMultiplyAddRwLoaded`, `mulFromLowConst` — and **the control set did not
grow with them.**  A calibration set that does not track what it calibrates against is precisely
the "green and dead" signal this file exists to refuse: every column the list forgets is a column
whose `resource` line this harness silently stopped checking.

★ It matters concretely here: **`gUnloop3` — the block LIMIT 2 is entirely about — was not in the
frozen list at all.**  The table-blindness warning therefore never fired under `--controls`.

⇒ The set is now SCRAPED from `theorem <g>_R_count_parsed_holds` in each paper's `ResourceProof.lean`.

⚠⚠ **AND THE SCRAPE CANNOT SHRINK THE SET.**  Another agent owns `ResourceProof.lean` and may be
mid-write; a short read would quietly retire controls, which is the same failure in a new costume.
So the frozen list is a **FLOOR**: the set actually run is `derived ∪ floor`, and any floor name the
scrape did NOT find is reported as a SCRAPE REGRESSION rather than silently dropped. -/

def provedSuffix : String := "_R_count_parsed_holds"

/-- ⚠ Read-only, and by TEXT: this file imports nothing from `FormalRV/Audit/`, so it never
    contends with the agents that own those modules. -/
def scrapeProved (path : String) : IO (List String) := do
  if !(← System.FilePath.pathExists path) then return []
  let src ← IO.FS.readFile path
  return ((src.splitOn "
").filterMap (fun ln =>
    if ln.startsWith "theorem " then
      let nm := (ln.drop 8).takeWhile (fun c => c.isAlphanum || c == '_')
      if nm.endsWith provedSuffix then some ((nm.dropEnd provedSuffix.length).toString) else none
    else none)).eraseDups

/-- `(run set, floor names the scrape missed)`.  The union is what runs; the miss list is LOUD. -/
def resolveControls (proofPath : String) (floor : List String) : IO (List String × List String) := do
  let derived ← scrapeProved proofPath
  if derived.isEmpty then
    IO.println s!"   ⚠⚠ SCRAPE FOUND NOTHING in {proofPath} — falling back to the FROZEN floor of {floor.length}; the control set is only as current as that list"
    return (floor, [])
  let missed := floor.filter (fun n => !derived.contains n)
  IO.println s!"   controls: {derived.length} scraped from {proofPath}, floor {floor.length}, running {((derived ++ floor).eraseDups).length}"
  return (((derived ++ floor).eraseDups), missed)

def paperFiles : List (String × String × String × List String) :=
  [ ("Gidney2025",      "FormalRV/Audit/Gidney2025/Gidney2025.prog",
     "FormalRV/Audit/Gidney2025/Resource/Logical/Summary/ResourceProof.lean",       controlsG25)
  , ("GidneyEkera2021", "FormalRV/Audit/GidneyEkera2021/GE2021.prog",
     "FormalRV/Audit/GidneyEkera2021/Resource/Logical/Summary/ResourceProof.lean",  controlsGE)
  , ("CainXu2026",      "FormalRV/Audit/CainXu2026/CainXu2026.prog",
     "FormalRV/Audit/CainXu2026/Resource/Logical/Summary/ResourceProof.lean",       controlsCX) ]

/-! ## §11 THE DRIVER -/

structure Tally where
  agree : Nat := 0
  diverge : Nat := 0
  unpriceable : Nat := 0
  missingCtl : List String := []
  deriving Inhabited

def runFile (path : String) (only : List String) (o : Opts) : IO (Tally × List (SpecBlock × BlockReport)) := do
  match ← load path o with
  | .error e => do
      IO.println s!"⚠ {path}: {e}"
      return ({}, [])
  | .ok l => do
      let sel := if only.isEmpty then l.blocks
                 else l.blocks.filter (fun b => only.contains b.unit)
      IO.println s!"══ {path} — {l.blocks.length} spec block(s) carry a `resource` line; measuring {sel.length}"
      printTables l.tables
      let mut t : Tally := {}
      let mut rs : List (SpecBlock × BlockReport) := []
      for b in sel do
        let r := measureBlock l.file l.de l.tables b o
        printReport r
        rs := rs ++ [(b, r)]
        match r.verdict with
        | .agrees => t := { t with agree := t.agree + 1 }
        | .diverges _ => t := { t with diverge := t.diverge + 1 }
        | .unpriceable _ => t := { t with unpriceable := t.unpriceable + 1 }
      -- ⚠ ANTI-VACUITY: a control name that named nothing must be LOUD.
      let present := l.blocks.map (·.unit)
      let miss := only.filter (fun n => !present.contains n)
      t := { t with missingCtl := miss }
      return (t, rs)

def usage : IO Unit := do
  IO.println "usage:"
  IO.println "  lake env lean --run scripts/lean_checks/ProbeSpecPreflight.lean --controls"
  IO.println "  lake env lean --run scripts/lean_checks/ProbeSpecPreflight.lean <file.prog> [--only a,b]"
  IO.println "        [--points N] [--trials N] [--pin k=v,k=v] [--arr NAME=SPEC]"
  IO.println "        [--table fine|coarse|zero] [--relax-undecidable]"
  IO.println ""
  IO.println "  --pin seeds SCALAR parameters the grid cannot reach (a whole-program `requires` is"
  IO.println "  a constraint system).  ⚠ A pin does NOT bypass the `requires` filter: the pinned"
  IO.println "  point is still checked, and a pin that makes it false is rejected like any other."
  IO.println ""
  IO.println "  --arr seeds an ARRAY, which no --pin can do (--pin is List (String × Nat)).  SPEC is"
  IO.println "      --arr Pmod=pAt        the file's own one-parameter `define`, read at the index"
  IO.println "      --arr Pm1=pAt-1       the same, with a constant offset (±k)"
  IO.println "      --arr T=3,5,7         a literal cycle (period = its length)"
  IO.println "  ⚠ A generator that is missing, arity-wrong, unevaluable in ℚ, or negative is an"
  IO.println "  ERROR, not a fallback to 0 — seeding an array with silent zeros is the failure this"
  IO.println "  flag exists to remove.  Repeat --arr for several arrays."
  IO.println ""
  IO.println "  --table picks the default witness table and therefore its PERIOD:"
  IO.println "      fine    (7j + 3 + 5k) % 8      period 8    (default)"
  IO.println "      coarse  (j/64 + 5k) % 8        period 512"
  IO.println "      zero    0                      period 1    (a CONTROL: some columns are welded"
  IO.println "                                                  against the all-zero table)"
  IO.println "  ⚠⚠ A summed window that is a WHOLE MULTIPLE of the active period makes every window"
  IO.println "  of that width sum the same, so an AGREES carries no information about which offset"
  IO.println "  the line reads.  The harness WARNS when that is the case; `--table coarse` is the"
  IO.println "  answer, and the period is MEASURED from the loaded table, never declared."
  IO.println ""
  IO.println "  --controls runs the columns already PROVED in FormalRV/Audit/*/ResourceProof.lean."
  IO.println "  ⚠ The set is SCRAPED from `theorem <g>_R_count_parsed_holds` at run time, UNIONED"
  IO.println "  with a frozen floor so a mid-write read can never silently retire a control.  It"
  IO.println "  EXITS NONZERO on a DIVERGES, on a control that named nothing, or on a negative"
  IO.println "  control that did not fire on exactly its own key.  ⚠ UNPRICEABLE does NOT fail the"
  IO.println "  run: it is a limit of this harness meeting the artifact, never a claim about a line."
  IO.println ""
  IO.println "  --relax-undecidable accepts a point whose every DECIDABLE conjunct holds, and names"
  IO.println "  each conjunct it did NOT enforce.  ⚠ A FALSE conjunct still rejects.  The resulting"
  IO.println "  verdict is strictly weaker and every line of the report says so.  NOT used by"
  IO.println "  --controls."

def main (args : List String) : IO Unit := do
  let mut only : List String := []
  let mut files : List String := []
  let mut controls := false
  let mut o : Opts := {}
  let mut i := 0
  let arr := args.toArray
  while h : i < arr.size do
    let a := arr[i]
    if a == "--controls" then controls := true; i := i + 1
    else if a == "--only" then
      only := ((arr[i+1]?).getD "").splitOn "," |>.filter (· != "")
      i := i + 2
    else if a == "--points" then
      o := { o with points := ((arr[i+1]?).bind (·.toNat?)).getD 3 }; i := i + 2
    else if a == "--trials" then
      o := { o with trials := ((arr[i+1]?).bind (·.toNat?)).getD 800 }; i := i + 2
    else if a == "--zerotables" then o := { o with table := .zero }; i := i + 1
    else if a == "--relax-undecidable" then o := { o with relax := true }; i := i + 1
    else if a == "--table" then
      let tk := (arr[i+1]?).getD "fine"
      match tk with
      | "fine"   => o := { o with table := .fine }
      | "coarse" => o := { o with table := .coarse }
      | "zero"   => o := { o with table := .zero }
      -- ⚠ AN UNRECOGNISED TABLE NAME IS A TYPO, NOT A DEFAULT.  Silently falling back to `fine`
      --   would run the very configuration the flag was passed to leave.
      | other    => IO.println s!"⚠ --table {other}: unknown; expected fine|coarse|zero"
                    o := { o with table := .fine }
      i := i + 2
    else if a == "--arr" then
      let raw := (arr[i+1]?).getD ""
      match parseArrSpec raw with
      | some p => o := { o with arrOvr := o.arrOvr ++ [p] }
      | none   => IO.println s!"⚠ --arr {raw}: unparseable; expected NAME=define, NAME=define±k, \
or NAME=v1,v2,…"
      i := i + 2
    else if a == "--pin" then
      let ps := ((arr[i+1]?).getD "").splitOn "," |>.filterMap (fun kv =>
        match kv.splitOn "=" with
        | [k, v] => (v.toNat?).map (fun n => (k, n))
        | _ => none)
      o := { o with pins := o.pins ++ ps }; i := i + 2
    else if a == "--help" then usage; i := i + 1
    else files := files ++ [a]; i := i + 1

  if controls then
    IO.println "════════════════════════════════════════════════════════════════════════════════"
    IO.println "  ProbeSpecPreflight — POSITIVE CONTROLS over the columns already PROVED & WELDED"
    IO.println "  ⚠ every one of these is `specCostOK`-true BY THEOREM.  A `DIVERGES` here is"
    IO.println "    THIS HARNESS's defect, not the column's."
    IO.println s!"  table: --table {o.table.tag} = {o.table.formula}"
    IO.println "════════════════════════════════════════════════════════════════════════════════"
    -- ⚠⚠ THE CONTROLS RUN STRICT, ALWAYS.  A positive control taken under
    --   `--relax-undecidable` would be a control that passed because a conjunct was not checked —
    --   the "green and dead" shape this whole file exists to refuse.
    if o.relax then
      IO.println "  ⚠ --relax-undecidable IGNORED for --controls: a control must run STRICT."
    o := { o with relax := false }
    -- ⚠⚠ THE ARITHMETIC FAST PATH IS CHECKED FIRST.  If `natModPow` and `^`-then-`%` disagree,
    --   every `requires` verdict below is computed by an instrument that is wrong about
    --   arithmetic, and no later green line means anything.  So this ABORTS, it does not warn.
    match natModPowAgrees with
    | .error e => do
        IO.println s!"✗✗ FAST-PATH CALIBRATION FAILED — {e}"
        IO.println "   `natModPow` disagrees with `(b^e) % m`.  Nothing below can be trusted."
        IO.Process.exit 1
    | .ok _ => IO.println "  ✔ natModPow ≡ (b^e) % m over the 12×12×12 grid, and at the Fermat scale (2^35596 mod 35597 = 1)"
    match measuredPeriodAgrees with
    | .error e => do
        IO.println s!"✗✗ PERIOD CALIBRATION FAILED — {e}"
        IO.println "   The table-blindness warning is computed from this number; a wrong period makes it fire on everything or on nothing.  Aborting."
        IO.Process.exit 1
    | .ok _ => IO.println "  ✔ measuredPeriod agrees with 8 known periods, including the 100-wide plateau that the old 4p-probe reported as period 1"
    let mut tot : Tally := {}
    let mut firstAgreeing : List (SpecBlock × BlockReport) := []
    let mut lastLoaded : Option Loaded := none
    let mut scrapeMissed : List String := []
    let mut softMiss : List String := []
    let mut total := 0
    for (nm, path, proofPath, floor) in paperFiles do
      IO.println ""
      IO.println s!"──────── {nm} ────────"
      let (ctl, missed) ← resolveControls proofPath floor
      scrapeMissed := scrapeMissed ++ missed.map (fun n => s!"{nm}:{n}")
      total := total + ctl.length
      let (t, rs) ← runFile path ctl o
      /- ⚠⚠ A CONTROL NAME THAT MATCHED NOTHING IS NOT ONE THING EITHER.
           • a **FLOOR** name (hand-curated, known to have been a live control yesterday) that now
             matches no `resource`-carrying block is a REGRESSION — something was renamed or
             deleted out from under the calibration set.  That FAILS the run.
           • a **SCRAPED** name that matches nothing is ordinary: `_R_count_parsed_holds` is proved
             for columns whose spec block lives in another file.  That is reported LOUDLY and does
             NOT fail — failing on it would train the reader to ignore the line. -/
      softMiss := softMiss ++ (t.missingCtl.filter (fun n => !floor.contains n)).map
                                (fun n => s!"{nm}:{n}")
      tot := { agree := tot.agree + t.agree, diverge := tot.diverge + t.diverge
             , unpriceable := tot.unpriceable + t.unpriceable
             , missingCtl := tot.missingCtl
                 ++ (t.missingCtl.filter (fun n => floor.contains n)).map (fun n => s!"{nm}:{n}") }
      if firstAgreeing.isEmpty then
        firstAgreeing := rs.filter (fun p => match p.2.verdict with | .agrees => true | _ => false)
        if !firstAgreeing.isEmpty then lastLoaded := (← load path o).toOption
    IO.println ""
    IO.println "════════════════════════════════════════════════════════════════════════════════"
    IO.println s!"POSITIVE-CONTROL PASS RATE: {tot.agree}/{total} proved columns come back AGREES"
    IO.println s!"  DIVERGES on a proved column : {tot.diverge}   ⚠ any nonzero number here is a HARNESS BUG"
    IO.println s!"  UNPRICEABLE                 : {tot.unpriceable}"
    if !softMiss.isEmpty then
      IO.println s!"  ⚠ {softMiss.length} SCRAPED name(s) match no `resource`-carrying block in that paper's `.prog` — proved elsewhere, or the spec lives in another file: {softMiss}.  Reported, NOT failed."
    if !tot.missingCtl.isEmpty then
      IO.println s!"  ⚠⚠ FLOOR CONTROL(S) THAT MATCHED NO `resource`-CARRYING BLOCK — A CALIBRATION REGRESSION: {tot.missingCtl}"
    if !scrapeMissed.isEmpty then
      IO.println s!"  ⚠⚠ SCRAPE REGRESSION — frozen floor name(s) the proofs no longer declare: {scrapeMissed}.  Either the theorem was renamed/retired, or `ResourceProof.lean` was read mid-write; the floor kept them in the run set, so nothing was silently dropped."
    IO.println "════════════════════════════════════════════════════════════════════════════════"
    let mut negOK := false
    match lastLoaded with
    | some l => negOK ← runNegativeControl l o firstAgreeing
    | none   => IO.println "  ✗ NEGATIVE CONTROL COULD NOT RUN — no agreeing block was produced"

    /- ⚠⚠⚠ **THE VERDICT MUST BE ABLE TO GO RED, AND IT COULD NOT.**  Until now `--controls`
       printed its failures and then fell off the end of `main`, so the process exited **0** no
       matter what: a `DIVERGES` on a proved column, a negative control that never fired, a
       control naming nothing — all of it exited 0.  The commit that shipped the previous version
       cited "`--controls` → EXIT 0" as its evidence of passing; that evidence was VACUOUS, because
       no run of any kind could produce anything else.  A green light wired to the mains is the
       exact defect class this campaign exists to catch, and it was sitting in the checker. -/
    IO.println ""
    let mut fails : List String := []
    if tot.diverge > 0 then
      fails := fails ++ [s!"{tot.diverge} DIVERGES on a column that is TRUE BY THEOREM — a HARNESS bug"]
    if !tot.missingCtl.isEmpty then
      fails := fails ++ [s!"{tot.missingCtl.length} FLOOR control name(s) matched no `resource`-carrying block — the calibration set lost a column it used to check"]
    if !negOK then
      fails := fails ++ ["the NEGATIVE control did not fire on exactly its own key"]
    if fails.isEmpty then
      IO.println s!"✔✔ CONTROLS PASS — {tot.agree}/{total} AGREE, 0 DIVERGES, negative control fired on exactly its own key.  ({tot.unpriceable} UNPRICEABLE: a limit of THIS HARNESS meeting these artifacts, never a claim about a line.)"
    else do
      IO.println "✗✗ CONTROLS FAIL — exiting NONZERO:"
      for f in fails do IO.println s!"     • {f}"
      IO.Process.exit 1
  else if files.isEmpty then
    usage
  else
    let mut tot : Tally := {}
    for p in files do
      let (t, _) ← runFile p only o
      tot := { agree := tot.agree + t.agree, diverge := tot.diverge + t.diverge
             , unpriceable := tot.unpriceable + t.unpriceable, missingCtl := tot.missingCtl }
    IO.println ""
    IO.println s!"── {tot.agree} AGREES · {tot.diverge} DIVERGES · {tot.unpriceable} UNPRICEABLE"

end SpecPreflight

def main (args : List String) : IO Unit := SpecPreflight.main args
