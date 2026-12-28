/-
Compare the `resource` rows of a `.prog` file with the priced circuit at a few points.

For every spec block with a `resource` row the program searches for parameter values that meet the
block's `requires`. At each point it elaborates the gadget or program, prices the circuit with
`Circ.cost?` and compares `toffoli`, `t`, `clifford`, `rot` and `meas` one by one. It prints AGREES,
DIVERGES with the gap for each width, or UNPRICEABLE with the reason.

This is a test at a few small points and with artificial table contents, not a proof. The resource
row is evaluated by a second evaluator over `ℚ` (§1), because `SExpr.evalF` is noncomputable. Option
`--controls` runs the program on columns that are proved in `FormalRV/Audit` and on a row that is
changed on purpose, and exits with 1 if a result is wrong. Any other run exits with 0, also when a
row diverges.

Run: lake env lean --run scripts/lean_checks/ProbeSpecPreflight.lean FILE.prog [OPTION…]
Run: lake env lean --run scripts/lean_checks/ProbeSpecPreflight.lean --controls
Option `--help` lists the options.
-/
import FormalRV.QParam.Elab
import FormalRV.QParamSpec.Parser
import FormalRV.QParamSpec.QParam.QParamParser
import FormalRV.QParamSpec.Core.SourceLoad

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 20000

open FormalRV.QParam (elabAt)
-- The namespace of `Circ`, `Cost`, `GExpr` and `ArrEnv` (`FormalRV/QParam/GateLang.lean`).
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec

namespace SpecPreflight

/-! ## §1 An evaluator over `ℚ` for `SExpr` and `SProp'`

`evalQ` follows `SExpr.evalF` (`QParamSpec/QParam/QParamExpr.lean`) case by case. It uses `ℚ`,
because `.div` is exact division there. The result is `none` for a case that has no rational value,
so that such an expression is reported as undecided and never as a wrong number. -/

structure QCtx where
  vars : List (String × Rat) := []
  arrs : List (String × (Nat → Rat)) := []
  deriving Inhabited

def QCtx.look (c : QCtx) (s : String) : Rat :=
  match c.vars.find? (fun p => p.1 == s) with | some p => p.2 | none => 0

def QCtx.lookArr (c : QCtx) (nm : String) (j : Nat) : Rat :=
  match c.arrs.find? (fun p => p.1 == nm) with | some p => p.2 j | none => 0

def QCtx.wv (c : QCtx) (v : String) (x : Rat) : QCtx := { c with vars := (v, x) :: c.vars }

/-- The floor, as in `toI` of `evalF`. -/
def qFloor (q : Rat) : Int := Int.fdiv q.num (q.den : Int)

/-- The floor, with negative values mapped to 0, as in `toN` of `evalF`. -/
def qToN (q : Rat) : Nat := (qFloor q).toNat

/-- A power with an integer exponent, as in the `.pow` case of `evalF`. As in Lean, 0 to a negative
power is 0. -/
def qzpow (a : Rat) (e : Int) : Rat :=
  if 0 ≤ e then a ^ e.toNat
  else if a == 0 then 0 else (1 / a) ^ (-e).toNat

/-! ### `b^e mod m` by repeated squaring

The value is that of `(b^e) % m` for natural numbers. A `requires` can contain a Fermat condition
such as `powMod(g, p - 1, p) = 1`, and building `g^(p-1)` first takes too long for a five-digit `p`.
`natModPowAgrees` compares both ways of computing when `--controls` runs. -/

def natModPowGo (m : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0,     _, _, acc => acc
  | (f+1), b, e, acc =>
      if e == 0 then acc
      else natModPowGo m f (b * b % m) (e / 2) (if e % 2 == 1 then acc * b % m else acc)

/-- `b^e % m`. The fuel `log2 e + 2` suffices for every `e`, since each step halves the exponent. -/
def natModPow (b e m : Nat) : Nat :=
  if m ≤ 1 then 0 else natModPowGo m (Nat.log2 e + 2) (b % m) e 1

/-- The comparison in `.iteCmp`. As in `evalF`, it compares the values without rounding. -/
def qcmpRaw : CmpOp → Rat → Rat → Bool
  | .eq, x, y => x == y
  | .ne, x, y => x != y
  | .lt, x, y => x < y
  | .le, x, y => x ≤ y
  | .gt, x, y => y < x
  | .ge, x, y => y ≤ x

/-- The comparison in a proposition. As in `SProp'.holds`, it compares the floors of the values. -/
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

/-- The largest range of a sum, product or quantifier that is evaluated. A longer one gives `none`.
-/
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
  -- Exact division.
  | f, c, .div a b      =>
      match evalQ de f c a, evalQ de f c b with | some x, some y => some (x / y) | _, _ => none
  | f, c, .fdiv a b     =>
      match evalQ de f c a, evalQ de f c b with
      | some x, some y =>
          let xi := qFloor x; let yi := qFloor y
          some (if yi = 0 then 0 else ((Int.fdiv xi yi : Int) : Rat))
      | _, _ => none
  -- `b^e % m` uses `natModPow` if the base and the exponent are natural numbers and the modulus is
  -- positive. All other cases compute the power first.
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
  -- Only the expansion of a `define` uses fuel, as in `evalF`, because a `define` can be recursive.
  | 0,     _, .app _ _  => none
  | (f+1), c, .app nm args =>
      match de.find? (fun p => p.1 == nm) with
      -- `evalF` reads an undeclared name as 0. Here it gives `none`, so that a missing `define` is
      -- noticed.
      | none => none
      | some (_, d) =>
          let ovals := args.map (fun a => evalQ de f c a)
          if ovals.any (fun o => o.isNone) then none
          else
            let vals := ovals.map (fun o => o.getD 0)
            evalQ de f { c with vars := (d.params.zip vals) ++ c.vars } d.body
  -- The other cases are analytic functions, amplitudes and `bandRead`, which reads a classical
  -- register.
  | _, _, _             => none

/-- Conjunction in three-valued logic, with `none` for undecided. -/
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
                          | some false => some false          -- one false case decides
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
  -- `∀α` ranges over amplitude families, which a finite search cannot decide.
  | _, _, .allAmp _ _  => none

/-! ## §2 Conjuncts

A `requires` is evaluated conjunct by conjunct, so that the report can name the one that fails. -/

def conjuncts : SProp' → List SProp'
  | .and l r => conjuncts l ++ conjuncts r
  | p        => [p]

/-- Whether the proposition has a quantifier. `orderedConjuncts` puts such conjuncts last, because
they cost more to evaluate and most points fail an earlier one. -/
def isQuantified : SProp' → Bool
  | .allLt _ _ _ | .exLt _ _ _ | .allAmp _ _ => true
  | .not p => isQuantified p
  | .and l r | .or l r | .imp l r | .iff l r => isQuantified l || isQuantified r
  | _ => false

def orderedConjuncts (p : SProp') : List SProp' :=
  let cs := conjuncts p
  cs.filter (fun c => !isQuantified c) ++ cs.filter isQuantified

/-- The variables and arrays that an expression mentions, without the variables bound by its own
sums and products. -/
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

/-- The value of a `requires` at a point, the index of the first false conjunct, and the indices of
the undecided conjuncts before it. -/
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

/-! ## §3 The candidate values

The name of a parameter suggests its role (`roleOf`), and the role orders the values to try. This is
only a guess: `a` is a wire index in `cuccaroMAJ` and an address in `lookupPP`. The `requires` of
the block decides whether a point is used. -/

inductive Role where | offs | strd | konst | size
  deriving DecidableEq, Repr

/-- The distance between the zones in which offsets are placed. A wire index does not change the
cost, so the zones can be far apart. Then conjuncts such as `A + width ≤ B` hold at the first point.
-/
def zoneW : Nat := 4096

def containsSub (hay needle : String) : Bool := (hay.splitOn needle).length > 1

def offsetMarks : List String :=
  ["base", "wire", "zone", "off", "idx", "anc", "anz", "rec", "addr", "ctrl"]

def offsetExact : List String :=
  ["cb", "qa", "qb", "qz", "qx", "qc", "qm", "qcat", "a", "b", "cin", "pplow", "pphigh",
   "top", "flag", "mb", "s", "j"]

/-- Names of constants. Case matters, since `N` is a modulus and `n` a width. `d` is not in the
list, because `unaryQROMSegCoh` has a loop over `2^d`. -/
def konstExact : List String := ["N", "Ninv", "cst", "cstInv", "modulus", "p", "P"]

def roleOf (nm : String) : Role :=
  let l := nm.toLower
  if konstExact.contains nm then .konst
  else if l == "st" || containsSub l "stride" then .strd
  else if offsetMarks.any (fun m => containsSub l m) || offsetExact.contains l then .offs
  else .size

/-- The values to try for a role, the most likely first. For an offset the list starts with its own
zone `k` and goes on with the others. -/
def pool (r : Role) (k : Nat) : List Nat :=
  match r with
  -- There must be at least as many zones as offsets. Otherwise two registers get the same address.
  | .offs  => (List.range 24).map (fun i => ((k + i) % 24) * zoneW)
  | .strd  => [1, 2, 3]
  -- Sizes are at most 6, because some occur as exponents, and the cost folds a loop of `2^n` steps.
  | .size  => [2, 3, 4, 1, 5, 6, 0]
  | .konst => [3, 5, 7, 9, 11, 15, 1, 2, 4, 21, 33]

/-- All values, sizes first. This list is used if the search by role finds no point. -/
def poolWide (k : Nat) : List Nat :=
  pool .size k ++ pool .strd k ++ pool .konst k ++ pool .offs k

def nextRand (s : Nat) : Nat := (s * 1103515245 + 12345) % 2147483648

/-- A cheap hash of two numbers. -/
def hash2 (a b : Nat) : Nat := nextRand (nextRand (a * 2654435761 + b * 40503 + 7))

/-! ## §4 The price of the circuit -/

def fuelLadder : List Nat := [24, 48, 96, 160, 240]

inductive PriceResult where
  | ok      (fuel : Nat) (c : Cost)
  | ungroun                                   -- a `.call` is left at every fuel
  | refused (fuel : Nat)                      -- no `.call` is left, but `cost?` is `none`
  | unstable (f1 f2 : Nat)                    -- the cost changes with more fuel
  | freeName (fuel : Nat) (names : List String)

/-- The cost of the elaborated circuit, or the reason why there is none.

`Circ.cost?` is `none` if a `.call` is left, so a circuit with calls is elaborated again with more
fuel. A circuit without calls can still contain a free name, which `GExpr.eval` would read as 0, so
its free names are compared with the environment. The cost must also be the same with 16 more units
of fuel. -/
def priceAt (genv : GadgetEnv) (aenv : ArrEnv) (env : VarEnv) (subject : Circ) :
    List Nat → PriceResult
  | [] => .ungroun
  | f :: rest =>
      let el := elabAt genv aenv f env subject
      if el.hasCall then priceAt genv aenv env subject rest
      else
        let free := (el.freeVars (env.map (·.1))).eraseDups
        if !free.isEmpty then
          -- More fuel can remove the free name.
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

/-! ## §5 Points and tables -/

structure Point where
  /-- parameter names and values, in the order of declaration -/
  vals    : List (String × Nat)
  /-- the values of the `∀` binders of the block -/
  binders : List (String × Nat)
  /-- whether the point was found only with the values of `poolWide` -/
  wide    : Bool
  /-- The indices of the conjuncts that are undecided at this point. It is empty unless
  `--relax-undecidable` is given, and the report lists these conjuncts. -/
  skipped : List Nat := []
  deriving Inhabited

/-- One key at one point. `spec` is `none` if the row cannot be evaluated. -/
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

/-! ### The contents of the arrays

Every array of the file gets a table. The tables of different arrays differ, so that a row that
reads the wrong array can be noticed. With `--table zero` all entries are 0; this shows whether a
gap depends on the tables.

The default table `fine` has period 8. A row that sums a whole number of periods has the same value
for every start of the window, so an error in the start is not seen. `sumWindowWarnings` reports
this case, and `--table coarse`, with period 512, avoids it.

All entries of these tables are below 8. `--arr` sets the contents of an array when `requires` needs
other values; `--pin` sets scalar parameters only. -/

inductive TableKind where | fine | coarse | zero
  deriving DecidableEq, Repr, Inhabited

def TableKind.tag : TableKind → String
  | .fine => "fine" | .coarse => "coarse" | .zero => "zero"

def TableKind.formula : TableKind → String
  | .fine => "(7j + 3 + 5k) % 8" | .coarse => "(j/64 + 5k) % 8" | .zero => "0"

/-- Entry `j` of the table for the `k`-th array. -/
def tableFn : TableKind → Nat → Nat → Nat
  | .fine,   k, j => (7 * j + 3 + 5 * k) % 8
  | .coarse, k, j => (j / 64 + 5 * k) % 8
  | .zero,   _, _ => 0

/-- The largest period that `measuredPeriod` looks for. -/
def periodCap : Nat := 1024
/-- The number of rows that `measuredPeriod` reads. Even the largest period is compared over 3072
rows. -/
def periodProbe : Nat := 4096

/-- The smallest period up to `periodCap` that holds on the first `periodProbe` rows, or `none`.
Every candidate is tested on the whole window. A few multiples of the candidate are not enough:
`coarse` is constant on the first 64 rows and would seem to have period 1. -/
def measuredPeriod (f : Nat → Nat) : Option Nat :=
  (List.range periodCap).findSome? (fun i =>
    let p := i + 1
    if (List.range (periodProbe - p)).all (fun j => f j == f (j + p)) then some p else none)

/-- The function with its first `n` values stored in an array. -/
def memoTable (n : Nat) (f : Nat → Nat) : Nat → Nat :=
  let a : Array Nat := (Array.range n).map f
  fun j => if j < a.size then a[j]! else f j

/-- What `--arr` can assign to an array: a `define` of the file with one parameter, plus a constant,
or a list of values. The `define` is evaluated without arrays, so one that itself reads an array,
such as `pAt(i) = Pmod[i]` in `Gidney2025.prog`, gives 0 there. -/
inductive ArrSpec where
  | gen  (defName : String) (off : Int)     -- `f`, `f-1`, `f+3`
  | lits (vs : List Nat)                    -- `3,5,7`, repeated
  deriving Repr, Inhabited

def ArrSpec.render : ArrSpec → String
  | .gen d o => if o == 0 then s!"{d}(j)" else if o < 0 then s!"{d}(j) - {-o}" else s!"{d}(j) + {o}"
  | .lits vs => s!"cycle{vs}"

/-- Reads `NAME=f`, `NAME=f-1`, `NAME=f+3` or `NAME=3,5,7`. -/
def parseArrSpec (s : String) : Option (String × ArrSpec) :=
  match s.splitOn "=" with
  | [nm, rhs] =>
      if rhs == "" then none
      else if (rhs.splitOn ",").all (fun t => t != "" && (t.toNat?).isSome) then
        some (nm, .lits ((rhs.splitOn ",").filterMap (·.toNat?)))
      else
        -- the name of a `define`, with an optional `-k` or `+k`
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

/-- The tables for the arrays `names`. An `--arr` option that names an unknown array or function, or
a function that cannot be evaluated or is negative, is an error. -/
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
            -- `raw` reads an undecided value as 0, so check that the first 32 values are defined.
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
  -- An `--arr` option for an array that the file does not declare is an error.
  let unknown := ovr.filter (fun p => !names.contains p.1)
  if !unknown.isEmpty then
    throw s!"--arr named array(s) {unknown.map (·.1)} that this `.prog` does not declare; \
it declares {names}"
  return out

def aenvOf (ts : List TableInfo) : ArrEnv := ts.map (fun t => (t.name, t.fn))

def arrsOf (ts : List TableInfo) : List (String × (Nat → Rat)) :=
  ts.map (fun t => (t.name, fun j => ((t.fn j : Nat) : Rat)))

/-- The variables at a point: the binders, the parameters of the unit and `dim`. -/
def ctxOfPoint (arrs : List (String × (Nat → Rat))) (dim : Nat) (p : Point) : QCtx :=
  { vars := (p.binders.map (fun q => (q.1, ((q.2 : Nat) : Rat))))
              ++ (p.vals.map (fun q => (q.1, ((q.2 : Nat) : Rat))))
              ++ [("dim", ((dim : Nat) : Rat))]
  , arrs := arrs }

/-! ### Printing a conjunct

`ppP` prints the parsed proposition in the notation of the `.prog` files, so the report shows what
was evaluated. -/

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

/-! ### Windows that are a multiple of the period

`cxTable(a, W, tOff) = Σ s < 2^a . popCountBelow(W, Tanf[tOff + s])` in `Gidney2025.prog` sums over
`2^a` consecutive rows. If `2^a` is a multiple of the period of the table, the sum does not depend
on `tOff`, and AGREES says nothing about `tOff`. The functions below find such sums in the
`resource` row, also inside `define`s, and `sumWindowWarnings` prints a warning. The warning does
not mean that the row is wrong. -/

/-- The arrays that an expression reads at an index with one of the names `tn`. The walk follows
`define` calls: if an argument contains such a name, the parameter is added to the names. -/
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

/-- `(array, window width)` for every sum in the expression whose variable moves an array index, at
the point `c`. Only the expansion of a `define` uses fuel. -/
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
  -- A `define` can be recursive, so this case uses fuel.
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

/-- A warning for every summed window whose width is a multiple of the measured period of its table.
-/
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

/-- Values given by `--pin`. They are for blocks whose `requires` is too strict for the search. A
pinned point is still checked against the whole `requires`. -/
abbrev Pins := List (String × Nat)

/-! ### The order of the zones

The zones follow the order that `requires` demands, not the order of declaration. For example,
`CainXu2026.prog` declares `addrZone` before `ancZone`, but its `cxLayout` places `ancZone` first.
Every conjunct `A + … ≤ B` or `A + … < B` with one offset on each side gives an edge from `A` to
`B`, and the zones are numbered along the longest paths. Offsets without edges keep the order of
declaration. -/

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

/-- Raise the rank of the target of every edge above that of its source, `n` times. On a graph with
`n` nodes and no cycle this gives the longest paths. -/
def relaxRanks (edges : List (String × String)) : Nat → List (String × Nat) → List (String × Nat)
  | 0, r => r
  | (n+1), r =>
      let r' := edges.foldl (fun (acc : List (String × Nat)) e =>
        let rx := ((acc.find? (fun p => p.1 == e.1)).map (·.2)).getD 0
        let ry := ((acc.find? (fun p => p.1 == e.2)).map (·.2)).getD 0
        if ry ≤ rx then acc.map (fun p => if p.1 == e.2 then (p.1, rx + 1) else p) else acc) r
      relaxRanks edges n r'

/-- A zone number for every offset parameter, all different. -/
def zoneSlots (params : List String) (cs : List SProp') : List (String × Nat) :=
  let offs := params.filter (fun p => roleOf p == Role.offs)
  let ranks := relaxRanks (offsetEdges params cs) offs.length (offs.map (fun o => (o, 0)))
  -- Equal ranks are ordered by declaration, so two offsets never share a zone.
  let keyed := offs.zipIdx.map (fun q =>
    (q.1, (((ranks.find? (fun p => p.1 == q.1)).map (·.2)).getD 0, q.2)))
  let sorted := (keyed.toArray.qsort (fun a b =>
    a.2.1 < b.2.1 || (a.2.1 == b.2.1 && a.2.2 < b.2.2))).toList
  sorted.zipIdx.map (fun q => (q.1.1, q.2))

/-- The parameter values of trial `t`. The parameter `primary` gets the value `pv`. -/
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
      -- Trial 0 takes the first value for every parameter. The trials below 64 change only some
      -- parameters, since often a single conjunct fails.
      let seed := hash2 t i
      let keepDefault := (seed / 64) % 4 != 0 && t < 64
      if keepDefault then (nm, pl.headD 2)
      else (nm, pl.getD (seed % pl.length) 2)))

/-- Values for the binders: 0 in trial 0, then values below 4. -/
def sampleBinders (bs : List (String × Option SExpr)) (t : Nat) : List (String × Nat) :=
  bs.zipIdx.map (fun q =>
    if t == 0 then (q.1.1, 0)
    else
      (q.1.1, (hash2 (t + 991) q.2) % 4))

/-- Whether the values of the binders lie below their bounds. A block says nothing about other
values. -/
def bindersInRange (de : DefEnv) (fuel : Nat) (c : QCtx) (bs : List (String × Option SExpr))
    (vals : List (String × Nat)) : Option Bool :=
  bs.foldl (fun acc b =>
    match b.2 with
    | none    => acc                       -- `∀α` has no bound
    | some bd =>
        match evalQ de fuel c bd with
        | none    => kAnd acc none
        | some bv =>
            let v := ((vals.find? (fun q => q.1 == b.1)).map (·.2)).getD 0
            kAnd acc (some ((v : Int) < qFloor bv))) (some true)

/-! ## §6 The search -/

structure Search where
  found     : List Point
  tried     : Nat
  rejected  : Nat
  undecided : Nat
  /-- how often each conjunct was the first to fail -/
  hist      : List (Nat × Nat)
  /-- how often each conjunct was undecided -/
  uhist     : List (Nat × Nat)

def bumpHist (h : List (Nat × Nat)) (i : Nat) : List (Nat × Nat) :=
  if h.any (fun p => p.1 == i) then h.map (fun p => if p.1 == i then (p.1, p.2 + 1) else p)
  else h ++ [(i, 1)]

def bumpAll (h : List (Nat × Nat)) (is : List Nat) : List (Nat × Nat) :=
  is.foldl bumpHist h

/-! ### Solving equations

The `requires` of a whole program contains equations such as `tSize = 2^(wExp + wMul)` in
`CainXu2026.prog`, which no list of values meets by chance. A conjunct `x = e`, where `x` is a
parameter that does not occur in `e`, determines `x`, so `x` is computed from it. The solved point
is then checked against the whole `requires`. -/

/-- Set every parameter that a conjunct `x = e` determines, once. -/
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
                 -- A negative value is not used. Clamping it to 0 would hide the conflict.
                 if z < 0 then acc
                 else acc.map (fun p => if p.1 == x then (p.1, z.toNat) else p))
    | _ => acc) vals

/-- The parameters that some conjunct determines. The width sweep must not set them, since it would
overwrite the solution. -/
def determinedIn (params : List String) (cs : List SProp') : List String :=
  cs.filterMap (fun c =>
    match c with
    | .cmp .eq (.var x) r => if params.contains x && !(sexprVars r).contains x then some x else none
    | .cmp .eq l (.var x) => if params.contains x && !(sexprVars l).contains x then some x else none
    | _ => none)

/-- Three passes, so that a determined parameter can depend on another one. -/
def solveEqs (de : DefEnv) (arrs : List (String × (Nat → Rat))) (dim : Nat)
    (params : List String) (cs : List SProp') (binders : List (String × Nat))
    (vals : List (String × Nat)) : List (String × Nat) :=
  let v1 := solvePass de arrs dim params cs binders vals
  let v2 := solvePass de arrs dim params cs binders v1
  solvePass de arrs dim params cs binders v2

/-- Search for one point that meets `requires`, with `primary` set to `pv`, in at most `budget`
trials. With `relax` a point is also accepted if some conjuncts are undecided and none is false;
their indices go into `Point.skipped`. The controls never use `relax`. -/
def searchGo (de : DefEnv) (arrs : List (String × (Nat → Rat))) (dim : Nat)
    (params : List String) (bs : List (String × Option SExpr)) (cs : List SProp')
    (primary : Option String) (pv : Nat) (wide : Bool) (pins : Pins) (relax : Bool) :
    Nat → Nat → Search → Search
  | 0,          _, s => s
  | (budget+1), t, s =>
      -- Every sample is tried twice, first with the equations solved and then as it is, because
      -- solving can spoil a point when two conjuncts determine each other.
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
            -- No conjunct is false, and at least one is undecided.
            if relax && bOK != some false then
              { s with found := s.found ++ [{ pt with skipped := und }]
                     , uhist := bumpAll s.uhist und }
            else
            searchGo de arrs dim params bs cs primary pv wide pins relax budget (t+1)
              { s with undecided := s.undecided + 1, uhist := bumpAll s.uhist und }

/-- The widths of the sweep. A single point does not tell a wrong constant from a wrong coefficient
or exponent. Over several widths a constant gap points to a wrong price of one operation, and a
varying gap to a coefficient or an exponent. -/
def widthLadder : List Nat := [2, 3, 4, 5, 6, 1]

/-- The parameter that the sweep sets: the first one with the role of a size. -/
def primaryOf (pins : Pins) (cs : List SProp') (params : List String) : Option String :=
  -- A pinned or determined parameter has only one value, so it cannot be swept.
  let det := determinedIn params cs
  (params.find? (fun p => roleOf p == Role.size && !pins.any (fun q => q.1 == p)
                          && !det.contains p))

def collectPoints (de : DefEnv) (arrs : List (String × (Nat → Rat))) (dim : Nat)
    (params : List String) (bs : List (String × Option SExpr)) (cs : List SProp')
    (want : Nat) (trials : Nat) (pins : Pins) (relax : Bool) : Search :=
  let prim := primaryOf pins cs params
  let rungs := match prim with
               | none   => [0]                     -- no size parameter
               | some _ => widthLadder.take (want + 2)
  let s0 : Search := { found := [], tried := 0, rejected := 0, undecided := 0, hist := []
                     , uhist := [] }
  let narrow := rungs.foldl (fun s pv =>
      if s.found.length ≥ want then s
      else searchGo de arrs dim params bs cs prim pv false pins relax trials 0 s) s0
  if narrow.found.length ≥ 1 then narrow
  else
    -- No point was found by role, so try all values for every parameter. The report says so.
    rungs.foldl (fun s pv =>
      if s.found.length ≥ want then s
      else searchGo de arrs dim params bs cs prim pv true pins relax (trials * 2) 0 s) narrow

/-! ## §7 The report -/

def specKeyAt (de : DefEnv) (b : SpecBlock) (k : ResKey) (c : QCtx) : Option (Option Int) :=
  (b.resource.find? (fun p => p.1 == k)).map (fun p => (evalQ de 48 c p.2).map qFloor)

/-- The keys of the row at one point that `specCostOK` compares. -/
def rowsAt (de : DefEnv) (b : SpecBlock) (c : QCtx) (cost : Cost) : List KeyRow :=
  fiveKeys.filterMap (fun q =>
    match specKeyAt de b q.1 c with
    | none      => none                       -- key not in the block
    | some sv   => some { key := q.2, spec := sv, circ := costKey cost q.1 })

/-! ### The reasons for UNPRICEABLE

* `grid`: the search found no point. More trials or a `--pin` can help.
* `repr`: the program cannot price the circuit at the points it found, or the file has no such
  gadget or program. More trials do not help.
* `eval`: a conjunct or a key cannot be evaluated over `ℚ`.

None of them says that the row is wrong, and AGREES does not say that it is proved. -/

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
  missing : List String            -- keys not in the block
  tried   : Nat
  rejected : Nat
  undecided : Nat
  usedWide : Bool
  /-- the parameter that the width sweep set -/
  prim    : Option String := none
  /-- the conjuncts that were undecided at the points used -/
  relaxed : List String := []
  /-- warnings about windows that are a multiple of the period -/
  warns   : List String := []

def verdictTag : Verdict → String
  | .agrees => "AGREES"
  | .diverges ks => s!"DIVERGES [{String.intercalate ", " ks}]"
  | .unpriceable w => s!"UNPRICEABLE {w.tag} — {w.detail}"

/-- The gap between circuit and row for each width. See `widthLadder` for how to read its shape. -/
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

/-! ## §8 Measuring a block -/

open Exercise.Parser

/-- The circuit that a block describes: a gadget call or the body of a program. -/
inductive Subject where
  | subj (circ : Circ)
  | absent

/-- The parameters of the gadget, which become the arguments of the call. The list is empty for a
program, whose parameters are read from the environment. -/
def ownParamsOf (f : ProgFile) (unit : String) : Option (List String) :=
  match f.gadgets.find? (fun g => g.name == unit) with
  | some g => some g.params
  | none =>
      if (f.programs.any (fun p => p.name == unit)) || unit == f.progName then some []
      else none

/-- The `params` of the file that the block mentions and the gadget does not declare. They are part
of the point and are passed in the environment. For example, `scatterBand()` in `Gidney2025.prog`
has no parameters of its own and reads `maskBits`; an unbound `maskBits` would be read as 0. -/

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
  /-- trials for each width; every sample takes two -/
  trials : Nat := 800
  pins   : Pins := []
  /-- the table for arrays without an `--arr` option -/
  table  : TableKind := .fine
  /-- the arrays set by `--arr` -/
  arrOvr : List (String × ArrSpec) := []
  /-- accept points with undecided conjuncts; see `searchGo` -/
  relax  : Bool := false
  deriving Inhabited


/-- Measure one block. The negative control calls this function with a changed copy of a block, so
no `.prog` file has to be edited. -/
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
      -- Show the three most frequent conjuncts. The most frequent one alone is often a conjunct
      -- that the solver meets in every second trial.
      let showTop := fun (h : List (Nat × Nat)) =>
        ((h.toArray.qsort (fun a bb => a.2 > bb.2)).toList.take 3).map (fun p =>
          let txt := match cs[p.1]? with | some c => showConjunct c | none => "?"
          s!"{p.2}× [{txt}]")
      let top  := showTop srch.hist
      let utop := showTop srch.uhist
      -- If most points were undecided, more trials do not help, so the reason is `eval`.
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
            -- The gadget's own parameters are in the call. The others go into the environment.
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
      -- The conjuncts that were undecided at the points used.
      let relaxedTxt := ((srch.found.map (·.skipped)).flatten).eraseDups.map (fun i =>
        match cs[i]? with | some c => showConjunct c | none => "?")
      if oks.isEmpty then
        -- More points do not help when pricing fails, so the reason is `repr`.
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
  -- Always print the conjuncts that were not enforced, because the verdict is then weaker.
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

/-! ## §9 Loading a file, and the checks of the program itself -/


structure Loaded where
  file : ProgFile
  de   : DefEnv
  /-- the table of every array, with its period and origin -/
  tables : List TableInfo
  blocks : List SpecBlock          -- the blocks with a `resource` row


/-- Load a `.prog` file. The tables are built here, because a function named by `--arr` is a
`define` of the file. -/
def load (path : String) (o : Opts) : IO (Except String Loaded) := do
  let src ← try FormalRV.QParamSpec.Core.SourceLoad.loadProg path
            catch e => pure s!"\x00{e}"
  if src.startsWith "\x00" then return .error s!"SOURCE UNREADABLE — {(src.drop 1).take 160}"
  -- `parseChecked` is also what `prog_def` uses. `parseFile` alone accepts files that `checkFile`
  -- refuses.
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

/-- Compare `natModPow` with `(b^e) % m` for all `b`, `e` and `m` below 12 with `m > 1`. -/
def natModPowAgrees : Except String Unit := do
  for b in List.range 12 do
    for e in List.range 12 do
      for m in List.range 12 do
        if m > 1 then
          let slow := (b ^ e) % m
          let fast := natModPow b e m
          if slow != fast then
            throw s!"natModPow {b} {e} {m} = {fast} but ({b}^{e}) % {m} = {slow}"
  -- One comparison with a large exponent.
  let p := 35597
  if natModPow 2 (p - 1) p != (2 ^ (p - 1)) % p then
    throw s!"natModPow disagrees at the Fermat scale (b=2, e={p-1}, m={p})"
  -- 35597 is prime, so by Fermat's theorem the result is 1.
  if natModPow 2 (p - 1) p != 1 then
    throw s!"natModPow 2 {p-1} {p} = {natModPow 2 (p-1) p}, but Fermat says 1"
  return ()

/-- Compare `measuredPeriod` with known periods. The function `stair` is constant on the first 100
rows and has period 700. -/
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

/-- The block with 1 added to one key of its `resource` row. The negative control measures it and
demands DIVERGES for this key and for no other. -/
def perturb (b : SpecBlock) (k : ResKey) : SpecBlock :=
  { b with resource := b.resource.map (fun p => if p.1 == k then (p.1, .add p.2 (.lit 1)) else p) }

def runOneNegative (l : Loaded) (o : Opts) (agreeing : List (SpecBlock × BlockReport))
    (key : ResKey) (keyName : String) : IO Bool := do
  -- the first block that agrees and has the key
  let target := agreeing.find? (fun p => p.1.resource.any (fun r => r.1 == key))
  match target with
  | none =>
      IO.println s!"  ✗ no agreeing block carries a `{keyName}` key — the control CANNOT RUN, and \
that is a failure of the control, not a pass"
      return false
  | some (b, _) =>
      let b' := perturb b key
      -- Check that the key was changed.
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
            -- The row is larger by 1, so the gap must be -1 at every point.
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

/-- Run the negative control for `clifford` and for `toffoli`. Each must be the only key that
diverges. -/
def runNegativeControl (l : Loaded) (o : Opts) (agreeing : List (SpecBlock × BlockReport)) :
    IO Bool := do
  IO.println ""
  IO.println "════ NEGATIVE CONTROL — a checker that cannot FAIL proves nothing ════"
  let a ← runOneNegative l o agreeing .clifford "clifford"
  let b ← runOneNegative l o agreeing .toffoli "toffoli"
  IO.println (if a && b then "  ✔✔ both single-key perturbations fired on their OWN key alone"
              else "  ✗✗ THE NEGATIVE CONTROL FAILED — nothing above it can be trusted")
  return (a && b)

/-! ## §10 The positive controls

The controls are columns that are proved in Lean. For a gadget `<g>` the theorem
`<g>_R_count_parsed_holds` in `FormalRV/Audit` states that the circuit has a cost and that the cost
meets `specCostOK`. If such a column diverges here, this program is wrong. A name in these lists
that matches no block with a `resource` row makes the run fail. -/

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

/-! ### Names read from the proofs

`resolveControls` adds the names of the theorems `<g>_R_count_parsed_holds` that it finds in the
file given in `paperFiles`, `Resource/Logical/Summary/ResourceProof.lean` of the paper. These files
contain no such theorem: the theorems are in the folders `Resource/Logical/Gadgets` and, for GE2021,
also `Resource/Logical/Runway`. So the search adds nothing, and the lists above decide which
controls run. -/

def provedSuffix : String := "_R_count_parsed_holds"

/-- The gadget names of the theorems `<g>_R_count_parsed_holds` in a Lean file, read as text. -/
def scrapeProved (path : String) : IO (List String) := do
  if !(← System.FilePath.pathExists path) then return []
  let src ← IO.FS.readFile path
  return ((src.splitOn "
").filterMap (fun ln =>
    if ln.startsWith "theorem " then
      let nm := (ln.drop 8).takeWhile (fun c => c.isAlphanum || c == '_')
      if nm.endsWith provedSuffix then some ((nm.dropEnd provedSuffix.length).toString) else none
    else none)).eraseDups

/-- The names to run and the names of the fixed list that the file does not contain. -/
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

/-! ## §11 The command line -/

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
      -- Names from `--only` or from the controls that match no block.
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
      -- An unknown name of a table is reported, and `fine` is used.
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
    -- A control must check every conjunct, so `--relax-undecidable` is ignored here.
    if o.relax then
      IO.println "  ⚠ --relax-undecidable IGNORED for --controls: a control must run STRICT."
    o := { o with relax := false }
    -- Every verdict depends on `natModPow`, so stop if it is wrong.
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
    | .ok _ => IO.println "  ✔ measuredPeriod agrees with 8 known periods, including a series constant on [0, 100) whose period is 700"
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
      /- A name of the fixed list that matches no block with a `resource` row makes the run fail. A
      name read from the proofs that matches no block is only printed, since its spec block can be
      in another file. -/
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

    /- Exit with 1 if a control fails. -/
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
