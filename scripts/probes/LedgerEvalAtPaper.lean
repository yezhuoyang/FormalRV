/-
  scripts/probes/LedgerEvalAtPaper.lean — ★ EVALUATE A PROVED `resource` LINE AT A CHOSEN POINT.

  Built for `FormalRV/Audit/RESOURCE_LEDGER.md`: the ledger has to state OUR number at the
  PAPER's own parameters, and the only honest source for it is the `resource` expression the
  campaign actually PROVED — i.e. the one `parseSpecFile` returns, not a re-typed formula.

  ⚠ §1 below (from `import` to the end of `evalQ`) is a BYTE COPY of
  `scripts/lean_checks/ProbeSpecPreflight.lean:67-270` — the ℚ shadow of `SExpr.evalF` that file calibrates
  with `--controls` against every welded column.  It is copied rather than retyped precisely so
  that no transcription can drift; re-copy it if the original moves.

  USAGE
      lake env lean --run scripts/probes/LedgerEvalAtPaper.lean <file.prog> <unit> k=v k=v ...
      ... --keys toffoli,t,meas          -- restrict (clifford lines can be minutes)
      ... --fuel 64,128                  -- fuel-stability check (default 64,96)
      ... --arr T=0                      -- bind a declared array to the constant 0

  ★ Fuel 64 is not decoration: every `specCostOK` in the three `Audit/*/ResourceProof.lean`
  files is stated at fuel `64`, so 64 is the number the THEOREM is about.
-/
import FormalRV.QParam.Elab
import FormalRV.QParamSpec.Parser
import FormalRV.QParamSpec.QParamParser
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

end SpecPreflight

open SpecPreflight
open Exercise.Parser

/-! ## §2 THE DRIVER — one parsed `spec` block, one point, the five `Cost` keys -/

def keyName : ResKey → String
  | .toffoli => "toffoli" | .t => "t" | .clifford => "clifford" | .rot => "rot"
  | .meas => "meas" | .depth => "depth" | .toffdepth => "toffdepth" | .width => "width"
  | .ops => "ops" | .qubits => "qubits"

/-- Print an exact ℚ as an integer when it is one, else as `num/den ≈ float`. -/
def showQ (q : Rat) : String :=
  if q.den == 1 then toString q.num else s!"{q.num}/{q.den} ≈ {(Float.ofInt q.num) / (Float.ofNat q.den)}"

def parseAssign (s : String) : Option (String × Int) :=
  match s.splitOn "=" with
  | [k, v] => (v.trim.toInt?).map (fun n => (k.trim, n))
  | _ => none

def main (args : List String) : IO Unit := do
  let mut path := ""
  let mut unit := ""
  let mut asg  : List (String × Rat) := []
  let mut keys : List String := ["toffoli", "t", "clifford", "rot", "meas", "qubits"]
  let mut fuels : List Nat := [64, 96]
  let mut arrs : List (String × (Nat → Rat)) := []
  let mut ptsFile := ""
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--keys" :: v :: tl => keys := (v.splitOn ",").map String.trim; rest := tl
    | "--fuel" :: v :: tl =>
        fuels := ((v.splitOn ",").map (fun s => (s.trim.toNat?).getD 64)); rest := tl
    | "--file" :: v :: tl => ptsFile := v; rest := tl
    | "--arr" :: v :: tl =>
        match v.splitOn "=" with
        | [nm, c] => arrs := (nm.trim, fun _ => ((c.trim.toInt?).getD 0 : Int)) :: arrs
        | _ => pure ()
        rest := tl
    | a :: tl =>
        if a.contains '=' then
          match parseAssign a with
          | some (k, v) => asg := (k, (v : Rat)) :: asg
          | none => IO.println s!"⚠ cannot parse assignment `{a}`"
        else if path == "" then path := a
        else unit := a
        rest := tl
    | [] => rest := []
  if path == "" || unit == "" then
    IO.println "usage: <file.prog> <unit> k=v ... [--keys ...] [--fuel ...] [--arr T=0] [--file pts.txt]"
    return
  -- ★ MANY POINTS IN ONE PROCESS: each line of `--file` is a whitespace-separated `k=v` list,
  --   merged over the command-line assignments.  A sweep run in one process is the same parse
  --   for every row, which is the point.
  let extraPts : List (List (String × Rat)) ←
    if ptsFile == "" then pure [[]] else do
      let txt ← IO.FS.readFile ptsFile
      pure (((txt.splitOn "
").map (fun ln =>
        ((ln.splitOn " ").filterMap (fun w =>
          (parseAssign w.trim).map (fun kv => (kv.1, (kv.2 : Rat))))))).filter (fun l => !l.isEmpty))
  let src ← FormalRV.QParamSpec.Core.SourceLoad.loadProg path
  -- ★ `parseChecked` FIRST — the door `prog_def` uses.  A file it refuses is not the file the
  --   theorems are about, and reporting a number off a `parseFile`-only read is exactly the
  --   "wrong door" defect this tree has already paid for.
  match parseChecked src with
  | .error e => IO.println s!"parseChecked REFUSED — {e.take 300}"
  | .ok _ =>
  match FormalRV.QParamSpec.QParamSpec.Parser.parseSpecFile src with
  | .error e => IO.println s!"parseSpecFile REFUSED — {e.take 300}"
  | .ok sf =>
    match sf.specs.find? (fun b => b.unit == unit) with
    | none => IO.println s!"no `spec {unit}` in {path}; have: {(sf.specs.map (·.unit))}"
    | some b =>
      IO.println s!"── {path}  ::  spec {unit}"
      for pt in extraPts do
        let asg' := pt.reverse ++ asg
        let ptStr := String.intercalate " " (asg'.reverse.map (fun p => s!"{p.1}={p.2.num}"))
        IO.println s!"   point: {ptStr}"
        let c : QCtx := { vars := asg', arrs := arrs }
        for (k, e) in b.resource do
          if keys.contains (keyName k) then
            let vals := fuels.map (fun f => evalQ sf.defenv f c e)
            let shown := (fuels.zip vals).map (fun (f, o) =>
              match o with | some q => s!"f{f}={showQ q}" | none => s!"f{f}=UNPRICEABLE")
            let stable := match vals with
              | [] => "—"
              | v0 :: tl => if tl.all (fun v => v == v0) then "STABLE" else "FUEL-UNSTABLE"
            let shownStr := String.intercalate "  " shown
            IO.println s!"     {keyName k}: {shownStr}   [{stable}]"
