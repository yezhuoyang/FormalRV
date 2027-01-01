/-
Check the `resource` row of every `.qppm` spec block against the program in the same file.

For every unit in `corpusUnits` the program parses the `.qppm` text and counts the measurements,
frame updates, magic states and synthesis error in the body of each gadget and of the main program.
It compares the counts with the keys `meas`, `frame`, `magicT` and `synthEps` of the block with the
unit's name, up to associativity and commutativity of `+` and `·`. It also compares the bound of a
`within` suffix with `synthEps`, and it demands the suffix exactly when `synthEps` is not zero.

Only `.ppmRot` contributes to `synthEps`. The bound of a `within ||Tr_anc(.)||_1 <= …` suffix can
also contain logical-error terms, and the program reports such a unit. It does not check the other
clauses of a specification or any key other than these four.

Run: lake env lean --run scripts/lean_checks/CheckQppmSpecs.lean
-/
import FormalRV.QParamPPM.Render
import FormalRV.QParamPPM.File
import FormalRV.Descent.CoherentPPM
import FormalRV.QParamSpecPPM.Surface.SourceSpecs
import FormalRV.QParamSpec.Core.ProgramSource

open FormalRV.QParam.GateLang
open FormalRV.QParamPPM
open FormalRV.QParamSpecPPM.SourceSpecs

/-- The units to check: every unit in `corpusUnits`. -/
def corpus : List String := corpusUnits

/-- The operator-norm suffix of an approximate clause, as the emitter writes it. -/
def withinMark : String := "within ||.|| <= "

/-- The trace-norm suffix, printed for units compiled by the pass chain in `FormalRV/Descent/Passes`
(`QParamSpecPPM/Surface/TraceNormSurface.lean`). Its bound uses the specification syntax, where
floor division is `//`. -/
def traceNormMark : String := "within ||Tr_anc(.)||_1 <= "

/-! ## §1. Normal form up to associativity and commutativity -/

/-- The terms of a sum. -/
partial def addends : GExpr → List GExpr
  | .add a b => addends a ++ addends b
  | e => [e]

/-- The factors of a product. -/
partial def factors : GExpr → List GExpr
  | .mul a b => factors a ++ factors b
  | e => [e]

def isLit : GExpr → Bool
  | .lit _ => true
  | _      => false

/-- Insert into a list that is sorted by the printed form. -/
def insertE (x : GExpr) : List GExpr → List GExpr
  | []      => [x]
  | y :: ys => if x.pretty < y.pretty then x :: y :: ys else y :: insertE x ys

def sortE (l : List GExpr) : List GExpr := l.foldl (fun acc x => insertE x acc) []

/-- The normal form of a count. Sums and products are flattened, their literals folded into one and
the other terms sorted. Every other operation keeps its shape. In particular `-`, which is truncated
on `ℕ`, is not reassociated, since that can change the value. -/
partial def normE : GExpr → GExpr
  | .add a b =>
      let ts := (addends (.add a b)).map normE
      let n := ts.foldl (fun acc t => match t with | .lit m => acc + m | _ => acc) 0
      let rest := sortE (ts.filter (fun t => !isLit t))
      let terms := rest ++ (if n == 0 then [] else [GExpr.lit n])
      match terms with
      | []      => .lit 0
      | t :: ts' => ts'.foldl GExpr.add t
  | .mul a b =>
      let fs := (factors (.mul a b)).map normE
      let n := fs.foldl (fun acc t => match t with | .lit m => acc * m | _ => acc) 1
      if n == 0 then .lit 0 else
      let rest := sortE (fs.filter (fun t => !isLit t))
      let terms := (if n == 1 then [] else [GExpr.lit n]) ++ rest
      match terms with
      | []      => .lit 1
      | t :: ts' => ts'.foldl GExpr.mul t
  | .sub a b     => .sub (normE a) (normE b)
  | .div a b     => .div (normE a) (normE b)
  | .pow a b     => .pow (normE a) (normE b)
  | .mod a b     => .mod (normE a) (normE b)
  | .idx s i     => .idx s (normE i)
  | .ifLt x y a b => .ifLt (normE x) (normE y) (normE a) (normE b)
  | e            => e

/-- Fold the literals with `foldE`, then bring the result to normal form. -/
def canon (e : GExpr) : GExpr := normE (foldE (normE (foldE e)))

/-- Whether the count is the literal zero in normal form. -/
def isZeroE (e : GExpr) : Bool := (canon e).pretty == "0"

/-! ## §2. Reading the spec block -/

/-- The text of the entry `k: v` in the `resource { … }` line. -/
def resourceKey (lines : List String) (k : String) : Option String :=
  match lines.find? (fun l => l.trimAscii.toString.startsWith "resource") with
  | none => none
  | some l =>
      let afterBrace := (l.dropWhile (· != '{')).toString.drop 1
      let inner := (afterBrace.takeWhile (· != '}')).toString
      ((inner.splitOn ",").map (·.trimAscii.toString)).findSome? (fun kv =>
        match kv.splitOn ":" with
        | [a, b] => if a.trimAscii.toString == k then some b.trimAscii.toString else none
        | _      => none)

/-- The bound of the first `within` suffix, in either spelling. -/
def withinOf (lines : List String) : Option String :=
  lines.findSome? (fun l =>
    [withinMark, traceNormMark].findSome? (fun m =>
      match l.splitOn m with
      | [_, rhs] => some rhs.trimAscii.toString
      | _        => none))

/-- The result of comparing a declared count with a counted one. `unreadable` means that the
declared text does not parse, which is not the same as a different count. -/
inductive CmpResult | agree | differs | unreadable
  deriving DecidableEq

def cmpCount (declared : String) (actual : GExpr) : CmpResult :=
  match FormalRV.QParamSpec.ProgParser.parseExpr declared with
  | .error _ => .unreadable
  | .ok d    => if canon d == canon actual then .agree else .differs

structure Fail where
  file : String
  unit : String
  what : String

def checkFile (nm : String) : IO (Nat × List Fail) := do
  -- `resolveQppm` finds the programs under `FormalRV/Examples` and under `FormalRV/Audit`.
  let txt ← FormalRV.ProgramSource.readText (← resolveQppm nm)
  match Parser.parseFile txt with
  | .error e => return (0, [⟨nm, "<file>", "REFUSED BY ITS OWN READER: " ++ (e.take 60).toString⟩])
  | .ok f =>
    let memo := buildMemo f.gadgets
    let mut fails : List Fail := []
    let mut checked := 0
    -- Every gadget and the main program, each against the block with its name.
    let units : List (String × QParamPPMAST) :=
      (f.gadgets.map (fun g => (g.name, g.body))) ++ [("program", f.prog)]
    for (unit, body) in units do
      match f.specs.find? (fun s => s.1 == unit) with
      | none => fails := fails ++ [⟨nm, unit, "NO SPEC BLOCK"⟩]
      | some (_, lines) =>
        let c := (body.countsWith memo).fold
        checked := checked + 1
        -- The four counted keys.
        for (k, actual) in [("meas", c.meas), ("frame", c.frame), ("magicT", c.magicT),
                            ("synthEps", c.synthEps)] do
          match resourceKey lines k with
          | none => fails := fails ++ [⟨nm, unit, s!"resource has no `{k}`"⟩]
          | some d =>
              match cmpCount d actual with
              | .agree => pure ()
              | .unreadable =>
                  fails := fails ++ [⟨nm, unit, s!"{k}: file says `{d}` — UNREADABLE by parseExpr"⟩]
              | .differs =>
                  fails := fails ++
                    [⟨nm, unit, s!"{k}: file says `{d}`, body counts `{(canon actual).pretty}`"⟩]
        -- Without synthesis error the unit must have no bound. Using magic states adds no synthesis
        -- error.
        let exact := isZeroE c.synthEps
        match withinOf lines, exact with
        | none,   false => fails := fails ++
            [⟨nm, unit, s!"synthesises `{(canon c.synthEps).pretty}` and states NO bound \
— exact by omission"⟩]
        | some w, true  => fails := fails ++
            [⟨nm, unit, s!"synthesises nothing yet states a bound `{w}`"⟩]
        | none,   true  => pure ()      -- exact, and no bound
        | some w, false =>
            -- In a specification `//` is floor division and `/` is exact division. In a program
            -- body `/` is floor division. So `//` is translated to `/`, and a single `/` is
            -- refused.
            if (w.replace "//" "").contains '/' then
              fails := fails ++ [⟨nm, unit, s!"within `{w}` divides exactly with `/`; a spec budget spells floor division `//`"⟩]
            else
            match cmpCount (w.replace "//" "/") c.synthEps with
            | .agree => pure ()
            | .unreadable =>
                fails := fails ++ [⟨nm, unit, s!"within `{w}` — UNREADABLE by parseExpr"⟩]
            | .differs =>
                fails := fails ++
                  [⟨nm, unit, s!"within `{w}` ≠ synthEps `{(canon c.synthEps).pretty}`"⟩]
    return (checked, fails)

def main : IO Unit := do
  -- Self-test: each comparison must accept a count that differs only in the order of its terms and
  -- reject a wrong one, and the readers must find the suffixes and the resource keys.
  let realLine := "  ensures      {{ |y⟩_q[b] }}  " ++ withinMark ++ "(n·synthEps[k+1])"
  let checks : List (String × Bool) :=
    [ -- The same count, associated in two ways.
      -- `n-3` and `n-2-1` count as different, because `-` is not reassociated.
      ("reassociation accepted",
        cmpCount "14+(n-2-1)·14" (.add (.lit 1) (.add (.lit 1) (.add (.lit 12)
          (.mul (.sub (.sub (.var "n") (.lit 2)) (.lit 1)) (.lit 14))))) == .agree)
    , ("commutation accepted", cmpCount "3+n" (.add (.var "n") (.lit 3)) == .agree)
    , -- a wrong count
      ("wrong literal rejected", cmpCount "n·8" (.mul (.var "n") (.lit 7)) == .differs)
    , ("wrong term rejected", cmpCount "n+3" (.add (.var "m") (.lit 3)) == .differs)
    , ("monus not reassociated", cmpCount "n-(2-1)" (.sub (.sub (.var "n") (.lit 2)) (.lit 1))
        == .differs)
    , -- the bound of a suffix in the emitter's spelling
      ("bound read off a real line", withinOf [realLine] == some "(n·synthEps[k+1])")
    , ("trace-norm bound read", withinOf ["  ensures {{ |y⟩_q[b] }}  " ++ traceNormMark ++
        "(synthEps[n//2])"] == some "(synthEps[n//2])")
    , ("no bound reads as none", withinOf ["  ensures      {{ |y⟩_q[b] }}"] == none)
    , ("bound value compares", cmpCount "(n·synthEps[k+1])"
        (.mul (.var "n") (.idx "synthEps" (.add (.var "k") (.lit 1)))) == .agree)
    , ("resource key read", resourceKey ["  resource   { meas: 1+2, frame: 9, magicT: 0 }"] "frame"
        == some "9")
    , ("missing key reads none",
        resourceKey ["  resource   { meas: 1+2 }"] "synthEps" == none) ]
  for (nm, ok) in checks do
    if !ok then IO.println s!"[self-test] ⚠ FAILED: {nm}"
  let selfOK := checks.all Prod.snd
  let verdict := if selfOK then s!"{checks.length}/{checks.length} OK" else "FAILED"
  IO.println s!"[self-test] count/bound/key readers accept AC and reject a wrong value: {verdict}"
  if !selfOK then
    IO.println "⚠ self-test FAILED — the checker's own readers are wrong; not reporting"
    return
  let mut totalUnits := 0
  let mut allFails : List Fail := []
  for nm in corpus do
    let (n, fs) ← checkFile nm
    totalUnits := totalUnits + n
    allFails := allFails ++ fs
    let mark := if fs.isEmpty then "OK  " else "FAIL"
    IO.println s!"  {mark}  {nm}: {n} units checked, {fs.length} problem(s)"
  IO.println ""
  if allFails.isEmpty then
    IO.println s!"ALL SPECS AGREE WITH THEIR PROGRAMS — {totalUnits} units across {corpus.length} files"
  else
    IO.println s!"{allFails.length} PROBLEM(S) across {totalUnits} units:"
    for x in allFails.take 40 do
      IO.println s!"    {x.file} / {x.unit}: {x.what}"
