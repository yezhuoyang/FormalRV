/-
  scripts/lean_checks/CheckQppmSpecs.lean — **EVERY `.qppm` SPEC, CHECKED AGAINST THE FILE THAT CARRIES IT.**

      LEAN_NUM_THREADS=4 lake env lean --run scripts/lean_checks/CheckQppmSpecs.lean

  ⚠⚠ THE EMITTER DERIVING A NUMBER IS NOT EVIDENCE THAT THE NUMBER IS RIGHT.  It derived them from
  the `QParamPPMAST` it held in memory; this reads the FILE BACK OFF DISK, recounts from the PARSED
  program, and compares.  A printer bug, a reader bug, or a spec attached to the wrong unit all
  show up here and cannot show up in the emitter.

  What is checked, per unit (every gadget, and the program):

    resource.meas     ==  measurements counted in the parsed body
    resource.frame    ==  frame updates counted in the parsed body
    resource.magicT   ==  magic states counted in the parsed body
    resource.synthEps ==  synthesis error counted in the parsed body
    within            ==  resource.synthEps      (the bound must be the count it is built from)
    within present   <=>  synthEps ≠ 0           (both directions — see below)

  ⚠⚠ THE `<=>` IS THE LOAD-BEARING ONE.  The convention is that an EXACT postcondition carries no
  `within` suffix, so a unit that DOES approximate and is missing one claims exactness BY OMISSION.
  Checking only "if present then right" would pass that file.  Both directions are checked.

  ## ⚠ TWO DEFECTS THIS FILE SHIPPED, BOTH OF WHICH MADE IT AGREE WITH NOTHING

  **1. IT TESTED THE OLD ERROR RULE.**  It required `within == magicT·epsT`.  That model was
  retired: a distilled `|T⟩` is PERFECT, so injection is EXACT and π/2, π/4, π/8 all compile with
  zero error — a Toffoli-only gadget approximates NOTHING.  Error enters only where a rotation has
  no exact Clifford+T form (`ExactSynthesisImpossible.QFTinv_not_exactly_cliffordT`), i.e. `ppmRot`
  and only `ppmRot`.  That is `synthEps`.  Under the old rule every magic-consuming gadget in the
  corpus was reported as "exact by omission" — 223 problems, essentially all of them spurious.

  **2. IT LOOKED FOR A SPELLING THAT DOES NOT OCCUR.**  `withinOf` split on `within ‖·‖ ≤ `
  (unicode) while the emitter writes `within ||.|| <= ` (ASCII).  So it found NO bound anywhere in
  the corpus — and its self-test passed, because the self-test used the unicode spelling too.  A
  self-test written against a fiction is the "check that cannot fail" trap wearing a different hat.
  The constant is now shared with the emitter's spelling and the self-test asserts it against a
  line lifted from a real artifact.

  ⚠ COMPARISON IS UP TO ASSOCIATIVITY AND COMMUTATIVITY, NOT ON THE STRING, AND NOT ON `foldE`
  ALONE.  `foldE` folds only a literal-against-a-literal, so it cannot reassociate: the reader's
  `seqAll` builds a right-nested `.app` chain, so a body the emitter counted as `14` comes back
  from the parse as `1+(1+(1+…))` — the same number, a different tree, and 223 reported
  differences that were not differences.  `+` and `·` are associative and commutative over `ℕ`, so
  a count may legitimately be built either way; `normE` puts both in one normal form.  `-` is
  MONUS and is left opaque.
-/
import FormalRV.QParamPPM.Render
import FormalRV.QParamPPM.File
import FormalRV.Descent.CoherentPPM
import FormalRV.QParamSpecPPM.Surface.SourceSpecs
import FormalRV.QParamSpec.Core.ProgramSource

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM
open FormalRV.QParamSpecPPM.SourceSpecs

/-- The `.qppm` corpus.  ⚠⚠ IT WAS WRITTEN OUT HERE — a hand-written 14 against an emitter that
writes 22, so `Shor`, `ShorLegacy`, `CainXu2026` and the `9x` ladder had no spec check at all.
The reasoning "written out, so a file DISAPPEARING is visible" is right about deletion and blind to
ADDITION, which is the direction this corpus actually moves.  `corpusUnits` sits beside
`srcOf`/`dstOf`, so a program lands in the emitter and in every gate at once. -/
def corpus : List String := corpusUnits

/-- ★ THE ONE SPELLING OF THE BOUND, shared by the printer and this reader.  The two drifting
apart is exactly what made this checker blind. -/
def withinMark : String := "within ||.|| <= "

/-- The trace-norm spelling, printed for units compiled through the verified pass chain
(`QParamSpecPPM/TraceNormSurface.lean`).  Its budget is written in the spec surface, where
floor division is `//`. -/
def traceNormMark : String := "within ||Tr_anc(.)||_1 <= "

/-! ## §1. ⚠ AC NORMALISATION — the counts are equal as NUMBERS, not as TREES. -/

/-- Flatten a `+` chain. -/
partial def addends : GExpr → List GExpr
  | .add a b => addends a ++ addends b
  | e => [e]

/-- Flatten a `·` chain. -/
partial def factors : GExpr → List GExpr
  | .mul a b => factors a ++ factors b
  | e => [e]

def isLit : GExpr → Bool
  | .lit _ => true
  | _      => false

/-- Insertion sort on the printed form — a total order, which is all a canonical shape needs. -/
def insertE (x : GExpr) : List GExpr → List GExpr
  | []      => [x]
  | y :: ys => if x.pretty < y.pretty then x :: y :: ys else y :: insertE x ys

def sortE (l : List GExpr) : List GExpr := l.foldl (fun acc x => insertE x acc) []

/-- **THE NORMAL FORM.**  `+` and `·` are flattened, their literals folded into one, the remaining
terms sorted, and the chain rebuilt left-nested.  Everything else recurses into its children.

⚠ `-` IS MONUS AND STAYS OPAQUE.  It is neither associative nor commutative over `ℕ`, so
reassociating it would make this checker accept counts that are genuinely different. -/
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

/-- `foldE` first (literal arithmetic under `-`, `·`, …), then AC. -/
def canon (e : GExpr) : GExpr := normE (foldE (normE (foldE e)))

/-- Is this count zero? -/
def isZeroE (e : GExpr) : Bool := (canon e).pretty == "0"

/-! ## §2. Reading the spec block. -/

/-- Pull `k: v` out of a `resource { … }` line.  Returns the raw text. -/
def resourceKey (lines : List String) (k : String) : Option String :=
  match lines.find? (fun l => l.trim.startsWith "resource") with
  | none => none
  | some l =>
      let afterBrace := (l.dropWhile (· != '{')).toString.drop 1
      let inner := (afterBrace.takeWhile (· != '}')).toString
      ((inner.splitOn ",").map String.trim).findSome? (fun kv =>
        match kv.splitOn ":" with
        | [a, b] => if a.trim == k then some b.trim else none
        | _      => none)

/-- The `within ||.|| <= <e>` suffix on whichever clause carries it, if any. -/
def withinOf (lines : List String) : Option String :=
  lines.findSome? (fun l =>
    [withinMark, traceNormMark].findSome? (fun m =>
      match l.splitOn m with
      | [_, rhs] => some rhs.trim
      | _        => none))

/-- ⚠ COMPARE COUNTS, NOT TEXT — and say which side failed.  A value the expression reader cannot
read is a DIFFERENT defect from a value that disagrees, and reporting them as one sent the last
session looking for arithmetic bugs that were parse failures. -/
inductive CmpResult | agree | differs | unreadable
  deriving DecidableEq

def cmpCount (declared : String) (actual : GExpr) : CmpResult :=
  match Parser.parseExpr declared with
  | .error _ => .unreadable
  | .ok d    => if canon d == canon actual then .agree else .differs

structure Fail where
  file : String
  unit : String
  what : String

def checkFile (nm : String) : IO (Nat × List Fail) := do
  -- ⚠⚠⚠ **THE HARDCODED `PPM/Examples/` PATH — the papers do not live there.**  `dstOf` routes
  --   `GE2021`, `Gidney2025` and `CainXu2026` to `Audit/<Paper>/`, so this read two
  --   abandoned 2026-08-29 orphans and never saw a shipping paper artifact.  `resolveQppm` consults
  --   the same table the emitter writes through.
  let txt ← FormalRV.ProgramSource.readText (← resolveQppm nm)
  match Parser.parseFile txt with
  | .error e => return (0, [⟨nm, "<file>", "REFUSED BY ITS OWN READER: " ++ (e.take 60).toString⟩])
  | .ok f =>
    let memo := buildMemo f.gadgets
    let mut fails : List Fail := []
    let mut checked := 0
    -- every gadget, then the program, against the block that names it
    let units : List (String × QParamPPMAST) :=
      (f.gadgets.map (fun g => (g.name, g.body))) ++ [("program", f.prog)]
    for (unit, body) in units do
      match f.specs.find? (fun s => s.1 == unit) with
      | none => fails := fails ++ [⟨nm, unit, "NO SPEC BLOCK"⟩]
      | some (_, lines) =>
        let c := (body.countsWith memo).fold
        checked := checked + 1
        -- ★ THE FOUR COUNTED KEYS.  `synthEps` is one of them: it is the key the error bound is
        --   built from, and leaving it unchecked let the bound be checked against nothing.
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
        -- ★★ THE ERROR BOUND, BOTH DIRECTIONS — AND IT RIDES ON `synthEps`, NOT ON `magicT`.
        --   A distilled |T⟩ is perfect, so consuming one is exact; a gadget of nothing but
        --   Toffolis approximates nothing and must carry NO bound.
        let exact := isZeroE c.synthEps
        match withinOf lines, exact with
        | none,   false => fails := fails ++
            [⟨nm, unit, s!"synthesises `{(canon c.synthEps).pretty}` and states NO bound \
— exact by omission"⟩]
        | some w, true  => fails := fails ++
            [⟨nm, unit, s!"synthesises nothing yet states a bound `{w}`"⟩]
        | none,   true  => pure ()      -- exact, correctly silent
        | some w, false =>
            -- ⚠ A BOUND IS SPEC TEXT: `//` is floor division there and `/` is EXACT, so a bare
            --   `/` does not denote the count's floor division.  Translate `//` to the body
            --   surface's `/` and refuse the bare one.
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
  -- ★ A CHECKER THAT CANNOT FAIL IS NOT A CHECKER.  Each comparison is shown ACCEPTING a value
  --   that differs only by association and REJECTING one that is genuinely wrong — and the bound
  --   reader is shown against a line lifted verbatim from an artifact, which is the assertion the
  --   previous version got wrong by testing a spelling nothing emits.
  let realLine := "  ensures      {{ |y⟩_q[b] }}  " ++ withinMark ++ "(n·synthEps[k+1])"
  let checks : List (String × Bool) :=
    [ -- AC: the same count built the two ways the emitter and the reader build it
      -- ⚠ THE MONUS SHAPE MUST MATCH ON BOTH SIDES — `n-3` and `n-2-1` are deliberately NOT
      --   equated, since reassociating monus would let a genuinely different count through.
      ("reassociation accepted",
        cmpCount "14+(n-2-1)·14" (.add (.lit 1) (.add (.lit 1) (.add (.lit 12)
          (.mul (.sub (.sub (.var "n") (.lit 2)) (.lit 1)) (.lit 14))))) == .agree)
    , ("commutation accepted", cmpCount "3+n" (.add (.var "n") (.lit 3)) == .agree)
    , -- and a genuinely wrong one is still caught
      ("wrong literal rejected", cmpCount "n·8" (.mul (.var "n") (.lit 7)) == .differs)
    , ("wrong term rejected", cmpCount "n+3" (.add (.var "m") (.lit 3)) == .differs)
    , ("monus not reassociated", cmpCount "n-(2-1)" (.sub (.sub (.var "n") (.lit 2)) (.lit 1))
        == .differs)
    , -- the bound reader, against the spelling that is actually on disk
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
