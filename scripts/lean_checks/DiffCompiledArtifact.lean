/-
  scripts/lean_checks/DiffCompiledArtifact.lean — **WHERE DOES THE ARTIFACT DIFFER FROM THE COMPILER'S OUTPUT?**

      LEAN_NUM_THREADS=4 lake env lean --run scripts/lean_checks/DiffCompiledArtifact.lean

  ⚠⚠ `decide` PROVED FALSE, TWICE:

      (compilePPM measAddProgC).map railNorm = some measAddQppm.prog     -- FALSE
      (compilePPM lookupProgC).map railNorm  = some lookupQppm.prog      -- FALSE

  while the SAME statement is TRUE for `DJ` and `Grover`.  A refutation with no location is
  not a diagnosis: the two readings — a MISSING NORMALISATION (bookkeeping) and a REAL DISCREPANCY
  (the shipped artifact is not the compiler's output) — have completely different consequences, and
  nothing in a `decide` failure distinguishes them.

  ★ SO THIS WALKS BOTH TERMS AND NAMES THE FIRST DIVERGENCES WITH THEIR PATHS.  DJ and Grover are
  run too, as POSITIVE CONTROLS: a differ that reports "no difference" on a pair known to be equal
  is the only evidence that its silence means anything.
-/
import FormalRV.QParamSpecPPM.Surface.PPMCompileNorm
import FormalRV.QParamSpecPPM.Surface.SourceSpecs
import FormalRV.QParamPPM.File
import FormalRV.Descent.CoherentPPM
import FormalRV.QParamSpec.Core.ProgramSource

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM
open FormalRV.QParamPPM
open FormalRV.QParamSpecPPM.SourceSpecs
open FormalRV.QParamSpecPPM.DJTransport (compilePPM railNorm)

/-- The constructor name, so a mismatch reports WHICH shapes met. -/
def ctorTag : QParamPPMAST → String
  | .gate _             => "gate"
  | .rot _              => "rot"
  | .meas _ _           => "meas"
  | .cond _ _           => "cond"
  | .nop                => "nop"
  | .app _ _            => "app"
  | .embed _ _          => "embed"
  | .ite _ _ _          => "ite"
  | .forRange _ _ _ _   => "forRange"
  | .forRangeH _ _ _ _  => "forRangeH"
  | .forRangeDown _ _ _ => "forRangeDown"
  | .measP _ _          => "measP"
  | .frameP _           => "frameP"
  | .call _ _ _         => "call"
  | .prepMagic _ _      => "prepMagic"
  | .ppmRot _ _ _ _ _ _ _ _ => "ppmRot"
  | .frameC _           => "frameC"
  | .parityC _ _ _ _ _  => "parityC"
  | .prepAutoCcz _      => "prepAutoCcz"
  | .condNot _ _        => "condNot"

/-- `.app` flattened and `.nop` dropped — the form `railNorm` normalises INTO, so comparing at this
level cannot report a pure bracketing difference as a real one. -/
partial def flatApp : QParamPPMAST → List QParamPPMAST
  | .app a b => flatApp a ++ flatApp b
  | .nop     => []
  | p        => [p]

def shortRepr (p : QParamPPMAST) : String := ((toString (repr p)).take 260).toString

mutual

/-- Every divergence between two programs, each with the path that reaches it. -/
partial def diffAt (path : String) (l r : QParamPPMAST) : List String :=
  match l, r with
  | .app _ _, _ | _, .app _ _ =>
      diffList path 0 (flatApp l) (flatApp r)
  | .cond c₁ b₁, .cond c₂ b₂ =>
      (if c₁ == c₂ then [] else [s!"{path}: cond SITE differs: {repr c₁} vs {repr c₂}"])
        ++ diffAt (path ++ "/cond") b₁ b₂
  | .condNot c₁ b₁, .condNot c₂ b₂ =>
      (if c₁ == c₂ then [] else [s!"{path}: condNot SITE differs: {repr c₁} vs {repr c₂}"])
        ++ diffAt (path ++ "/condNot") b₁ b₂
  | .embed o₁ b₁, .embed o₂ b₂ =>
      (if o₁ == o₂ then [] else [s!"{path}: embed OFFSET differs: {repr o₁} vs {repr o₂}"])
        ++ diffAt (path ++ "/embed") b₁ b₂
  | .ite p₁ x₁ y₁, .ite p₂ x₂ y₂ =>
      (if p₁ == p₂ then [] else [s!"{path}: ite PRED differs: {repr p₁} vs {repr p₂}"])
        ++ diffAt (path ++ "/then") x₁ x₂ ++ diffAt (path ++ "/else") y₁ y₂
  | .forRange v₁ lo₁ hi₁ b₁, .forRange v₂ lo₂ hi₂ b₂ =>
      (if v₁ == v₂ && lo₁ == lo₂ && hi₁ == hi₂ then []
       else [s!"{path}: forRange HEADER differs: {v₁} {repr lo₁}..{repr hi₁} vs {v₂} {repr lo₂}..{repr hi₂}"])
        ++ diffAt (path ++ s!"/for {v₁}") b₁ b₂
  | .forRangeH v₁ lo₁ hi₁ b₁, .forRangeH v₂ lo₂ hi₂ b₂ =>
      (if v₁ == v₂ && lo₁ == lo₂ && hi₁ == hi₂ then []
       else [s!"{path}: forRangeH HEADER differs: {v₁} {repr lo₁}..{repr hi₁} vs {v₂} {repr lo₂}..{repr hi₂}"])
        ++ diffAt (path ++ s!"/forH {v₁}") b₁ b₂
  | .forRangeDown v₁ hi₁ b₁, .forRangeDown v₂ hi₂ b₂ =>
      (if v₁ == v₂ && hi₁ == hi₂ then []
       else [s!"{path}: forRangeDown HEADER differs: {v₁} ..{repr hi₁} vs {v₂} ..{repr hi₂}"])
        ++ diffAt (path ++ s!"/forDown {v₁}") b₁ b₂
  -- ⚠ A `call` MATCHES A `call` AND STILL DIFFERS, so report the THREE FIELDS separately: a
  --   whole-term `repr` truncates before reaching the placement map, which is exactly where the
  --   difference turned out to live.
  | .call n₁ as₁ m₁, .call n₂ as₂ m₂ =>
      (if n₁ == n₂ then [] else [s!"{path}: call NAME: {n₁} vs {n₂}"])
      ++ (if as₁ == as₂ then []
          else if as₁.length != as₂.length then
            [s!"{path}: call `{n₁}` ARITY: {as₁.length} vs {as₂.length}"]
          else
            (List.zip as₁ as₂).zipIdx.filterMap (fun ((a, b), i) =>
              if a == b then none
              else some s!"{path}: call `{n₁}` ARG #{i}: {repr a}   vs   {repr b}"))
      ++ (if m₁ == m₂ then [] else [s!"{path}: call `{n₁}` MAP: {repr m₁}   vs   {repr m₂}"])
  | x, y =>
      if x == y then []
      else
        [s!"{path}: {ctorTag x} ≠ {ctorTag y}\n      compiler: {shortRepr x}\n      artifact: {shortRepr y}"]

partial def diffList (path : String) (i : Nat) : List QParamPPMAST → List QParamPPMAST → List String
  | [], [] => []
  | x :: xs, y :: ys => diffAt s!"{path}[{i}]" x y ++ diffList path (i + 1) xs ys
  | x :: xs, [] =>
      [s!"{path}[{i}]: COMPILER HAS {xs.length + 1} EXTRA — first is {ctorTag x}: {shortRepr x}"]
  | [], y :: ys =>
      [s!"{path}[{i}]: ARTIFACT HAS {ys.length + 1} EXTRA — first is {ctorTag y}: {shortRepr y}"]

end

/-- Leaves at every depth, for a size comparison that a bracketing difference cannot move. -/
partial def leafCount : QParamPPMAST → Nat
  | .app a b            => leafCount a + leafCount b
  | .nop                => 0
  | .cond _ b           => leafCount b
  | .condNot _ b        => leafCount b
  | .embed _ b          => leafCount b
  | .ite _ x y          => leafCount x + leafCount y
  | .forRange _ _ _ b   => leafCount b
  | .forRangeH _ _ _ b  => leafCount b
  | .forRangeDown _ _ b => leafCount b
  | _                   => 1

def tagHistogram (p : QParamPPMAST) : List (String × Nat) := Id.run do
  let rec go : QParamPPMAST → List String
    | .app a b            => go a ++ go b
    | .nop                => []
    | .cond _ b           => "cond" :: go b
    | .condNot _ b        => "condNot" :: go b
    | .embed _ b          => "embed" :: go b
    | .ite _ x y          => "ite" :: (go x ++ go y)
    | .forRange _ _ _ b   => "forRange" :: go b
    | .forRangeH _ _ _ b  => "forRangeH" :: go b
    | .forRangeDown _ _ b => "forRangeDown" :: go b
    | q                   => [ctorTag q]
  let tags := go p
  let mut out : List (String × Nat) := []
  for t in tags.eraseDups do
    out := out ++ [(t, tags.countP (· == t))]
  return out

/-- ⚠ `SourceLoad.loadProg`, NOT `IO.FS.readFile`.  `DJ.prog` opens with
`use ../Primer/primer.prog`, which the raw parser refuses — so a plain read makes the POSITIVE
CONTROL fail to load, and a differ whose control never ran proves nothing.  This is the loader
`prog_def` itself uses, so the circuit here is the one the theorem is about.

★★ **BOTH DOORS, because the two differ and that difference is the finding.**  `parseChecked` =
`parseFile` + `resolveRecArgs`, the §9.6 surface→physical resolution of a call's record-base
argument.  `prog_def` (hence the theorem's LEFT side) goes through `parseChecked`;
`scripts/emitters/EmitQppmExamples.lean:63` — which produced the artifact on the RIGHT — goes through
`parseFile`. -/
def loadProgCircs (nm : String) : IO (Circ × Circ) := do
  let p ← resolveProg nm
  let src ← FormalRV.QParamSpec.Core.SourceLoad.loadProg p
  match Exercise.Parser.parseChecked src, Exercise.Parser.parseFile src with
  | .error e, _ | _, .error e => throw <| IO.userError s!"{nm}: `.prog` REFUSED — {e}"
  | .ok fc, .ok fr => return (fc.prog, fr.prog)

def loadQppmProg (nm : String) : IO QParamPPMAST := do
  let p ← resolveQppm nm
  let txt ← FormalRV.ProgramSource.readText p
  match Parser.parseFile txt with
  | .error e => throw <| IO.userError s!"{nm}: `.qppm` REFUSED — {e}"
  | .ok f    => return f.prog

def report (nm : String) : IO Unit := do
  IO.println s!"\n══ {nm} ═══════════════════════════════════════════════════════════"
  let (cChecked, cRaw) ← loadProgCircs nm
  let a ← loadQppmProg nm
  match (compilePPM cChecked).map railNorm, (compilePPM cRaw).map railNorm with
  | none, _ | _, none =>
      IO.println s!"  ⚠ THE COMPILER REFUSED `{nm}` — `Circ.toQParamPPMAST` returned none."
  | some comp, some compRaw =>
      IO.println s!"  leaves:  compiler {leafCount comp}   artifact {leafCount a}"
      IO.println s!"  top-level `.app` spine: compiler {(flatApp comp).length}   artifact {(flatApp a).length}"
      IO.println s!"  histograms {if tagHistogram comp == tagHistogram a then "AGREE" else "DIFFER"}: {tagHistogram comp}"
      -- ★ THE DECISIVE PAIR.  Which of the two parses is the artifact the compilation OF?
      let hitChecked := comp == a
      let hitRaw     := compRaw == a
      -- ⚠⚠ A LIBRARY'S PROGRAM IS `.nop` ON BOTH SIDES, so the equation holds VACUOUSLY and says
      --   nothing about the gadgets that carry the file's content.  Labelled, never counted as a
      --   pass: a vacuous match beside real ones is how a corpus comes to look uniformly verified.
      if leafCount comp == 0 && leafCount a == 0 then
        IO.println s!"  ⚠ LIBRARY — no top-level program; the equation is VACUOUS here."
      IO.println s!"  parseChecked (= `prog_def`, the theorem's LHS) matches artifact : {hitChecked}"
      IO.println s!"  parseFile    (= the emitter's door)            matches artifact : {hitRaw}"
      if comp == compRaw then
        IO.println s!"  ★ the two parses AGREE here — `resolveRecArgs` is the identity on this program"
      else
        IO.println s!"  ⚠ the two parses DIFFER — `resolveRecArgs` rewrote a record-base argument:"
        for d in (diffAt "resolveRecArgs" compRaw comp).take 4 do
          IO.println s!"      • {d}"
      if hitChecked then
        IO.println s!"  ✅ IDENTICAL after `railNorm`."
      else
        let ds := diffAt "prog" comp a
        IO.println s!"  ❌ DIFFERS from the theorem's LHS — {ds.length} site(s); first 6:"
        for d in ds.take 6 do
          IO.println s!"    • {d}"

def main : IO Unit := do
  IO.println "── §2 DIAGNOSIS: compiler output vs shipped artifact ──"
  IO.println "   (DJ and Grover are POSITIVE CONTROLS — both are `decide`-proved equal)"
  -- ★ THE WHOLE CORPUS, not the four with theorems.  `decide` does not scale to `Gidney2025`,
  --   but this walk does — and "is the artifact the compilation?" is a question about every file,
  --   so the ones no theorem covers are exactly the ones a hand-written list would omit.
  for nm in [ "primer", "DJ", "Grover", "MeasAdder", "Lookup"
            , "GE2021", "Gidney2025", "CainXu2026"
            , "cuccaro", "gidney", "modmult"
            , "DJLegacy", "GroverLegacy", "LookupLegacy", "MeasAdderLegacy" ] do
    try report nm
    catch e => IO.println s!"  ⚠ {nm}: {e}"
