/-
  scripts/emitters/EmitNumericCases.lean — **EMIT THE COMPILED PROGRAMS FOR NUMERIC VALIDATION.**

      lake env lean --run scripts/emitters/EmitNumericCases.lean
      python3 scripts/validation/validate_ppm_numeric.py --mutate

  Lean compiles; Python measures.  This writes, per case, `build/numeric/<name>/`:

      prog.ppm   the GROUND program `lower` emitted, via `PPMProg.render`
      case.txt   `dataW` / `flag` / one `site` line per resource site / one `src` line per gate

  ⚠⚠ THE POINT IS THAT NOTHING HERE JUDGES ANYTHING.  This file must not compare, assert or score:
  if the emitter and the checker share a mistake, the mistake is invisible.  Lean's only job is to
  hand over exactly what the compiler produced.

  ★ THE RESOURCE SITES ARE READ OFF THE PARAMETRIC AST, NOT RECOMPUTED.  `Circ.toQParamPPMAST`
  carries `.prepMagic sp site` nodes naming each site and its species, and `events` drops them on
  the way to the ground rail (`.prepMagic _ _ => []` — a compiled program does not prepare its own
  resources, which is a live gap).  So the AST is the only record of what each site must start in,
  and the checker is entitled to that record rather than to a guess.
-/
import FormalRV.Descent.CoherentPPM
import FormalRV.PPM.Syntax.Notation

open FormalRV.QParamPPM
open FormalRV.PPM.Prog
open FormalRV.Shor.Program.GateLang

/-- Every `(site, species)` the program prepares.

⚠⚠ LOOP BODIES MUST BE EXPANDED HERE TOO.  The emitter compiles a body ONCE and indexes its sites by
the trip (`base + v * bodySlots + k`), so evaluating the site expression at the empty environment
reads `v = 0` and reports only the FIRST trip's sites — leaving every later trip's resource state
unprepared in the checker's input, which reads as a compiler failure that is not one. -/
partial def magicSitesOf (env : VarEnv) : QParamPPMAST → List (Nat × MagicSpecies)
  | .prepMagic sp d => [(d.eval env [], sp)]
  -- ★ all nine sites start from `|0>` (the ground program prepares them); `.cczState` prints "zero"
  | .prepAutoCcz d  => (List.range 9).map (fun k => (d.eval env [] + k, MagicSpecies.cczState))
  | .app a b        => magicSitesOf env a ++ magicSitesOf env b
  | .cond _ b       => magicSitesOf env b
  | .condNot _ b    => magicSitesOf env b
  | .embed _ b      => magicSitesOf env b
  | .ite _ x y      => magicSitesOf env x ++ magicSitesOf env y
  | .forRange v lo hi b =>
      (List.range (hi.eval env [] - lo.eval env [])).flatMap
        (fun k => magicSitesOf ((v, lo.eval env [] + k) :: env) b)
  | .forRangeH v lo hi b =>
      (List.range (hi.eval env [] - lo.eval env [])).flatMap
        (fun k => magicSitesOf ((v, lo.eval env [] + k) :: env) b)
  | .forRangeDown v hi b =>
      (List.range (hi.eval env [])).flatMap (fun k => magicSitesOf ((v, k) :: env) b)
  | _ => []

def speciesName : MagicSpecies → String
  | .yState => "yPlus" | .tState => "tState" | .cczState => "zero"

/-- The source circuit as one line per gate, in the vocabulary `validate_ppm_numeric.py` models.

⚠ LOOPS ARE EXPANDED HERE, and only here.  The checker's reference is a flat gate list — teaching it
control flow would mean writing a second elaborator and then trusting the two to agree.  The
COMPILED side keeps its loop node; it is the REFERENCE that is flattened, which is the safe
direction (a loop bug in the compiler still shows up as a mismatch). -/
partial def srcLines (env : VarEnv) : Circ → List String
  | .skip        => []
  | .X q         => [s!"src X {q.eval env []}"]
  | .H q         => [s!"src H {q.eval env []}"]
  | .Rz q k      => [s!"src Rz {q.eval env []} {k.eval env []}"]
  | .CX a b      => [s!"src CX {a.eval env []} {b.eval env []}"]
  | .CCX a b c   => [s!"src CCX {a.eval env []} {b.eval env []} {c.eval env []}"]
  | .ctrl a (.Rz b k) => [s!"src CRz {a.eval env []} {b.eval env []} {k.eval env []}"]
  | .seq a b     => srcLines env a ++ srcLines env b
  | .forRange v lo hi b =>
      (List.range (hi.eval env [] - lo.eval env [])).flatMap
        (fun k => srcLines ((v, lo.eval env [] + k) :: env) b)
  | _            => ["src UNSUPPORTED"]

structure Case where
  name  : String
  dataW : Nat
  circ  : Circ

/-- ⚠ EVERY CASE IS A CIRCUIT THE EMITTER GROUNDS.  A rotation at depth ≥ 4 compiles to NOTHING
(`ppmRot` has no ground expansion), so including one here would ship an empty program to the
checker and read its refusal as a failure — the refusal is real, but it is not this file's subject. -/
def cases : List Case :=
  [ ⟨"X",      1, Circ.X (.lit 0)⟩
  , ⟨"XX",     2, Circ.seq (Circ.X (.lit 0)) (Circ.X (.lit 1))⟩
  , ⟨"CX",     2, Circ.CX (.lit 0) (.lit 1)⟩
  , ⟨"H",      1, Circ.H (.lit 0)⟩
  , ⟨"HH",     1, Circ.seq (Circ.H (.lit 0)) (Circ.H (.lit 0))⟩
  , ⟨"Rz1",    1, Circ.Rz (.lit 0) (.lit 1)⟩
  , ⟨"Rz2",    1, Circ.Rz (.lit 0) (.lit 2)⟩          -- a real |T> injection
  , ⟨"CRz0",   2, Circ.ctrl (.lit 0) (Circ.Rz (.lit 1) (.lit 0))⟩
  , ⟨"CRz1",   2, Circ.ctrl (.lit 0) (Circ.Rz (.lit 1) (.lit 1))⟩   -- three |T> injections
  , ⟨"CCX",    3, Circ.CCX (.lit 0) (.lit 1) (.lit 2)⟩
  , ⟨"bell",   2, Circ.seq (Circ.H (.lit 0)) (Circ.CX (.lit 0) (.lit 1))⟩
  , ⟨"hloop2", 2, Circ.forRange "i" (.lit 0) (.lit 2) (Circ.H (.var "i"))⟩
  , ⟨"hloop3", 3, Circ.forRange "i" (.lit 0) (.lit 3) (Circ.H (.var "i"))⟩
  -- ★★★★ **DEUTSCH-JOZSA's UNITARY CORE, AT `n = 1`, BOTH SECRETS.**  This is the case the
  --   `.qppm` transport gap is about: `DJ`'s program compiles every `H` and every `CX` to a
  --   `quarterRot` gadget, and the open question is whether the DATA register still carries the
  --   source circuit's unitary once those gadgets are executed and their branches summed.
  -- ⚠ THE READOUT IS EXCLUDED ON PURPOSE.  `measure`/`cif` are not in `srcLines`' vocabulary —
  --   the checker's reference is a flat UNITARY gate list — so including them would compare
  --   against `src UNSUPPORTED`.  The gadgets under test are all in this prefix.
  -- ⚠ BOTH SECRETS, because `a = 0` makes the oracle EMPTY and the case would then test the
  --   H-sandwich alone; `a = 1` is the branch that actually fires a `CX`.
  , ⟨"dj1a1", 2, Circ.seq (Circ.H (.lit 0))
                   (Circ.seq (Circ.X (.lit 1))
                     (Circ.seq (Circ.H (.lit 1))
                       (Circ.seq (Circ.CX (.lit 0) (.lit 1)) (Circ.H (.lit 0)))))⟩
  , ⟨"dj1a0", 2, Circ.seq (Circ.H (.lit 0))
                   (Circ.seq (Circ.X (.lit 1))
                     (Circ.seq (Circ.H (.lit 1)) (Circ.H (.lit 0))))⟩
  ]

def emitCase (c : Case) : IO Unit := do
  match lower [] [] c.dataW c.circ, Circ.toQParamPPMAST c.circ with
  | some prog, some ast => do
      let dir := System.mkFilePath ["build", "numeric", c.name]
      IO.FS.createDirAll dir
      IO.FS.writeFile (dir / "prog.ppm") (PPMProg.render prog ++ "\n")
      let sites := magicSitesOf [] ast
      let siteLines := sites.map (fun s => s!"site {c.dataW + 1 + s.1} {speciesName s.2}")
      let metaLines := [s!"name {c.name}", s!"dataW {c.dataW}", s!"flag {c.dataW}"]
                  ++ siteLines ++ srcLines [] c.circ
      IO.FS.writeFile (dir / "case.txt") (String.intercalate "\n" metaLines ++ "\n")
      IO.println s!"{c.name}: {prog.length} stmts, {sites.length} sites"
  | _, _ => IO.println s!"{c.name}: REFUSED by the compiler — no case emitted"

def main : IO Unit := do
  IO.println "── emitting compiled programs for numeric validation ──"
  for c in cases do emitCase c
  IO.println "── done; now: python3 scripts/validation/validate_ppm_numeric.py --mutate ──"
