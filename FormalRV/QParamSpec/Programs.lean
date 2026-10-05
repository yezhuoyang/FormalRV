/-
  FormalRV.QParamSpec.Programs — THE FIVE PARAMETRIC PROGRAMS.
  ══════════════════════════════════════════════════════════════════════
  ★★★★★★ **NO PROGRAM IS DEFINED IN LEAN HERE.  EACH IS THE PARSE OF ITS `.prog` FILE.**

  `Exercise/programs/<P>.prog` is the ONE definition of program `<P>`.  `prog_def`
  (`FormalRV/QParamSpec/FromProg.lean`) reads the file at elaboration time, runs
  `Exercise.Parser.parseChecked` — the parse AND the `q:` / `c:` / call-resolution checks — reflects
  the resulting `Circ` into a term, and DECLARES the constant to be exactly that parse.
  `scripts/checks/check_prog_sole_source.py` (a CI step) refuses a hand-written Lean term creeping back in.

  ⚠⚠ **WHY THIS FILE NO LONGER CONTAINS THE PROGRAMS — READ BEFORE "RESTORING" THEM.**
  It used to hold five hand-written `Circ` terms, and its own header called itself "THE CANONICAL,
  LEAN-PARSEABLE STORE OF THE PROGRAMS … the source of truth is this file".  The program files were
  then GENERATED FROM those terms by `FormalRV/QParamSpec/Emit.lean` ("a review surface") and COMPARED back by
  `FormalRV/QParamSpec/ParserCheck.lean`.  That is two sources with a comparison between them, and a comparison
  is exactly what can be satisfied by editing whichever side is inconvenient.
  ⇒ The dependency is inverted.  The file is the definition; there is no second copy to reconcile.
  ⚠ `FormalRV/QParamSpec/Emit.lean` IS DELETED, not disabled — it survives as `FormalRV/QParamSpec/GadgetLibrary.lean`,
  which carries only the environment.  An emitter pointed at the source would destroy the source.

  ★ THE 2026-08-17 GRAMMAR CHANGE WAS FREE, AND THAT WAS CHECKED, NOT ASSUMED.  The whole surface
  was rewritten (`..<`, `at offset`, `forH`, `if c[q]:`, `measure(q) → c[k]`, `prims` all deleted;
  widths, classical widths and `@map` added) and the five programs were rewritten with it.  Before
  the old parser was removed, each new parse was proved DEFINITIONALLY EQUAL to the old one:

      theorem dj_is_unchanged : dj = legacyDJ := rfl     -- and the other four

  so every downstream proof (`FormalRV/QParamSpec/*`) sees the same term it always saw and nothing had to
  be reproved.  ⚠ Those five theorems and `FormalRV/QParamSpec/LegacyParser.lean` were DELETED once they had
  run green — a transition check kept after the transition is scaffolding.

  ⚠ THE ONE THING NOT SOURCED FROM A FILE, AND IT IS PINNED: `groverDiffusion` is INLINE in
  `GroverLegacy.prog`'s `program:` section (it is not a `gadget`), so it cannot be its own `prog_def`.
  It is kept as a named Lean sub-term and `grover_contains_the_diffusion` pins it INSIDE the parsed
  `grover` by `rfl` — so it cannot drift from the file either.

  ⚠ PATH: `prog_def` reads `FormalRV/QParamSpec/<path>` relative to the working directory, so builds must be
  run from the repository root (they are).

  Grammar: `FormalRV/QParamSpec/LANGUAGE.md`.  Specs: `FormalRV/QParamSpec/SPECS.md` §1–§5 (W/S/A/R/N).
  Mathematics: `FormalRV/QParamSpec/TUTORIAL.tex`.
-/
import FormalRV.Shor.Program.GidneyPrograms
import FormalRV.Shor.Program.ShorFull
import FormalRV.QParamSpec.Oracles
import FormalRV.QParamSpec.FromProg

namespace FormalRV.QParamSpec.Programs

open FormalRV.Shor.Program.GateLang
open GExpr Circ

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- ⚠ NOT `private`.  These four are the surface the SPEC files reason about, so a proof that has to
-- name a program's shape must be able to put them in a `simp` set — and a `private def` in another
-- module cannot be named at all.  `FormalRV/QParamSpec/DJ.lean`'s `dj_loopsLiveSource_holds` is the first
-- proof that needs it and it is not the last.  These are SYNTAX HELPERS, not programs.
def v (s : String) : GExpr := var s
/-- A gadget call AT THE IDENTITY PLACEMENT (construction-only; never a pattern). -/
def gc (nm : String) (args : List GExpr) : Circ := Circ.call nm args MapExpr.idM
def n0 : GExpr := lit 0
def n1 : GExpr := lit 1

/-! ## THE FIVE PROGRAMS, EACH THE PARSE OF ITS FILE

Read the algorithm in the `.prog` file, not here.  Each file is self-contained: it carries the
transitive closure of every gadget its program calls, so one file tells you exactly what runs.

  §1 Deutsch–Jozsa                 `FormalRV/Examples/DJ/DJLegacy.prog`
  §2 Grover, one solution          `FormalRV/Examples/Grover/GroverLegacy.prog`
  §3 Measurement-uncompute adder   `FormalRV/Examples/MeasAdder/MeasAdderLegacy.prog`
  §4 Windowed table lookup / QROM  `FormalRV/Examples/Lookup/LookupLegacy.prog`
  §5 Vanilla Shor                  `FormalRV/Examples/Shor/ShorLegacy.prog`
-/

prog_def dj        from "FormalRV/Examples/DJ/DJLegacy.prog"
prog_def grover    from "FormalRV/Examples/Grover/GroverLegacy.prog"
prog_def measAdder from "FormalRV/Examples/MeasAdder/MeasAdderLegacy.prog"
-- ★ 2026-08-16: `LookupLegacy.prog` calls `unaryQROMCoh` / `unaryQROMSegCoh` (Gidney's X-basis
-- measured AND-uncompute release) instead of `unaryQROM` / `unaryQROMSeg` (the Z-basis `Circ.mz`
-- release, which MEASURES THE ADDRESS BIT and destroys the coherent load).  Same gadget parameter
-- lists, same recursion, same Toffoli/T/measurement counts; only the release changes.
prog_def lookup    from "FormalRV/Examples/Lookup/LookupLegacy.prog"
prog_def shor      from "FormalRV/Examples/Shor/ShorLegacy.prog"

/-! ## THE ONE INLINE SUB-TERM, PINNED TO THE FILE -/

/-- One diffusion: H-layer, X-layer, the (n−1)-controlled Z, X-layer, H-layer.
    The multi-control is the `mcz` GADGET (`Grover.qprog` defines it) — reused by the oracle too.

    ⚠ This is NOT a second source.  `grover_contains_the_diffusion` below proves it is literally
    the sub-term of the parsed `grover`, so editing either side is a build error. -/
def groverDiffusion : Circ :=
    forRange "i" n0 (v "n") (Circ.H (v "i"))
  ⨾ forRange "i" n0 (v "n") (Circ.X (v "i"))
  ⨾ gc "mcz" [v "n", v "anc"]
  ⨾ forRange "i" n0 (v "n") (Circ.X (v "i"))
  ⨾ forRange "i" n0 (v "n") (Circ.H (v "i"))

/-- ★ `groverDiffusion` IS the diffusion inside the parsed `grover`, and `grover` IS the file.
    `rfl`, so a drift on either side fails the build. -/
theorem grover_contains_the_diffusion :
    grover =
      (forRange "i" n0 (v "n") (Circ.H (v "i"))
        ⨾ forRange "t" n0 (v "k")
            (gc "groverOracle" [v "n", v "s", v "anc"] ⨾ groverDiffusion)
        ⨾ forRange "i" n0 (v "n") (Circ.mzInto (v "i") (add (add (v "rec") (v "n")) (v "i")))) := rfl

end FormalRV.QParamSpec.Programs
