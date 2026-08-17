/-
  Exercise.Programs — THE FIVE PARAMETRIC PROGRAMS.
  ══════════════════════════════════════════════════════════════════════
  ★★★★★★ **NO PROGRAM IS DEFINED IN LEAN HERE.  EACH IS THE PARSE OF ITS `.qprog` FILE.**

  `Exercise/programs/<P>.qprog` is the ONE definition of program `<P>`.  `qprog_def`
  (`Exercise/FromQProg.lean`) reads the file at elaboration time, runs `Exercise.Parser.parseFile`,
  reflects the resulting `Circ` into a term, and DECLARES the constant to be exactly that parse.

  ⚠⚠ **WHY THIS FILE NO LONGER CONTAINS THE PROGRAMS — READ BEFORE "RESTORING" THEM.**
  It used to hold five hand-written `Circ` terms, and its own header called itself "THE CANONICAL,
  LEAN-PARSEABLE STORE OF THE PROGRAMS … the source of truth is this file".  The `.qprog` files
  were then GENERATED FROM those terms by `Exercise/Emit.lean` ("a review surface") and COMPARED
  back by `Exercise/ParserCheck.lean`.  That is two sources with a comparison between them, and a
  comparison is exactly what can be satisfied by editing whichever side is inconvenient.
  ⇒ The dependency is inverted.  The file is the definition; there is no second copy to reconcile.

  ★ THE TRANSITION WAS FREE, AND THAT IS CHECKED, NOT ASSUMED.  Before the swap, each parse was
  proved DEFINITIONALLY EQUAL to the hand-written term it replaces — not merely up to `nSeq`:

      theorem dj_raw : ProgramsQ.dj = Exercise.Programs.dj := rfl     -- and the other four

  so every downstream proof (`Exercise/Spec/*`, `Exercise/Core/Programs2,3`) sees the same term it
  always saw.  Nothing had to be reproved.

  ⚠ `Exercise/Emit.lean` STILL RUNS THE OTHER WAY (Lean term ⟶ `.qprog`).  It is now a
  REGENERATOR ONLY, and running it would overwrite the source with a render of the source.  Do not
  use it to "fix" a `.qprog`; edit the `.qprog`.

  ⚠ THE ONE THING NOT SOURCED FROM A FILE, AND IT IS PINNED: `groverDiffusion` is INLINE in
  `Grover.qprog`'s `program` section (it is not a `gadget`), so it cannot be its own `qprog_def`.
  It is kept as a named Lean sub-term and `grover_contains_the_diffusion` pins it INSIDE the parsed
  `grover` by `rfl` — so it cannot drift from the file either.

  ⚠ PATH: `qprog_def` reads `Exercise/<path>` relative to the working directory, so builds must be
  run from the repository root (they are).

  Specs: `Exercise/SPECS.md` §1–§5 (W/S/A/R/N).  Mathematics: `Exercise/TUTORIAL.tex`.
-/
import FormalRV.Shor.Program.GidneyPrograms
import FormalRV.Shor.Program.ShorFull
import Exercise.Oracles
import Exercise.FromQProg

namespace Exercise.Programs

open FormalRV.Shor.Program.GateLang
open GExpr Circ

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- ⚠ NOT `private`.  These four are the surface the SPEC files reason about, so a proof that has to
-- name a program's shape must be able to put them in a `simp` set — and a `private def` in another
-- module cannot be named at all.  `Exercise/Spec/DJ.lean`'s `dj_loopsLiveSource_holds` is the first
-- proof that needs it and it is not the last.  These are SYNTAX HELPERS, not programs.
def v (s : String) : GExpr := var s
/-- A gadget call AT THE IDENTITY PLACEMENT (construction-only; never a pattern). -/
def gc (nm : String) (args : List GExpr) : Circ := Circ.call nm args MapExpr.idM
def n0 : GExpr := lit 0
def n1 : GExpr := lit 1

/-! ## THE FIVE PROGRAMS, EACH THE PARSE OF ITS FILE

Read the algorithm in the `.qprog` file, not here.  Each file is self-contained: it carries the
transitive closure of every gadget its program calls, so one file tells you exactly what runs.

  §1 Deutsch–Jozsa                 `Exercise/programs/DJ.qprog`
  §2 Grover, one solution          `Exercise/programs/Grover.qprog`
  §3 Measurement-uncompute adder   `Exercise/programs/MeasAdder.qprog`
  §4 Windowed table lookup / QROM  `Exercise/programs/Lookup.qprog`
  §5 Vanilla Shor                  `Exercise/programs/Shor.qprog`
-/

qprog_def dj        from "programs/DJ.qprog"
qprog_def grover    from "programs/Grover.qprog"
qprog_def measAdder from "programs/MeasAdder.qprog"
-- ★ 2026-08-16: `Lookup.qprog` now calls `unaryQROMCoh` / `unaryQROMSegCoh` (Gidney's X-basis
-- measured AND-uncompute release) instead of `unaryQROM` / `unaryQROMSeg` (the Z-basis `Circ.mz`
-- release, which MEASURES THE ADDRESS BIT and destroys the coherent load).  Same gadget parameter
-- lists, same recursion, same Toffoli/T/measurement counts; only the release changes.
qprog_def lookup    from "programs/Lookup.qprog"
qprog_def shor      from "programs/Shor.qprog"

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
        ⨾ forRange "i" n0 (v "n") (Circ.mzRecord (v "i") (add (v "rec") (v "i")))) := rfl

end Exercise.Programs
