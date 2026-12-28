import FormalRV.Shor.Program.GidneyPrograms
import FormalRV.Shor.Program.ShorFull
import FormalRV.QParamSpec.Oracles
import FormalRV.QParamSpec.FromProg

/-!
# The five exercise programs as parses of their `.prog` files

This module declares the five exercise programs `dj`, `grover`, `measAdder`, `lookup` and `shor` by
`prog_def`, each as the parse of its `.prog` file under `FormalRV/Examples/`, so that no program is
written as a Lean term. The one exception is `groverDiffusion`, which is inline in
`GroverLegacy.prog`'s program section rather than a gadget; it is kept as a named sub-term and
pinned inside the parsed `grover` by `grover_contains_the_diffusion`. Builds must run from the
repository root, because `prog_def` reads paths relative to it.

The `.prog` file is the one definition of its program. `prog_def` (`FromProg.lean`) reads the file
at elaboration time, runs `QParamSpec.ProgParser.parseChecked` (the parse together with the `q:`/`c:`
width and call-resolution checks), reflects the resulting `Circ` into a term and declares the
constant to be exactly that parse. There is therefore no second, hand-written copy to reconcile, and
none should be added here; the CI step `scripts/checks/check_prog_sole_source.py` refuses one.
-/

namespace FormalRV.QParamSpec.Programs

open FormalRV.QParam.GateLang
open FormalRV.QParam.GateLang.GExpr FormalRV.QParam.GateLang.Circ

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- Not `private`.  These four are the surface the spec files reason about, so a proof that has to
-- name a program's shape must be able to put them in a `simp` set — and a `private def` in another
-- module cannot be named at all.  `FormalRV/Examples/DJ/GadgetSpec.lean`'s
-- `dj_loopsLiveSource_holds` is the first proof that needs it and it is not the last.  These are
-- syntax helpers, not programs.
def v (s : String) : GExpr := var s
/-- A gadget call at the identity placement (construction-only; never a pattern). -/
def gc (nm : String) (args : List GExpr) : Circ := Circ.call nm args MapExpr.idM
def n0 : GExpr := lit 0
def n1 : GExpr := lit 1

/-! ## The five programs, each the parse of its file

Read the algorithm in the `.prog` file, not here.  Each file is self-contained: it carries the
transitive closure of every gadget its program calls, so one file tells you exactly what runs.

  §1 Deutsch–Jozsa                 `FormalRV/Examples/DJ/DJLegacy.prog`
  §2 Grover, one solution          `FormalRV/Examples/Grover/GroverLegacy.prog`
  §3 Measurement-uncompute adder   `FormalRV/Examples/MeasAdder/MeasAdderLegacy.prog`
  §4 Windowed table lookup / QROM  `FormalRV/Examples/Lookup/LookupLegacy.prog`
  §5 Textbook Shor                  `FormalRV/Examples/Shor/ShorLegacy.prog`
-/

prog_def dj        from "FormalRV/Examples/DJ/DJLegacy.prog"
prog_def grover    from "FormalRV/Examples/Grover/GroverLegacy.prog"
prog_def measAdder from "FormalRV/Examples/MeasAdder/MeasAdderLegacy.prog"
-- `LookupLegacy.prog` calls `unaryQROMCoh` / `unaryQROMSegCoh` (Gidney's X-basis measured
-- AND-uncompute release), not `unaryQROM` / `unaryQROMSeg` (the Z-basis `Circ.mz` release, which
-- measures the address bit and destroys the coherent load).  Same gadget parameter lists, same
-- recursion, same Toffoli/T/measurement counts; only the release differs.
prog_def lookup    from "FormalRV/Examples/Lookup/LookupLegacy.prog"
prog_def shor      from "FormalRV/Examples/Shor/ShorLegacy.prog"

/-! ## The one inline sub-term, pinned to the file -/

/-- One diffusion: H-layer, X-layer, the (n−1)-controlled Z, X-layer, H-layer.
    The multi-control is the `mcz` gadget (`Grover.qprog` defines it) — reused by the oracle too.

    This is not a second source.  `grover_contains_the_diffusion` below proves it is literally
    the sub-term of the parsed `grover`, so editing either side is a build error. -/
def groverDiffusion : Circ :=
    forRange "i" n0 (v "n") (Circ.H (v "i"))
  ⨾ forRange "i" n0 (v "n") (Circ.X (v "i"))
  ⨾ gc "mcz" [v "n", v "anc"]
  ⨾ forRange "i" n0 (v "n") (Circ.X (v "i"))
  ⨾ forRange "i" n0 (v "n") (Circ.H (v "i"))

/-- `groverDiffusion` is the diffusion inside the parsed `grover`, and `grover` is the file.
    `rfl`, so a drift on either side fails the build. -/
theorem grover_contains_the_diffusion :
    grover =
      (forRange "i" n0 (v "n") (Circ.H (v "i"))
        ⨾ forRange "t" n0 (v "k")
            (gc "groverOracle" [v "n", v "s", v "anc"] ⨾ groverDiffusion)
        ⨾ forRange "i" n0 (v "n") (Circ.mzInto (v "i") (add (add (v "rec") (v "n")) (v "i")))) :=
        rfl

end FormalRV.QParamSpec.Programs
