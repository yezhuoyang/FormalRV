/-
  FormalRV.QParamSpec.Corpus.DJ.Proof — ★★★★★ **DEUTSCH–JOZSA, BOUND TO THE CORPUS FILE.**

  ⚠ REBUILD MARKER: a `.prog` edit does NOT invalidate this olean — the file is not a Lean
  dependency. After editing `10_DJ.prog`, change THIS file (not just `touch` it: lake hashes
  content) or the constants below silently keep the OLD parse.

  ★ WHAT THIS FILE IS FOR.  `FormalRV/QParamSpec/DJ.lean` proves the Deutsch–Jozsa lane end to end
  (9 of 9 obligations, `dj_channel` at abstract `dim`/`env`).  This file's job is to bind that
  result to `10_DJ.prog` — and §2 below is the measurement that says exactly what stands between
  them, because it is NOT what the two files' text suggests.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QParamSpec.Corpus.Rail
import FormalRV.QParamSpec.QParamFromProg
import FormalRV.QParamSpec.FromProg
import FormalRV.QParamSpec.Programs

namespace FormalRV.QParamSpec.CorpusDJ

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.CorpusRail

/-! ## §1 THE PROGRAM AND SPEC HALVES, FROM THE FILE -/

prog_env djGadgets from "FormalRV/QParamSpec/Corpus/DJ/10_DJ.prog"
prog_def djProgC from "FormalRV/QParamSpec/Corpus/DJ/10_DJ.prog"
qparmspec_defs djCDefs from "FormalRV/QParamSpec/Corpus/DJ/10_DJ.prog"
qparmspec_def djCReq from "FormalRV/QParamSpec/Corpus/DJ/10_DJ.prog" for "dj"

/-! ## §2 ★★★★★★ THE MEASUREMENT — how `10_DJ.prog` DIFFERS from the shipped `programs/DJ.prog`

⚠⚠ **THE BODIES ARE CHARACTER-IDENTICAL AND THE PROGRAMS ARE STILL NOT THE SAME TERM.**  Read the
two files side by side and every statement matches (`for 0 ≤ i < n: H(i)`, `X(n)`, `H(n)`,
`djOracle(n, a) @ id()`, the second `H` band, the `measure`/`when` loop).  What differs is the
HEADER:

    programs/DJ.prog   :  params n, a, rec   program[q: rec + n, c: n]
    10_DJ.prog         :  params n, a        program dj[q: n + 1, c: n]

and `c` is a PRIVATE, 0-BASED register that the parser places immediately above the qubit width.
So the RECORD BASE is baked into the parsed term, and the two parses differ in exactly one place:

    `Programs.dj`  measures into  `(rec + n) + i`
    `djProgC`      measures into  `(n + 1) + i`

★ Everything else — including `MapExpr.gen (GExpr.var "#i")` on the oracle call — is identical.
So `DJ.lean`'s results transplant at any environment where `rec` reads as `1`, and NOT otherwise;
at an environment with no `rec` binding the shipped program's base collapses to `0 + n = n`
(`gadget-body-free-names-are-silently-wrong-circuits`), which is the WRONG wire and would go
unnoticed. -/

/-- ★★★ **THE PARSE, PINNED.**  `rfl`, so a drifting `.prog` moves this line. -/
theorem djProgC_pin :
    djProgC =
      .seq (.forRange "i" (.lit 0) (.var "n") (Circ.H (.var "i")))
        (.seq (Circ.X (.var "n"))
          (.seq (Circ.H (.var "n"))
            (.seq (Circ.call "djOracle" [.var "n", .var "a"] (MapExpr.gen (.var "#i")))
              (.seq (.forRange "i" (.lit 0) (.var "n") (Circ.H (.var "i")))
                (.forRange "i" (.lit 0) (.var "n")
                  (.seq (Circ.measure (.var "i") (((GExpr.var "n").add (.lit 1)).add (.var "i")))
                    (Circ.cif (((GExpr.var "n").add (.lit 1)).add (.var "i"))
                      (Circ.X (.var "i"))))))))) := rfl

/-- ★★★★★ **THE ONE DIFFERENCE, AS A THEOREM.**  The shipped program's record base and this one's
    agree exactly when `rec` reads as `1` — which is what a transplant of `DJ.lean`'s `dj_channel`
    must supply, and the only thing it must supply about the wiring. -/
theorem recBase_agree (env : VarEnv) (h : (GExpr.var "rec").eval env [] = 1) :
    ((GExpr.var "rec").add (GExpr.var "n")).eval env []
      = ((GExpr.var "n").add (GExpr.lit 1)).eval env [] := by
  show (GExpr.var "rec").eval env [] + (GExpr.var "n").eval env []
      = (GExpr.var "n").eval env [] + (GExpr.lit 1).eval env []
  rw [h]
  show 1 + (GExpr.var "n").eval env [] = (GExpr.var "n").eval env [] + 1
  omega

/-- ⚠⚠ **AND THE REFUTATION AT `rec = 0`** — the case an environment that simply forgets to bind
    `rec` lands in.  The two bases differ by the whole target wire, so a transplant that omits the
    `rec = 1` hypothesis is not merely unproved, it is FALSE. -/
theorem recBase_disagree_without_rec (env : VarEnv) (h : (GExpr.var "rec").eval env [] = 0) :
    ((GExpr.var "rec").add (GExpr.var "n")).eval env []
      + 1 = ((GExpr.var "n").add (GExpr.lit 1)).eval env [] := by
  show (GExpr.var "rec").eval env [] + (GExpr.var "n").eval env [] + 1
      = (GExpr.var "n").eval env [] + (GExpr.lit 1).eval env []
  rw [h]
  show 0 + (GExpr.var "n").eval env [] + 1 = (GExpr.var "n").eval env [] + 1
  omega

/-! ## §3 THE SPEC HALF, PINNED

⚠⚠ **`dj`'s `ensures` IS A BARE WRITER**, so `Assertion.asWriter` returns `some` and `specTriple`
takes the `satisfiesWriter` (band-STABILISATION) branch — **NOT** the state-equality arm the §14
phase drivers feed.  The survey files `dj` under `phase` because its BODY carries `H`/`measure`, but
it is not a §14 row and reaching for `specTriple_of_conjugation` here would be a category error. -/

theorem djC_binders : djCReq.binders = [] := rfl

theorem djC_assumes : djCReq.assumes
    = some { ket := .w (.ketConst false
        (.range .q (.lit 0) ((SExpr.var "n").add (SExpr.lit 1)))) } := rfl

theorem djC_ensures : djCReq.ensures
    = some { ket := .w (.tensor
        (.ketConst false (.range .q (.lit 0) (.var "n")))
        (.ketMinus (.one .q (.var "n")))) } := rfl

/-- …and therefore the `ensures` really IS a writer — the branch above is the one that fires. -/
theorem djC_ensures_is_a_writer :
    (djCReq.ensures.bind Assertion.asWriter).isSome = true := rfl

end FormalRV.QParamSpec.CorpusDJ
