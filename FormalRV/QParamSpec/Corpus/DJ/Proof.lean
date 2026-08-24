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
-- for `djOracle_lower` — `10_DJ.prog` `use`s the primer, so its oracle IS the primer's.
import FormalRV.QParamSpec.Corpus.Primer.Proof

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

/-! ## §4 ★★★★★★ THE LOWERING — every piece borrowed, none re-derived

★ `DJ.lean`'s band lemmas were stated over `djGenv` although their proofs never read it. They are
generalised there now (`hBand_lower_gen`, `recordBand_lower_gen`), so this file cites them instead
of copying them. The oracle comes from `CorpusPrimer` — `10_DJ.prog` `use`s the primer, and the
gadget environments turn out to be the SAME LIST. -/

/-- ★★★ **`10_DJ`'s GADGET ENVIRONMENT IS THE PRIMER'S**, by `rfl`: the file `use`s
`01_primer.prog` and declares no gadget of its own. So every gadget fact proved in `CorpusPrimer`
applies here unchanged — in particular `djOracle_lower`. -/
theorem djGadgets_eq_primer :
    djGadgets = FormalRV.QParamSpec.CorpusPrimer.primerGadgets := rfl

/-- the `H` band, at this file's environment and offset `0`. -/
theorem djC_hBand_lower (dim : Nat) (env : VarEnv) (g : Nat) :
    (FormalRV.QParam.elabAt djGadgets [] (g + 2) env
        (Circ.forRange "i" (.lit 0) (.var "n") (Circ.H (.var "i")))).toBaseCom [] dim env 0
      = some ((List.range (FormalRV.QParamSpec.DJ.djN env)).foldl
          (fun acc k => Com.useq acc (Com.embedU (BaseUCom.H k))) Com.cskip) := by
  rw [FormalRV.QParamSpec.DJ.hBand_lower_gen djGadgets env g (.var "n") 0]
  simp only [Nat.zero_add]
  rfl

/-- ★★★★★ the READOUT band — and this is where the corpus's record base enters: `n + 1`, where the
    shipped program has `rec + n` (§2). -/
theorem djC_record_lower (dim : Nat) (env : VarEnv) (g : Nat) :
    (FormalRV.QParam.elabAt djGadgets [] (g + 5) env
        (Circ.forRange "i" (.lit 0) (.var "n")
          (Circ.mzInto (.var "i") (((GExpr.var "n").add (.lit 1)).add (.var "i"))))).toBaseCom
        [] dim env 0
      = some ((List.range (FormalRV.QParamSpec.DJ.djN env)).foldl
          (fun acc k => Com.useq acc
            (FormalRV.QParamSpec.DJ.recCellCom dim k
              (FormalRV.QParamSpec.DJ.djN env + 1 + k))) Com.cskip) := by
  rw [FormalRV.QParamSpec.DJ.recordBand_lower_gen djGadgets env g
        ((GExpr.var "n").add (.lit 1)) (fun _ => rfl)]
  rfl

/-- the ORACLE, from `CorpusPrimer` — the same gadget, the same environment. -/
theorem djC_oracle_lower (dim : Nat) (env : VarEnv) (f : Nat) (off : Nat) :
    (FormalRV.QParam.elabAt djGadgets [] (f + 4) env
        (Circ.call "djOracle" [.var "n", .var "a"] MapExpr.idM)).toBaseCom [] dim env off
      = some ((List.range ((GExpr.var "n").eval env [])).foldl
          (fun acc k => Com.useq acc
            (if ((GExpr.var "a").eval env []).testBit (0 + k)
             then Com.embedU (BaseUCom.CNOT (off + (0 + k)) (off + (GExpr.var "n").eval env []))
             else Com.cskip)) Com.cskip) := by
  rw [djGadgets_eq_primer]
  exact FormalRV.QParamSpec.CorpusPrimer.djOracle_lower dim env f (.var "n") (.var "a") off

/-- the oracle at this program's own offset `0`. -/
theorem djC_oracle_lower0 (dim : Nat) (env : VarEnv) (f : Nat) :
    (FormalRV.QParam.elabAt djGadgets [] (f + 4) env
        (Circ.call "djOracle" [.var "n", .var "a"] MapExpr.idM)).toBaseCom [] dim env 0
      = some ((List.range (FormalRV.QParamSpec.DJ.djN env)).foldl
          (fun acc k => Com.useq acc
            (if (FormalRV.QParamSpec.DJ.djA env).testBit k
             then Com.embedU (BaseUCom.CNOT k (FormalRV.QParamSpec.DJ.djN env))
             else Com.cskip)) Com.cskip) := by
  rw [djC_oracle_lower dim env f 0]
  simp only [Nat.zero_add]
  rfl

open FormalRV.QParamSpec.DJ in
/-- ★★★★★★ **THE WHOLE CORPUS PROGRAM, LOWERED**, at abstract `dim` and `env` — six components,
    every one of them borrowed.  This is `DJ.djProg_lower_eq`'s shape with the record base at
    `n + 1` instead of `rec + n`, which §2 measured as the ONLY difference between the two
    programs. -/
theorem djProgC_lower {dim : Nat} (env : VarEnv) :
    (FormalRV.QParam.elabAt djGadgets [] 64 env djProgC).toBaseCom [] dim env 0
      = some (Com.useq
          ((List.range (djN env)).foldl
            (fun acc k => Com.useq acc (Com.embedU (BaseUCom.H k))) Com.cskip)
          (Com.useq (Com.embedU (BaseUCom.X (djN env)))
            (Com.useq (Com.embedU (BaseUCom.H (djN env)))
              (Com.useq
                ((List.range (djN env)).foldl
                  (fun acc k => Com.useq acc
                    (if (djA env).testBit k
                     then Com.embedU (BaseUCom.CNOT k (djN env)) else Com.cskip)) Com.cskip)
                (Com.useq
                  ((List.range (djN env)).foldl
                    (fun acc k => Com.useq acc (Com.embedU (BaseUCom.H k))) Com.cskip)
                  ((List.range (djN env)).foldl
                    (fun acc k => Com.useq acc (recCellCom dim k (djN env + 1 + k)))
                    Com.cskip)))))) := by
  show ((FormalRV.QParam.elabAt djGadgets [] 64 env
      (Circ.forRange "i" (.lit 0) (.var "n") (Circ.H (.var "i"))
        ⨾ Circ.X (.var "n") ⨾ Circ.H (.var "n")
        ⨾ Circ.call "djOracle" [.var "n", .var "a"] MapExpr.idM
        ⨾ Circ.forRange "i" (.lit 0) (.var "n") (Circ.H (.var "i"))
        ⨾ Circ.forRange "i" (.lit 0) (.var "n")
            (Circ.mzInto (.var "i") (((GExpr.var "n").add (.lit 1)).add (.var "i"))))).toBaseCom
    [] dim env 0) = _
  rw [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq,
    FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq]
  have hX : (FormalRV.QParam.elabAt djGadgets [] 62 env (Circ.X (.var "n"))).toBaseCom [] dim env 0
      = some (Com.embedU (BaseUCom.X (djN env))) := by
    rw [FormalRV.QParam.elab_X]
    show some (Com.embedU (BaseUCom.X (0 + (GExpr.var "n").eval env []))) = _
    simp only [Nat.zero_add]
    rfl
  have hH : (FormalRV.QParam.elabAt djGadgets [] 61 env (Circ.H (.var "n"))).toBaseCom [] dim env 0
      = some (Com.embedU (BaseUCom.H (djN env))) := by
    rw [FormalRV.QParam.elab_H]
    show some (Com.embedU (BaseUCom.H (0 + (GExpr.var "n").eval env []))) = _
    simp only [Nat.zero_add]
    rfl
  exact FormalRV.QParamSpec.lower_seq_eq [] (djC_hBand_lower dim env 61)
    (FormalRV.QParamSpec.lower_seq_eq [] hX
      (FormalRV.QParamSpec.lower_seq_eq [] hH
        (FormalRV.QParamSpec.lower_seq_eq [] (djC_oracle_lower0 dim env 56)
          (FormalRV.QParamSpec.lower_seq_eq [] (djC_hBand_lower dim env 57)
            (djC_record_lower dim env 54)))))

/-! ## §5 ★★★★★★ THE CHANNEL

`DJ.lean`'s `dj_channel` looked like it depended on `djGenv`/`djProg`; the dependency was ONE
rewrite. `dj_channel_lowered` is the same theorem over the LOWERED form and an arbitrary record
base, so this file's program — the same shape at base `n + 1` — gets it directly.

⚠ The record base must sit STRICTLY above the data band. At `rb = n` the first record slot IS the
`|−⟩` wire. Here `rb = n + 1`, which is the tightest value that works, and it is forced by the
corpus header `program dj[q: n + 1, c: n]` rather than chosen. -/

open FormalRV.QParamSpec.DJ FormalRV.Framework.BaseCom Matrix in
/-- ★★★★★★ **THE WHOLE CORPUS CHANNEL, AT ABSTRACT `dim`, `n`, `a`.**  On `|0…0⟩` the program
    leaves a `|−⟩` on the target with the SECRET written on the record band.

    ⚠ `pureOf` IS QUALIFIED ON PURPOSE.  There are TWO of them —
    `FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.pureOf` (what `DJ.lean` opens, and therefore
    what `dj_channel_lowered` is stated in) and `CorpusRail.pureOf` (which this file opens).  They
    are the same definition but DIFFERENT CONSTANTS, and a bare `pureOf` here would silently pick
    the wrong one. -/
theorem djC_channel (dim : Nat) (env : VarEnv)
    (hn : 0 < djN env) (hnd : djN env + 1 ≤ dim) (hfit : djN env + 1 + djN env ≤ dim)
    (C : BaseCom dim)
    (hC : (FormalRV.QParam.elabAt djGadgets [] 64 env djProgC).toBaseCom [] dim env 0 = some C) :
    c_eval C (FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.pureOf dim (fun _ => false))
      = minusAt dim (djN env)
          (recBandAssign (bandAssign (djA env) (fun _ => false) (djN env))
            (djN env + 1) (djN env))
        * (minusAt dim (djN env)
            (recBandAssign (bandAssign (djA env) (fun _ => false) (djN env))
              (djN env + 1) (djN env)))ᴴ := by
  rw [djProgC_lower (dim := dim) env] at hC
  have hCe := Option.some_inj.mp hC
  subst hCe
  exact dj_channel_lowered dim env (djN env + 1) hn hnd (by omega) (by omega)

end FormalRV.QParamSpec.CorpusDJ
