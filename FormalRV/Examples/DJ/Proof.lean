import FormalRV.QParamSpec.Basis.Rail
import FormalRV.QParamSpec.QParam.QParamFromProg
-- §7's Born column: `recWires` + `bandProj_recWires_support` — the record-band fold both lanes
-- had written by hand.  Imported for the `outcomes` proof, not for the `specTriple` one.
import FormalRV.QParamSpec.QParam.QParamBridge
import FormalRV.QParamSpec.FromProg
import FormalRV.QParamSpec.Programs
-- for `djOracle_lower` — `DJ.prog` `use`s the primer, so its oracle IS the primer's.
import FormalRV.Examples.Primer.Proof

/-!
# Deutsch–Jozsa bound to the corpus file `DJ.prog`

This module binds the Deutsch–Jozsa result of `FormalRV/QParamSpec/DJ.lean` to `FormalRV/Examples/DJ/DJ.prog`: it
reads the program, gadgets and spec from the file (`prog_env`, `prog_def`, `qparmspec_def`), measures where the
parse differs from `DJLegacy.prog` (the record base, `recBase_agree`), and lowers it piece by piece by reusing the
primer's oracle (`djGadgets_eq_primer`, `djProgC_lower`). It proves the channel `djC_channel`, the spec triple
`djC_correct` with the satisfiability witness `djC_row_is_satisfiable`, and the `outcomes` column `djC_outcomes`
(`Pr[c[0,n) = a] = 1`). Lake does not track `DJ.prog`, so after editing it this file must change for the constants
to be re-parsed.
-/

open FormalRV.QParamSpec

namespace FormalRV.Examples.DJ

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.BasisRail

/-! ## §1 The program and spec halves, from the file -/

prog_env djGadgets from "FormalRV/Examples/DJ/DJ.prog"
prog_def djProgC from "FormalRV/Examples/DJ/DJ.prog"
qparmspec_defs djCDefs from "FormalRV/Examples/DJ/DJ.prog"
qparmspec_def djCReq from "FormalRV/Examples/DJ/DJ.prog" for "dj"

/-! ## §2 THE MEASUREMENT — how `DJ.prog` DIFFERS from the shipped `programs/DJLegacy.prog`

**THE BODIES ARE CHARACTER-IDENTICAL AND THE PROGRAMS ARE STILL NOT THE SAME TERM.**  Read the
two files side by side and every statement matches (`for 0 ≤ i < n: H(i)`, `X(n)`, `H(n)`,
`djOracle(n, a) @ id()`, the second `H` band, the `measure`/`when` loop).  What differs is the
HEADER:

    programs/DJLegacy.prog   :  params n, a, rec   program[q: rec + n, c: n]
    DJ.prog         :  params n, a        program dj[q: n + 1, c: n]

and `c` is a PRIVATE, 0-BASED register that the parser places immediately above the qubit width.
So the RECORD BASE is baked into the parsed term, and the two parses differ in exactly one place:

    `Programs.dj`  measures into  `(rec + n) + i`
    `djProgC`      measures into  `(n + 1) + i`

Everything else — including `MapExpr.gen (GExpr.var "#i")` on the oracle call — is identical.
So `DJ.lean`'s results transplant at any environment where `rec` reads as `1`, and NOT otherwise;
at an environment with no `rec` binding the shipped program's base collapses to `0 + n = n`
(`gadget-body-free-names-are-silently-wrong-circuits`), which is the WRONG wire and would go
unnoticed. -/

/-- **THE PARSE, PINNED.**  `rfl`, so a drifting `.prog` moves this line. -/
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

/-- **THE ONE DIFFERENCE, AS A THEOREM.**  The shipped program's record base and this one's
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

/-- **AND THE REFUTATION AT `rec = 0`** — the case an environment that simply forgets to bind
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

/-! ## §3 The spec half, pinned

**`dj`'s `ensures` IS A BARE WRITER**, so `Assertion.asWriter` returns `some` and `specTriple`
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

/-! ## §4 THE LOWERING — every piece borrowed, none re-derived

`DJ.lean`'s band lemmas were stated over `djGenv` although their proofs never read it. They are
generalised there now (`hBand_lower_gen`, `recordBand_lower_gen`), so this file cites them instead
of copying them. The oracle comes from `CorpusPrimer` — `DJ.prog` `use`s the primer, and the
gadget environments turn out to be the SAME LIST. -/

/-- **`DJ`'s GADGET ENVIRONMENT IS THE PRIMER'S**, by `rfl`: the file `use`s
`primer.prog` and declares no gadget of its own. So every gadget fact proved in `CorpusPrimer`
applies here unchanged — in particular `djOracle_lower`. -/
theorem djGadgets_eq_primer :
    djGadgets = FormalRV.QParamSpec.CorpusPrimer.primerGadgets := rfl

/-- the `H` band, at this file's environment and offset `0`. -/
theorem djC_hBand_lower (dim : Nat) (env : VarEnv) (g : Nat) :
    (FormalRV.QParam.elabAt djGadgets [] (g + 2) env
        (Circ.forRange "i" (.lit 0) (.var "n") (Circ.H (.var "i")))).toBaseCom [] dim env 0
      = some ((List.range (FormalRV.Examples.DJ.Spec.djN env)).foldl
          (fun acc k => Com.useq acc (Com.embedU (BaseUCom.H k))) Com.cskip) := by
  rw [FormalRV.Examples.DJ.Spec.hBand_lower_gen djGadgets env g (.var "n") 0]
  simp only [Nat.zero_add]
  rfl

/-- the READOUT band — and this is where the corpus's record base enters: `n + 1`, where the
    shipped program has `rec + n` (§2). -/
theorem djC_record_lower (dim : Nat) (env : VarEnv) (g : Nat) :
    (FormalRV.QParam.elabAt djGadgets [] (g + 5) env
        (Circ.forRange "i" (.lit 0) (.var "n")
          (Circ.mzInto (.var "i") (((GExpr.var "n").add (.lit 1)).add (.var "i"))))).toBaseCom
        [] dim env 0
      = some ((List.range (FormalRV.Examples.DJ.Spec.djN env)).foldl
          (fun acc k => Com.useq acc
            (FormalRV.Examples.DJ.Spec.recCellCom dim k
              (FormalRV.Examples.DJ.Spec.djN env + 1 + k))) Com.cskip) := by
  rw [FormalRV.Examples.DJ.Spec.recordBand_lower_gen djGadgets env g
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
      = some ((List.range (FormalRV.Examples.DJ.Spec.djN env)).foldl
          (fun acc k => Com.useq acc
            (if (FormalRV.Examples.DJ.Spec.djA env).testBit k
             then Com.embedU (BaseUCom.CNOT k (FormalRV.Examples.DJ.Spec.djN env))
             else Com.cskip)) Com.cskip) := by
  rw [djC_oracle_lower dim env f 0]
  simp only [Nat.zero_add]
  rfl

open FormalRV.Examples.DJ.Spec FormalRV.QParamSpec.Basis in
/-- **THE WHOLE CORPUS PROGRAM, LOWERED**, at abstract `dim` and `env` — six components,
    every one of them borrowed.  This is `FormalRV.Examples.DJ.Spec.djProg_lower_eq`'s shape with the record base at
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

/-! ## §5 The channel

`DJ.lean`'s `dj_channel` looked like it depended on `djGenv`/`djProg`; the dependency was ONE
rewrite. `dj_channel_lowered` is the same theorem over the LOWERED form and an arbitrary record
base, so this file's program — the same shape at base `n + 1` — gets it directly.

The record base must sit STRICTLY above the data band. At `rb = n` the first record slot IS the
`|−⟩` wire. Here `rb = n + 1`, which is the tightest value that works, and it is forced by the
corpus header `program dj[q: n + 1, c: n]` rather than chosen. -/

open FormalRV.Examples.DJ.Spec FormalRV.QParamSpec.Basis FormalRV.Framework.BaseCom Matrix in
/-- **THE WHOLE CORPUS CHANNEL, AT ABSTRACT `dim`, `n`, `a`.**  On `|0…0⟩` the program
    leaves a `|−⟩` on the target with the SECRET written on the record band.

    `pureOf` IS QUALIFIED ON PURPOSE.  There are TWO of them —
    `FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.pureOf` (what `DJ.lean` opens, and therefore
    what `dj_channel_lowered` is stated in) and `BasisRail.pureOf` (which this file opens).  They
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

/-! ## §6 `dj` meets its spec

This is the `satisfiesWriter` branch, NOT a §14 driver (§3).  The `ensures` writer names two
bands and the output state must be STABILISED by both: `|0⟩_q[0,n)` because the correction loop
resets every data wire, and `|−⟩_q[n]` because the target never left that eigenspace. -/

open FormalRV.Examples.DJ.Spec FormalRV.QParamSpec.Basis Matrix in
/-- a projector that supports `minusAt` supports its density. -/
private theorem minusAt_outer_support {dim : Nat} (cw : Nat)
    (P : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ) (f : Nat → Bool)
    (h : P * minusAt dim cw f = minusAt dim cw f) :
    P * (minusAt dim cw f * (minusAt dim cw f)ᴴ) = minusAt dim cw f * (minusAt dim cw f)ᴴ := by
  rw [← Matrix.mul_assoc, h]

open FormalRV.Examples.DJ.Spec FormalRV.QParamSpec.Basis Matrix in
/-- the `|−⟩` factor: `pmMat true` padded at the target IS `minusProj`. -/
private theorem pmMat_pad_eq_minusProj (dim cw : Nat) :
    pad_u dim cw (pmMat true) = minusProj cw dim := by
  rw [minusProj_eq_pad]
  simp [pmMat]

open FormalRV.Examples.DJ.Spec FormalRV.QParamSpec.Basis FormalRV.Framework.BaseCom Matrix in
/-- **THE DEUTSCH–JOZSA PROGRAM MEETS ITS CORPUS SPEC**, ∀ `dim`, ∀ `n`, ∀ secret `a`.

Every ingredient is borrowed: `djC_channel` for the state, `minusProj_minusAt` for the `|−⟩`
factor, `proj_minusAt_eq` + `recBandAssign_input` for the reset data band, and
`satisfiesWriter_of_support` for the one-sided ⟹ two-sided step. -/
theorem djC_correct (de : DefEnv) (F : Nat) (c : Ctx) (dim : Nat) (env : VarEnv)
    (hn : 0 < djN env) (hnd : djN env + 1 ≤ dim) (hfit : djN env + 1 + djN env ≤ dim)
    (hNc : SExpr.evalF de F c (SExpr.var "n") = ((djN env : Nat) : ℂ))
    (C : BaseCom dim)
    (hC : (FormalRV.QParam.elabAt djGadgets [] 64 env djProgC).toBaseCom [] dim env 0 = some C) :
    specTriple djCReq de F c dim C := by
  have hnlt : djN env < dim := by omega
  set g : Nat → Bool :=
    recBandAssign (bandAssign (djA env) (fun _ => false) (djN env)) (djN env + 1) (djN env)
    with hg
  have hgz : ∀ j, j < djN env → g j = false := by
    intro j hj
    rw [hg]
    exact recBandAssign_input _ _ (djN env) (by omega) j hj
  have hpre : Ket.toVec de F c dim
        (.w (.ketConst false (.range .q (.lit 0) ((SExpr.var "n").add (SExpr.lit 1)))))
      = f_to_vec dim (fun _ => false) := by
    exact toVec_ketConst_false de F c dim _
  have hwmin : Band.wires de F c (Band.one Space.q (SExpr.var "n")) = [djN env] := by
    simp [Band.wires, valN_toN hNc]
  have hwband : Band.wires de F c (Band.range Space.q (SExpr.lit 0) (SExpr.var "n"))
      = List.range (djN env) := BasisRail.wires_range_zero de F c _ _ hNc
  unfold specTriple
  rw [djC_binders]
  -- the residual `underBinders … []` is DEFINITIONALLY the body, but `rw` is syntactic and
  -- cannot see through it (same trap as `CorpusPrimer.kickbackCX_correct`).
  show satisfiesWriter de F c dim
      ((Writer.ketConst false (Band.range Space.q (SExpr.lit 0) (SExpr.var "n"))).tensor
        (Writer.ketMinus (Band.one Space.q (SExpr.var "n"))))
      (c_eval C (Ket.toVec de F c dim
          (Ket.w (Writer.ketConst false
            (Band.range Space.q (SExpr.lit 0) ((SExpr.var "n").add (SExpr.lit 1)))))
        * (Ket.toVec de F c dim
            (Ket.w (Writer.ketConst false
              (Band.range Space.q (SExpr.lit 0) ((SExpr.var "n").add (SExpr.lit 1))))))ᴴ))
  rw [hpre,
      show f_to_vec dim (fun _ => false) * (f_to_vec dim (fun _ => false))ᴴ
        = FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.pureOf dim (fun _ => false) from rfl,
      djC_channel dim env hn hnd hfit C hC]
  refine satisfiesWriter_of_support de F c dim _ _ (outer_conjTranspose _) ?_
  -- THE `|−⟩` FACTOR, then the reset data band — the order `Writer.proj` multiplies them.
  have hmin : (padBand dim (Band.wires de F c (Band.one Space.q (SExpr.var "n")))
        (fun _ => pmMat true))
        * (minusAt dim (djN env) g * (minusAt dim (djN env) g)ᴴ)
      = minusAt dim (djN env) g * (minusAt dim (djN env) g)ᴴ := by
    rw [hwmin]
    refine padBand_support dim _ _ _ ?_
    intro pq hpq
    simp only [List.zipIdx, List.mem_cons, List.not_mem_nil, or_false] at hpq
    subst hpq
    refine minusAt_outer_support _ _ _ ?_
    rw [pmMat_pad_eq_minusProj]
    exact minusProj_minusAt dim (djN env) hnlt g
  have hband : (bandProj dim
        (Band.wires de F c (Band.range Space.q (SExpr.lit 0) (SExpr.var "n"))) (fun _ => false))
        * (minusAt dim (djN env) g * (minusAt dim (djN env) g)ᴴ)
      = minusAt dim (djN env) g * (minusAt dim (djN env) g)ᴴ := by
    rw [bandProj_eq_padBand, hwband]
    refine padBand_support dim _ _ _ ?_
    intro pq hpq
    obtain ⟨_, hlt, hget⟩ := List.mem_zipIdx hpq
    simp only [List.length_range, Nat.zero_add] at hlt
    simp only [List.getElem_range, Nat.sub_zero] at hget
    refine minusAt_outer_support _ _ _ ?_
    have hp1 : pq.1 = pq.2 := hget
    rw [hp1]
    have : pad_u dim pq.2 (BaseUCom.bool_to_matrix false)
        = BaseUCom.proj pq.2 dim (g pq.2) := by rw [hgz pq.2 hlt]; rfl
    rw [this]
    exact proj_minusAt_eq dim pq.2 (djN env) (by omega) (by omega) g
  simp only [Writer.proj]
  rw [Matrix.mul_assoc, hmin]
  exact hband

open FormalRV.Examples.DJ.Spec FormalRV.QParamSpec.Basis in
/-- **THE ANTI-VACUITY WITNESS.**  `djC_correct` takes five hypotheses AND a lowering; all six
    are inhabited at `n = 1`, `a = 1`, `dim = 3` (the smallest `dim` its own `hfit` admits).  The
    lowering is not assumed — `djProgC_lower` supplies it, so the row is a theorem about a REAL
    circuit (`tobaseCom-refuses-call-transport-vacuous` is the shape this rules out).

    The secret is `1`, not `0`: at `a = 0` the oracle is all-`cskip` and the row would hold for
    the trivial reason. -/
theorem djC_row_is_satisfiable (de : DefEnv) (F : Nat) :
    ∃ C : BaseCom 3, specTriple djCReq de F { vars := [("n", ((1 : Nat) : ℂ))] } 3 C := by
  refine ⟨_, djC_correct de F _ 3 [("n", 1), ("a", 1)] ?_ ?_ ?_ ?_ _ (djProgC_lower _)⟩
  · show 0 < 1; omega
  · show 1 + 1 ≤ 3; omega
  · show 1 + 1 + 1 ≤ 3; omega
  · have hd1 : djN [("n", 1), ("a", 1)] = 1 := rfl
    rw [hd1]
    refine valN_var _ _ _ _ _ ?_
    simp [Ctx.lookupVar]

/-! ## §7 The `outcomes` column — `Pr[ c[0,n) = a ] = 1`

**WHY THIS IS A SEPARATE THEOREM AND NOT PART OF `djC_correct`.**  `specTriple` conjoins
`requires`/`assumes`/`ensures` and stops; `outcomes` has its own predicate, `Meaning.specOutcomes`.
So `djC_correct` — which is a `specTriple` — proves the STATE half of this block and says nothing
about the measurement statistics, even though the statistics are the POINT of Deutsch–Jozsa.  I
closed that row on 2026-08-23 without flagging the gap and caught it two turns later by counting
`outcomes` lines; `scripts/surveys/survey_basis_rows.py` now prints the offenders by name.

**THE FIX IS THIS THEOREM, NOT A WIDER `specTriple`.**  Folding `specOutcomes` into `specTriple`
is the owner's stated preference and is a live task, but it is a change to a shared core file with
two `useq` composition rules over it (`QParamCompose:518`, `:583`), each of which would need a new
`B.outcomes = B2.outcomes` side condition.  This theorem is what such a fold would CITE, so it is
worth having either way, and the row's Born line stops being unproved today.

**THE ROUTE IS DJParsed's, TRANSPLANTED — SIX STEPS, EVERY ONE BORROWED.**  `djC_channel` for
the state; `recBandAssign_rec` for what the record band picked up; `proj_minusAt_eq` for the
one-sided support off the `|−⟩` wire; `Bridge.bandProj_recWires_support` to fold the cells into the
band; `bandReadsProb_of_support` to collapse the read to a trace; `trace_minusAt` for `1`.

**AND THE ONE-SIDED / CONJUGATED DISTINCTION IS THE WHOLE REASON IT IS SHORT.**  A Born read is
`trace (P * ρ)`, so it needs `P * ρ = ρ`; an `ensures` needs `P * ρ * Pᴴ = ρ`.  Reaching for the
`ensures` lemma here is what makes `outcomes` columns look hard. -/

/-- The corpus block's parsed Born line, pinned to the shape the proof consumes. -/
theorem djC_outcomes_pin :
    djCReq.outcomes
      = Outcomes.prCmp (Band.range Space.c (SExpr.lit 0) (SExpr.var "n")) (SExpr.var "a")
          CmpOp.eq (SExpr.lit 1) := rfl

open FormalRV.Examples.DJ.Spec FormalRV.QParamSpec.Basis in
/-- The record band of `DJ.prog` is `[n+1, n+1+n)` — the corpus program's record base is `n+1`,
    NOT the shipped lane's `rec + n` (§2).  `hRec` is a HYPOTHESIS on the caller's `Ctx` because
    `Ctx.rbase` is a field, not a lookup of a variable called `rec` (`QParamAst:72`). -/
theorem djC_c_wires (de : DefEnv) (F : Nat) (c : Ctx) (env : VarEnv)
    (hNc : SExpr.evalF de F c (SExpr.var "n") = ((djN env : Nat) : ℂ))
    (hRec : c.recBase = djN env + 1) :
    (Band.range Space.c (SExpr.lit 0) (SExpr.var "n")).wires de F c
      = FormalRV.QParamSpec.QParamSpec.Bridge.recWires (djN env + 1) (djN env) := by
  simp only [Band.wires, FormalRV.QParamSpec.QParamSpec.Bridge.recWires, hRec, beq_self_eq_true,
    if_pos, valN_toN hNc, valN_toN (valN_lit de F c 0)]
  simp

open FormalRV.Examples.DJ.Spec FormalRV.QParamSpec.Basis FormalRV.Framework.BaseCom Matrix in
/-- **THE DEUTSCH–JOZSA PROGRAM'S RECORD BAND READS THE SECRET WITH PROBABILITY 1**, ∀ `dim`,
    ∀ `n`, ∀ secret `a` — the corpus block's `outcomes` line, as the parsed obligation. -/
theorem djC_outcomes (de : DefEnv) (F : Nat) (c : Ctx) (dim : Nat) (env : VarEnv)
    (hn : 0 < djN env) (hnd : djN env + 1 ≤ dim) (hfit : djN env + 1 + djN env ≤ dim)
    (hNc : SExpr.evalF de F c (SExpr.var "n") = ((djN env : Nat) : ℂ))
    (hAc : toN (SExpr.evalF de F c (SExpr.var "a")) = djA env)
    (hRec : c.recBase = djN env + 1)
    (C : BaseCom dim)
    (hC : (FormalRV.QParam.elabAt djGadgets [] 64 env djProgC).toBaseCom [] dim env 0 = some C) :
    specOutcomes djCReq de F c dim
      (c_eval C (FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.pureOf dim (fun _ => false))) := by
  set n := djN env with hnDef
  set g : Nat → Bool :=
    recBandAssign (bandAssign (djA env) (fun _ => false) n) (n + 1) n with hg
  set ρ := minusAt dim n g * (minusAt dim n g)ᴴ with hρ
  have hchan := djC_channel dim env hn hnd hfit C hC
  -- (2) the record wire `n+1+i` picked up bit `i` of the secret
  have hbit : ∀ i, i < n → g (n + 1 + i) = Nat.testBit (djA env) i := by
    intro i hi
    rw [hg, recBandAssign_rec _ (n + 1) n (by omega) i hi]
    simp [bandAssign, Nat.not_lt.mpr (show n ≤ n + 1 + i by omega), hi]
  -- (3)+(4): the band ONE-SIDEDLY supports the final state, wire by wire
  have hsupp : bandProj dim
      (FormalRV.QParamSpec.QParamSpec.Bridge.recWires (n + 1) n)
      (fun j => Nat.testBit (djA env) j) * ρ = ρ := by
    refine FormalRV.QParamSpec.QParamSpec.Bridge.bandProj_recWires_support ρ (n + 1) n _
      (fun i hi => ?_)
    rw [← hbit i hi, hρ, ← Matrix.mul_assoc,
      proj_minusAt_eq dim (n + 1 + i) n (by omega) (by omega) g]
  -- (5)+(6): the read collapses to the trace, which is 1
  unfold specOutcomes
  rw [djC_outcomes_pin]
  show CmpOp.relR .eq (bandReadsProb dim
      ((Band.range Space.c (SExpr.lit 0) (SExpr.var "n")).wires de F c)
      (toN (SExpr.evalF de F c (SExpr.var "a")))
      (c_eval C (FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.pureOf dim
        (fun _ => false)))).re
    (SExpr.evalF de F c (SExpr.lit 1)).re
  rw [hAc, djC_c_wires de F c env hNc hRec, hchan,
    bandReadsProb_of_support dim _ _ ρ hsupp, hρ, trace_minusAt dim n (by omega) g]
  simp [CmpOp.relR, SExpr.evalF]

open FormalRV.Examples.DJ.Spec FormalRV.QParamSpec.Basis FormalRV.Framework.BaseCom Matrix in
/-- **ANTI-VACUITY FOR THE BORN COLUMN**, at `n = 1`, `a = 1`, `dim = 3`, with the lowering
    supplied rather than assumed.  `a = 1` again, not `0`: at `a = 0` the record band reads all
    zeros and `Pr[…] = 1` would hold of a program that never ran the oracle. -/
theorem djC_outcomes_is_satisfiable (de : DefEnv) (F : Nat) :
    ∃ C : BaseCom 3, specOutcomes djCReq de F
      { vars := [("n", ((1 : Nat) : ℂ)), ("a", ((1 : Nat) : ℂ))], rbase := 2 } 3
      (c_eval C (FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.pureOf 3 (fun _ => false))) := by
  refine ⟨_, djC_outcomes de F _ 3 [("n", 1), ("a", 1)] ?_ ?_ ?_ ?_ ?_ rfl _ (djProgC_lower _)⟩
  · show 0 < 1; omega
  · show 1 + 1 ≤ 3; omega
  · show 1 + 1 + 1 ≤ 3; omega
  · have hd1 : djN [("n", 1), ("a", 1)] = 1 := rfl
    rw [hd1]
    refine valN_var _ _ _ _ _ ?_
    simp [Ctx.lookupVar]
  · have ha1 : djA [("n", 1), ("a", 1)] = 1 := rfl
    rw [ha1]
    show toN (SExpr.evalF de F _ (SExpr.var "a")) = 1
    rw [valN_var _ _ _ _ (1 : Nat) (by simp [Ctx.lookupVar])]
    simp [toN, toI]

end FormalRV.Examples.DJ

-- reparse-2026-09-01b
