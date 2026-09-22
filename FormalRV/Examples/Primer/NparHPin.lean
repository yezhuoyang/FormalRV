import FormalRV.Examples.Primer.SpecTargets
import FormalRV.QParamSpecPPM.PPMCompileNorm
import FormalRV.Examples.DJ.ParsedArtifacts
import FormalRV.QParamPPM.MeasureResetCore
import FormalRV.QParamSpecPPM.FromQppm
import FormalRV.QParamSpecPPM.Obligation
import FormalRV.QParamSpecPPM.FoldInduction
import FormalRV.QParamPPM.HLoopEncapsulation
import FormalRV.QParam.Ex1_ParallelH

/-!
# `nparH` — THE ARTIFACT'S LOOP, PINNED TO THE PROVED `H` CELL

★★★★ **WHAT THIS FILE DOES.**  The gadget `nparH(n, base)` of `01_primer.qppm` (and, byte for
byte, of `10_DJ.qppm`) is a `for 0 <= i < n` whose body is THREE magic-state quarter rotations
(`Z`, `X`, `Z`) on `q[base+i]` — the Hadamard written as three π/4 rotations.  This file

* pins the PARSED gadget body to a transcription (`nparH_body_in_primer`, `nparH_body_in_dj`) —
  `rfl` against BOTH artifacts;
* pins the parsed spec block's four columns (`nparH_*_pin`);
* pins the COMPILATION of that body through `toCircFreshInlined` (`nparH_circ_pin`, generic in the
  gadget environment — the body has no calls) to `Circ.forRange "i" 0 n nparHCell`;
* lowers ONE trip of `nparHCell` through `Circ.toBaseCom` to `flatCell` (`nparHCell_lowers`), a
  right-nested chain of the SHIPPED atoms of `QuarterRotEncapsulation` (`mzIntoComC`, `prepYComC`,
  `measP2ComC`, `measP2XComC`, `measP1ComC`, `corrZComC`, `corrXComC`) at the artifact's wires;
* lowers the whole gadget to the plain fold of `flatCell` (`nparH_lowers`);
* shows the compiled trip is a RE-ASSOCIATION of the proved cell `hCellComC`
  (`flatCell_c_eval_eq_hCellF`: same eighteen atoms, same linear order, different brackets), and
* folds `HLoopEncapsulation.hLoop_lowers_affine` over it (`nparH_lowersUpToJunk`): the compiled
  gadget IS `n` Hadamards up to a resource-local junk, on inputs clean on the ladder ancilla and
  the records.

⚠ THE WIRES ARE READ OUT OF THE ARTIFACT, NOT CHOSEN.  The compiler places trip `i`'s three
ancillas at `ancBase + 3·i + j` and its nine records at `mBase + 9·i + m` (the loop stride `9` is
`mWidth` of the body, written by the compiler as a sum of fifteen literals — `wGE` below), and
borrows `measAnc` as the shared ladder ancilla.  `wire_q`, `wire_a`, `wire_m`, `wire_ma` are the
wire arithmetic, stated under the only hypothesis the compiler's environment needs: the three
placement expressions do not mention the loop variable `i`.

⚠ `nparH_lowers` exposes the trip count as `(GExpr.var "n").eval env aenv` — the value the
circuit was built at — and the loop binding as `("i", k) :: env`, reached through the
abbreviations `qE`/`aE`/`mE`/`maE`: `Circ.toBaseCom`'s `forRange` arm spells it
`("i", lo.eval env aenv + k)` with `lo = lit 0`, and the proof normalises that `0 + k` to `k`
(`Nat.zero_add`) before the abbreviations are matched.

⚠ COUNTING.  The SOURCE body has fifteen statements per trip (three rotations × `prepare`,
`measure`, `measure`, `when`, `when`), and `mWidth` is written as fifteen literals (`wGE`).  The
flattened `BaseCom` has EIGHTEEN atoms per trip (six per quarter rotation: `mz`, `prep`, `P2`,
`P1`, `corr`, `corr`): the three extra atoms are the compiler-inserted `mzInto` resets
(`prepMagic`'s arm) — exactly the `3·n` record wires that the artifact's `base + 10·n + 2` band
bounds (`NparHSpecReads.nparH_requires_bounds_band`, since the 2026-09-03 source correction).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Examples.Primer.NparHPin

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM
open FormalRV.QParamPPM.ToCirc
open FormalRV.QParamPPM.MeasureResetCore
open FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.QParamPPM.HLoopEncapsulation
open FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.Obligation
open FormalRV.QParamSpecPPM.FoldInduction
open FormalRV.Examples.Primer.SpecTargets (nparH nparH_defs)
open FormalRV.Examples.DJ.ArtifactIsTheCompilation (djQppm)
open Matrix

/-! ## §1 THE ARTIFACTS — the gadget body, pinned to BOTH parses -/

qppm_file_def primerQppm from "FormalRV/Examples/Primer/01_primer.qppm"

prog_env primerSourceGadgets from "FormalRV/Examples/Primer/01_primer.prog"

/-- The source parser retains the symbolic Hadamard loop and its parameter names. -/
theorem nparH_source_body :
    (primerSourceGadgets.find? (·.name == "nparH")).map GadgetDef.body =
      some (FormalRV.QParam.Ex1.hLayer "base" "n" "i") := rfl

/-- The data wire of trip `i` as the SOURCE writes it: `q[base+i]`. -/
def qSrc : GExpr := .add (.var "base") (.var "i")

/-- Trip `i`'s `j`-th rotation ancilla as the SOURCE writes it: `anc[0+0+i·3+j]`. -/
def ancSrc (j : Nat) : GExpr :=
  .add (.add (.add (.lit 0) (.lit 0)) (.mul (.var "i") (.lit 3))) (.lit j)

/-- The source's `m[0]` / `m[1]` sites (rebound per statement by the freshening compiler). -/
def mSite (j : Nat) : CSite := ⟨.lit j, .m⟩

/-- The current artifact's SSA names: trip `i` owns six measurement outcomes, two per rotation.
The previous literal-name helper remains available for callers discussing the older emitter. -/
def freshMSite (j outcome : Nat) : CSite :=
  let start : GExpr := .mul (.var "i") (.lit 6)
  let first := if j = 0 then start else GExpr.add start (.lit (2 * j))
  ⟨if outcome = 0 then first else .add first (.lit outcome), .m⟩

/-- One quarter rotation of the gadget body: prepare `|Y+⟩`, measure the product, measure the
ancilla in `X`, correct on both records.  `k` is the rotation axis on `q[base+i]` (`Z` or `X`). -/
def qrBodyP (j : Nat) (k : FormalRV.PPM.Prog.PKind) (rest : QParamPPMAST) : QParamPPMAST :=
  .app (.prepMagic .yState (ancSrc j))
    (.app (.measP [⟨qSrc, k, .q⟩, ⟨ancSrc j, .z, .anc⟩] (freshMSite j 0))
      (.app (.measP [⟨ancSrc j, .x, .anc⟩] (freshMSite j 1))
        (.app (.cond (freshMSite j 0) (.frameP [⟨qSrc, k, .q⟩]))
          rest)))

/-- The body of `nparH(n, base)` as the parser produces it: a `for 0 <= i < n` around three quarter
rotations `Z`, `X`, `Z`.  ⚠ A transcription of the parse (`01_primer.qppm`, gadget `nparH`) —
pinned below to both artifacts. -/
def nparHBodyP : QParamPPMAST :=
  .forRange "i" (.lit 0) (.var "n")
    (qrBodyP 0 .z
      (.app (.cond (freshMSite 0 1) (.frameP [⟨qSrc, .z, .q⟩]))
        (qrBodyP 1 .x
          (.app (.cond (freshMSite 1 1) (.frameP [⟨qSrc, .x, .q⟩]))
            (qrBodyP 2 .z
              (.cond (freshMSite 2 1) (.frameP [⟨qSrc, .z, .q⟩])))))))

/-- ★ `01_primer.qppm` declares `nparH(n, base)` with exactly this body. -/
theorem nparH_body_in_primer :
    primerQppm.gadgets.find? (·.name == "nparH") = some ⟨"nparH", ["n", "base"], nparHBodyP⟩ :=
  rfl

/-- ★ `10_DJ.qppm` declares the SAME `nparH`, byte for byte. -/
theorem nparH_body_in_dj :
    djQppm.gadgets.find? (·.name == "nparH") = some ⟨"nparH", ["n", "base"], nparHBodyP⟩ :=
  rfl

/-! ## §2 THE SPEC BLOCK, PINNED -/

theorem nparH_binders_pin : nparH.binders = [] := rfl

theorem nparH_assumes_pin : nparH.assumes
    = some { ket := .w (.ketConst false
        (.range .q (.var "base") (.add (.var "base") (.var "n")))) } := rfl

theorem nparH_ensures_pin : nparH.ensures
    = some { ket := (Ket.sum "x" (.pow (.lit 2) (.var "n"))
        (.smul (.div (.lit 1) (.sqrt (.pow (.lit 2) (.var "n"))))
          (.w (.ketE (.var "x")
            (.range .q (.var "base") (.add (.var "base") (.var "n"))))))) } := rfl

theorem nparH_requires_pin :
    nparH.requires =
      SProp'.and (.cmp .lt (.lit 0) (.var "n"))
        (SProp'.and (.cmp .le ((SExpr.var "base").add (.var "n")) (.var "dim"))
          (.cmp .le (((SExpr.var "base").add ((SExpr.lit 13).mul (.var "n"))).add (.lit 1))
            (.var "dim"))) := rfl

/-! ## §3 THE COMPILATION, PINNED — `nparHBodyP` compiles to a `forRange` around `nparHCell` -/

/-- The compiled data wire: `0 + (base + i)` — `wireOf` adds the placement offset `0`. -/
def qGE : GExpr := .add (.lit 0) qSrc

/-- The compiled rotation ancilla `j` of trip `i`: `ancBase + (0+0+i·3+j)`. -/
def aGE (ab : GExpr) (j : Nat) : GExpr := .add ab (ancSrc j)

/-- The loop's record stride, as the compiler writes `mWidth` of the body: fifteen literals (one
per statement — `1` for each `prepare`/`measure`, `0` for each `when`) that sum to `9`. -/
def wGE : GExpr :=
  .add (.lit 1) (.add (.lit 1) (.add (.lit 1) (.add (.lit 0) (.add (.lit 0) (.add (.lit 1)
    (.add (.lit 1) (.add (.lit 1) (.add (.lit 0) (.add (.lit 0) (.add (.lit 1) (.add (.lit 1)
      (.add (.lit 1) (.add (.lit 0) (.lit 0))))))))))))))

/-- The slot offset of trip `i`'s `j`-th record inside the `m` region: `0 + (i - 0)·w`, then `j`
trailing `+ 1`s (one per slot the freshening compiler has consumed). -/
def mOff : Nat → GExpr
  | 0     => .add (.lit 0) (.mul (.sub (.var "i") (.lit 0)) wGE)
  | j + 1 => .add (mOff j) (.lit 1)

/-- The compiled record wire `j` of trip `i`: `mBase + mOff j`. -/
def mGE (mb : GExpr) (j : Nat) : GExpr := .add mb (mOff j)

/-- `Circ.mzInto`: measure `a` into `m`, then `X a` if `m` — the ancilla reset of `prepare`. -/
def mzC (a m : GExpr) : Circ := .seq (.measure a m) (.cif m (.X a))

/-- `H ; S` on `a` (`S = Rz 0 ; Rz 1`): `|0⟩ ↦ |Y+⟩`. -/
def prepC (a : GExpr) : Circ := .seq (.H a) (.seq (.Rz a (.lit 0)) (.Rz a (.lit 1)))

/-- `measure Z[q] Z[a] -> m` compiled: the parity ladder onto `M`. -/
def measP2ZC (q a M m : GExpr) : Circ :=
  .seq (.seq (.seq .skip .skip) .skip)
    (.seq (.seq (.seq .skip (.CX q M)) (.CX a M))
      (.seq (.measure M m)
        (.seq (.seq (.seq .skip (.CX a M)) (.CX q M))
          (.seq (.seq .skip .skip) .skip))))

/-- `measure X[q] Z[a] -> m` compiled: the same ladder, wrapped in `H q`. -/
def measP2XC (q a M m : GExpr) : Circ :=
  .seq (.seq (.seq .skip (.H q)) .skip)
    (.seq (.seq (.seq .skip (.CX q M)) (.CX a M))
      (.seq (.measure M m)
        (.seq (.seq (.seq .skip (.CX a M)) (.CX q M))
          (.seq (.seq .skip (.H q)) .skip))))

/-- `measure X[a] -> m` compiled: `X_a` through `M`. -/
def measP1C (a M m : GExpr) : Circ :=
  .seq (.seq .skip (.H a))
    (.seq (.seq .skip (.CX a M))
      (.seq (.measure M m)
        (.seq (.seq .skip (.CX a M)) (.seq .skip (.H a)))))

/-- `when m: frame Z[q]` compiled. -/
def corrZC (q m : GExpr) : Circ := .cif m (.seq .skip (.Rz q (.lit 0)))

/-- `when m: frame X[q]` compiled. -/
def corrXC (q m : GExpr) : Circ := .cif m (.seq .skip (.X q))

/-- ★ **ONE TRIP OF THE COMPILED LOOP** — the `Circ` that `toCircFreshInlined` emits for the body
of `nparHBodyP`, with the placement expressions `ab`/`mb`/`ma` substituted.  Eighteen atoms in the
source order (`mz`, `prep`, `P2`, `P1`, `corr`, `corr`, three times — the `mz` of each rotation is
the compiler-inserted reset of `prepMagic`'s arm, not a source statement), right-nested as the
compiler brackets them.  ⚠ A transcription — pinned by `nparH_circ_pin`. -/
def nparHCell (ab mb ma : GExpr) : Circ :=
  .seq (.seq (mzC (aGE ab 0) (mGE mb 0)) (prepC (aGE ab 0)))
    (.seq (measP2ZC qGE (aGE ab 0) ma (mGE mb 1))
      (.seq (measP1C (aGE ab 0) ma (mGE mb 2))
        (.seq (corrZC qGE (mGE mb 1))
          (.seq (corrZC qGE (mGE mb 2))
            (.seq (.seq (mzC (aGE ab 1) (mGE mb 3)) (prepC (aGE ab 1)))
              (.seq (measP2XC qGE (aGE ab 1) ma (mGE mb 4))
                (.seq (measP1C (aGE ab 1) ma (mGE mb 5))
                  (.seq (corrXC qGE (mGE mb 4))
                    (.seq (corrXC qGE (mGE mb 5))
                      (.seq (.seq (mzC (aGE ab 2) (mGE mb 6)) (prepC (aGE ab 2)))
                        (.seq (measP2ZC qGE (aGE ab 2) ma (mGE mb 7))
                          (.seq (measP1C (aGE ab 2) ma (mGE mb 8))
                            (.seq (corrZC qGE (mGE mb 7)) (corrZC qGE (mGE mb 8)))))))))))))))

/-- ★★★ **THE COMPILER OUTPUT IS `forRange "i" 0 n nparHCell`**, for EVERY gadget environment
(the body has no calls) and every placement triple. -/
theorem nparH_circ_pin (genv : PPMGadgetEnv) (ab mb ma : GExpr) :
    toCircFreshInlined genv 8 ab mb ma nparHBodyP
      = some (Circ.forRange "i" (.lit 0) (.var "n") (nparHCell ab mb ma)) := rfl

set_option maxRecDepth 4000 in
/-- Compiling the parsed source with the existing emitter, normalising its printed association,
and applying the existing allocating lowering succeeds with the proved symbolic loop cell.
This is a pin after `toCircFreshInlined`, not a raw source-to-artifact AST identity: the current
artifact uses SSA outcome names whereas the Lean emitter still rebinds literal names. -/
theorem nparH_source_compilation_circ_pin (genv : PPMGadgetEnv) (ab mb ma : GExpr) :
    ((primerSourceGadgets.find? (·.name == "nparH")).bind fun g =>
      (Circ.toQParamPPMAST g.body).bind fun p =>
        toCircFreshInlined genv 8 ab mb ma
          (FormalRV.QParamSpecPPM.DJTransport.railNorm p)) =
      some (Circ.forRange "i" (.lit 0) (.var "n") (nparHCell ab mb ma)) := rfl

/-- The independently parsed target also succeeds with that same symbolic loop cell. -/
theorem nparH_artifact_circ_pin (genv : PPMGadgetEnv) (ab mb ma : GExpr) :
    ((primerQppm.gadgets.find? (·.name == "nparH")).bind fun g =>
      toCircFreshInlined genv 8 ab mb ma g.body) =
      some (Circ.forRange "i" (.lit 0) (.var "n") (nparHCell ab mb ma)) := by
  rw [nparH_body_in_primer]
  exact nparH_circ_pin genv ab mb ma

/-- Both file parses meet after the existing allocating lowering. The two success pins above
ensure this equality cannot hold merely because both translations refused the program. -/
theorem nparH_source_artifact_same_allocating_lowering
    (genv : PPMGadgetEnv) (ab mb ma : GExpr) :
    ((primerSourceGadgets.find? (·.name == "nparH")).bind fun g =>
      (Circ.toQParamPPMAST g.body).bind fun p =>
        toCircFreshInlined genv 8 ab mb ma
          (FormalRV.QParamSpecPPM.DJTransport.railNorm p)) =
    ((primerQppm.gadgets.find? (·.name == "nparH")).bind fun g =>
      toCircFreshInlined genv 8 ab mb ma g.body) := by
  rw [nparH_source_compilation_circ_pin, nparH_artifact_circ_pin]

/-! ## §4 ONE TRIP LOWERS TO THE SHIPPED ATOMS -/

/-- ★ **THE COMPILED TRIP, AS `BaseCom`** — the seven shipped atoms of `QuarterRotEncapsulation`
in the compiler's bracketing: a right-nested chain `(mz ; prep) ; P2 ; P1 ; corr ; corr ; …`
— eighteen atoms, six per rotation.  Compare `hCellComC`, which groups the same eighteen atoms by
rotation. -/
noncomputable def flatCell (dim q M a0 a1 a2 m0 m1 m2 m3 m4 m5 m6 m7 m8 : Nat) : BaseCom dim :=
  Com.useq (Com.useq (mzIntoComC dim a0 m0) (prepYComC dim a0))
    (Com.useq (measP2ComC dim q a0 M m1)
      (Com.useq (measP1ComC dim a0 M m2)
        (Com.useq (corrZComC dim q m1)
          (Com.useq (corrZComC dim q m2)
            (Com.useq (Com.useq (mzIntoComC dim a1 m3) (prepYComC dim a1))
              (Com.useq (measP2XComC dim q a1 M m4)
                (Com.useq (measP1ComC dim a1 M m5)
                  (Com.useq (corrXComC dim q m4)
                    (Com.useq (corrXComC dim q m5)
                      (Com.useq (Com.useq (mzIntoComC dim a2 m6) (prepYComC dim a2))
                        (Com.useq (measP2ComC dim q a2 M m7)
                          (Com.useq (measP1ComC dim a2 M m8)
                            (Com.useq (corrZComC dim q m7) (corrZComC dim q m8))))))))))))))

/-- A literal evaluates to itself.  ⚠ The ONLY `GExpr.eval` arm the trip lowering opens — the
wire expressions stay opaque so the atoms line up with the fold.
Restates `FormalRV.Contract.CircIR.eval_lit` (`Contract/Instances/CircSyntax.lean:626`), kept under
this name because the simp sets of `NparHPPMSpecSat` cite it. -/
theorem lit_eval (env : VarEnv) (aenv : ArrEnv) (n : Nat) : (GExpr.lit n).eval env aenv = n := rfl

/-- The `add` arm alone.  ⚠ `simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]` opens EVERY arm at once, including `.var`,
which turns a variable read into a `List.find?` that the lookup lemmas below no longer match — so
the wire arithmetic works arm by arm.
Restates `FormalRV.Contract.CircIR.eval_add` (`Contract/Instances/CircSyntax.lean:629`). -/
theorem eval_add (env : VarEnv) (aenv : ArrEnv) (a b : GExpr) :
    (GExpr.add a b).eval env aenv = a.eval env aenv + b.eval env aenv := rfl

/-- The `sub` arm alone.  Restates `FormalRV.Contract.CircIR.eval_sub`
(`Contract/Instances/CircSyntax.lean:632`). -/
theorem eval_sub (env : VarEnv) (aenv : ArrEnv) (a b : GExpr) :
    (GExpr.sub a b).eval env aenv = a.eval env aenv - b.eval env aenv := rfl

/-- The `mul` arm alone.  Restates `FormalRV.Contract.CircIR.eval_mul`
(`Contract/Instances/CircSyntax.lean:635`). -/
theorem eval_mul (env : VarEnv) (aenv : ArrEnv) (a b : GExpr) :
    (GExpr.mul a b).eval env aenv = a.eval env aenv * b.eval env aenv := rfl

/-- Trip `k`'s data wire: `qGE` at trip `k`'s environment.  ⚠ The binding is `("i", k)` — the
compiler spells it `("i", lo.eval env aenv + k)` with `lo = lit 0`, and `nparH_lowers` normalises
that `0 + k` to `k` BEFORE this abbreviation is matched (`Nat.zero_add` must be in the simp set
there, and must NOT be applied after the abbreviations are introduced). -/
def qE (env : VarEnv) (aenv : ArrEnv) (k : Nat) : Nat := qGE.eval (("i", k) :: env) aenv

/-- Trip `k`'s `j`-th rotation ancilla. -/
def aE (ab : GExpr) (env : VarEnv) (aenv : ArrEnv) (j k : Nat) : Nat :=
  (aGE ab j).eval (("i", k) :: env) aenv

/-- Trip `k`'s `j`-th record. -/
def mE (mb : GExpr) (env : VarEnv) (aenv : ArrEnv) (j k : Nat) : Nat :=
  (mGE mb j).eval (("i", k) :: env) aenv

/-- The ladder ancilla at trip `k` (the placement expression itself, evaluated there). -/
def maE (ma : GExpr) (env : VarEnv) (aenv : ArrEnv) (k : Nat) : Nat :=
  ma.eval (("i", k) :: env) aenv

/-- ★★★ **ONE TRIP OF `nparHCell` LOWERS TO `flatCell`** at the artifact's wires — leaf for leaf,
skip for skip.  The wire evaluations are NOT opened: only the literal arms of `GExpr.eval`
(the `Rz` exponents) and the `0 + _` of the placement offset are reduced. -/
theorem nparHCell_lowers (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (ab mb ma : GExpr)
    (k : Nat) :
    (nparHCell ab mb ma).toBaseCom aenv dim (("i", k) :: env) 0
      = some (flatCell dim (qE env aenv k) (maE ma env aenv k)
          (aE ab env aenv 0 k) (aE ab env aenv 1 k) (aE ab env aenv 2 k)
          (mE mb env aenv 0 k) (mE mb env aenv 1 k) (mE mb env aenv 2 k)
          (mE mb env aenv 3 k) (mE mb env aenv 4 k) (mE mb env aenv 5 k)
          (mE mb env aenv 6 k) (mE mb env aenv 7 k) (mE mb env aenv 8 k)) := by
  simp only [nparHCell, mzC, prepC, measP2ZC, measP2XC, measP1C, corrZC, corrXC,
    Circ.toBaseCom, Nat.zero_add, lit_eval]
  rfl

/-! ## §5 THE WIRE ARITHMETIC — what the compiled expressions evaluate to -/

/-- The loop variable reads back at the head of its own binding.  Restates
`FormalRV.Contract.CircIR.eval_var_here` (`Contract/Instances/CircSyntax.lean:648`) at `"i"`. -/
theorem eval_var_i (env : VarEnv) (aenv : ArrEnv) (k : Nat) :
    (GExpr.var "i").eval (("i", k) :: env) aenv = k := rfl

/-- `base` is not `i`: the binding is skipped.  Restates `FormalRV.Contract.CircIR.eval_var_skip`
(`Contract/Instances/CircSyntax.lean:654`) at `"base"`/`"i"`. -/
theorem eval_var_base (env : VarEnv) (aenv : ArrEnv) (k : Nat) :
    (GExpr.var "base").eval (("i", k) :: env) aenv = (GExpr.var "base").eval env aenv := rfl

/-- The fifteen-literal width sum is `9`. -/
theorem wGE_eval (env : VarEnv) (aenv : ArrEnv) : wGE.eval env aenv = 9 := rfl

/-- Record offset `j` is `j` past record offset `0`.  ⚠ NOT by pattern-matching `rfl`: the `0`
case's `x = x + 0` sends `isDefEq` into `GExpr.eval` on an open environment and times out
(`whnf`, 400k heartbeats); `Nat.add_zero` closes it instantly. -/
theorem mOff_eval_succ (env : VarEnv) (aenv : ArrEnv) :
    ∀ j, (mOff j).eval env aenv = (mOff 0).eval env aenv + j := by
  intro j
  induction j with
  | zero => exact (Nat.add_zero _).symm
  | succ j ih =>
    rw [show mOff (j + 1) = .add (mOff j) (.lit 1) from rfl, eval_add, lit_eval, ih]; omega

/-- Trip `k`'s data wire is `base + k`. -/
theorem wire_q (env : VarEnv) (aenv : ArrEnv) (k : Nat) :
    qE env aenv k = (GExpr.var "base").eval env aenv + k := by
  show (GExpr.add (.lit 0) (.add (.var "base") (.var "i"))).eval (("i", k) :: env) aenv = _
  rw [eval_add, eval_add, lit_eval, eval_var_i, eval_var_base]
  omega

/-- Trip `k`'s `j`-th rotation ancilla is `ancBase + 3k + j`, when `ancBase` does not mention `i`. -/
theorem wire_a (ab : GExpr) (env : VarEnv) (aenv : ArrEnv)
    (hab : ∀ k, ab.eval (("i", k) :: env) aenv = ab.eval env aenv) (j k : Nat) :
    aE ab env aenv j k = ab.eval env aenv + 3 * k + j := by
  show (GExpr.add ab (ancSrc j)).eval (("i", k) :: env) aenv = _
  rw [eval_add, hab k]
  simp only [ancSrc, eval_add, eval_mul, lit_eval, eval_var_i]
  omega

/-- Trip `k`'s `j`-th record is `mBase + 9k + j`, when `mBase` does not mention `i`. -/
theorem wire_m (mb : GExpr) (env : VarEnv) (aenv : ArrEnv)
    (hmb : ∀ k, mb.eval (("i", k) :: env) aenv = mb.eval env aenv) (j k : Nat) :
    mE mb env aenv j k = mb.eval env aenv + 9 * k + j := by
  show (GExpr.add mb (mOff j)).eval (("i", k) :: env) aenv = _
  rw [eval_add, hmb k, mOff_eval_succ]
  simp only [mOff, eval_add, eval_mul, eval_sub, lit_eval, eval_var_i, wGE_eval]
  omega

/-- The ladder ancilla is the same wire on every trip, when `measAnc` does not mention `i`. -/
theorem wire_ma (ma : GExpr) (env : VarEnv) (aenv : ArrEnv)
    (hma : ∀ k, ma.eval (("i", k) :: env) aenv = ma.eval env aenv) (k : Nat) :
    maE ma env aenv k = ma.eval env aenv := hma k

/-! ## §6 THE WHOLE GADGET LOWERS TO THE FOLD -/

/-- ★★★★ **`nparH` LOWERS** to the plain fold of `flatCell` over `List.range n`, with `n` read out
of the environment the circuit is built at. -/
theorem nparH_lowers (genv : PPMGadgetEnv) (aenv : ArrEnv) (dim : Nat) (env : VarEnv)
    (ab mb ma : GExpr) :
    ppmDenote genv 8 aenv dim ab mb ma env nparHBodyP
      = some ((List.range ((GExpr.var "n").eval env aenv)).foldl
          (fun acc k => Com.useq acc
            (flatCell dim (qE env aenv k) (maE ma env aenv k)
              (aE ab env aenv 0 k) (aE ab env aenv 1 k) (aE ab env aenv 2 k)
              (mE mb env aenv 0 k) (mE mb env aenv 1 k) (mE mb env aenv 2 k)
              (mE mb env aenv 3 k) (mE mb env aenv 4 k) (mE mb env aenv 5 k)
              (mE mb env aenv 6 k) (mE mb env aenv 7 k) (mE mb env aenv 8 k)))
          Com.cskip) := by
  unfold ppmDenote
  rw [nparH_circ_pin]
  show (Circ.forRange "i" (.lit 0) (.var "n") (nparHCell ab mb ma)).toBaseCom aenv dim env 0 = _
  rw [Circ.toBaseCom]
  simp only [lit_eval, Nat.sub_zero, Nat.zero_add, nparHCell_lowers aenv dim env ab mb ma]
  exact foldl_option_some _ _ _

/-! ## §7 THE COMPILED TRIP IS A RE-ASSOCIATION OF THE PROVED CELL -/

/-- ★ `flatCell` and `hCellComC` are the SAME eighteen atoms (six per rotation, the `mzInto`
resets included) in the same order, bracketed differently; `c_eval` cannot tell them apart. -/
theorem flatCell_c_eval (dim q M a0 a1 a2 m0 m1 m2 m3 m4 m5 m6 m7 m8 : Nat) (ρ : DensityMat dim) :
    c_eval (flatCell dim q M a0 a1 a2 m0 m1 m2 m3 m4 m5 m6 m7 m8) ρ
      = c_eval (hCellComC dim q M a0 m0 m1 m2 a1 m3 m4 m5 a2 m6 m7 m8) ρ := by
  simp only [flatCell, hCellComC, quarterRotZComC, quarterRotXComC, c_eval_useq_rw]

/-- ★★★ **THE COMPILED TRIP `k` IS THE PROVED CELL `hCellF` AT THE ARTIFACT'S WIRES**:
`Q i = base + i`, `A i j = ancBase + 3i + j`, `R i m = mBase + 9i + m`, `M = measAnc`. -/
theorem flatCell_c_eval_eq_hCellF (dim : Nat) (env : VarEnv) (aenv : ArrEnv) (ab mb ma : GExpr)
    (hab : ∀ k, ab.eval (("i", k) :: env) aenv = ab.eval env aenv)
    (hmb : ∀ k, mb.eval (("i", k) :: env) aenv = mb.eval env aenv)
    (hma : ∀ k, ma.eval (("i", k) :: env) aenv = ma.eval env aenv)
    (k : Nat) (ρ : DensityMat dim) :
    c_eval (flatCell dim (qE env aenv k) (maE ma env aenv k)
              (aE ab env aenv 0 k) (aE ab env aenv 1 k) (aE ab env aenv 2 k)
              (mE mb env aenv 0 k) (mE mb env aenv 1 k) (mE mb env aenv 2 k)
              (mE mb env aenv 3 k) (mE mb env aenv 4 k) (mE mb env aenv 5 k)
              (mE mb env aenv 6 k) (mE mb env aenv 7 k) (mE mb env aenv 8 k)) ρ
      = c_eval (hCellF dim (fun i => (GExpr.var "base").eval env aenv + i) (ma.eval env aenv)
                  (fun i j => ab.eval env aenv + 3 * i + j)
                  (fun i m => mb.eval env aenv + 9 * i + m) k) ρ := by
  rw [wire_q, wire_ma ma env aenv hma,
    wire_a ab env aenv hab 0, wire_a ab env aenv hab 1, wire_a ab env aenv hab 2,
    wire_m mb env aenv hmb 0, wire_m mb env aenv hmb 1, wire_m mb env aenv hmb 2,
    wire_m mb env aenv hmb 3, wire_m mb env aenv hmb 4, wire_m mb env aenv hmb 5,
    wire_m mb env aenv hmb 6, wire_m mb env aenv hmb 7, wire_m mb env aenv hmb 8,
    flatCell_c_eval]
  rfl

/-! ## §8 `LoopWires` FROM BAND HYPOTHESES -/

/-- ★ **THE FOURTEEN-WIRE DISCIPLINE FROM SIX BAND SEPARATIONS.**  The data band `[base, base+n)`,
the ancilla band `[AB, AB+3n)`, the record band `[MB, MB+9n)` and the ladder wire `MA` are in
range and pairwise disjoint — every `LoopWires` field is then linear arithmetic. -/
theorem loopWires_of_bands (dim n base AB MB MA : Nat)
    (hq : base + n ≤ dim) (hA : AB + 3 * n ≤ dim) (hR : MB + 9 * n ≤ dim) (hM : MA < dim)
    (hqA : base + n ≤ AB ∨ AB + 3 * n ≤ base) (hqR : base + n ≤ MB ∨ MB + 9 * n ≤ base)
    (hAR : AB + 3 * n ≤ MB ∨ MB + 9 * n ≤ AB) (hMq : MA < base ∨ base + n ≤ MA)
    (hMA : MA < AB ∨ AB + 3 * n ≤ MA) (hMR : MA < MB ∨ MB + 9 * n ≤ MA) :
    LoopWires dim n (fun i => base + i) MA (fun i j => AB + 3 * i + j)
      (fun i m => MB + 9 * i + m) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi w hw
    simp only [hCellWires, hCellPriv, List.mem_cons, List.not_mem_nil, or_false] at hw
    omega
  · intro i hi
    -- ⚠ `omega` does not split a 90-conjunct goal; `and_intros` hands it one `≠` at a time.
    --   `not_false_eq_true` is for the tail `x ∉ []`, which `List.not_mem_nil` leaves as `¬False`.
    simp only [hCellWires, hCellPriv, List.nodup_cons, List.mem_cons, List.not_mem_nil,
      or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
    and_intros <;> omega
  · intro i hi j hj hij w hw w' hw'
    simp only [hCellPriv, List.mem_cons, List.not_mem_nil, or_false] at hw hw'
    omega

/-- ★ **THE CANONICAL PLACEMENT** — ancillas right after the data band, records after the
ancillas, the ladder wire last: `base + 13n + 1 ≤ dim` is all it needs. -/
theorem loopWires_canonical (dim n base : Nat) (h : base + 13 * n + 1 ≤ dim) :
    LoopWires dim n (fun i => base + i) (base + 13 * n) (fun i j => base + n + 3 * i + j)
      (fun i m => base + 4 * n + 9 * i + m) :=
  loopWires_of_bands dim n base (base + n) (base + 4 * n) (base + 13 * n)
    (by omega) (by omega) (by omega) (by omega)
    (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))

/-! ## §9 ★★★★★ THE LOOP ROW -/

/-- ★★★★★ **THE COMPILED `nparH` IS `n` HADAMARDS UP TO JUNK**, on inputs clean on the ladder
ancilla and every record — `hLoop_lowers_affine` at the artifact's wires, with the per-trip
channel equality `flatCell_c_eval_eq_hCellF`. -/
theorem nparH_lowersUpToJunk (dim : Nat) (env : VarEnv) (aenv : ArrEnv) (ab mb ma : GExpr)
    (hab : ∀ k, ab.eval (("i", k) :: env) aenv = ab.eval env aenv)
    (hmb : ∀ k, mb.eval (("i", k) :: env) aenv = mb.eval env aenv)
    (hma : ∀ k, ma.eval (("i", k) :: env) aenv = ma.eval env aenv)
    (H : LoopWires dim ((GExpr.var "n").eval env aenv)
          (fun i => (GExpr.var "base").eval env aenv + i) (ma.eval env aenv)
          (fun i j => ab.eval env aenv + 3 * i + j) (fun i m => mb.eval env aenv + 9 * i + m)) :
    LowersUpToJunkOn
      (hLoopClean (ma.eval env aenv) (fun i m => mb.eval env aenv + 9 * i + m)
        ((GExpr.var "n").eval env aenv))
      ((List.range ((GExpr.var "n").eval env aenv)).foldl
          (fun acc k => Com.useq acc
            (flatCell dim (qE env aenv k) (maE ma env aenv k)
              (aE ab env aenv 0 k) (aE ab env aenv 1 k) (aE ab env aenv 2 k)
              (mE mb env aenv 0 k) (mE mb env aenv 1 k) (mE mb env aenv 2 k)
              (mE mb env aenv 3 k) (mE mb env aenv 4 k) (mE mb env aenv 5 k)
              (mE mb env aenv 6 k) (mE mb env aenv 7 k) (mE mb env aenv 8 k)))
          Com.cskip)
      ((List.range ((GExpr.var "n").eval env aenv)).foldl
          (fun acc k => Com.useq acc
            (Com.embedU (BaseUCom.H ((GExpr.var "base").eval env aenv + k))))
          Com.cskip)
      (junkFoldL (hCellJ dim (fun i j => ab.eval env aenv + 3 * i + j)
                    (fun i m => mb.eval env aenv + 9 * i + m))
        (List.range ((GExpr.var "n").eval env aenv)) id) :=
  hLoop_lowers_affine dim ((GExpr.var "n").eval env aenv) ((GExpr.var "base").eval env aenv)
    (ma.eval env aenv) (fun i j => ab.eval env aenv + 3 * i + j)
    (fun i m => mb.eval env aenv + 9 * i + m) H _
    (fun k _ ρ => flatCell_c_eval_eq_hCellF dim env aenv ab mb ma hab hmb hma k ρ)

/-- ★ The `.prog` rail's `hBandCom` is the target fold of `hLoop_lowers_affine`.  Restates
`FormalRV.Examples.Grover.Init.hBandCom_eq_foldl` (`Grover/Init.lean:77`), whose file is not in
this import closure. -/
theorem hBandCom_eq_foldl (dim base : Nat) :
    ∀ n, FormalRV.QParam.Ex1.hBandCom dim base n
      = (List.range n).foldl
          (fun acc k => Com.useq acc (Com.embedU (BaseUCom.H (base + k)))) Com.cskip
  | 0     => rfl
  | n + 1 => by
      rw [List.range_succ, List.foldl_append, ← hBandCom_eq_foldl dim base n]
      simp [FormalRV.QParam.Ex1.hBandCom]

end FormalRV.Examples.Primer.NparHPin
