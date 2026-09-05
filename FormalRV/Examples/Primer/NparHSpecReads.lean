import FormalRV.Examples.Primer.NparHPin
import FormalRV.Examples.DJ.ParsedArtifacts
import FormalRV.QParamSpec.Basis.Rail

import FormalRV.QParamSpec.ExprLemmas
/-!
# `nparH` — THE SPEC SIDE OF THE Σ-ROW, READ OFF THE PARSE AT `ctxOfEnv`

★★★★ **WHAT THIS FILE PROVES.**  Everything the `.qppm` obligation `ppmSpecSat` needs to know
about the PARSED block `nparH` (`01_primer.qppm`, byte for byte `10_DJ.qppm`) when that block is
read at the point `ctxOfEnv dim env` the compiled circuit is built at — and nothing about circuits,
except the final `.prog` row, which cites the existing rail driver `specTriple_of_hband`.

★ THE OBJECT IS THE PARSE, NEVER A LEAN RESTATEMENT OF IT.  Every column is reached through
`NparHPin`'s `rfl` pins (`nparH_binders_pin`, `nparH_assumes_pin`, `nparH_ensures_pin`,
`nparH_requires_pin`); the two `abbrev`s below (`nparHPreKet`, `nparHPostKet`) are the ket terms
those pins already contain, spelled once so the wire lemma can name them.

* `nparH_pre_reads` — what the parsed `requires` says in ℕ at `ctxOfEnv`: `0 < n`,
  `base + n ≤ dim`, `base + 10·n + 2 ≤ dim`, with `n`/`base` spelled as the CIRCUIT reads them
  (`(GExpr.var _).eval env aenv`), through `ctxOfEnv_lookupVar`.
* `nparH_hB` / `nparH_hH` / `nparH_hbnd` / `nparH_hS` — the four evaluation hypotheses of
  `specTriple_of_hband`, discharged at a GENERAL `env` (the `Proof.lean` witness did it at one
  point).  `lookupVar_withVar_ne` is the one context fact they need: the `Σ`'s own binder `x` does
  not shadow `base`/`n`.
* `nparH_prog_row` — ★★★ THE `.prog` ROW OF `nparH` at `ctxOfEnv dim env`: the block holds of
  `Ex1.hBandCom dim base n` under `base + n ≤ dim`.  This is the program-layer proof the `.qppm`
  row will cite; the `hfit` it needs is the SECOND conjunct of `nparH_pre_reads`.
* `nparH_asWriter_none` / `nparH_post_wires_in_band` — the `ensures` is a genuine superposition
  (the `| none =>` arm of `specTriple`), and every wire it names lies in `[base, base+n)`.
* `nparH_is_satisfiable` / `nparH_room_is_satisfiable` — the `requires` is inhabited, and
  inhabited at a point where the compiled loop also FITS (`dim = 14`, `n = 1`, `base = 0`).

★★★ **`nparH_requires_bounds_band` — THE `requires` BOUNDS THE COMPILED BAND.**
The parsed line says `base + 13·n + 1 ≤ dim`, and that is exactly what the COMPILED gadget needs
(`NparHPin` §5–§6, `loopWires_canonical`): `n` data wires, `3·n` rotation ancillas, `9·n` record
wires and ONE shared ladder wire.  So the `.qppm` row of `nparH` IS discharged from the parsed
`requires` at every admitted point — a full `ppmSpecSat`, not a pointwise statement.

⚠⚠ **UNTIL 2026-09-03 THE LINE READ `base + 10·n + 2 ≤ dim` AND THE ROW WAS FALSE.**  That bound
admits `dim = 12, n = 1, base = 0`, where the loop needs 14 wires; a record wire was then measured
off-device, the channel was the ZERO channel, and no state satisfied the `ensures`.  The fix was
made in the SOURCE `FormalRV/Examples/Primer/01_primer.prog:61` and the artifacts regenerated with
`qppmc progc --write` (`01_primer.qppm:530`, `10_DJ.qppm:598` are copies the compiler emits from
it — a `.qppm`-only edit would have been overwritten).  The arithmetic that convicted the old
bound survives as `NparHPPMSpecSat.loopWires_12_1_is_false`.

⚠ `Complex.natCast_re` must fire BEFORE `Nat.cast_pow` in `nparH_hS`: once the cast has been
pushed inside the power, the `.re` is of a ℂ-power and the lemma no longer matches.

Verify: `lake env lean FormalRV/Examples/Primer/NparHSpecReads.lean` (exit 0, no warnings).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Examples.Primer.NparHSpecReads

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
open FormalRV.QParamSpec.BasisRail
open FormalRV.Examples.Primer.NparHPin

/-! ## §1 THE TWO KETS OF THE PARSE, NAMED ONCE -/

/-- The parsed `assumes` ket: `|0⟩_q[base, base+n)`.  ⚠ An `abbrev` of the term inside
`nparH_assumes_pin`, not a restatement — it unfolds in unification. -/
abbrev nparHPreKet : Ket :=
  .w (.ketConst false (.range .q (.var "base") (.add (.var "base") (.var "n"))))

/-- The parsed `ensures` ket: `Σ x < 2ⁿ . (1/√2ⁿ)·|x⟩_q[base, base+n)`.  ⚠ An `abbrev` of the
term inside `nparH_ensures_pin`. -/
abbrev nparHPostKet : Ket :=
  Ket.sum "x" (.pow (.lit 2) (.var "n"))
    (.smul (.div (.lit 1) (.sqrt (.pow (.lit 2) (.var "n"))))
      (.w (.ketE (.var "x") (.range .q (.var "base") (.add (.var "base") (.var "n"))))))

/-! ## §2 READING THE PARSED `requires` AT `ctxOfEnv` -/

/-- What the parsed `requires` says at `ctxOfEnv dim env`, in ℕ, with `n` and `base` spelled as
the CIRCUIT reads them.  ⚠ Read off `nparH_requires_pin`, not restated; the `.lit 13 * n` conjunct
needs `← Nat.cast_mul` beside `← Nat.cast_add` before `toI_natCast` can fold it into ℕ.

★ THE THIRD CONJUNCT **IS** THE COMPILED LOOP'S ROOM BOUND (since the 2026-09-03 source
correction).  That is what turns the `.qppm` row from a pointwise statement into
`ppmSpecSat` — see `nparH_requires_bounds_band` and `NparHPPMSpecSat` §5. -/
theorem nparH_pre_reads (de : DefEnv) (F dim : Nat) (env : VarEnv) (aenv : ArrEnv)
    (hpre : nparH.pre de F (ctxOfEnv dim env)) :
    0 < (GExpr.var "n").eval env aenv
      ∧ (GExpr.var "base").eval env aenv + (GExpr.var "n").eval env aenv ≤ dim
      ∧ (GExpr.var "base").eval env aenv + 13 * (GExpr.var "n").eval env aenv + 1 ≤ dim := by
  unfold SpecBlock.pre at hpre
  rw [nparH_binders_pin] at hpre
  have h0 : SProp'.holds de F (ctxOfEnv dim env) nparH.requires := hpre
  rw [nparH_requires_pin] at h0
  obtain ⟨hn, hbn, hb10⟩ := h0
  have hlb := ctxOfEnv_lookupVar dim env aenv "base" (by decide)
  have hln := ctxOfEnv_lookupVar dim env aenv "n" (by decide)
  have hd : (ctxOfEnv dim env).lookupVar "dim" = ((dim : ℕ) : ℂ) := rfl
  simp only [SProp'.holds, CmpOp.rel, SExpr.evalF, hlb, hln, hd] at hn hbn hb10
  simp only [← Nat.cast_add, ← Nat.cast_mul, toI_natCast] at hn hbn hb10
  omega

/-! ## §3 THE FOUR EVALUATION HYPOTHESES OF `specTriple_of_hband`, AT A GENERAL `env` -/

/-- `base` under the `Σ`'s binder `x` reads the circuit's `base`. -/
theorem nparH_hB (de : DefEnv) (F dim : Nat) (env : VarEnv) (aenv : ArrEnv) :
    ∀ z : ℂ, SExpr.evalF de F ((ctxOfEnv dim env).withVar "x" z) (SExpr.var "base")
      = (((GExpr.var "base").eval env aenv : ℕ) : ℂ) := by
  intro z
  refine valN_var _ _ _ _ _ ?_
  rw [lookupVar_withVar_ne _ _ _ _ (by decide)]
  exact ctxOfEnv_lookupVar dim env aenv "base" (by decide)

/-- `n` under the `Σ`'s binder `x` reads the circuit's `n`. -/
theorem nparH_hN (de : DefEnv) (F dim : Nat) (env : VarEnv) (aenv : ArrEnv) :
    ∀ z : ℂ, SExpr.evalF de F ((ctxOfEnv dim env).withVar "x" z) (SExpr.var "n")
      = (((GExpr.var "n").eval env aenv : ℕ) : ℂ) := by
  intro z
  refine valN_var _ _ _ _ _ ?_
  rw [lookupVar_withVar_ne _ _ _ _ (by decide)]
  exact ctxOfEnv_lookupVar dim env aenv "n" (by decide)

/-- The band's upper end `base + n` under the binder reads the circuit's `base + n`. -/
theorem nparH_hH (de : DefEnv) (F dim : Nat) (env : VarEnv) (aenv : ArrEnv) :
    ∀ z : ℂ, SExpr.evalF de F ((ctxOfEnv dim env).withVar "x" z)
        ((SExpr.var "base").add (SExpr.var "n"))
      = (((GExpr.var "base").eval env aenv + (GExpr.var "n").eval env aenv : ℕ) : ℂ) := by
  intro z
  exact valN_add _ _ _ _ _ _ _ (nparH_hB de F dim env aenv z) (nparH_hN de F dim env aenv z)

/-- The `Σ` bound `2 ^ n` at the OUTER context is `2 ^ n` in ℕ. -/
theorem nparH_hbnd (de : DefEnv) (F dim : Nat) (env : VarEnv) (aenv : ArrEnv) :
    toN (SExpr.evalF de F (ctxOfEnv dim env) ((SExpr.lit 2).pow (SExpr.var "n")))
      = 2 ^ ((GExpr.var "n").eval env aenv) := by
  refine valN_toN ?_
  refine valN_pow _ _ _ _ _ 2 _ (valN_lit _ _ _ _) ?_
  refine valN_var _ _ _ _ _ ?_
  exact ctxOfEnv_lookupVar dim env aenv "n" (by decide)

/-- The normalisation `1 / sqrt(2 ^ n)` under the binder is `1/√2ⁿ` in ℂ.  ⚠ `.div` and `.sqrt` do
not unfold under `show`; each is opened by `conv_lhs => rw [SExpr.evalF]`.  ⚠ `Complex.natCast_re`
must fire BEFORE `Nat.cast_pow`. -/
theorem nparH_hS (de : DefEnv) (F dim : Nat) (env : VarEnv) (aenv : ArrEnv) :
    ∀ z : ℂ, SExpr.evalF de F ((ctxOfEnv dim env).withVar "x" z)
        ((SExpr.lit 1).div ((SExpr.lit 2).pow (SExpr.var "n")).sqrt)
      = ((1 : ℂ) / (Real.sqrt ((2 : ℝ) ^ ((GExpr.var "n").eval env aenv)) : ℂ)) := by
  intro z
  have hp : SExpr.evalF de F ((ctxOfEnv dim env).withVar "x" z)
      ((SExpr.lit 2).pow (SExpr.var "n"))
      = ((2 ^ (GExpr.var "n").eval env aenv : Nat) : ℂ) :=
    valN_pow _ _ _ _ _ 2 _ (valN_lit _ _ _ _) (nparH_hN de F dim env aenv z)
  rw [show SExpr.evalF de F ((ctxOfEnv dim env).withVar "x" z)
          ((SExpr.lit 1).div ((SExpr.lit 2).pow (SExpr.var "n")).sqrt)
        = SExpr.evalF de F ((ctxOfEnv dim env).withVar "x" z) (SExpr.lit 1)
          / SExpr.evalF de F ((ctxOfEnv dim env).withVar "x" z)
              ((SExpr.lit 2).pow (SExpr.var "n")).sqrt
      from by conv_lhs => rw [SExpr.evalF]]
  rw [valN_lit,
      show SExpr.evalF de F ((ctxOfEnv dim env).withVar "x" z)
            ((SExpr.lit 2).pow (SExpr.var "n")).sqrt
          = ((Real.sqrt (SExpr.evalF de F ((ctxOfEnv dim env).withVar "x" z)
              ((SExpr.lit 2).pow (SExpr.var "n"))).re : ℝ) : ℂ)
        from by conv_lhs => rw [SExpr.evalF],
      hp]
  -- ⚠ `Complex.natCast_re` FIRST: once `Nat.cast_pow` has pushed the cast inside the power the
  -- `.re` is of a ℂ-power and the lemma no longer fires.
  rw [Complex.natCast_re]
  simp only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]

/-! ## §4 ★★★ THE `.prog` ROW OF `nparH` AT `ctxOfEnv` -/

/-- ★★★ **THE `.prog` ROW.**  The parsed block `nparH` holds of `Ex1.hBandCom dim base n` at the
point `ctxOfEnv dim env` the circuit is built at, under `base + n ≤ dim` — the second conjunct of
`nparH_pre_reads`.  This is `BasisRail.specTriple_of_hband` (Rail §14d) at this file's four
evaluation facts;
no mathematics is redone here.  The `.qppm` row cites THIS. -/
theorem nparH_prog_row (de : DefEnv) (F dim : Nat) (env : VarEnv) (aenv : ArrEnv)
    (hfit : (GExpr.var "base").eval env aenv + (GExpr.var "n").eval env aenv ≤ dim) :
    specTriple nparH de F (ctxOfEnv dim env) dim
      (FormalRV.QParam.Ex1.hBandCom dim ((GExpr.var "base").eval env aenv)
        ((GExpr.var "n").eval env aenv)) :=
  specTriple_of_hband nparH de F (ctxOfEnv dim env) dim "x" (.var "base") (.var "n") _ _
    nparH_binders_pin nparH_assumes_pin nparH_ensures_pin hfit
    (nparH_hB de F dim env aenv) (nparH_hH de F dim env aenv)
    (nparH_hbnd de F dim env aenv) (nparH_hS de F dim env aenv)

/-! ## §5 THE `ensures` IS A SUPERPOSITION, AND IT NAMES ONLY THE BAND -/

/-- The parsed `ensures` is a `Σ`, so `specTriple` dispatches to its `| none =>` arm. -/
theorem nparH_asWriter_none : Assertion.asWriter { ket := nparHPostKet } = none := rfl

/-- Every wire the parsed `ensures` names lies in `[base, base+n)`: the `Σ` ranges over `x`, and
under each `x` the only band is `q[base, base+n)`, read through `nparH_hB`/`nparH_hH`. -/
theorem nparH_post_wires_in_band (de : DefEnv) (F dim : Nat) (env : VarEnv) (aenv : ArrEnv) :
    ∀ w ∈ Ket.wires de F (ctxOfEnv dim env) nparHPostKet,
      (GExpr.var "base").eval env aenv ≤ w
        ∧ w < (GExpr.var "base").eval env aenv + (GExpr.var "n").eval env aenv := by
  intro w hw
  simp only [Ket.wires, Writer.wires, List.mem_flatMap] at hw
  obtain ⟨j, -, hw⟩ := hw
  rw [wires_range_q de F _ _ _ _ _ (nparH_hB de F dim env aenv (j : ℂ))
        (nparH_hH de F dim env aenv (j : ℂ))] at hw
  simp only [strideWires, List.mem_map, List.mem_range] at hw
  obtain ⟨k, hk, rfl⟩ := hw
  omega

/-! ## §6 NON-VACUITY — AND THE BAND DEFECT -/

/-- The converse of `nparH_pre_reads` at the two-name environment `[("n", n), ("base", base)]`:
the three ℕ bounds are exactly the parsed `requires`. -/
theorem nparH_pre_of_bounds (de : DefEnv) (F dim n base : Nat)
    (h1 : 0 < n) (h2 : base + n ≤ dim) (h3 : base + 13 * n + 1 ≤ dim) :
    nparH.pre de F (ctxOfEnv dim [("n", n), ("base", base)]) := by
  unfold SpecBlock.pre
  rw [nparH_binders_pin]
  show SProp'.holds de F _ nparH.requires
  rw [nparH_requires_pin]
  have hlb : (ctxOfEnv dim [("n", n), ("base", base)]).lookupVar "base" = ((base : ℕ) : ℂ) :=
    ctxOfEnv_lookupVar dim [("n", n), ("base", base)] [] "base" (by decide)
  have hln : (ctxOfEnv dim [("n", n), ("base", base)]).lookupVar "n" = ((n : ℕ) : ℂ) :=
    ctxOfEnv_lookupVar dim [("n", n), ("base", base)] [] "n" (by decide)
  have hd : (ctxOfEnv dim [("n", n), ("base", base)]).lookupVar "dim" = ((dim : ℕ) : ℂ) := rfl
  refine ⟨?_, ?_, ?_⟩ <;>
    (simp only [SProp'.holds, CmpOp.rel, SExpr.evalF, hlb, hln, hd]
     simp only [← Nat.cast_add, ← Nat.cast_mul, toI_natCast]
     omega)

/-- The parsed `requires` is inhabited: `dim = 14`, `n = 1`, `base = 0`.  Generalises
`FormalRV.Examples.Primer.SpecTargets.nparH_is_satisfiable` (`SpecTargets.lean:98`), which is
stated at `nparH_defs 64` only, to every `de` and `F`. -/
theorem nparH_is_satisfiable (de : DefEnv) (F : Nat) : ppmSpecSat_nonvacuous nparH de F :=
  ⟨14, [("n", 1), ("base", 0)],
    nparH_pre_of_bounds de F 14 1 0 (by omega) (by omega) (by omega)⟩

/-- The parsed `requires` is inhabited at a point where the COMPILED loop also fits
(`base + 13·n + 1 ≤ dim`, `loopWires_canonical`'s hypothesis): `dim = 14`, `n = 1`, `base = 0`. -/
theorem nparH_room_is_satisfiable (de : DefEnv) (F : Nat) (aenv : ArrEnv) :
    ∃ (dim : Nat) (env : VarEnv), nparH.pre de F (ctxOfEnv dim env)
      ∧ (GExpr.var "base").eval env aenv + 13 * (GExpr.var "n").eval env aenv + 1 ≤ dim := by
  refine ⟨14, [("n", 1), ("base", 0)],
    nparH_pre_of_bounds de F 14 1 0 (by omega) (by omega) (by omega), ?_⟩
  have hb : (GExpr.var "base").eval [("n", 1), ("base", 0)] aenv = 0 := rfl
  have hn : (GExpr.var "n").eval [("n", 1), ("base", 0)] aenv = 1 := rfl
  rw [hb, hn]

/-- ★★★★★★ **THE ARTIFACT'S `requires` BOUNDS THE COMPILED BAND — AT EVERY ADMITTED POINT.**
The compiled gadget needs `n` data + `3·n` rotation ancillas + `9·n` record wires + `1` shared
ladder wire; the parsed third conjunct is exactly that bound, so the `.qppm` row of `nparH` gets
the loop's wire hypotheses from the `requires` alone and is a full `ppmSpecSat`
(`NparHPPMSpecSat.nparH_ppmSpecSat_canonical`), not a pointwise statement.

⚠⚠ **THIS WAS FALSE UNTIL 2026-09-03.**  The line read `base + 10·n + 2 ≤ dim`, which admits
`dim = 12, n = 1, base = 0` while the compiled loop needs 14 wires; at that point a record wire
was measured off-device and the channel was the ZERO channel, so `ppmSpecSat nparH` was FALSE —
proved, not suspected (the theorem was `nparH_ppmSpecSat_canonical_is_false`, deleted with this
correction because it is a statement about a parse that no longer exists; the arithmetic survives
as `NparHPPMSpecSat.loopWires_12_1_is_false`).  ★ THE FIX WAS IN THE SOURCE: `01_primer.prog:61`,
recompiled with `qppmc progc --write` so that `01_primer.qppm:530` and `10_DJ.qppm:598` — copies
the compiler emits — followed.  A `.qppm`-only edit would have been overwritten. -/
theorem nparH_requires_bounds_band (de : DefEnv) (F : Nat) (aenv : ArrEnv) :
    ∀ (dim : Nat) (env : VarEnv), nparH.pre de F (ctxOfEnv dim env) →
      (GExpr.var "base").eval env aenv + 13 * (GExpr.var "n").eval env aenv + 1 ≤ dim :=
  fun dim env hpre => (nparH_pre_reads de F dim env aenv hpre).2.2

end FormalRV.Examples.Primer.NparHSpecReads
