import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.MeasAdderShared

/-!
# Flag-release primitives shared by the arithmetic callers

This module holds the release primitives shared by the arithmetic callers: `flagW` is the flag wire, the
top carry slot of the width-`bits+1` layout, and `releaseCell` is the release as a `BaseCom`. `cx_lower`
and `release_lower` lower the two primitive legs, and `MxLC_release` shows that the release is a one-slot
mixture, `mxInto_chan_mixture` at the empty fixup.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.ModAddBackRow

open FormalRV.Framework FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec
open FormalRV.Examples.MeasAdder FormalRV.Examples.MeasAdder.Spec

/-- the flag wire: the top carry slot of the width-`bits+1` layout. -/
def flagW (BITS : Nat) : Nat := 3 * (BITS + 1) + 2

/-- the release, as a `BaseCom` — `mxInto_chan_mixture`'s shape at the EMPTY fixup. -/
noncomputable def releaseCell (dim F S : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.H F))
    (Com.useq (Com.meas F (Com.embedU (BaseUCom.X S)) Com.cskip)
      (Com.meas S (Com.embedU (BaseUCom.X F)) Com.cskip))


/-! ## §1 The two primitive legs

`rfl` does NOT close either.  `Circ.toBaseCom` carries an offset accumulator and emits
`off + q.eval env aenv`, so at `off = 0` every wire is `0 + w` — and `0 + w` is NOT defeq to `w`
for a SYMBOLIC `w`, because `Nat.add` recurses on its second argument.  `marFix_toBaseCom0` hit
exactly this and normalised the zero first; so does this.

Note the record index is deliberately NOT shifted by `off` (`Circ.toBaseCom`'s `.measure` arm
says so in as many words), which is why `S` appears bare on both sides while `F` needs the rewrite. -/

theorem cx_lower (dim a b : Nat) (venv : List (String × Nat)) :
    (Circ.CX (GExpr.lit a) (GExpr.lit b)).toBaseCom [] dim venv 0
      = some (Com.embedU (BaseUCom.CNOT a b)) := by
  simp only [Circ.toBaseCom, nexpr_eval, Nat.zero_add]

theorem release_lower (dim F S : Nat) (venv : List (String × Nat)) :
    (Circ.seq (Circ.H (GExpr.lit F))
      (Circ.seq (Circ.measure (GExpr.lit F) (GExpr.lit S))
        (Circ.cif (GExpr.lit S) (Circ.X (GExpr.lit F))))).toBaseCom [] dim venv 0
      = some (releaseCell dim F S) := by
  simp only [Circ.toBaseCom, nexpr_eval, Nat.zero_add, releaseCell]


/-- THE RELEASE IS A ONE-SLOT MIXTURE.  `mxInto_chan_mixture` at the EMPTY fixup — the
`when` body here is a bare `X(F)`, where the adder's own releases carry `X;CZ;X` before it. -/
theorem MxLC_release (dim F S : Nat) (hF : F < dim) (hS : S < dim) (hFS : F ≠ S) :
    MxLC dim S 1 (releaseCell dim F S) (fun f => update f F false) := by
  intro f hf
  have hfS : f S = false := by simpa using! hf 0 (by omega)
  -- TWO OBSTACLES, BOTH ABOUT SYNTAX RATHER THAN CONTENT, AND ONE ANSWER TO BOTH.
  --   (i) `Com.useq` is a CONSTRUCTOR, so `Com.useq Com.cskip A` is NOT the term `A` -- only
  --       `c_eval` of the two agree, which is what `marCell_channel`'s docstring calls the
  --       association bridge.
  --   (ii) `pureOf` is declared TWICE (`Corpus/Rail` and `CircTwoRailBridge`); `MxLC` is stated
  --       with the first and `mxInto_chan_mixture` with the second.
  --   `rw` needs a SYNTACTIC match and fails on both.  `refine`/`exact` check up to DEFEQ and
  --   see through both at once -- which is exactly why `marCell_channel` is a `:=` and not a
  --   tactic proof.
  refine Eq.trans (mxInto_chan_mixture dim F S hF hS hFS Com.cskip (fun _ _ => rfl) f hfS) ?_
  show _ = ((1 : ℂ) / 2) • (bandMix dim S 0 (update f F false)
      + bandMix dim S 0 (update (update f F false) (S + 0) true))
  rw [bandMix_zero, bandMix_zero, Nat.add_zero, smul_add]
  exact add_comm _ _


end FormalRV.Audit.Gidney2025.ModAddBackRow
