import FormalRV.Examples.Lookup.SegCohStride

/-!
# `unaryQROMSegCoh` and `unaryQROMCoh` rows at free table offsets

This module proves the `unaryQROMSegCoh` and `unaryQROMCoh` rows of `Lookup.prog` at arbitrary table offsets
`base` and `tOff` together with an arbitrary positive `posStride` (`segcoh_rows_at_arbitrary_offsets`, and
`segcoh_rows_at_arbitrary_offsets_exists` with the channel's existence discharged); the `lookup` row is left
to `SegCohStride` because it reads `base = tOff = 0` off the caller's `Ctx`. It evaluates the `posAt` and
`posSeg` `define` calls of the `requires` column and proves that both blocks' whole `requires` hold at a
witness point `cFO` with `W = 3` (`seg_requires_holds_at_the_free_offset_point`,
`coh_requires_holds_at_the_free_offset_point`), whereas the non-zero-offset witnesses of `SegCohGenLayout`
and `SegCohStride` violate the table clause (`the_shipped_nonzero_offset_witnesses_break_the_table_clause`).
The rows are instantiated at `cFO`, with `base = 2`, `tOff = 3`, `posStride = 3` and the non-constant table
`tvNC` (`segcoh_rows_at_the_free_offset_point`), and its elaboration differs from the zero-offset and
unit-stride ones (`the_free_offset_elaboration_is_neither_shipped_one`).

## Proof structure

§1 needs no new mathematics: `StrideAssembly.lkSeg_row_at_an_arbitrary_stride` already keeps `base` and
`tOff` free (the table index is `T[tOff + base + k]` throughout), and
`SegToCoh.lkCoh_row_of_lkSeg_row_generic`, generic in the caller's `Ctx`, lifts the segment row to the
coherent one. §2 discharges the `= some C` premise with `segChanG_is_the_lowering_at_generic`, which has no
hypothesis. §3 evaluates the `posAt` and `posSeg` calls, §4 proves all thirteen `requires` conjuncts of the
segment block and all ten of the coherent block at `cFO` under the blocks' own binder prefixes, §5
instantiates the rows there, and §6 shows the point and its elaboration are new.

§4 matters because `specTriple` never consumes `requires` (`SpecBlock.pre` is a separate column): a row
proved at a point its block's `requires` excludes is true but says nothing about any run of the block. The
earlier witnesses at `base = tOff = 3`, `W = 2` are such points, since `T[6] = 7` and `T[7] = 8` exceed
`2^W = 4`; this file's witness therefore uses `W = 3`.
-/

open FormalRV.QParamSpec

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 800000

namespace FormalRV.Examples.Lookup.FreeOffsets

open FormalRV.Examples.Lookup
open FormalRV.Examples.Lookup.ListDriver
open FormalRV.Examples.Lookup.ListDriverLane
open FormalRV.Examples.Lookup.SegCohGeneric
open FormalRV.Examples.Lookup.SegCohSpecSide (bandOf)
open FormalRV.Examples.Lookup.SegCohLowering
open FormalRV.Examples.Lookup.SegCohAssemble
open FormalRV.Examples.Lookup.StrideAssembly
open FormalRV.QParamSpec.BasisRail (strideWires valN_var valN_pow valN_toN valN_sub valN_mod holds_le holds_lt holds_eq holds_ne)
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework

/-! ## §1 The two gadget rows at arbitrary offsets and an arbitrary positive stride -/

/-- **`unaryQROMSegCoh`'s and `unaryQROMCoh`'s rows, generic in the four band bases, the
    position stride, both segment slack parameters, the control wire, the record base, both
    table offsets, the dimension, the depth, the word width and the table.**

    This is the union of what `SegCohStride.all_three_rows_at_an_arbitrary_positive_stride`
    (arbitrary `posStride`, `base = tOff = 0`) and
    `SegCohGenLayout.row_at_a_gapped_layout_and_a_nonconstant_table` (arbitrary offsets,
    `posStride = 1`) each had separately.

    The `lookup` row is deliberately absent: it is the one row that genuinely needs
    `base = tOff = 0`, because `SegToCoh.lookup_row_of_lkSeg_row_generic` reads those two scalars
    off the caller's `Ctx`.  It stays at `SegCohStride.lookup_row_at_an_arbitrary_positive_stride`.

    `0 < posStride` is load-bearing, not decoration -- see `SegCohStride` §9e. -/
theorem segcoh_rows_at_arbitrary_offsets
    (extra : VarEnv) (d W addrB ancB posB posS sl ss ct base tOff cb dim : Nat)
    (tv : ℕ → ℕ) (tf : ℕ → ℂ) (htf : ∀ k, tf k = ((tv k : Nat) : ℂ)) (hW : W + 2 ≤ 64)
    (hps : 0 < posS)
    (haa : addrB + d ≤ ancB) (hap : ancB + d ≤ posB) (hpc : posB + posS * W ≤ ct)
    (hcc : ct < cb) (hcd : cb + 2 ^ d ≤ dim + 1)
    (htgt : ∀ m, m < W → leafTgt posB posS sl ss m = posB + posS * m)
    (C : BaseCom dim)
    (hC : (elabAt lkGadgets (aenvOf tv) (6 * d + 7)
        (segEnv extra d W addrB ancB posB posS sl ss ct base tOff cb) lkSegBody).toBaseCom
        (aenvOf tv) dim (segEnv extra d W addrB ancB posB posS sl ss ct base tOff cb) 0 = some C) :
    specTriple lkSegReq lkDefs 64
        (segCtxGen d W addrB ancB posB posS sl ss ct base tOff cb dim tf) dim C
      ∧ specTriple lkCohReq lkDefs 64
          (segCtxGen d W addrB ancB posB posS sl ss ct base tOff cb dim tf) dim C := by
  have hseg := StrideAssembly.lkSeg_row_at_an_arbitrary_stride extra d W addrB ancB posB posS
    sl ss ct base tOff cb dim tv tf htf hW
    (StrideAssembly.leafActsStrided_holds dim W posB posS sl ss hps)
    (StrideAssembly.leafXCovStrided_holds dim W posB posS sl ss hps)
    hps haa hap hpc hcc hcd htgt C hC
  exact ⟨hseg,
    FormalRV.Examples.Lookup.SegToCoh.lkCoh_row_of_lkSeg_row_generic lkDefs 64 dim
      _ C FormalRV.Examples.Lookup.SegToCoh.lkDefs_u_fresh (by norm_num) hseg⟩

/-! ## §2 ...with the `∃ C` discharged, so the `hC` hypothesis is visibly satisfiable

`segChanG_is_the_lowering_at_generic` carries no hypothesis and is already generic in all
thirteen parameters, so the `= some C` premise of §1 is met at every point of the parameter
space, not only at the ones exhibited below. -/

theorem segcoh_rows_at_arbitrary_offsets_exists
    (extra : VarEnv) (d W addrB ancB posB posS sl ss ct base tOff cb dim : Nat)
    (tv : ℕ → ℕ) (tf : ℕ → ℂ) (htf : ∀ k, tf k = ((tv k : Nat) : ℂ)) (hW : W + 2 ≤ 64)
    (hps : 0 < posS)
    (haa : addrB + d ≤ ancB) (hap : ancB + d ≤ posB) (hpc : posB + posS * W ≤ ct)
    (hcc : ct < cb) (hcd : cb + 2 ^ d ≤ dim + 1)
    (htgt : ∀ m, m < W → leafTgt posB posS sl ss m = posB + posS * m) :
    ∃ C : BaseCom dim,
      (elabAt lkGadgets (aenvOf tv) (6 * d + 7)
          (segEnv extra d W addrB ancB posB posS sl ss ct base tOff cb) lkSegBody).toBaseCom
          (aenvOf tv) dim (segEnv extra d W addrB ancB posB posS sl ss ct base tOff cb) 0 = some C
        ∧ specTriple lkSegReq lkDefs 64
            (segCtxGen d W addrB ancB posB posS sl ss ct base tOff cb dim tf) dim C
        ∧ specTriple lkCohReq lkDefs 64
            (segCtxGen d W addrB ancB posB posS sl ss ct base tOff cb dim tf) dim C := by
  obtain ⟨C, hC, -⟩ := segChanG_is_the_lowering_at_generic (aenvOf tv) extra d W addrB ancB posB
    posS sl ss ct base tOff cb dim
  obtain ⟨h1, h2⟩ := segcoh_rows_at_arbitrary_offsets extra d W addrB ancB posB posS sl ss ct
    base tOff cb dim tv tf htf hW hps haa hap hpc hcc hcd htgt C hC
  exact ⟨C, hC, h1, h2⟩

/-! ## §3 The two `define` calls the `requires` column contains

`unaryQROMSegCoh`'s `requires` is the only one in the lane that calls a `define` from inside a
comparison: `posSeg(posBase, segStride, posStride, segLen, m) = posAt(posBase, posStride, m)`.
`SExpr.evalF`'s `.app` arm is the only fuel-consuming one, so each call costs one unit of fuel
and its arguments are read at the remaining fuel -- that is what the `f + 1` / `f` split below
records. -/

/-- `posAt(b, s, m) = b + s * m`, as the parser stored it. -/
def dPosAt : Defn :=
  { params := ["b", "s", "m"], second := [],
    body := SExpr.add (.var "b") (.mul (.var "s") (.var "m")) }

/-- `posSeg(b, ss, ps, sl, m) = b + ss * (m // sl) + ps * (m % sl)`, as the parser stored it. -/
def dPosSeg : Defn :=
  { params := ["b", "ss", "ps", "sl", "m"], second := [],
    body := SExpr.add (.add (.var "b") (.mul (.var "ss") (.fdiv (.var "m") (.var "sl"))))
              (.mul (.var "ps") (.mod (.var "m") (.var "sl"))) }

/-- `rfl`, so a drifting `.prog` moves this line. -/
theorem lkDefs_posAt :
    lkDefs.find? (fun p => p.1 == "posAt") = some ("posAt", dPosAt) := rfl

/-- `rfl`, so a drifting `.prog` moves this line. -/
theorem lkDefs_posSeg :
    lkDefs.find? (fun p => p.1 == "posSeg") = some ("posSeg", dPosSeg) := rfl

/-- a product with a zero left factor is `0` without evaluating the right one -- which is what
    lets `posSeg` be read at `segStride = 0` without a `//` value lemma. -/
theorem valN_mul_zero (de : DefEnv) (f : Nat) (c : Ctx) (a b : SExpr)
    (ha : SExpr.evalF de f c a = ((0 : Nat) : ℂ)) :
    SExpr.evalF de f c (SExpr.mul a b) = ((0 : Nat) : ℂ) := by
  simp only [SExpr.evalF, ha]; push_cast; ring

theorem valN_posAt (f : Nat) (c : Ctx) (a b m : SExpr) (x y z : Nat)
    (ha : SExpr.evalF lkDefs f c a = ((x : Nat) : ℂ))
    (hb : SExpr.evalF lkDefs f c b = ((y : Nat) : ℂ))
    (hm : SExpr.evalF lkDefs f c m = ((z : Nat) : ℂ)) :
    SExpr.evalF lkDefs (f + 1) c (SExpr.app "posAt" [a, b, m]) = ((x + y * z : Nat) : ℂ) := by
  rw [SExpr.evalF, lkDefs_posAt]
  simp only [dPosAt, List.map_cons, List.map_nil, ha, hb, hm]
  exact evalF_add_nat lkDefs f _ _ _ x (y * z) (valN_var _ _ _ _ _ rfl)
    (evalF_mul_nat lkDefs f _ _ _ y z (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl))

theorem valN_posSeg_zero_segStride (f : Nat) (c : Ctx) (b ss ps sl m : SExpr) (x y z w : Nat)
    (hb : SExpr.evalF lkDefs f c b = ((x : Nat) : ℂ))
    (hss : SExpr.evalF lkDefs f c ss = ((0 : Nat) : ℂ))
    (hps : SExpr.evalF lkDefs f c ps = ((y : Nat) : ℂ))
    (hsl : SExpr.evalF lkDefs f c sl = ((z : Nat) : ℂ))
    (hm : SExpr.evalF lkDefs f c m = ((w : Nat) : ℂ)) (hz : 0 < z) :
    SExpr.evalF lkDefs (f + 1) c (SExpr.app "posSeg" [b, ss, ps, sl, m])
      = ((x + y * (w % z) : Nat) : ℂ) := by
  rw [SExpr.evalF, lkDefs_posSeg]
  simp only [dPosSeg, List.map_cons, List.map_nil, hb, hss, hps, hsl, hm]
  refine evalF_add_nat lkDefs f _ _ _ x (y * (w % z)) ?_ ?_
  · refine (evalF_add_nat lkDefs f _ _ _ x 0 (valN_var _ _ _ _ _ rfl)
      (valN_mul_zero lkDefs f _ _ _ (valN_var _ _ _ _ _ rfl))).trans ?_
    norm_num
  · exact evalF_mul_nat lkDefs f _ _ _ y (w % z) (valN_var _ _ _ _ _ rfl)
      (valN_mod lkDefs f _ _ _ w z (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl) hz)

/-! ## §4 Anti-vacuity, part 1 -- the witness point is legal

`d = 1`, `W = 3`, `addrBase = 0`, `ancBase = 2`, `posBase = 5`, **`posStride = 3`**, `segLen = 3`,
`segStride = 0`, `ctlW = 15`, **`base = 2`**, **`tOff = 3`**, `cb = 17`, `dim = 19`, `T = tvNC`.

* the position band is `strideWires 5 3 3 = [5, 8, 11]` -- wires `6`, `7`, `9`, `10` are gaps
  *inside* it, where the contiguous band `bandOf 5 3` is `[5, 6, 7]`;
* every band is separated by a further gap (`1`; `3, 4`; `12 … 14`; `16`);
* `base` and `tOff` are both non-zero and unequal, so the read window is `T[5], T[6]`, not
  `T[0], T[1]`;
* `tvNC 5 = 6 < 2^3` and `tvNC 6 = 7 < 2^3`, so the block's own table clause holds -- and the two
  rows still differ, inside the three-bit word window.

`specTriple` never consumes `requires` (`SpecBlock.pre` is a separate column), so without this
section §5 would be a theorem about a point the block may never be run at. -/

/-- the witness context. -/
noncomputable def cFO : Ctx := segCtxGen 1 3 0 2 5 3 3 0 15 2 3 17 19 tfNC

/-- **All thirteen `unaryQROMSegCoh` `requires` conjuncts hold at the point**, under the
    block's own `∀ y < 2^W . ∀ u < 2 . ∀α .` prefix.  First proof of
    `SProp'.holds … lkSegReq.requires` anywhere in the lane. -/
theorem seg_requires_holds_at_the_free_offset_point : SpecBlock.pre lkSegReq lkDefs 64 cFO := by
  intro jy hjy ju hju g
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact holds_le lkDefs 64 _ _ _ 1 3 (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ rfl) (by omega)
  · exact holds_le lkDefs 64 _ _ _ 1 3 (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ rfl) (by omega)
  · exact holds_le lkDefs 64 _ _ _ 1 3 (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ rfl) (by omega)
  · -- The table clause, at the shifted window: `T[tOff + base + k] = T[5 + k] = k + 6 < 8`.
    intro k hk
    rw [valN_toN (valN_pow lkDefs 64 _ _ _ 2 1 (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ rfl))] at hk
    refine holds_lt lkDefs 64 _ _ _ ((5 + k) + 1) 8 ?_ ?_ (by omega)
    · rw [valN_idx lkDefs 64 _ "T" _ (5 + k)
        (evalF_add_nat lkDefs 64 _ _ _ 5 k
          (evalF_add_nat lkDefs 64 _ _ _ 3 2 (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl))
          (valN_var _ _ _ _ _ rfl))]
      rfl
    · exact valN_pow lkDefs 64 _ _ _ 2 3 (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ rfl)
  · -- The `define` clause: `posSeg(5, 0, 3, 3, m) = 5 + 3*(m % 3) = 5 + 3*m = posAt(5, 3, m)`.
    intro m hm
    rw [valN_toN (valN_var lkDefs 64 _ "W" 3 rfl)] at hm
    refine holds_eq lkDefs 64 _ _ _ (5 + 3 * (m % 3)) (5 + 3 * m) ?_ ?_ ?_
    · exact valN_posSeg_zero_segStride 63 _ _ _ _ _ _ 5 3 3 m
        (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl)
        (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl) (by omega)
    · exact valN_posAt 63 _ _ _ _ 5 3 m
        (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl)
    · rw [Nat.mod_eq_of_lt hm]
  · exact holds_le lkDefs 64 _ _ _ 1 2
      (evalF_add_nat lkDefs 64 _ _ _ 0 1 (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl))
      (valN_var _ _ _ _ _ rfl) (by omega)
  · exact holds_le lkDefs 64 _ _ _ 3 5
      (evalF_add_nat lkDefs 64 _ _ _ 2 1 (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl))
      (valN_var _ _ _ _ _ rfl) (by omega)
  · exact holds_le lkDefs 64 _ _ _ 3 15
      (evalF_add_nat lkDefs 64 _ _ _ 2 1 (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl))
      (valN_var _ _ _ _ _ rfl) (by omega)
  · -- the control wire misses every strided position cell: `15 ∉ {5, 8, 11}`.
    intro m hm
    rw [valN_toN (valN_var lkDefs 64 _ "W" 3 rfl)] at hm
    exact holds_ne lkDefs 64 _ _ _ 15 (5 + 3 * m) (valN_var _ _ _ _ _ rfl)
      (valN_posAt 63 _ _ _ _ 5 3 m
        (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl))
      (by omega)
  · exact holds_le lkDefs 64 _ _ _ 14 19
      (evalF_add_nat lkDefs 64 _ _ _ 5 9 (valN_var _ _ _ _ _ rfl)
        (evalF_mul_nat lkDefs 64 _ _ _ 3 3 (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl)))
      (valN_var _ _ _ _ _ rfl) (by omega)
  · exact holds_lt lkDefs 64 _ _ _ 15 19 (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl)
      (by omega)
  · exact holds_lt lkDefs 64 _ _ _ 15 17 (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl)
      (by omega)
  · exact holds_le lkDefs 64 _ _ _ 18 19
      (valN_sub lkDefs 64 _ _ _ 19 1
        (evalF_add_nat lkDefs 64 _ _ _ 17 2 (valN_var _ _ _ _ _ rfl)
          (valN_pow lkDefs 64 _ _ _ 2 1 (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ rfl)))
        (evalF_lit_any _ _ _ _) (by omega))
      (valN_var _ _ _ _ _ rfl) (by omega)

/-- **And all ten `unaryQROMCoh` `requires` conjuncts too**, under its own
    `∀ y < 2^W . ∀α .` prefix.  The coherent block's extra demand over the segment block's is
    `posBase + posStride * W ≤ ctlW` -- `5 + 3*3 = 14 ≤ 15`, which is why `ctlW` is `15` and not
    `14` at this point. -/
theorem coh_requires_holds_at_the_free_offset_point : SpecBlock.pre lkCohReq lkDefs 64 cFO := by
  intro jy hjy g
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact holds_le lkDefs 64 _ _ _ 1 1 (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ rfl) (by omega)
  · exact holds_le lkDefs 64 _ _ _ 1 3 (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ rfl) (by omega)
  · exact holds_le lkDefs 64 _ _ _ 1 3 (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ rfl) (by omega)
  · intro k hk
    rw [valN_toN (valN_pow lkDefs 64 _ _ _ 2 1 (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ rfl))] at hk
    refine holds_lt lkDefs 64 _ _ _ ((5 + k) + 1) 8 ?_ ?_ (by omega)
    · rw [valN_idx lkDefs 64 _ "T" _ (5 + k)
        (evalF_add_nat lkDefs 64 _ _ _ 5 k
          (evalF_add_nat lkDefs 64 _ _ _ 3 2 (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl))
          (valN_var _ _ _ _ _ rfl))]
      rfl
    · exact valN_pow lkDefs 64 _ _ _ 2 3 (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ rfl)
  · exact holds_le lkDefs 64 _ _ _ 1 2
      (evalF_add_nat lkDefs 64 _ _ _ 0 1 (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl))
      (valN_var _ _ _ _ _ rfl) (by omega)
  · exact holds_le lkDefs 64 _ _ _ 3 5
      (evalF_add_nat lkDefs 64 _ _ _ 2 1 (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl))
      (valN_var _ _ _ _ _ rfl) (by omega)
  · exact holds_le lkDefs 64 _ _ _ 14 15
      (evalF_add_nat lkDefs 64 _ _ _ 5 9 (valN_var _ _ _ _ _ rfl)
        (evalF_mul_nat lkDefs 64 _ _ _ 3 3 (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl)))
      (valN_var _ _ _ _ _ rfl) (by omega)
  · exact holds_lt lkDefs 64 _ _ _ 15 19 (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl)
      (by omega)
  · exact holds_lt lkDefs 64 _ _ _ 15 17 (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl)
      (by omega)
  · exact holds_le lkDefs 64 _ _ _ 18 19
      (valN_sub lkDefs 64 _ _ _ 19 1
        (evalF_add_nat lkDefs 64 _ _ _ 17 2 (valN_var _ _ _ _ _ rfl)
          (valN_pow lkDefs 64 _ _ _ 2 1 (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ rfl)))
        (evalF_lit_any _ _ _ _) (by omega))
      (valN_var _ _ _ _ _ rfl) (by omega)

/-- **And the finding, as a theorem rather than a remark.**  At the layout both shipped
    non-zero-offset witnesses use -- `base = tOff = 3`, `W = 2`, `d = 1`, `T = tvNC` -- the
    segment block's table clause `∀ k < 2^d . T[tOff + base + k] < 2^W` is false: the window is
    `T[6] = 7`, `T[7] = 8` and the bound is `2^2 = 4`.  So
    `SegCohGenLayout.row_at_a_gapped_layout_and_a_nonconstant_table` and
    `StrideAssembly.lkSeg_row_at_posStride_two_and_nonzero_offsets_unconditional` are true but
    are about a point the block's own `requires` excludes.  (`specTriple` never consumes
    `requires`, so nothing above or below them is unsound -- only weaker than it reads.) -/
theorem the_shipped_nonzero_offset_witnesses_break_the_table_clause :
    ¬ (∀ k, k < 2 ^ 1 → tvNC (3 + 3 + k) < 2 ^ 2)
      ∧ tvNC (3 + 3 + 0) = 7 ∧ tvNC (3 + 3 + 1) = 8 ∧ (2 : Nat) ^ 2 = 4
      ∧ (∀ k, k < 2 ^ 1 → tvNC (3 + 2 + k) < 2 ^ 3) :=
  ⟨by decide, rfl, rfl, rfl, by decide⟩

/-! ## §5 Anti-vacuity, part 2 -- the union fires at that legal point -/

/-- **The two rows at `posStride = 3`, `base = 2`, `tOff = 3`, A gapped layout and a
    non-constant table -- unconditionally, and at a point both blocks' `requires` admit.** -/
theorem segcoh_rows_at_the_free_offset_point :
    ∃ C : BaseCom 19,
      (elabAt lkGadgets (aenvOf tvNC) (6 * 1 + 7)
          (segEnv [] 1 3 0 2 5 3 3 0 15 2 3 17) lkSegBody).toBaseCom
          (aenvOf tvNC) 19 (segEnv [] 1 3 0 2 5 3 3 0 15 2 3 17) 0 = some C
        ∧ specTriple lkSegReq lkDefs 64 cFO 19 C
        ∧ specTriple lkCohReq lkDefs 64 cFO 19 C :=
  segcoh_rows_at_arbitrary_offsets_exists [] 1 3 0 2 5 3 3 0 15 2 3 17 19 tvNC tfNC
    tfNC_is_tvNC (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (StrideAssembly.htgt_at_segLen_W 5 3 3)

/-- ...and the same union at exactly the `posStride = 2` layout the stride lane already uses,
    with `base = tOff = 3`.  The segment half of this is
    `StrideAssembly.lkSeg_row_at_posStride_two_and_nonzero_offsets_unconditional`; the coherent
    half is new -- `SegCohStride` could only reach `lkCohReq` through
    `all_three_rows_at_an_arbitrary_positive_stride`, which pins `base = tOff = 0`.

    This point is *not* legal, and neither is the shipped segment row at it: at `W = 2` the
    table clause `∀ k < 2^d . T[tOff + base + k] < 2^W` reads `tvNC 6 = 7` and `tvNC 7 = 8`
    against `2^W = 4`.  It is kept only to show the coherent row lands at the stride lane's own
    layout; the legal witness is `segcoh_rows_at_the_free_offset_point`. -/
theorem segcoh_rows_at_posStride_two_and_nonzero_offsets :
    ∃ C : BaseCom 16,
      (elabAt lkGadgets (aenvOf tvNC) (6 * 1 + 7)
          (segEnv [] 1 2 0 2 5 2 2 0 12 3 3 14) lkSegBody).toBaseCom
          (aenvOf tvNC) 16 (segEnv [] 1 2 0 2 5 2 2 0 12 3 3 14) 0 = some C
        ∧ specTriple lkSegReq lkDefs 64 (segCtxGen 1 2 0 2 5 2 2 0 12 3 3 14 16 tfNC) 16 C
        ∧ specTriple lkCohReq lkDefs 64 (segCtxGen 1 2 0 2 5 2 2 0 12 3 3 14 16 tfNC) 16 C :=
  segcoh_rows_at_arbitrary_offsets_exists [] 1 2 0 2 5 2 2 0 12 3 3 14 16 tvNC tfNC
    tfNC_is_tvNC (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (StrideAssembly.htgt_at_segLen_W 5 2 2)

/-! ## §6 The point is none of the shipped ones -/

/-- the thirteen scalars of a point, in `segCtxGen`'s own argument order. -/
abbrev Point := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat

/-- the point §5 fires at. -/
def freeOffsetPoint : Point := (1, 3, 0, 2, 5, 3, 3, 0, 15, 2, 3, 17, 19)

/-- every concrete point at which a `lkSegReq`/`lkCohReq` row is already shipped in this lane:
    the three packed instances (`ListDriver.env1`/`env2`/`env3`, via `segCtxGen_is_segCtxG`),
    `SegCohGenLayout.row_at_a_gapped_layout_and_a_nonconstant_table`,
    `StrideAssembly.all_three_rows_at_posStride_two_unconditional` and
    `StrideAssembly.lkSeg_row_at_posStride_two_and_nonzero_offsets_unconditional`. -/
def shippedPoints : List Point :=
  [ (1, 2, 0, 1, 2, 1, 2, 0, 4,  0, 0, 5,  6),
    (2, 2, 0, 2, 4, 1, 2, 0, 6,  0, 0, 7,  10),
    (3, 2, 0, 3, 6, 1, 2, 0, 8,  0, 0, 9,  16),
    (1, 2, 0, 2, 5, 1, 2, 0, 9,  3, 3, 11, 12),
    (1, 2, 0, 2, 5, 2, 2, 0, 12, 0, 0, 14, 16),
    (1, 2, 0, 2, 5, 2, 2, 0, 12, 3, 3, 14, 16) ]

/-- the point is new as a point. -/
theorem the_free_offset_point_is_new : freeOffsetPoint ∉ shippedPoints := by
  simp [freeOffsetPoint, shippedPoints]

/-- ...and it is new in each of the two directions separately: the offsets are non-zero and
    unequal (so it is off `SegCohStride` §8/§10b's `0, 0` pin and off the `3, 3` gapped points),
    and the stride is neither `1` nor `2`. -/
theorem the_free_offset_point_is_off_both_pins :
    (2 : Nat) ≠ 0 ∧ (3 : Nat) ≠ 0 ∧ (2 : Nat) ≠ (3 : Nat)
      ∧ (3 : Nat) ≠ 1 ∧ (3 : Nat) ≠ 2 :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- the position band really is strided: `[5, 8, 11]`, with `6`, `7`, `9` and `10` all missing,
    where the contiguous band `bandOf 5 3` is `[5, 6, 7]`. -/
theorem the_free_offset_band_is_strided :
    strideWires 5 3 3 = [5, 8, 11] ∧ bandOf 5 3 = [5, 6, 7]
      ∧ (6 : Nat) ∉ strideWires 5 3 3 ∧ (7 : Nat) ∉ strideWires 5 3 3
      ∧ (9 : Nat) ∉ strideWires 5 3 3 ∧ (10 : Nat) ∉ strideWires 5 3 3 :=
  ⟨rfl, rfl, by decide, by decide, by decide, by decide⟩

/-- ...and the lowering targets those cells: trips `0, 1, 2` write wires `5, 8, 11`.
    At `posStride = 1` they would be `5, 6, 7`. -/
theorem the_free_offset_lowering_targets_the_strided_cells :
    leafTgt 5 3 3 0 0 = 5 ∧ leafTgt 5 3 3 0 1 = 8 ∧ leafTgt 5 3 3 0 2 = 11
      ∧ leafTgt 5 1 3 0 1 = 6 ∧ leafTgt 5 1 3 0 2 = 7 := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- the table rows the block actually reads are `T[tOff + base + k]` for `k ∈ {0, 1}`, i.e.
    `T[5] = 6` and `T[6] = 7` -- not `T[0], T[1]`; both are `< 2^W = 8` (so the table clause
    holds) and they differ inside the three-bit window, so the two address branches write
    different cells. -/
theorem the_free_offset_point_reads_a_shifted_nonconstant_slice :
    tvNC (3 + 2 + 0) = 6 ∧ tvNC (3 + 2 + 1) = 7
      ∧ tvNC (3 + 2 + 0) < 2 ^ 3 ∧ tvNC (3 + 2 + 1) < 2 ^ 3
      ∧ tvNC (3 + 2 + 0) ≠ tvNC (3 + 2 + 1)
      ∧ tvNC (3 + 2 + 0) ≠ tvNC (0 + 0 + 0)
      ∧ Nat.testBit (tvNC 5) 0 ≠ Nat.testBit (tvNC 6) 0 :=
  ⟨rfl, rfl, by decide, by decide, by decide, by decide, by decide⟩

/-- **Both generalisations move the circuit.**  At the same layout, the
    `base = 2, tOff = 3` elaborate is not the `base = tOff = 0` one -- it reads `T[5] = 6`
    (bits `1, 2` set → cells `1, 2` → wires `8` and `11`) and `T[6] = 7` (bits `0, 1, 2` set →
    wires `5`, `8` and `11`), where the zero-offset elaborate reads `T[0] = 1` and `T[1] = 2`.
    And it is not the `posStride = 1` elaborate at the same offsets either.  It is ground and it
    records from `cb = 17`, so the `∃ C` of §5 is not met by a `cskip`. -/
theorem the_free_offset_elaboration_is_neither_shipped_one :
    elabAt lkGadgets (aenvOf tvNC) (6*1+7) (segEnv [] 1 3 0 2 5 3 3 0 15 2 3 17) lkSegBody
        ≠ elabAt lkGadgets (aenvOf tvNC) (6*1+7) (segEnv [] 1 3 0 2 5 3 3 0 15 0 0 17) lkSegBody
      ∧ elabAt lkGadgets (aenvOf tvNC) (6*1+7) (segEnv [] 1 3 0 2 5 3 3 0 15 2 3 17) lkSegBody
        ≠ elabAt lkGadgets (aenvOf tvNC) (6*1+7) (segEnv [] 1 3 0 2 5 1 3 0 15 2 3 17) lkSegBody
      ∧ isGround (elabAt lkGadgets (aenvOf tvNC) (6*1+7)
          (segEnv [] 1 3 0 2 5 3 3 0 15 2 3 17) lkSegBody) = true
      ∧ recLits (elabAt lkGadgets (aenvOf tvNC) (6*1+7)
          (segEnv [] 1 3 0 2 5 3 3 0 15 2 3 17) lkSegBody) = [17] :=
  ⟨by decide, by decide, rfl, rfl⟩

/-- **And the offsets move the `ensures`, not only the circuit.**  `s_postBasis_eq` reads
    the `ensures` basis as `sBasisAt … (xorLowN W y (u·T[tOff+base+k])) u`.  At the free-offset
    point that is `xorLowN 3 0 (1·tvNC 5) = 6`; at `base = tOff = 0` it is
    `xorLowN 3 0 (1·tvNC 0) = 1`.  The two disagree on position wire `5` (cell `0`), so the
    generalisation is a statement about a different post-state, not a re-parametrisation of the
    same one. -/
theorem the_offsets_move_the_ensures :
    basisOf lkDefs 64 (sCK 1 3 0 2 5 3 3 0 15 2 3 17 19 tfNC 0 1 (fun _ => (0 : ℂ)) 0)
        SegCohD2Run.postW (fun _ => false)
      ≠ basisOf lkDefs 64 (sCK 1 3 0 2 5 3 3 0 15 0 0 17 19 tfNC 0 1 (fun _ => (0 : ℂ)) 0)
        SegCohD2Run.postW (fun _ => false) := by
  rw [StrideAssembly.s_postBasis_eq 1 3 0 2 5 3 3 0 15 2 3 17 19 tfNC tvNC 0 1
        (fun _ => (0 : ℂ)) (by norm_num) tfNC_is_tvNC (by norm_num) 0,
      StrideAssembly.s_postBasis_eq 1 3 0 2 5 3 3 0 15 0 0 17 19 tfNC tvNC 0 1
        (fun _ => (0 : ℂ)) (by norm_num) tfNC_is_tvNC (by norm_num) 0]
  intro h
  have h5 := congrFun h 5
  revert h5
  decide

#print axioms segcoh_rows_at_arbitrary_offsets
#print axioms segcoh_rows_at_arbitrary_offsets_exists
#print axioms lkDefs_posAt
#print axioms lkDefs_posSeg
#print axioms valN_posAt
#print axioms valN_posSeg_zero_segStride
#print axioms seg_requires_holds_at_the_free_offset_point
#print axioms coh_requires_holds_at_the_free_offset_point
#print axioms the_shipped_nonzero_offset_witnesses_break_the_table_clause
#print axioms segcoh_rows_at_the_free_offset_point
#print axioms segcoh_rows_at_posStride_two_and_nonzero_offsets
#print axioms the_free_offset_point_is_new
#print axioms the_free_offset_point_is_off_both_pins
#print axioms the_free_offset_band_is_strided
#print axioms the_free_offset_lowering_targets_the_strided_cells
#print axioms the_free_offset_point_reads_a_shifted_nonconstant_slice
#print axioms the_free_offset_elaboration_is_neither_shipped_one
#print axioms the_offsets_move_the_ensures

end FormalRV.Examples.Lookup.FreeOffsets
