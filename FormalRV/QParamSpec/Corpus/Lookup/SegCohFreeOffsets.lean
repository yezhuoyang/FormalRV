/-
  **GAP 1 — FREE `base` AND `tOff` FOR THE `unaryQROMSegCoh` AND `unaryQROMCoh` ROWS.**

  Intended repo path: `FormalRV/QParamSpec/Corpus/Lookup/SegCohFreeOffsets.lean`.

  `SegCohStride.all_three_rows_at_an_arbitrary_positive_stride` closes all three
  `40_Lookup.prog` rows at an arbitrary positive `posStride`, but passes `... ct 0 0 cb` to
  `segEnv`, i.e. it pins `base = tOff = 0`.  That pin is FORCED for the `lookup` row --
  `SegToCoh.lookup_row_of_lkSeg_row_generic` reads those two scalars off the caller's `Ctx` and
  demands they be zero, and `40_Lookup.prog`'s `program lookup` line really does pass `0, 0`.
  It is NOT forced for the other two rows: `unaryQROMSegCoh` and `unaryQROMCoh` take `base` and
  `tOff` as real gadget parameters.

  This file removes the pin.  There is no new mathematics in §1: `SegCohStride` §7
  (`lkSeg_row_at_an_arbitrary_stride`) already carries `base`/`tOff` as free parameters all the
  way through -- the table index is `T[tOff + base + k]` throughout (`s_xorE_val`,
  `s_postBasis_eq`, `s_outVec_nf`, `s_QopS_term`), and `segChanG_is_the_lowering_at_generic`
  produces the channel at `tOff + base` with no hypothesis.  What was missing was (a) the
  discharge of the two TARGET A `Prop`s off `0 < posStride` (`SegCohStride` §10) at free offsets
  and (b) the one-line hop to the coherent row through
  `SegToCoh.lkCoh_row_of_lkSeg_row_generic`, which is generic in `c : Ctx` and mentions no band.

  ⚠⚠ **AND ONE FINDING, WHICH IS WHY §3 EXISTS.**  Both shipped non-zero-offset witnesses --
  `SegCohGenLayout.row_at_a_gapped_layout_and_a_nonconstant_table` and
  `SegCohStride.lkSeg_row_at_posStride_two_and_nonzero_offsets_unconditional`, each at
  `base = tOff = 3`, `W = 2`, `T = tvNC` -- fire at a point where the block's OWN `requires`
  is FALSE: the clause `∀ k < 2^d . T[tOff + base + k] < 2^W` reads `T[6] = 7` and `T[7] = 8`
  against `2^W = 4`.  That does not make those theorems false (`specTriple` never consumes
  `requires`; `SegCohD2Run` §0 says so in terms), but it does make them weak witnesses: they are
  statements about a point the block may never be run at.  This file's witness is chosen at
  `W = 3` so that every one of the segment block's THIRTEEN `requires` conjuncts, and every one
  of the coherent block's TEN, holds there -- proved, under the blocks' own binder prefixes.
  ★ `SProp'.holds … lkSegReq.requires` had no proof anywhere in the lane before now
  (`SegCohD2Run.lean` §0: "Also not a theorem anywhere").

  §1 the two rows at arbitrary `base`, `tOff` AND arbitrary positive `posStride`.
  §2 the same with the `∃ C` discharged, so the `hC` hypothesis is visibly satisfiable.
  §3 the two `define` calls the `requires` column contains (`posAt`, `posSeg`), evaluated.
  §4 ⚠⚠ ANTI-VACUITY, PART 1 -- **the witness point is LEGAL**: both blocks' whole `requires`
     columns hold at it, under their binders.
  §5 ⚠⚠ ANTI-VACUITY, PART 2 -- the union FIRES there, at `base = 2`, `tOff = 3` (both non-zero,
     and UNEQUAL), `posStride = 3` (position band `[5, 8, 11]`, skipping wires `6`, `7`, `9`,
     `10`), against the non-constant table `tvNC` -- simultaneously.
  §6 ⚠⚠ ...and that point is none of the shipped ones: the elaborated circuit differs BOTH from
     the zero-offset elaborate at the same stride AND from the `posStride = 1` elaborate at the
     same offsets, and so does the `ensures` basis.  Neither generalisation is cosmetic.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QParamSpec.Corpus.Lookup.SegCohStride

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 800000

namespace FormalRV.QParamSpec.CorpusLookup.FreeOffsets

open FormalRV.QParamSpec.CorpusLookup
open FormalRV.QParamSpec.CorpusLookup.ListDriver
open FormalRV.QParamSpec.CorpusLookup.ListDriverLane
open FormalRV.QParamSpec.CorpusLookup.SegCohGeneric
open FormalRV.QParamSpec.CorpusLookup.SegCohSpecSide (bandOf)
open FormalRV.QParamSpec.CorpusLookup.SegCohLowering
open FormalRV.QParamSpec.CorpusLookup.SegCohAssemble
open FormalRV.QParamSpec.CorpusLookup.StrideAssembly
open FormalRV.QParamSpec.CorpusRail (strideWires valN_var valN_lit valN_add valN_mul valN_pow
  valN_toN valN_sub valN_mod toI_cast)
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework

/-! ## §1 ★★★★★★★ **THE TWO GADGET ROWS AT ARBITRARY OFFSETS AND AN ARBITRARY POSITIVE STRIDE** -/

/-- ★★★★★★★ **`unaryQROMSegCoh`'s AND `unaryQROMCoh`'s ROWS, GENERIC IN THE FOUR BAND BASES, THE
    POSITION STRIDE, BOTH SEGMENT SLACK PARAMETERS, THE CONTROL WIRE, THE RECORD BASE, BOTH
    TABLE OFFSETS, THE DIMENSION, THE DEPTH, THE WORD WIDTH AND THE TABLE.**

    This is the union of what `SegCohStride.all_three_rows_at_an_arbitrary_positive_stride`
    (arbitrary `posStride`, `base = tOff = 0`) and
    `SegCohGenLayout.row_at_a_gapped_layout_and_a_nonconstant_table` (arbitrary offsets,
    `posStride = 1`) each had separately.

    ⚠ The `lookup` row is deliberately ABSENT: it is the one row that genuinely needs
    `base = tOff = 0`, because `SegToCoh.lookup_row_of_lkSeg_row_generic` reads those two scalars
    off the caller's `Ctx`.  It stays at `SegCohStride.lookup_row_at_an_arbitrary_positive_stride`.

    ⚠ `0 < posStride` is load-bearing, not decoration -- see `SegCohStride` §9e. -/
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
    FormalRV.QParamSpec.CorpusLookup.SegToCoh.lkCoh_row_of_lkSeg_row_generic lkDefs 64 dim
      _ C FormalRV.QParamSpec.CorpusLookup.SegToCoh.lkDefs_u_fresh (by norm_num) hseg⟩

/-! ## §2 ...WITH THE `∃ C` DISCHARGED, SO THE `hC` HYPOTHESIS IS VISIBLY SATISFIABLE

`segChanG_is_the_lowering_at_generic` carries NO hypothesis and is already generic in all
thirteen parameters, so the `= some C` premise of §1 is met at EVERY point of the parameter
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

/-! ## §3 THE TWO `define` CALLS THE `requires` COLUMN CONTAINS

`unaryQROMSegCoh`'s `requires` is the only one in the lane that calls a `define` from inside a
comparison: `posSeg(posBase, segStride, posStride, segLen, m) = posAt(posBase, posStride, m)`.
`SExpr.evalF`'s `.app` arm is the ONLY fuel-consuming one, so each call costs one unit of fuel
and its arguments are read at the REMAINING fuel -- that is what the `f + 1` / `f` split below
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

/-- ★ `rfl`, so a drifting `.prog` moves this line. -/
theorem lkDefs_posAt :
    lkDefs.find? (fun p => p.1 == "posAt") = some ("posAt", dPosAt) := rfl

/-- ★ `rfl`, so a drifting `.prog` moves this line. -/
theorem lkDefs_posSeg :
    lkDefs.find? (fun p => p.1 == "posSeg") = some ("posSeg", dPosSeg) := rfl

/-- a product with a zero LEFT factor is `0` WITHOUT evaluating the right one -- which is what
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
  exact valN_add lkDefs f _ _ _ x (y * z) (valN_var _ _ _ _ _ rfl)
    (valN_mul lkDefs f _ _ _ y z (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl))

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
  refine valN_add lkDefs f _ _ _ x (y * (w % z)) ?_ ?_
  · refine (valN_add lkDefs f _ _ _ x 0 (valN_var _ _ _ _ _ rfl)
      (valN_mul_zero lkDefs f _ _ _ (valN_var _ _ _ _ _ rfl))).trans ?_
    norm_num
  · exact valN_mul lkDefs f _ _ _ y (w % z) (valN_var _ _ _ _ _ rfl)
      (valN_mod lkDefs f _ _ _ w z (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl) hz)

/-- the `=` conjunct, as a value comparison.  (`Corpus/Lookup/Proof.lean` carries `holds_le` and
    `holds_lt`; `=` and `≠` are only in `Corpus/Shor/ProgramRow.lean`, so they are re-stated here
    rather than importing the Shor lane into the Lookup one.) -/
theorem holds_eq' (de : DefEnv) (f : Nat) (c : Ctx) (l r : SExpr) (a b : Nat)
    (hl : SExpr.evalF de f c l = ((a : Nat) : ℂ)) (hr : SExpr.evalF de f c r = ((b : Nat) : ℂ))
    (hab : a = b) : SProp'.holds de f c (SProp'.cmp CmpOp.eq l r) := by
  simp only [SProp'.holds, hl, hr, toI_cast]
  show ((a : Nat) : ℤ) = ((b : Nat) : ℤ)
  exact_mod_cast hab

/-- ...and the `≠` conjunct. -/
theorem holds_ne' (de : DefEnv) (f : Nat) (c : Ctx) (l r : SExpr) (a b : Nat)
    (hl : SExpr.evalF de f c l = ((a : Nat) : ℂ)) (hr : SExpr.evalF de f c r = ((b : Nat) : ℂ))
    (hab : a ≠ b) : SProp'.holds de f c (SProp'.cmp CmpOp.ne l r) := by
  simp only [SProp'.holds, hl, hr, toI_cast]
  show ((a : Nat) : ℤ) ≠ ((b : Nat) : ℤ)
  exact_mod_cast hab

/-! ## §4 ⚠⚠ ANTI-VACUITY, PART 1 -- **THE WITNESS POINT IS LEGAL**

`d = 1`, `W = 3`, `addrBase = 0`, `ancBase = 2`, `posBase = 5`, **`posStride = 3`**, `segLen = 3`,
`segStride = 0`, `ctlW = 15`, **`base = 2`**, **`tOff = 3`**, `cb = 17`, `dim = 19`, `T = tvNC`.

* the position band is `strideWires 5 3 3 = [5, 8, 11]` -- wires `6`, `7`, `9`, `10` are GAPS
  *inside* it, where the contiguous band `bandOf 5 3` is `[5, 6, 7]`;
* every band is separated by a further gap (`1`; `3, 4`; `12 … 14`; `16`);
* `base` and `tOff` are both NON-ZERO and UNEQUAL, so the read window is `T[5], T[6]`, not
  `T[0], T[1]`;
* `tvNC 5 = 6 < 2^3` and `tvNC 6 = 7 < 2^3`, so the block's own table clause HOLDS -- and the two
  rows still differ, inside the three-bit word window.

`specTriple` never consumes `requires` (`SpecBlock.pre` is a separate column), so without this
section §5 would be a theorem about a point the block may never be run at. -/

/-- the witness context. -/
noncomputable def cFO : Ctx := segCtxGen 1 3 0 2 5 3 3 0 15 2 3 17 19 tfNC

/-- ★★★★★★★ **ALL THIRTEEN `unaryQROMSegCoh` `requires` CONJUNCTS HOLD AT THE POINT**, under the
    block's own `∀ y < 2^W . ∀ u < 2 . ∀α .` prefix.  ⚠ First proof of
    `SProp'.holds … lkSegReq.requires` anywhere in the lane. -/
theorem seg_requires_holds_at_the_free_offset_point : SpecBlock.pre lkSegReq lkDefs 64 cFO := by
  intro jy hjy ju hju g
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact holds_le lkDefs 64 _ _ _ 1 3 (valN_lit _ _ _ _) (valN_var _ _ _ _ _ rfl) (by omega)
  · exact holds_le lkDefs 64 _ _ _ 1 3 (valN_lit _ _ _ _) (valN_var _ _ _ _ _ rfl) (by omega)
  · exact holds_le lkDefs 64 _ _ _ 1 3 (valN_lit _ _ _ _) (valN_var _ _ _ _ _ rfl) (by omega)
  · -- ★ THE TABLE CLAUSE, AT THE SHIFTED WINDOW: `T[tOff + base + k] = T[5 + k] = k + 6 < 8`.
    intro k hk
    rw [valN_toN (valN_pow lkDefs 64 _ _ _ 2 1 (valN_lit _ _ _ _) (valN_var _ _ _ _ _ rfl))] at hk
    refine holds_lt lkDefs 64 _ _ _ ((5 + k) + 1) 8 ?_ ?_ (by omega)
    · rw [valN_idx lkDefs 64 _ "T" _ (5 + k)
        (valN_add lkDefs 64 _ _ _ 5 k
          (valN_add lkDefs 64 _ _ _ 3 2 (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl))
          (valN_var _ _ _ _ _ rfl))]
      rfl
    · exact valN_pow lkDefs 64 _ _ _ 2 3 (valN_lit _ _ _ _) (valN_var _ _ _ _ _ rfl)
  · -- ★ THE `define` CLAUSE: `posSeg(5, 0, 3, 3, m) = 5 + 3*(m % 3) = 5 + 3*m = posAt(5, 3, m)`.
    intro m hm
    rw [valN_toN (valN_var lkDefs 64 _ "W" 3 rfl)] at hm
    refine holds_eq' lkDefs 64 _ _ _ (5 + 3 * (m % 3)) (5 + 3 * m) ?_ ?_ ?_
    · exact valN_posSeg_zero_segStride 63 _ _ _ _ _ _ 5 3 3 m
        (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl)
        (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl) (by omega)
    · exact valN_posAt 63 _ _ _ _ 5 3 m
        (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl)
    · rw [Nat.mod_eq_of_lt hm]
  · exact holds_le lkDefs 64 _ _ _ 1 2
      (valN_add lkDefs 64 _ _ _ 0 1 (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl))
      (valN_var _ _ _ _ _ rfl) (by omega)
  · exact holds_le lkDefs 64 _ _ _ 3 5
      (valN_add lkDefs 64 _ _ _ 2 1 (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl))
      (valN_var _ _ _ _ _ rfl) (by omega)
  · exact holds_le lkDefs 64 _ _ _ 3 15
      (valN_add lkDefs 64 _ _ _ 2 1 (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl))
      (valN_var _ _ _ _ _ rfl) (by omega)
  · -- ★ the control wire misses EVERY strided position cell: `15 ∉ {5, 8, 11}`.
    intro m hm
    rw [valN_toN (valN_var lkDefs 64 _ "W" 3 rfl)] at hm
    exact holds_ne' lkDefs 64 _ _ _ 15 (5 + 3 * m) (valN_var _ _ _ _ _ rfl)
      (valN_posAt 63 _ _ _ _ 5 3 m
        (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl))
      (by omega)
  · exact holds_le lkDefs 64 _ _ _ 14 19
      (valN_add lkDefs 64 _ _ _ 5 9 (valN_var _ _ _ _ _ rfl)
        (valN_mul lkDefs 64 _ _ _ 3 3 (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl)))
      (valN_var _ _ _ _ _ rfl) (by omega)
  · exact holds_lt lkDefs 64 _ _ _ 15 19 (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl)
      (by omega)
  · exact holds_lt lkDefs 64 _ _ _ 15 17 (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl)
      (by omega)
  · exact holds_le lkDefs 64 _ _ _ 18 19
      (valN_sub lkDefs 64 _ _ _ 19 1
        (valN_add lkDefs 64 _ _ _ 17 2 (valN_var _ _ _ _ _ rfl)
          (valN_pow lkDefs 64 _ _ _ 2 1 (valN_lit _ _ _ _) (valN_var _ _ _ _ _ rfl)))
        (valN_lit _ _ _ _) (by omega))
      (valN_var _ _ _ _ _ rfl) (by omega)

/-- ★★★★★★★ **AND ALL TEN `unaryQROMCoh` `requires` CONJUNCTS TOO**, under its own
    `∀ y < 2^W . ∀α .` prefix.  ⚠ The coherent block's extra demand over the segment block's is
    `posBase + posStride * W ≤ ctlW` -- `5 + 3*3 = 14 ≤ 15`, which is why `ctlW` is `15` and not
    `14` at this point. -/
theorem coh_requires_holds_at_the_free_offset_point : SpecBlock.pre lkCohReq lkDefs 64 cFO := by
  intro jy hjy g
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact holds_le lkDefs 64 _ _ _ 1 1 (valN_lit _ _ _ _) (valN_var _ _ _ _ _ rfl) (by omega)
  · exact holds_le lkDefs 64 _ _ _ 1 3 (valN_lit _ _ _ _) (valN_var _ _ _ _ _ rfl) (by omega)
  · exact holds_le lkDefs 64 _ _ _ 1 3 (valN_lit _ _ _ _) (valN_var _ _ _ _ _ rfl) (by omega)
  · intro k hk
    rw [valN_toN (valN_pow lkDefs 64 _ _ _ 2 1 (valN_lit _ _ _ _) (valN_var _ _ _ _ _ rfl))] at hk
    refine holds_lt lkDefs 64 _ _ _ ((5 + k) + 1) 8 ?_ ?_ (by omega)
    · rw [valN_idx lkDefs 64 _ "T" _ (5 + k)
        (valN_add lkDefs 64 _ _ _ 5 k
          (valN_add lkDefs 64 _ _ _ 3 2 (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl))
          (valN_var _ _ _ _ _ rfl))]
      rfl
    · exact valN_pow lkDefs 64 _ _ _ 2 3 (valN_lit _ _ _ _) (valN_var _ _ _ _ _ rfl)
  · exact holds_le lkDefs 64 _ _ _ 1 2
      (valN_add lkDefs 64 _ _ _ 0 1 (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl))
      (valN_var _ _ _ _ _ rfl) (by omega)
  · exact holds_le lkDefs 64 _ _ _ 3 5
      (valN_add lkDefs 64 _ _ _ 2 1 (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl))
      (valN_var _ _ _ _ _ rfl) (by omega)
  · exact holds_le lkDefs 64 _ _ _ 14 15
      (valN_add lkDefs 64 _ _ _ 5 9 (valN_var _ _ _ _ _ rfl)
        (valN_mul lkDefs 64 _ _ _ 3 3 (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl)))
      (valN_var _ _ _ _ _ rfl) (by omega)
  · exact holds_lt lkDefs 64 _ _ _ 15 19 (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl)
      (by omega)
  · exact holds_lt lkDefs 64 _ _ _ 15 17 (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl)
      (by omega)
  · exact holds_le lkDefs 64 _ _ _ 18 19
      (valN_sub lkDefs 64 _ _ _ 19 1
        (valN_add lkDefs 64 _ _ _ 17 2 (valN_var _ _ _ _ _ rfl)
          (valN_pow lkDefs 64 _ _ _ 2 1 (valN_lit _ _ _ _) (valN_var _ _ _ _ _ rfl)))
        (valN_lit _ _ _ _) (by omega))
      (valN_var _ _ _ _ _ rfl) (by omega)

/-- ⚠⚠⚠ **AND THE FINDING, AS A THEOREM RATHER THAN A REMARK.**  At the layout BOTH shipped
    non-zero-offset witnesses use -- `base = tOff = 3`, `W = 2`, `d = 1`, `T = tvNC` -- the
    segment block's table clause `∀ k < 2^d . T[tOff + base + k] < 2^W` is FALSE: the window is
    `T[6] = 7`, `T[7] = 8` and the bound is `2^2 = 4`.  So
    `SegCohGenLayout.row_at_a_gapped_layout_and_a_nonconstant_table` and
    `StrideAssembly.lkSeg_row_at_posStride_two_and_nonzero_offsets_unconditional` are TRUE but
    are about a point the block's own `requires` excludes.  (`specTriple` never consumes
    `requires`, so nothing above or below them is unsound -- only weaker than it reads.) -/
theorem the_shipped_nonzero_offset_witnesses_break_the_table_clause :
    ¬ (∀ k, k < 2 ^ 1 → tvNC (3 + 3 + k) < 2 ^ 2)
      ∧ tvNC (3 + 3 + 0) = 7 ∧ tvNC (3 + 3 + 1) = 8 ∧ (2 : Nat) ^ 2 = 4
      ∧ (∀ k, k < 2 ^ 1 → tvNC (3 + 2 + k) < 2 ^ 3) :=
  ⟨by decide, rfl, rfl, rfl, by decide⟩

/-! ## §5 ⚠⚠ ANTI-VACUITY, PART 2 -- **THE UNION FIRES AT THAT LEGAL POINT** -/

/-- ★★★★★★★ **THE TWO ROWS AT `posStride = 3`, `base = 2`, `tOff = 3`, A GAPPED LAYOUT AND A
    NON-CONSTANT TABLE -- UNCONDITIONALLY, AND AT A POINT BOTH BLOCKS' `requires` ADMIT.** -/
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

/-- ★ ...and the same union at exactly the `posStride = 2` layout the stride lane already uses,
    with `base = tOff = 3`.  The SEGMENT half of this is
    `StrideAssembly.lkSeg_row_at_posStride_two_and_nonzero_offsets_unconditional`; the COHERENT
    half is new -- `SegCohStride` could only reach `lkCohReq` through
    `all_three_rows_at_an_arbitrary_positive_stride`, which pins `base = tOff = 0`.

    ⚠⚠ THIS POINT IS *NOT* LEGAL, and neither is the shipped segment row at it: at `W = 2` the
    table clause `∀ k < 2^d . T[tOff + base + k] < 2^W` reads `tvNC 6 = 7` and `tvNC 7 = 8`
    against `2^W = 4`.  It is kept only to show the coherent row lands at the stride lane's own
    layout; the LEGAL witness is `segcoh_rows_at_the_free_offset_point`. -/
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

/-! ## §6 ⚠⚠ THE POINT IS NONE OF THE SHIPPED ONES -/

/-- the thirteen scalars of a point, in `segCtxGen`'s own argument order. -/
abbrev Point := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat

/-- the point §5 fires at. -/
def freeOffsetPoint : Point := (1, 3, 0, 2, 5, 3, 3, 0, 15, 2, 3, 17, 19)

/-- every CONCRETE point at which a `lkSegReq`/`lkCohReq` row is already shipped in this lane:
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

/-- ★ the point is new as a POINT. -/
theorem the_free_offset_point_is_new : freeOffsetPoint ∉ shippedPoints := by decide

/-- ★ ...and it is new in each of the two directions separately: the offsets are non-zero AND
    unequal (so it is off `SegCohStride` §8/§10b's `0, 0` pin and off the `3, 3` gapped points),
    and the stride is neither `1` nor `2`. -/
theorem the_free_offset_point_is_off_both_pins :
    (2 : Nat) ≠ 0 ∧ (3 : Nat) ≠ 0 ∧ (2 : Nat) ≠ (3 : Nat)
      ∧ (3 : Nat) ≠ 1 ∧ (3 : Nat) ≠ 2 :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- ★ the position band really is strided: `[5, 8, 11]`, with `6`, `7`, `9` and `10` all missing,
    where the contiguous band `bandOf 5 3` is `[5, 6, 7]`. -/
theorem the_free_offset_band_is_strided :
    strideWires 5 3 3 = [5, 8, 11] ∧ bandOf 5 3 = [5, 6, 7]
      ∧ (6 : Nat) ∉ strideWires 5 3 3 ∧ (7 : Nat) ∉ strideWires 5 3 3
      ∧ (9 : Nat) ∉ strideWires 5 3 3 ∧ (10 : Nat) ∉ strideWires 5 3 3 :=
  ⟨rfl, rfl, by decide, by decide, by decide, by decide⟩

/-- ★ ...and the LOWERING targets those cells: trips `0, 1, 2` write wires `5, 8, 11`.
    At `posStride = 1` they would be `5, 6, 7`. -/
theorem the_free_offset_lowering_targets_the_strided_cells :
    leafTgt 5 3 3 0 0 = 5 ∧ leafTgt 5 3 3 0 1 = 8 ∧ leafTgt 5 3 3 0 2 = 11
      ∧ leafTgt 5 1 3 0 1 = 6 ∧ leafTgt 5 1 3 0 2 = 7 := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- ★ the table rows the block actually reads are `T[tOff + base + k]` for `k ∈ {0, 1}`, i.e.
    `T[5] = 6` and `T[6] = 7` -- NOT `T[0], T[1]`; both are `< 2^W = 8` (so the table clause
    holds) and they differ INSIDE the three-bit window, so the two address branches write
    different cells. -/
theorem the_free_offset_point_reads_a_shifted_nonconstant_slice :
    tvNC (3 + 2 + 0) = 6 ∧ tvNC (3 + 2 + 1) = 7
      ∧ tvNC (3 + 2 + 0) < 2 ^ 3 ∧ tvNC (3 + 2 + 1) < 2 ^ 3
      ∧ tvNC (3 + 2 + 0) ≠ tvNC (3 + 2 + 1)
      ∧ tvNC (3 + 2 + 0) ≠ tvNC (0 + 0 + 0)
      ∧ Nat.testBit (tvNC 5) 0 ≠ Nat.testBit (tvNC 6) 0 :=
  ⟨rfl, rfl, by decide, by decide, by decide, by decide, by decide⟩

/-- ★★★★★★ **BOTH GENERALISATIONS MOVE THE CIRCUIT.**  At the SAME layout, the
    `base = 2, tOff = 3` elaborate is not the `base = tOff = 0` one -- it reads `T[5] = 6`
    (bits `1, 2` set → cells `1, 2` → wires `8` and `11`) and `T[6] = 7` (bits `0, 1, 2` set →
    wires `5`, `8` and `11`), where the zero-offset elaborate reads `T[0] = 1` and `T[1] = 2`.
    And it is not the `posStride = 1` elaborate at the same offsets either.  It is GROUND and it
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

/-- ★★★★★★ **AND THE OFFSETS MOVE THE `ensures`, NOT ONLY THE CIRCUIT.**  `s_postBasis_eq` reads
    the `ensures` basis as `sBasisAt … (xorLowN W y (u·T[tOff+base+k])) u`.  At the free-offset
    point that is `xorLowN 3 0 (1·tvNC 5) = 6`; at `base = tOff = 0` it is
    `xorLowN 3 0 (1·tvNC 0) = 1`.  The two disagree on position wire `5` (cell `0`), so the
    generalisation is a statement about a DIFFERENT post-state, not a re-parametrisation of the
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

end FormalRV.QParamSpec.CorpusLookup.FreeOffsets
