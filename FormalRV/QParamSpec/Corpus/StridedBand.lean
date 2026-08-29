/-
  FormalRV.QParamSpec.Corpus.StridedBand — **THE WRITER-CELL LAYER OVER `Rail`'s STRIDED BAND.**

  ⚠⚠ **CORRECTION (2026-08-29).  THIS FILE'S ORIGINAL HEADER AND COMMIT MESSAGE WERE WRONG.**
  They said `Corpus/Rail.lean` §9b was "contiguous-only" and that eleven open rows "cannot reach
  that rail".  BOTH ARE FALSE.  `Rail.lean` has had a complete strided section since 2026-08-23
  (`c945d2de`) — `wires_strided_q`, `stride_cells`, `stride_zipIdx_mem`, `writeBits_stride_at`,
  `writeBits_stride_off`, `writeBits_stride_congr` — and `mzDescending`'s row, which is ON a
  strided band, was proved with it on 2026-08-26 (`122f1665`).  So `gidneyModAddBack` was NOT
  "the first row on a strided band" either.

  ★ WHAT IS ACTUALLY NEW HERE is the WRITER-CELL layer, which `Rail` stops short of:

      writerCells_strided_mem   which wire and which bit a strided `ketE` cell carries
      basisOf_strided_q         the `BasisFn` a strided `assumes` prepares

  §1 and §4 are now CONVENIENCE WRAPPERS, derived from `Rail`'s own lemmas rather than reproved —
  they pre-supply the cell count so a caller does not carry `(hi - lo + st - 1) / st` around.

  ⚠ HOW THE DUPLICATION HAPPENED, so it does not happen a third time: I grepped for
  `writerCells.*strided` (correctly absent) and read `Band.wires`' definition — but never grepped
  for `wires_strided`, THE NAME I WAS ABOUT TO WRITE.  Grep the name you are about to define.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QParamSpec.Corpus.Rail

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 4000

namespace FormalRV.QParamSpec.CorpusStridedBand

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.CorpusRail

/-! ## §1 ★★★★★★ THE WIRE LIST OF A STRIDED `q`-BAND

The mirror of `wires_range_zero`.  Three `SExpr`s are evaluated instead of one, and the count is
passed in rather than computed — see the header for why a division would be a trap. -/

theorem wires_strided_q (de : DefEnv) (F : Nat) (c : Ctx) (LO HI ST : SExpr)
    (lo hi st n : Nat)
    (hlo : SExpr.evalF de F c LO = (lo : ℂ))
    (hhi : SExpr.evalF de F c HI = (hi : ℂ))
    (hst : SExpr.evalF de F c ST = (st : ℂ))
    (hst0 : 0 < st)
    (hn : (hi - lo + st - 1) / st = n) :
    Band.wires de F c (Band.strided Space.q LO HI ST)
      = (List.range n).map (fun j => lo + st * j) := by
  rw [FormalRV.QParamSpec.CorpusRail.wires_strided_q de F c LO HI ST lo hi st hlo hhi hst hst0,
      hn]
  rfl

/-! ## §2 ★★★★★★ ONE CELL OF A STRIDED KET

The mirror of `writerCells_range_mem`.  A row consumes this to learn, of an arbitrary cell the
writer produced, WHICH wire it is and WHICH bit it carries — the strided case differs only in that
the wire is `lo + st * j` where the contiguous one is `j`. -/

theorem writerCells_strided_mem (de : DefEnv) (F : Nat) (c : Ctx) (LO HI ST e : SExpr)
    (lo hi st n v : Nat)
    (hlo : SExpr.evalF de F c LO = (lo : ℂ))
    (hhi : SExpr.evalF de F c HI = (hi : ℂ))
    (hst : SExpr.evalF de F c ST = (st : ℂ))
    (hst0 : 0 < st)
    (hn : (hi - lo + st - 1) / st = n)
    (he : SExpr.evalF de F c e = (v : ℂ)) :
    ∀ p ∈ writerCells de F c (Writer.ketE e (Band.strided Space.q LO HI ST)),
      ∃ j, j < n ∧ p.1 = lo + st * j ∧ p.2 = Nat.testBit v j := by
  intro p hp
  simp only [writerCells, wires_strided_q de F c LO HI ST lo hi st n hlo hhi hst hst0 hn,
             valN_toN he, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  obtain ⟨_, hlt, hget⟩ := List.mem_zipIdx hq
  simp only [List.length_map, List.length_range, Nat.zero_add] at hlt
  refine ⟨q.2, hlt, ?_, ?_⟩
  · simp only [List.getElem_map, List.getElem_range] at hget
    simp [hget]
  · simp

/-! ## §3 ★★★★★ AND THE BASIS STATE IT PREPARES

`basisOf` is `writeBits` over exactly the list §1 computes, so this is §1 transported.  A row uses
it to name the concrete `BasisFn` its `assumes` hands the channel. -/

theorem basisOf_strided_q (de : DefEnv) (F : Nat) (c : Ctx) (LO HI ST e : SExpr)
    (lo hi st n v : Nat) (f : BasisFn)
    (hlo : SExpr.evalF de F c LO = (lo : ℂ))
    (hhi : SExpr.evalF de F c HI = (hi : ℂ))
    (hst : SExpr.evalF de F c ST = (st : ℂ))
    (hst0 : 0 < st)
    (hn : (hi - lo + st - 1) / st = n)
    (he : SExpr.evalF de F c e = (v : ℂ)) :
    basisOf de F c (Writer.ketE e (Band.strided Space.q LO HI ST)) f
      = writeBits ((List.range n).map (fun j => lo + st * j)) v f := by
  simp only [basisOf, wires_strided_q de F c LO HI ST lo hi st n hlo hhi hst hst0 hn,
             valN_toN he]

/-! ## §4 ★★★★ THE STRIDE-3 TARGET REGISTER, NAMED

`70_Gidney2025.prog` writes `q[base+1, base+3*W+1 : 3)` wherever it means "the target register".
This is that band's wire list, with the ceiling discharged once so no row repeats the `omega`. -/

theorem strideThree_count (W : Nat) : (3 * W + 1 - 1 + 3 - 1) / 3 = W := by
  have h : 3 * W + 1 - 1 + 3 - 1 = 3 * W + 3 - 1 := by omega
  rw [h]
  exact FormalRV.QParamSpec.CorpusRail.stride_cells W 3 (by omega)

theorem wires_targetBand (de : DefEnv) (F : Nat) (c : Ctx) (LO HI ST : SExpr) (W : Nat)
    (hlo : SExpr.evalF de F c LO = ((1 : Nat) : ℂ))
    (hhi : SExpr.evalF de F c HI = ((3 * W + 1 : Nat) : ℂ))
    (hst : SExpr.evalF de F c ST = ((3 : Nat) : ℂ)) :
    Band.wires de F c (Band.strided Space.q LO HI ST)
      = (List.range W).map (fun j => 1 + 3 * j) :=
  wires_strided_q de F c LO HI ST 1 (3 * W + 1) 3 W hlo hhi hst (by omega)
    (strideThree_count W)

/-! ## §5 ★★★★★ THE SAME BAND IN `c`-SPACE — AND THE `recBase` IT CARRIES

⚠⚠ `Band.wires` PREPENDS `c.recBase` to a `Space.c` band, and NOTHING ON THE CIRCUIT SIDE DOES:
`Circ.toBaseCom`'s `.measure` and `.cif` arms read the record index UNSHIFTED (`GateLangLower.lean`
says so in its own comment — *"THE RECORD INDEX IS **NOT** SHIFTED BY `off`"*).  So a row whose
gadget READS `c[e]` has to pin `recBase = 0`, or the assertion and the circuit are talking about
different wires.  That pin is a hypothesis here rather than a silent assumption. -/

theorem wires_strided_c (de : DefEnv) (F : Nat) (c : Ctx) (LO HI ST : SExpr)
    (lo hi st n : Nat)
    (hlo : SExpr.evalF de F c LO = (lo : ℂ))
    (hhi : SExpr.evalF de F c HI = (hi : ℂ))
    (hst : SExpr.evalF de F c ST = (st : ℂ))
    (hst0 : 0 < st)
    (hn : (hi - lo + st - 1) / st = n)
    (hrec : c.recBase = 0) :
    Band.wires de F c (Band.strided Space.c LO HI ST) = strideWires lo st n := by
  have hsp : ((Space.c == Space.c) = true) := by decide
  have hst0' : (st == 0) = false := by simp; omega
  simp only [Band.wires, valN_toN hlo, valN_toN hhi, valN_toN hst, hsp, if_true, hrec,
    hst0', Bool.false_eq_true, if_false, hn, Nat.zero_add]
  simp [strideWires]

/-! ## §V ANTI-VACUITY — the stride-zero arm is REACHABLE, and dropping `0 < st` is FALSE

★ `Band.wires` has an explicit `if st == 0 then []` arm, so a strided band whose stride evaluates
to zero has NO wires at all.  §1's conclusion at `st = 0` would say the wire list is
`(List.range n).map (fun _ => lo)` — a nonempty list of copies of `lo` as soon as `n > 0`.  So the
hypothesis is not bookkeeping: without it §1 is false, and `wires_strided_stride_zero` below is the
counterexample.

★ The second control checks §1 is not silently about the CONTIGUOUS band: at stride 3 the list
`[1, 4, 7]` is not `List.range 3`, so nothing here could have been proved by reusing §9b. -/

section AntiVacuity

/-- CONTROL 1.  At stride `0` the band is EMPTY, so §1's conclusion fails for every `n > 0`. -/
theorem wires_strided_stride_zero (de : DefEnv) (F : Nat) (c : Ctx) (LO HI ST : SExpr)
    (hst : SExpr.evalF de F c ST = ((0 : Nat) : ℂ)) :
    Band.wires de F c (Band.strided Space.q LO HI ST) = [] := by
  have hs : toN (SExpr.evalF de F c ST) = 0 := valN_toN hst
  have hsp : ((Space.q == Space.c) = false) := by decide
  simp only [Band.wires, hs, hsp, Bool.false_eq_true, if_false]
  simp

example : ([] : List Nat) ≠ (List.range 2).map (fun j => 5 + 0 * j) := by decide

/-- CONTROL 2.  A stride-3 band is not a contiguous one — §9b could not have covered this. -/
example : (List.range 3).map (fun j => 1 + 3 * j) ≠ List.range 3 := by decide

end AntiVacuity

end FormalRV.QParamSpec.CorpusStridedBand
