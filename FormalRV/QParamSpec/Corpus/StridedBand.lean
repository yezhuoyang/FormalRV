/-
  FormalRV.QParamSpec.Corpus.StridedBand — **THE WRITER RAIL FOR `q[lo, hi : s)`.**

  `Corpus/Rail.lean` §9b gives `wires_range_zero` / `writerCells_range_mem` / `basisOf_range_eval`
  for the CONTIGUOUS band, and every measuring row in the corpus is built on them.  This file is
  their strided counterpart, and it exists because **eleven of the corpus's twenty-seven open rows
  state their `assumes`/`ensures` over a STRIDED band** and none of them can reach that rail:

      gidney2025  gApproxModexp  gOnePrime  gLoop2  gLoop2Step  gUnloop2  gUnloop2Step
      gLoop3      gLoop4         gLoop4Step gUnloop3  gidneyModAddBack

  `70_Gidney2025.prog` lays its registers out at stride three — read / target / carry per bit — so
  the value a row talks about lives on `target_idx k = 3k+1`, never on a contiguous run.

  ★★ **NOTHING BELOW `Band.wires` IS BAND-SPECIFIC.**  `writerCells` and `basisOf` are written
  against `b.wires de fuel c` and nothing else, so the contiguous lemmas are not a rail the strided
  case has to be bolted onto — they are one instantiation and this is another.  That is why this
  file is short: the general machinery was already there, only the wire LIST had never been
  evaluated for `.strided`.

  ⚠ **THE COUNT IS A CEILING, AND `q[1, 3*(bits+1)+1 : 3)` LANDS OFF THE ROUND NUMBER.**
  `Band.wires` gives `(hi - lo + s - 1) / s` wires.  At `lo = 1`, `hi = 3*(bits+1)+1`, `s = 3` that
  is `(3*(bits+1) + 2) / 3 = bits + 1` — the two left over are what make the ceiling necessary, and
  a reader who assumes `(hi - lo) / s` gets `bits + 1` here too but is wrong in general.  §1 states
  the count as a hypothesis so the caller must produce it, rather than baking in a division.

  ⚠ **STRIDE `0` IS A REAL ARM.**  `Band.wires` returns `[]` when the stride evaluates to zero, so
  every lemma here carries `0 < st`.  §V shows the arm is reachable and that dropping the
  hypothesis is not merely unproved but FALSE.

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
  have hl : toN (SExpr.evalF de F c LO) = lo := valN_toN hlo
  have hh : toN (SExpr.evalF de F c HI) = hi := valN_toN hhi
  have hs : toN (SExpr.evalF de F c ST) = st := valN_toN hst
  have hsp : ((Space.q == Space.c) = false) := by decide
  have hz : (st == 0) = false := by
    simp only [beq_eq_false_iff_ne]; omega
  simp only [Band.wires, hl, hh, hs, hsp, hz, Bool.false_eq_true, if_false, hn]
  simp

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
  have h : 3 * W + 1 - 1 + 3 - 1 = 3 * W + 2 := by omega
  rw [h]
  omega

theorem wires_targetBand (de : DefEnv) (F : Nat) (c : Ctx) (LO HI ST : SExpr) (W : Nat)
    (hlo : SExpr.evalF de F c LO = ((1 : Nat) : ℂ))
    (hhi : SExpr.evalF de F c HI = ((3 * W + 1 : Nat) : ℂ))
    (hst : SExpr.evalF de F c ST = ((3 : Nat) : ℂ)) :
    Band.wires de F c (Band.strided Space.q LO HI ST)
      = (List.range W).map (fun j => 1 + 3 * j) :=
  wires_strided_q de F c LO HI ST 1 (3 * W + 1) 3 W hlo hhi hst (by omega)
    (strideThree_count W)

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
