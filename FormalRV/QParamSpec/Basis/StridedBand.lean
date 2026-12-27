import FormalRV.QParamSpec.Basis.Rail

/-!
# Writer cells over strided bands

This module adds the writer-cell layer over the strided bands of `Rail`: the wire list of a strided
`q`-band (`wires_strided_q`), which wire and bit a strided ket cell carries (`writerCells_strided_mem`),
and the basis state it prepares (`basisOf_strided_q`). It names the stride-3 target register
(`wires_targetBand`), treats the same band in `c`-space with its record base (`wires_strided_c`), and
shows that a band of stride zero has no wires (`wires_strided_stride_zero`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 4000

namespace FormalRV.QParamSpec.BasisStridedBand

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail

/-! ## §1 The wire list of a strided `q`-band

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
  rw [FormalRV.QParamSpec.BasisRail.wires_strided_q de F c LO HI ST lo hi st hlo hhi hst hst0,
      hn]
  rfl

/-! ## §2 One cell of a strided ket

The mirror of `writerCells_range_mem`.  A row consumes this to learn, of an arbitrary cell the
writer produced, which wire it is and which bit it carries — the strided case differs only in that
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

/-! ## §3 And the basis state it prepares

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

/-! ## §4 The stride-3 target register, named

`Gidney2025.prog` writes `q[base+1, base+3*W+1 : 3)` wherever it means "the target register".
This is that band's wire list, with the ceiling discharged once so no row repeats the `omega`. -/

theorem strideThree_count (W : Nat) : (3 * W + 1 - 1 + 3 - 1) / 3 = W := by
  have h : 3 * W + 1 - 1 + 3 - 1 = 3 * W + 3 - 1 := by omega
  rw [h]
  exact FormalRV.QParamSpec.BasisRail.stride_cells W 3 (by omega)

theorem wires_targetBand (de : DefEnv) (F : Nat) (c : Ctx) (LO HI ST : SExpr) (W : Nat)
    (hlo : SExpr.evalF de F c LO = ((1 : Nat) : ℂ))
    (hhi : SExpr.evalF de F c HI = ((3 * W + 1 : Nat) : ℂ))
    (hst : SExpr.evalF de F c ST = ((3 : Nat) : ℂ)) :
    Band.wires de F c (Band.strided Space.q LO HI ST)
      = (List.range W).map (fun j => 1 + 3 * j) :=
  wires_strided_q de F c LO HI ST 1 (3 * W + 1) 3 W hlo hhi hst (by omega)
    (strideThree_count W)

/-! ## §5 The same band in `c`-space — and the `recBase` it carries

`Band.wires` prepends `c.recBase` to a `Space.c` band, and nothing on the circuit side does:
`Circ.toBaseCom`'s `.measure` and `.cif` arms read the record index unshifted (`GateLangLower.lean`
says so in its own comment — *"the record index is **not** shifted by `off`"*).  So a row whose
gadget reads `c[e]` has to pin `recBase = 0`, or the assertion and the circuit are talking about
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
  simp only [Band.wires, valN_toN hlo, valN_toN hhi, valN_toN hst, hsp, ite_true, hrec,
    hst0', Bool.false_eq_true, ite_false, hn, Nat.zero_add]
  simp [strideWires]

/-! ## §V Anti-vacuity — the stride-zero arm is reachable, and dropping `0 < st` is false

`Band.wires` has an explicit `if st == 0 then []` arm, so a strided band whose stride evaluates
to zero has no wires at all.  §1's conclusion at `st = 0` would say the wire list is
`(List.range n).map (fun _ => lo)` — a nonempty list of copies of `lo` as soon as `n > 0`.  So the
hypothesis is not bookkeeping: without it §1 is false, and `wires_strided_stride_zero` below is the
counterexample.

The second control checks §1 is not silently about the contiguous band: at stride 3 the list
`[1, 4, 7]` is not `List.range 3`, so nothing here could have been proved by reusing §9b. -/

section AntiVacuity

/-- Control 1.  At stride `0` the band is empty, so §1's conclusion fails for every `n > 0`. -/
theorem wires_strided_stride_zero (de : DefEnv) (F : Nat) (c : Ctx) (LO HI ST : SExpr)
    (hst : SExpr.evalF de F c ST = ((0 : Nat) : ℂ)) :
    Band.wires de F c (Band.strided Space.q LO HI ST) = [] := by
  have hs : toN (SExpr.evalF de F c ST) = 0 := valN_toN hst
  have hsp : ((Space.q == Space.c) = false) := by decide
  simp only [Band.wires, hs, hsp, Bool.false_eq_true, ite_false]
  simp

example : ([] : List Nat) ≠ (List.range 2).map (fun j => 5 + 0 * j) := by decide

/-- Control 2.  A stride-3 band is not a contiguous one — §9b could not have covered this. -/
example : (List.range 3).map (fun j => 1 + 3 * j) ≠ List.range 3 := by decide

end AntiVacuity

end FormalRV.QParamSpec.BasisStridedBand
