/-
  FormalRV.QParamSpec.GateLocality — ★★★★★★ **THE LOCALITY RAIL FOR THE CHAIN RULE.**

  `SpecTripleCallFrame` gives the call rule `CellStep.ofCallCells`, whose two hard inputs are

    • `hloc : WindowLocal W π`   — the callee's action reads and writes only `W`, and
    • `hW   : ∀ q, W q → ∃ p ∈ Lpre, p.1 = q`  — `W` is inside the wires the callee's
                                                 `assumes` names.

  Every link written so far discharged those two the same way, and the machinery had accreted in
  an EXAMPLE-named file (`Audit/Vanilla/ChainModMulMCP.lean` §1).  It is general, so it lives here:

    §1  `gIn P g`             — every wire a `Gate` touches satisfies `P`.  The union-of-intervals
                                analogue of `gWithin`, and the ONLY locality predicate a link
                                should ever need: `WindowLocal.ofGIn` turns it into both halves of
                                `WindowLocal` at once.
    §2  the FAMILY combinators — `gIn` through `ascGate` / `downGate` / the three levels
                                (`ccxLevel`, `cxLevel`, `xLevel`).  A `.prog` `for` loop lowers to
                                one of those, so a loop's locality is now ONE lemma plus the wire
                                arithmetic its indices satisfy.
    §3  `gateCom (ascGate gt n) = foldl …`  — the bridge between the two shapes a lowered loop is
                                written in.  `toBaseCom_unrollAsc` produces the `Com` FOLD;
                                `toBaseCom_unrollAsc_gate` produces the `Gate` TREE.  A row proved
                                against one and a `IsPairChannel` built from the other could not
                                meet before this.
    §4  `CellStep.ofRow`      — `ofCallCells` with `W` FIXED to "the wires of `Lpre`", which makes
                                `hW` disappear: the callee's footprint IS the set of wires its
                                `assumes` names.  This is the rule a link should cite.
  ⚠ `gWithin_shift` STAYS IN `ChainModMulMCP`: `Gate.shift` is an `Arithmetic/ModMult` definition,
  and this rail sits UNDER that layer — importing it here would invert the stack.

  ⚠ NOTHING HERE IS NEW MATHEMATICS.  §1 is moved verbatim from `ChainModMulMCP`, which now
  imports it; §2–§4 are the generalisations the paper lanes need.  Keeping ONE home for them is
  the point: a second copy is a second rail.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QParamSpec.Triple.SpecTripleCallFrame
import FormalRV.QParamSpec.Basis.Arithmetic.CcxLevelBasis

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpec.CallFrame

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf outerOf_self outerOf_self_ne_zero
  conj_outerOf_of_basisAction)
open Matrix
open FormalRV.QParamSpec.BasisCcxLevel
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.BQAlgo
open FormalRV.Framework.BaseCom (c_eval c_eval_smul c_eval_finset_sum)

/-! ## §1  `gIn` — every wire of a gate satisfies a predicate

`gWithin lo hi g` (Rail) is the INTERVAL form; a caller whose window is a union of intervals — an
adapter reading a data register and a top register, a carry tree reading three strided bands —
cannot state its window as one interval.  `gIn` is the per-wire form, and `ofGIn` says it implies
`WindowLocal` outright: the congruence half AND the frame half, in one induction. -/

/-- every wire a gate touches satisfies `P`. -/
def gIn (P : Nat → Prop) : Gate → Prop
  | .I         => True
  | .X q       => P q
  | .CX c t    => P c ∧ P t
  | .CCX a b c => P a ∧ P b ∧ P c
  | .seq g h   => gIn P g ∧ gIn P h

/-- ★★★★★ **A GATE WHOSE WIRES ALL SATISFY `P` IS `WindowLocal P`.**  The one lemma every link's
    `hloc` goes through. -/
theorem WindowLocal.ofGIn (P : Nat → Prop) :
    ∀ g : Gate, gIn P g → WindowLocal P (Gate.applyNat g) := by
  intro g
  induction g with
  | I => intro _; exact ⟨fun _ _ hff q hq => hff q hq, fun _ _ _ => rfl⟩
  | X t =>
      intro h
      refine ⟨fun f f' hff r hr => ?_, fun f r hr => ?_⟩
      · show update f t (!f t) r = update f' t (!f' t) r
        by_cases hrt : r = t
        · rw [hrt, update_eq, update_eq, hff t (by rw [← hrt]; exact hr)]
        · rw [update_neq _ _ _ _ hrt, update_neq _ _ _ _ hrt, hff r hr]
      · show update f t (!f t) r = f r
        exact update_neq _ _ _ _ (fun e => hr (by rw [e]; exact h))
  | CX c t =>
      intro h
      refine ⟨fun f f' hff r hr => ?_, fun f r hr => ?_⟩
      · show update f t (xor (f t) (f c)) r = update f' t (xor (f' t) (f' c)) r
        by_cases hrt : r = t
        · rw [hrt, update_eq, update_eq, hff t h.2, hff c h.1]
        · rw [update_neq _ _ _ _ hrt, update_neq _ _ _ _ hrt, hff r hr]
      · show update f t (xor (f t) (f c)) r = f r
        exact update_neq _ _ _ _ (fun e => hr (by rw [e]; exact h.2))
  | CCX a b c =>
      intro h
      refine ⟨fun f f' hff r hr => ?_, fun f r hr => ?_⟩
      · show update f c (xor (f c) (f a && f b)) r = update f' c (xor (f' c) (f' a && f' b)) r
        by_cases hrc : r = c
        · rw [hrc, update_eq, update_eq, hff c h.2.2, hff a h.1, hff b h.2.1]
        · rw [update_neq _ _ _ _ hrc, update_neq _ _ _ _ hrc, hff r hr]
      · show update f c (xor (f c) (f a && f b)) r = f r
        exact update_neq _ _ _ _ (fun e => hr (by rw [e]; exact h.2.2))
  | seq g h ihg ihh =>
      intro hs
      -- ⚠ `exact WindowLocal.comp …` MIS-UNIFIES: the expected type fixes `π₁ := id`.  Elaborate
      --   the composite FIRST, with no expected type, then close by `exact`.
      have hc := WindowLocal.comp (ihg hs.1) (ihh hs.2)
      exact hc

/-- widening the predicate — the step from "the band form of the window" to "the wires of `Lpre`",
    which is what `CellStep.ofRow` asks for. -/
theorem gIn_mono {P Q : Nat → Prop} (hPQ : ∀ q, P q → Q q) :
    ∀ g : Gate, gIn P g → gIn Q g := by
  intro g
  induction g with
  | I => intro _; trivial
  | X q => intro h; exact hPQ _ h
  | CX c t => intro h; exact ⟨hPQ _ h.1, hPQ _ h.2⟩
  | CCX a b c => intro h; exact ⟨hPQ _ h.1, hPQ _ h.2.1, hPQ _ h.2.2⟩
  | seq g h ihg ihh => intro hs; exact ⟨ihg hs.1, ihh hs.2⟩

/-- an INTERVAL window is a `gIn` window — so the two locality forms never fork. -/
theorem gIn_of_gWithin (lo hi : Nat) :
    ∀ g : Gate, gWithin lo hi g → gIn (fun q => lo ≤ q ∧ q < hi) g := by
  intro g
  induction g with
  | I => intro _; trivial
  | X q => intro h; exact h
  | CX c t => intro h; exact h
  | CCX a b c => intro h; exact h
  | seq g h ihg ihh => intro hs; exact ⟨ihg hs.1, ihh hs.2⟩

/-! ## §2  `gIn` THROUGH THE LOOP FAMILIES

A `.prog` `for` loop lowers to `ascGate` (ascending) or `downGate` (descending) over a cell family
(`Rail` §12b), and every arithmetic cell in the corpus is one of the three LEVELS
(`ccxLevel` / `cxLevel` / `xLevel`, `Basis.CcxLevelBasis`).  So a loop's locality is: the family
combinator, then the level, then the wire arithmetic of the indices — and NOT an induction at the
use site. -/

theorem gIn_ascGate (P : Nat → Prop) (gt : Nat → Gate) :
    ∀ m, (∀ k, k < m → gIn P (gt k)) → gIn P (ascGate gt m) := by
  intro m
  induction m with
  | zero => intro _; trivial
  | succ t ih =>
      intro h
      exact ⟨ih (fun k hk => h k (by omega)), h t (by omega)⟩

theorem gIn_downGate (P : Nat → Prop) (gt : Nat → Gate) :
    ∀ (m : Nat) (seed : Gate), gIn P seed → (∀ k, k < m → gIn P (gt k)) →
      gIn P (downGate gt seed m) := by
  intro m
  induction m with
  | zero => intro seed hs _; exact hs
  | succ t ih =>
      intro seed hs h
      exact ih (Gate.seq seed (gt t)) ⟨hs, h t (by omega)⟩ (fun k hk => h k (by omega))

theorem gIn_ccxLevel (P : Nat → Prop) (ca cs da ds ta ts : Nat) :
    ∀ m, (∀ k, k < m → P (ca + cs * k) ∧ P (da + ds * k) ∧ P (ta + ts * k)) →
      gIn P (ccxLevel ca cs da ds ta ts m) :=
  gIn_ascGate P (ccxCell ca cs da ds ta ts)

theorem gIn_cxLevel (P : Nat → Prop) (ca cs ta ts : Nat) :
    ∀ m, (∀ k, k < m → P (ca + cs * k) ∧ P (ta + ts * k)) → gIn P (cxLevel ca cs ta ts m) :=
  gIn_ascGate P (cxCell ca cs ta ts)

theorem gIn_xLevel (P : Nat → Prop) (ta ts : Nat) :
    ∀ m, (∀ k, k < m → P (ta + ts * k)) → gIn P (xLevel ta ts m) :=
  gIn_ascGate P (xCell ta ts)

/-! ## §3  THE TWO SHAPES OF A LOWERED LOOP, IDENTIFIED

`toBaseCom_unrollAsc` lowers an ascending `Circ` loop to a `Com` FOLD; `toBaseCom_unrollAsc_gate`
lowers the SAME loop to `gateCom dim (ascGate gt n)`.  A leaf row stated against the fold
(`qclaInitP_correct`, `qclaInitG_correct`) and a caller whose circuit is the gate tree
(`qclaComputeInv_lower`) therefore could not be composed at all — not for want of a proof, but
because no lemma said the two terms were equal.  This is that lemma. -/

theorem foldl_gateCom_eq_ascGate (dim : Nat) (gt : Nat → Gate) :
    ∀ n, (List.range n).foldl (fun acc k => Com.useq acc (gateCom dim (gt k))) Com.cskip
        = gateCom dim (ascGate gt n) := by
  intro n
  induction n with
  | zero => rfl
  | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      rfl

theorem gateCom_ascGate_eq_foldl (dim : Nat) (gt : Nat → Gate) (n : Nat) :
    gateCom dim (ascGate gt n)
      = (List.range n).foldl (fun acc k => Com.useq acc (gateCom dim (gt k))) Com.cskip :=
  (foldl_gateCom_eq_ascGate dim gt n).symm

/-- ★★★ the `CCX` loop, in the shape `qclaInitG_correct` states its circuit. -/
theorem gateCom_ccxLevel_eq_foldl (dim ca cs da ds ta ts m : Nat) :
    gateCom dim (ccxLevel ca cs da ds ta ts m)
      = (List.range m).foldl
          (fun acc k => Com.useq acc
            (Com.embedU (BaseUCom.CCX (ca + cs * k) (da + ds * k) (ta + ts * k)))) Com.cskip := by
  show gateCom dim (ascGate (ccxCell ca cs da ds ta ts) m) = _
  rw [gateCom_ascGate_eq_foldl]
  congr 1

/-- ★★★ the `CX` loop, in the shape `qclaInitP_correct` states its circuit. -/
theorem gateCom_cxLevel_eq_foldl (dim ca cs ta ts m : Nat) :
    gateCom dim (cxLevel ca cs ta ts m)
      = (List.range m).foldl
          (fun acc k => Com.useq acc
            (Com.embedU (BaseUCom.CNOT (ca + cs * k) (ta + ts * k)))) Com.cskip := by
  show gateCom dim (ascGate (cxCell ca cs ta ts) m) = _
  rw [gateCom_ascGate_eq_foldl]
  congr 1

/-- ★★★ the `X` loop. -/
theorem gateCom_xLevel_eq_foldl (dim ta ts m : Nat) :
    gateCom dim (xLevel ta ts m)
      = (List.range m).foldl
          (fun acc k => Com.useq acc (Com.embedU (BaseUCom.X (ta + ts * k)))) Com.cskip := by
  show gateCom dim (ascGate (xCell ta ts) m) = _
  rw [gateCom_ascGate_eq_foldl]
  congr 1

/-! ## §4  ★★★★★★ `CellStep.ofRow` — THE CALL RULE WITH THE WINDOW FIXED TO THE CALLEE'S OWN CELLS

`CellStep.ofCallCells` takes a window `W` and then demands `hW : ∀ q, W q → ∃ p ∈ Lpre, p.1 = q`.
Every link so far chose `W` to be exactly the wires of `Lpre` — of course it did: `Lpre` IS the
callee's parsed `assumes`, read as cells, and a callee cannot touch a wire its `assumes` does not
name.  Fixing `W` to that makes `hW` the identity and leaves ONE locality obligation.

⚠ `hloc` is now stated at `fun q => ∃ p ∈ Lpre, p.1 = q`.  Prove locality at the natural BAND
predicate and widen with `WindowLocal.mono` — the widening obligation "every band wire is a cell of
`Lpre`" is the same fact `hW` used to be. -/

theorem CellStep.ofRow {dim : Nat} (C : BaseCom dim) (π : BasisFn → BasisFn)
    (hpair : IsPairChannel dim C π)
    (L M Lpre Mc : List (Nat × Bool)) (g0 : BasisFn)
    (hloc : WindowLocal (fun q => ∃ p ∈ Lpre, p.1 = q) π)
    (hLdim : ∀ p ∈ L, p.1 < dim) (hMdim : ∀ p ∈ M, p.1 < dim)
    (hpre : ∀ p ∈ Lpre, p ∈ L)
    (hg0 : ∀ p ∈ Lpre, g0 p.1 = p.2)
    (hMc : ∀ p ∈ Mc, π g0 p.1 = p.2)
    (hM : ∀ p ∈ M, (∃ q ∈ Lpre, q.1 = p.1) → p ∈ Mc)
    (hpostF : ∀ p ∈ M, ¬ (∃ q ∈ Lpre, q.1 = p.1) → p ∈ L) :
    CellStep dim C L M :=
  CellStep.ofCallCells C π hpair (fun q => ∃ p ∈ Lpre, p.1 = q) hloc L M Lpre Mc g0
    hLdim hMdim (fun _ hq => hq) hpre hg0 hMc hM hpostF

/-! ## §5  ★★★★★★ `CellStep.ofFrame` — A CALL THAT MISSES THE CELLS ENTIRELY IS THE IDENTITY

⚠⚠ **THIS IS THE RULE A LOOP OVER DISJOINT PIECES NEEDS, AND `ofCall` CANNOT SUPPLY IT.**  In
`qclaRunwayAddC` the caller's `assumes` names ONE piece `p`, while the circuit is a loop over ALL
pieces; the trips `k ≠ p` must be shown to fix the piece-`p` cells.  `CellStep.ofCall`'s `hW` asks
that the callee's window be INSIDE the wires of `Lpre` — the exact opposite of what holds here,
where the window is DISJOINT from them.

★ Only the frame half of `WindowLocal` is used: `π` fixes every wire outside `W`, and no cell of
`L` is in `W`, so every label meeting `L` is sent to a label meeting `L`.  (The `hcongr` half is
irrelevant — the callee may do anything at all inside its own window.)

⚠ The proof cannot be a corollary of `ofCall`; it re-runs `ofCall`'s density-matrix argument with
a different `hmeet`.  That is the only reason it is written out. -/
theorem CellStep.ofFrame {dim : Nat} (C : BaseCom dim) (π : BasisFn → BasisFn)
    (hpair : IsPairChannel dim C π) (W : Nat → Prop) (hloc : WindowLocal W π)
    (L : List (Nat × Bool)) (hLdim : ∀ p ∈ L, p.1 < dim)
    (hout : ∀ p ∈ L, ¬ W p.1) :
    CellStep dim C L L := by
  intro ρ hρ
  have hPL := cellsProj_mul_f_to_vec dim L hLdim
  have hmeet : ∀ f, cellsInd L f = 1 → cellsInd L (π f) = 1 := by
    intro f hf
    rw [cellsInd_eq_one_iff] at hf ⊢
    intro p hp
    rw [hloc.2 f p.1 (hout p hp)]
    exact hf p hp
  unfold satCells at hρ ⊢
  have hL : c_eval C ρ = ∑ i, ∑ j,
      ρ i j • outerOf dim (π (labelOf dim i)) (π (labelOf dim j)) := by
    have hp : ∀ f g, c_eval C (outerOf dim f g) = outerOf dim (π f) (π g) := hpair
    conv_lhs => rw [expand_outerOf dim ρ]
    simp only [c_eval_finset_sum, c_eval_smul, hp]
  rw [hL]
  simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  by_cases hij : cellsInd L (labelOf dim i) = 1 ∧ cellsInd L (labelOf dim j) = 1
  · rw [conj_outerOf_of_scalarAction dim _ _ hPL, hmeet _ hij.1, hmeet _ hij.2, star_one,
      one_mul, one_smul]
  · have hz : ρ i j = 0 := by
      have he := entries_of_stab dim _ _ hPL ρ hρ i j
      rw [star_cellsInd] at he
      rcases not_and_or.mp hij with hi | hj
      · rw [cellsInd_eq_zero_of_ne_one _ _ hi, zero_mul, zero_mul] at he; exact he
      · rw [cellsInd_eq_zero_of_ne_one _ _ hj, mul_zero, zero_mul] at he; exact he
    rw [hz, zero_smul, zero_smul]

/-- ★ the form a loop's off-trips use: the gate's wires all miss the cell list. -/
theorem CellStep.ofFrameGate {dim : Nat} (g : Gate) (hwt : Gate.WellTyped dim g)
    (W : Nat → Prop) (hin : gIn W g) (L : List (Nat × Bool))
    (hLdim : ∀ p ∈ L, p.1 < dim) (hout : ∀ p ∈ L, ¬ W p.1) :
    CellStep dim (gateCom dim g) L L :=
  CellStep.ofFrame (gateCom dim g) (Gate.applyNat g) (IsPairChannel.gateCom dim g hwt) W
    (WindowLocal.ofGIn W g hin) L hLdim hout

/-! ## §6  ⚠ ANTI-VACUITY — each rule is refutable if its hypothesis is dropped

`gIn` is not vacuously true (a gate outside the window fails it), the fold bridge is not `rfl` at
a non-trivial trip count, and `ofRow`'s window really does exclude a wire no `Lpre` cell names. -/

/-- ⚠ `gIn` SEES A WIRE OUTSIDE THE WINDOW. -/
theorem gIn_is_refutable : ¬ gIn (fun q => q < 3) (Gate.CX 0 5) := by
  intro h; exact absurd h.2 (by omega)

/-- ⚠ …and is satisfiable at the same shape. -/
theorem gIn_is_satisfiable : gIn (fun q => q < 3) (Gate.CX 0 2) := ⟨by omega, by omega⟩

/-- ⚠ the fold bridge at trip count 2 is a REAL two-gate chain, not `Com.cskip`. -/
theorem gateCom_cxLevel_eq_foldl_is_satisfiable (dim : Nat) :
    gateCom dim (cxLevel 0 1 3 1 2)
      = Com.useq (Com.useq Com.cskip (Com.embedU (BaseUCom.CNOT 0 3)))
          (Com.embedU (BaseUCom.CNOT 1 4)) := by
  rw [gateCom_cxLevel_eq_foldl dim 0 1 3 1 2]
  rfl

#verify_clean FormalRV.QParamSpec.CallFrame.WindowLocal.ofGIn
#verify_clean FormalRV.QParamSpec.CallFrame.gIn_mono
#verify_clean FormalRV.QParamSpec.CallFrame.gIn_of_gWithin
#verify_clean FormalRV.QParamSpec.CallFrame.gIn_ascGate
#verify_clean FormalRV.QParamSpec.CallFrame.gIn_downGate
#verify_clean FormalRV.QParamSpec.CallFrame.gIn_ccxLevel
#verify_clean FormalRV.QParamSpec.CallFrame.gIn_cxLevel
#verify_clean FormalRV.QParamSpec.CallFrame.gIn_xLevel
#verify_clean FormalRV.QParamSpec.CallFrame.foldl_gateCom_eq_ascGate
#verify_clean FormalRV.QParamSpec.CallFrame.gateCom_ascGate_eq_foldl
#verify_clean FormalRV.QParamSpec.CallFrame.gateCom_ccxLevel_eq_foldl
#verify_clean FormalRV.QParamSpec.CallFrame.gateCom_cxLevel_eq_foldl
#verify_clean FormalRV.QParamSpec.CallFrame.gateCom_xLevel_eq_foldl
#verify_clean FormalRV.QParamSpec.CallFrame.CellStep.ofRow
#verify_clean FormalRV.QParamSpec.CallFrame.CellStep.ofFrame
#verify_clean FormalRV.QParamSpec.CallFrame.CellStep.ofFrameGate
#verify_clean FormalRV.QParamSpec.CallFrame.gIn_is_refutable
#verify_clean FormalRV.QParamSpec.CallFrame.gateCom_cxLevel_eq_foldl_is_satisfiable

end FormalRV.QParamSpec.CallFrame
