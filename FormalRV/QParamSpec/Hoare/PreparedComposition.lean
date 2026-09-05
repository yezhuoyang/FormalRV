import FormalRV.QParamSpec.SpecTripleMeasFrame
import FormalRV.QParamSpec.Basis.MxLCFold
import FormalRV.QParamSpec.CallFrameTwoWindow
import FormalRV.QParamSpec.SpecTripleConseq
import FormalRV.QParamSpec.SpecTripleLoop

/-!
# Compatibility helpers for prepared and measurement proofs

These existing frame, cell-loop, and measurement-ledger facts are retained from the retired
`HoareChain` module. Duplicate rule aliases and their identity pins have been removed.
Use `FormalRV.QParamSpec.Hoare` for canonical state-predicate composition; these helpers
support older prepared rows and the existing measurement ledger without changing semantics.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpec.CallFrame

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.Framework
open FormalRV.BQAlgo
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework.BaseCom (c_eval)

/-! ### ★★★★★★ **FRAME** — a disjoint rider survives a NON-trivial triple

`CellStep.ofFrame` is the `P = Q` corner of this.  Here the callee genuinely moves `L` to `M`
inside its window `W`, and every cell of `R` — which `W` does not name — is carried across
UNCHANGED.  That is the frame rule with a real triple in the premise, and it is what lets a
caller's `ensures` mention a band its callee's `ensures` is silent about.

★ Content: `hloc.2` (the FRAME half of `WindowLocal`; the congruence half is NOT used) says `π`
fixes every wire outside `W`, so a label meeting `L ++ R` is sent to a label meeting `M ++ R`;
`CellStep.ofMeet` turns that into the density statement.  No new density-matrix argument. -/
theorem CellStep.frameSep {dim : Nat} (C : BaseCom dim) (π : BasisFn → BasisFn)
    (hpair : IsPairChannel dim C π) (W : Nat → Prop) (hloc : WindowLocal W π)
    (L M R : List (Nat × Bool))
    (hLdim : ∀ p ∈ L, p.1 < dim) (hMdim : ∀ p ∈ M, p.1 < dim) (hRdim : ∀ p ∈ R, p.1 < dim)
    (hRout : ∀ p ∈ R, ¬ W p.1)
    (hmeet : ∀ f : BasisFn, (∀ p ∈ L, f p.1 = p.2) → ∀ p ∈ M, π f p.1 = p.2) :
    CellStep dim C (L ++ R) (M ++ R) := by
  refine CellStep.ofMeet C π hpair (L ++ R) (M ++ R) ?_ ?_ ?_
  · intro p hp
    rcases List.mem_append.mp hp with h | h
    · exact hLdim p h
    · exact hRdim p h
  · intro p hp
    rcases List.mem_append.mp hp with h | h
    · exact hMdim p h
    · exact hRdim p h
  · intro f hf
    rw [cellsInd_eq_one_iff] at hf ⊢
    intro p hp
    rcases List.mem_append.mp hp with h | h
    · exact hmeet f (fun q hq => hf q (List.mem_append.mpr (Or.inl hq))) p h
    · rw [hloc.2 f p.1 (hRout p h)]
      exact hf p (List.mem_append.mpr (Or.inr h))

/-! ### ★★★★★★ **THE LOOP RULE, DELIVERED AS A PARSED ROW.**

`CellStep.range` proves `{I 0} loop n {I n}` about a FOLD of cells.  A lane holds a `.prog` block
whose `assumes`/`ensures` are basis writers, and owes `specTriple`.  This is the one step between
them: give the indexed invariant `I`, pin its two ENDPOINTS to the parsed writers' cells, and the
row follows.

⚠⚠ THE TWO ENDPOINT EQUATIONS ARE THE WHOLE SOUNDNESS ARGUMENT.  `I cc 0 = cells(assumes)` and
`I cc n = cells(ensures)` are what make the invariant a statement about THIS block rather than
about some family the prover chose; without them a CONSTANT `I` would prove every row.  §V's
`loopInv_endpoints_are_load_bearing` exhibits exactly that constant family.

⚠ `I` is indexed by the `Ctx` as well as the trip, for `SpecTriple.loopChain`'s reason: the
conclusion lives under the block's `∀` prefix and is read in an EXTENDED context. -/
theorem specTriple_of_cellLoopInvariant {B : SpecBlock} {de : DefEnv} {fuel : Nat} {c : Ctx}
    {dim : Nat} {pre post : Assertion} {wpre wpost : Writer}
    (cell : Nat → BaseCom dim) (I : Ctx → Nat → List (Nat × Bool)) (n : Nat)
    (hA : B.assumes = some pre) (hK : pre.ket = .w wpre) (hB : isBasisWriter wpre = true)
    (hE : B.ensures = some post) (hK' : post.ket = .w wpost) (hB' : isBasisWriter wpost = true)
    (h : underBinders de fuel B.binders c (fun cc =>
      (∀ p ∈ writerCells de fuel cc wpre, p.1 < dim) ∧
      Consistent (writerCells de fuel cc wpre) ∧
      I cc 0 = writerCells de fuel cc wpre ∧
      I cc n = writerCells de fuel cc wpost ∧
      ∀ k, k < n → CellStep dim (cell k) (I cc k) (I cc (k + 1)))) :
    specTriple B de fuel c dim
      ((List.range n).foldl (fun acc k => Com.useq acc (cell k)) Com.cskip) := by
  refine specTriple_of_cellStep hA hK hB hE hK' hB' ?_
  refine underBinders_mp1 de fuel B.binders c _ _ ?_ h
  rintro cc ⟨hdim, hcons, h0, hn, hstep⟩
  refine ⟨hdim, hcons, ?_⟩
  rw [← h0, ← hn]
  exact CellStep.range cell (I cc) n hstep

end FormalRV.QParamSpec.CallFrame

namespace FormalRV.QParamSpec.MeasFrame

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.BasisMeasChain
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)

/-- Compose the existing measurement step over adjacent record bands.
Both framing and step hypotheses are required only for iterations that execute. -/
theorem MxStep.range {dim : Nat} (Bw base w : Nat) (cell : Nat → BaseCom dim)
    (Fc : Nat → BasisFn → BasisFn) (L : Nat → List (Nat × Bool))
    (hBw : Bw ≤ base) :
    ∀ n : Nat, (∀ k, k < n → Frames Bw (Fc k)) →
      (∀ k, k < n → MxStep dim (base + w * k) w (cell k) (Fc k) (L k) (L (k + 1))) →
      MxStep dim base (w * n)
        ((List.range n).foldl (fun acc k => Com.useq acc (cell k)) Com.cskip)
        (fun f => (List.range n).foldl (fun g k => Fc k g) f)
        (L 0) (L n)
  | 0, _, _ => ⟨fun _ _ => rfl, fun _ hf p hp => hf p hp⟩
  | n + 1, hF, h => by
      have hIH := MxStep.range Bw base w cell Fc L hBw n
        (fun k hk => hF k (Nat.lt_succ_of_lt hk))
        (fun k hk => h k (Nat.lt_succ_of_lt hk))
      have hlast := h n (Nat.lt_succ_self n)
      have hcirc : (List.range (n + 1)).foldl (fun acc k => Com.useq acc (cell k)) Com.cskip
          = Com.useq ((List.range n).foldl (fun acc k => Com.useq acc (cell k)) Com.cskip)
              (cell n) := by
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hact : (fun f => (List.range (n + 1)).foldl (fun g k => Fc k g) f)
          = (fun f => Fc n ((List.range n).foldl (fun g k => Fc k g) f)) := by
        funext f
        rw [List.range_succ, List.foldl_append]
        rfl
      rw [hcirc, hact]
      exact MxStep.seq Bw base (w * n) w (w * (n + 1))
        ((List.range n).foldl (fun acc k => Com.useq acc (cell k)) Com.cskip) (cell n)
        (fun f => (List.range n).foldl (fun g k => Fc k g) f) (Fc n)
        (L 0) (L n) (L (n + 1)) hBw (Nat.mul_succ w n).symm
        (BasisMxLCFold.Frames_foldMap Bw Fc n
          (fun k hk => hF k (Nat.lt_succ_of_lt hk)))
        (hF n (Nat.lt_succ_self n)) hIH hlast

end FormalRV.QParamSpec.MeasFrame

namespace FormalRV.QParamSpec.MeasFrame

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.BasisMeasChain
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)

/-- ★★★★★★ **THE MIXTURE LEDGER AT WIDTH `0` IS THE PURE STATEMENT.**  `bandMix dim base 0 g` is
`pureOf dim g` by `bandMix_zero`, and the cleanliness hypothesis `∀ i < 0, …` is vacuous, so
`MxLC dim base 0` says exactly "`C` permutes basis states by `F`".  Both `base` and the record
side conditions drop out — which is why a UNITARY callee can be carried on the measuring rail
without inventing a record band for it. -/
theorem MxLC_zero_iff_pure (dim base : Nat) (C : BaseCom dim) (F : BasisFn → BasisFn) :
    MxLC dim base 0 C F ↔ ∀ f : BasisFn, c_eval C (pureOf dim f) = pureOf dim (F f) := by
  constructor
  · intro h f
    exact h f (fun i hi => absurd hi (Nat.not_lt_zero i))
  · intro h f _
    exact h f

/-- ★★★★★ **EVERY PAIR CHANNEL IS A WIDTH-`0` MIXTURE LEDGER.**  `IsPairChannel` is the stronger
    statement (it fixes `C` on every coherence `|f⟩⟨g|`, not just the diagonal), so this direction
    is free — and there is NO converse: a measuring `C` has no pair action at all. -/
theorem MxLC_zero_of_isPairChannel (dim base : Nat) (C : BaseCom dim) (π : BasisFn → BasisFn)
    (h : IsPairChannel dim C π) : MxLC dim base 0 C π :=
  (MxLC_zero_iff_pure dim base C π).mpr (fun f => h.pure f)

/-- ★★★★★ **A UNITARY CALLEE, AS AN `MxStep`.**  The ledger half is width `0`; the cell half is
    the same meet statement `CellStep.ofMeet` consumes.  This is the bridge that lets a `for` whose
    trips are unitary be closed by `MxStep.range` alongside trips that measure. -/
theorem MxStep.ofPairMeet {dim : Nat} (base : Nat) (C : BaseCom dim) (π : BasisFn → BasisFn)
    (L M : List (Nat × Bool)) (hpair : IsPairChannel dim C π)
    (hmeet : ∀ f : BasisFn, (∀ p ∈ L, f p.1 = p.2) → ∀ p ∈ M, π f p.1 = p.2) :
    MxStep dim base 0 C π L M :=
  ⟨MxLC_zero_of_isPairChannel dim base C π hpair, hmeet⟩

end FormalRV.QParamSpec.MeasFrame


namespace FormalRV.QParamSpec.Hoare.PreparedChecks

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.MeasFrame
open FormalRV.QParamSpec.BasisMeasChain
open FormalRV.Framework
open FormalRV.BQAlgo
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework.BaseCom (c_eval)

/-- `X 0` is well typed at every width above wire `0`. -/
private theorem wtX (q dim : Nat) (h : q < dim) : Gate.WellTyped dim (Gate.X q) := h

/-! ### §V.1  FRAME -/

/-- ★★★★ **FRAME IS INHABITED AT A CELL THAT MOVES, WITH A RIDER THAT REALLY RIDES.**
`X 0` at `dim = 2`: the window is `{0}`, the triple `{q0 = 0} X0 {q0 = 1}` genuinely moves wire 0,
and wire 1 — which the window does not name — is carried across holding `1`.

⚠ THE POST IS NOT THE PRE, so `CellStep.ofFrame` cannot state this conclusion at all: its
conclusion is `CellStep dim C L L`.  That is what makes `frameSep` a generalisation and not a
restatement (`frameSep_post_differs_from_pre` below is the `≠`). -/
theorem frameSep_moves_and_carries_a_rider :
    CellStep 2 (gateCom 2 (Gate.X 0))
      ([((0 : Nat), false)] ++ [((1 : Nat), true)])
      ([((0 : Nat), true)] ++ [((1 : Nat), true)]) := by
  refine CellStep.frameSep (gateCom 2 (Gate.X 0)) (Gate.applyNat (Gate.X 0))
    (IsPairChannel.gateCom 2 (Gate.X 0) (wtX 0 2 (by omega)))
    (fun q => q = 0) (WindowLocal.ofGIn (fun q => q = 0) (Gate.X 0) rfl)
    [(0, false)] [(0, true)] [(1, true)] ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp; decide
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp; decide
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp; decide
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    intro hc
    exact absurd hc (by decide)
  · intro f hf p hp
    have h0 : f 0 = false := hf (0, false) (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    show Gate.applyNat (Gate.X 0) f 0 = true
    rw [Gate.applyNat_X, update_eq, h0]
    rfl

/-- ⚠ …and the conclusion really is out of `CellStep.ofFrame`'s reach. -/
theorem frameSep_post_differs_from_pre :
    ([((0 : Nat), false)] ++ [((1 : Nat), true)])
      ≠ ([((0 : Nat), true)] ++ [((1 : Nat), true)]) := by decide

/-- ⚠⚠⚠ **THE NEGATIVE CONTROL — `hRout` IS LOAD-BEARING.**  Drop it and take the rider INSIDE the
window: `X 1` at `dim = 2` with the rider `q1 = 0`.  Every other hypothesis of `frameSep` still
holds (with `L = M = []`, `R = [(1,false)]`, `W = {1}`), and the conclusion is FALSE — the gate
flips the very wire the rider claims to preserve.  So a use of the frame rule that dropped
`hRout` would be proving something false, which is what an anti-vacuity control has to exhibit. -/
theorem frameSep_hRout_is_load_bearing :
    ¬ CellStep 2 (gateCom 2 (Gate.X 1)) [((1 : Nat), false)] [((1 : Nat), false)] := by
  intro hstep
  have hdim : ∀ p ∈ [((1 : Nat), false)], p.1 < 2 := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp; decide
  have hpair : IsPairChannel 2 (gateCom 2 (Gate.X 1)) (Gate.applyNat (Gate.X 1)) :=
    IsPairChannel.gateCom 2 (Gate.X 1) (wtX 1 2 (by omega))
  have hmeet : ∀ p ∈ [((1 : Nat), false)], (fun _ => false : BasisFn) p.1 = p.2 := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp; rfl
  have hs := hstep (pureOf 2 (fun _ => false))
    (satCells_pure_of_meets 2 _ hdim (fun _ => false) hmeet)
  rw [hpair.pure] at hs
  have hout := meets_of_satCells_pure 2 _ hdim _ hs (1, false) (by simp)
  rw [Gate.applyNat_X, update_eq] at hout
  exact absurd hout (by decide)

/-! ### §V.2  LOOP -/

/-- the alternating invariant: wire `0` carries the trip's parity, and nothing else is named. -/
private def parityCells (k : Nat) : List (Nat × Bool) := [(0, decide (k % 2 = 1))]

private theorem parity_succ (k : Nat) :
    (decide ((k + 1) % 2 = 1)) = !(decide (k % 2 = 1)) := by
  have hk : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases hk with hk | hk
  · have h1 : (k + 1) % 2 = 1 := by omega
    simp [h1, hk]
  · have h1 : (k + 1) % 2 = 0 := by omega
    simp [h1, hk]

/-- ★★★★ **THE LOOP'S CELL HYPOTHESIS IS INHABITED, AT A CELL THAT MOVES.**  ∀ trip — nothing is
    instantiated at a numeral, so the control exercises the rule's own generality. -/
theorem loopInv_cellStep_is_inhabited (k : Nat) :
    CellStep 2 (gateCom 2 (Gate.X 0)) (parityCells k) (parityCells (k + 1)) := by
  refine CellStep.ofMeet (gateCom 2 (Gate.X 0)) (Gate.applyNat (Gate.X 0))
    (IsPairChannel.gateCom 2 (Gate.X 0) (wtX 0 2 (by omega)))
    (parityCells k) (parityCells (k + 1)) ?_ ?_ ?_
  · intro p hp
    simp only [parityCells, List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp; exact Nat.zero_lt_two
  · intro p hp
    simp only [parityCells, List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp; exact Nat.zero_lt_two
  · intro f hf
    rw [cellsInd_eq_one_iff] at hf ⊢
    have h0 : f 0 = decide (k % 2 = 1) := hf (0, decide (k % 2 = 1)) (by simp [parityCells])
    intro p hp
    simp only [parityCells, List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    show Gate.applyNat (Gate.X 0) f 0 = decide ((k + 1) % 2 = 1)
    rw [Gate.applyNat_X, update_eq, h0, parity_succ]

/-- ★★★★ **AND THE INVARIANT REALLY MOVES** — one trip changes it. -/
theorem loopInv_invariant_really_moves : parityCells 1 ≠ parityCells 0 := by decide

/-- a state lies in the EMPTY cell list unconditionally (`cellsProj [] = 1`). -/
theorem satCells_nil (dim : Nat) (ρ : DensityMat dim) : satCells dim [] ρ := by
  unfold satCells cellsProj
  simp

/-- ⚠⚠⚠ **THE NEGATIVE CONTROL — THE ENDPOINT EQUATIONS CARRY ALL THE CONTENT.**

`CellStep dim C [] []` holds for EVERY circuit at EVERY width, so the CONSTANT empty invariant
satisfies the loop rule's step hypothesis vacuously.  A loop row proved with an invariant that is
not pinned to the parsed `assumes`/`ensures` therefore says NOTHING — which is exactly why
`specTriple_of_cellLoopInvariant` takes `I cc 0 = writerCells … wpre` and
`I cc n = writerCells … wpost` as hypotheses rather than letting the prover choose `I` freely. -/
theorem loopInv_endpoints_are_load_bearing (dim : Nat) (C : BaseCom dim) :
    CellStep dim C [] [] :=
  fun ρ _ => satCells_nil dim (c_eval C ρ)

/-! ### §V.3  THE MEASURING LOOP -/

/-- `X 0` is blind at and above wire `1`: it neither reads nor writes there. -/
private theorem framesX0 : Frames 1 (Gate.applyNat (Gate.X 0)) := by
  intro g s b hs
  show update (update g s b) 0 (!(update g s b) 0) = update (update g 0 (!g 0)) s b
  rw [update_neq g s 0 b (by omega)]
  exact update_comm g s 0 b (!g 0) (by omega)

/-- ★★★★★ **`MxStep.range`'s CELL HYPOTHESIS IS INHABITED — AND BY A UNITARY CALLEE.**

At record width `w = 0` the ledger half is `MxLC_zero_of_isPairChannel` and the cell half is the
same meet the `CellStep` control uses, so the moving `X 0` family satisfies `MxStep.range`'s
hypothesis at every trip and every band base.  ⇒ two things at once: the measuring loop rule is
usable, and §D's claim that a unitary callee rides the measuring rail with the record side
conditions vacuous is exhibited, not merely stated. -/
theorem mxRange_hypothesis_is_inhabited (base k : Nat) :
    MxStep 2 (base + 0 * k) 0 (gateCom 2 (Gate.X 0)) (Gate.applyNat (Gate.X 0))
      (parityCells k) (parityCells (k + 1)) := by
  refine MxStep.ofPairMeet (base + 0 * k) (gateCom 2 (Gate.X 0)) (Gate.applyNat (Gate.X 0))
    (parityCells k) (parityCells (k + 1))
    (IsPairChannel.gateCom 2 (Gate.X 0) (wtX 0 2 (by omega))) ?_
  intro f hf p hp
  have h0 : f 0 = decide (k % 2 = 1) := hf (0, decide (k % 2 = 1)) (by simp [parityCells])
  simp only [parityCells, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst hp
  show Gate.applyNat (Gate.X 0) f 0 = decide ((k + 1) % 2 = 1)
  rw [Gate.applyNat_X, update_eq, h0, parity_succ]

/-- ★★★★★ **AND THE MEASURING LOOP RULE FIRES ON IT, AT A SYMBOLIC TRIP COUNT.**  Nothing is
    unrolled: `n` is universally quantified, and the conclusion is the fold's own row. -/
theorem mxRange_fires_at_a_moving_cell (base n : Nat) (hbase : 1 ≤ base) :
    MxStep 2 base (0 * n)
      ((List.range n).foldl (fun acc _ => Com.useq acc (gateCom 2 (Gate.X 0))) Com.cskip)
      (fun f => (List.range n).foldl (fun g _ => Gate.applyNat (Gate.X 0) g) f)
      (parityCells 0) (parityCells n) :=
  MxStep.range 1 base 0 (fun _ => gateCom 2 (Gate.X 0)) (fun _ => Gate.applyNat (Gate.X 0))
    parityCells hbase n (fun _ _ => framesX0)
    (fun k _ => mxRange_hypothesis_is_inhabited base k)

end FormalRV.QParamSpec.Hoare.PreparedChecks

#verify_clean FormalRV.QParamSpec.CallFrame.CellStep.frameSep
#verify_clean FormalRV.QParamSpec.CallFrame.specTriple_of_cellLoopInvariant
#verify_clean FormalRV.QParamSpec.BasisMxLCFold.Frames_foldMap
#verify_clean FormalRV.QParamSpec.MeasFrame.MxStep.range
#verify_clean FormalRV.QParamSpec.MeasFrame.MxLC_zero_iff_pure
#verify_clean FormalRV.QParamSpec.MeasFrame.MxLC_zero_of_isPairChannel
#verify_clean FormalRV.QParamSpec.MeasFrame.MxStep.ofPairMeet
#verify_clean FormalRV.QParamSpec.Hoare.PreparedChecks.frameSep_moves_and_carries_a_rider
#verify_clean FormalRV.QParamSpec.Hoare.PreparedChecks.frameSep_post_differs_from_pre
#verify_clean FormalRV.QParamSpec.Hoare.PreparedChecks.frameSep_hRout_is_load_bearing
#verify_clean FormalRV.QParamSpec.Hoare.PreparedChecks.loopInv_cellStep_is_inhabited
#verify_clean FormalRV.QParamSpec.Hoare.PreparedChecks.loopInv_invariant_really_moves
#verify_clean FormalRV.QParamSpec.Hoare.PreparedChecks.satCells_nil
#verify_clean FormalRV.QParamSpec.Hoare.PreparedChecks.loopInv_endpoints_are_load_bearing
#verify_clean FormalRV.QParamSpec.Hoare.PreparedChecks.mxRange_hypothesis_is_inhabited
#verify_clean FormalRV.QParamSpec.Hoare.PreparedChecks.mxRange_fires_at_a_moving_cell
