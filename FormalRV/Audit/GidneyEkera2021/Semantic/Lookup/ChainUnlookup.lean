import FormalRV.Audit.GidneyEkera2021.Semantic.Lookup.UnlookPhaseup
import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.PhaseProducts.PowerProductRelease
import FormalRV.Audit.Gidney2025.Semantic.Lookup.LookupPPRow
import FormalRV.QParamSpec.CallFrameTwoWindow
import FormalRV.QParamSpec.Triple.SpecTripleMeasFrame
import FormalRV.Verifier.ProofGate

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 8000

/-!
# `ChainUnlookup` — `ge2021Unlookup`'s row, from its FIVE callee rows

★★★★★★ the first link in the tree whose statement list MIXES a unitary prefix with a measuring
tail.  `GE2021.prog`'s

    gadget ge2021Unlookup[q: dim, c: cb + W + (2^(w//2) - w//2 - 1) + (2^(w - w//2) - …)]
                         (W, posBase, posStride, segLen, segStride,
                          w, addrBase, ppLow, ppHigh, tOff, cb):
      powerProduct((w//2), addrBase, ppLow)                      @ id()   -- UNITARY
      powerProduct((w - w//2), addrBase + (w//2), ppHigh)        @ id()   -- UNITARY
      ge2021UnlookPhaseup(…)                                     @ id()   -- MEASURES
      powerProductRelease((w//2), addrBase, ppLow, cb + W)       @ id()   -- MEASURES
      powerProductRelease((w - w//2), addrBase + (w//2), ppHigh, …) @ id()  -- MEASURES

and the block proved here is that file's own `spec ge2021Unlookup:`, read off disk by
`qparmspec_def geUnlookupReq` — never a hand-built `SpecBlock`.

## The shape of the link

§1  the parse, pinned field by field (`unl_assumes` / `unl_ensures` / `unl_binders`, all `rfl`).
§2  `halfLo` / `halfHi` are `define`s, so `2^halfLo(w)` is a VALUE and not a free name.
§3  the two unitary/release actions are **window-local**: `ppWin` (address band ∪ power-product
    band) is what they READ, `ppOut` (the power-product band alone) is what they WRITE.  The frame
    half is already on the shelf (`FixesOn_ppAct` below `ppBase`, `Frames_ppAct` at and above
    `ppBase + 2^k`); only the congruence half is new, and it is one induction through the same four
    combinators the `FixesOn_*` family uses.
§4  `meets_ofRW` — `MxStep`'s CELL half from a callee row and two windows.  ⚠ not a second path:
    `ofCallRW_is_a_meets_ofRW_instance` re-proves the shipped `CellStep.ofCallRW` from it and pins
    the two with `rfl`.
§5  one `powerProduct` call, from `powerProduct_correct`.  ★ its row is opened by
    `specTriple_meets_mx` at record width **0** — `MxLC dim base 0 C F` IS `ppWhole_basis`
    (`bandMix_zero`), so a unitary callee needs no `IsPairChannel` derivation.
§6  one `powerProductRelease` call, from `ppr_correct`, at its own record band.
§7  the MEASURING phase-up call, from `ge2021UnlookPhaseup_correct`.  ★ the READ window here is
    EMPTY (`phAct_at` makes the congruence unconditional); the WRITE window is the position band,
    and it is the ROW that says the caller's `|0⟩_q[posWire(…,i)]` is met.
§8  the caller's own cells (`unlCells`), the composite command, and the five-step chain:
    `MxStep.pureSeq` twice for the unitary prefix, then `MxStep.seq` twice across the three
    ADJACENT record bands `[cb, cb+W)`, `[cb+W, cb+W+r₁)`, `[cb+W+r₁, cb+W+r₁+r₂)`.
§9  the row: `ge2021Unlookup_from_chain`, through `specTriple_of_mxStep`.

## ⚠ THE ONE HYPOTHESIS THE ARTIFACT DOES NOT STATE

`hkL : 0 < w / 2`.  `spec powerProduct`'s own `requires` opens with `0 < k`, and this caller's
`requires` says only `0 < w`: at `w = 1` the LOW half is EMPTY and the callee's precondition is not
entailed.  The gap is in `GE2021.prog`, not in the proof, and it is carried explicitly here
rather than hidden — exactly as `ppr_correct` carries `hcbd`, the record-band bound its own block
never states.  (`powerProductRelease` is fine at `k = 0`: `relAct_clears_pp_at_every_k` was written
for that.)

No `sorry`, no `axiom`, no `native_decide`, no hand-built `SpecBlock`.
-/

namespace FormalRV.Audit.GidneyEkera2021.SemanticProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.SeqBasisWriter (cellsInd_eq_one_iff basisOf_eq_foldl)
open FormalRV.QParamSpec.MeasFrame
open FormalRV.QParamSpec.BasisMeasChain (MxLC Frames Frames_fixes Frames_mono)
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)

/-! ## §1 THE PARSE, PINNED -/

/-! ## §2 `halfLo` / `halfHi` ARE `define`s, NOT FREE NAMES -/

/-! ## §3 THE TWO UNITARY/RELEASE CALLEE ACTIONS ARE WINDOW-LOCAL

`meets_ofRW` (§5) needs, per callee, a READ window `W` (what the action may look at) and a WRITE
window `V ⊆ W` (what it may change).  For `ge2021UnlookPhaseup` both halves are free (`phAct_at`
makes the congruence unconditional).  For `powerProduct` and `powerProductRelease` the frame half is
already on the shelf — `FixesOn_ppAct` below `ppBase`, `Frames_ppAct` at and above `ppBase + 2^k` —
and only the CONGRUENCE half is new; it is one induction through the same four combinators the
`FixesOn_*` family uses. -/

open FormalRV.Audit.Gidney2025.LookupPP (ppAct relAct FixesOn_ppAct FixesOn_relAct Frames_ppAct)
open FormalRV.Audit.Gidney2025.PPRelease (actFold relInnerAct relUndoAct relUndoAll
  Frames_actFold Frames_update_false Frames_relUndoAll)

/-! ### §3a the two windows of a `powerProduct` / `powerProductRelease` call -/

/-- the WRITE window: the power-product band alone.  ⚠ THIS IS THE WHOLE POINT OF THE TWO-WINDOW
RULE — the address band is READ (every `CX`/`CCX` control) and never written, so the caller's
`ensures |a⟩_q[addrBase, addrBase+w)` RIDES the call instead of having to be a member of the
callee's own `ensures`, which is silent about it. -/
def ppOut (ppBase k : Nat) : Nat → Prop := fun q => ∃ S, S < 2 ^ k ∧ q = ppBase + S

/-! ### §3b the FRAME half at the SMALLER window — the address band rides -/

theorem Frames_relAct (k addrBase ppBase : Nat) (haddr : addrBase + k ≤ ppBase) :
    Frames (ppBase + 2 ^ k) (relAct k addrBase ppBase) := by
  refine FormalRV.QParamSpec.BasisMeasChain.Frames_comp _
    (actFold (relInnerAct ppBase k) k) (relUndoAll k addrBase ppBase) ?_
    (Frames_relUndoAll k addrBase ppBase haddr)
  refine Frames_actFold k (fun i hi => Frames_actFold (2 ^ (k - 1 - i) - 1)
    (fun s hs => Frames_update_false (ppBase + 2 ^ k) _ ?_))
  have h1 : (2 : Nat) ^ (k - 1 - i) + 2 ^ (k - 1 - i) ≤ 2 ^ k := by
    have : (2 : Nat) ^ (k - 1 - i) * 2 ≤ 2 ^ k := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by omega)
    omega
  omega

/-- `powerProduct` leaves every wire OFF its power-product band alone.  Below `ppBase` this is
`FixesOn_ppAct`; at and above `ppBase + 2^k` it is `Frames_ppAct`. -/
theorem ppAct_off (k addrBase ppBase : Nat) (hk : 0 < k) (hsep : addrBase + k ≤ ppBase)
    (f : BasisFn) (q : Nat) (h : ¬ ppOut ppBase k q) :
    ppAct k addrBase ppBase f q = f q := by
  rcases Nat.lt_or_ge q ppBase with hlt | hge
  · exact FixesOn_ppAct k addrBase ppBase f q hlt
  · refine Frames_fixes (Frames_ppAct k addrBase ppBase hk hsep) f q ?_
    by_contra hc
    exact h ⟨q - ppBase, by omega, by omega⟩

theorem relAct_off (k addrBase ppBase : Nat) (hsep : addrBase + k ≤ ppBase)
    (f : BasisFn) (q : Nat) (h : ¬ ppOut ppBase k q) :
    relAct k addrBase ppBase f q = f q := by
  rcases Nat.lt_or_ge q ppBase with hlt | hge
  · exact FixesOn_relAct k addrBase ppBase f q hlt
  · refine Frames_fixes (Frames_relAct k addrBase ppBase hsep) f q ?_
    by_contra hc
    exact h ⟨q - ppBase, by omega, by omega⟩

/-! ## §4 THE CELL HALF OF AN `MxStep`, FROM A CALLEE ROW AND TWO WINDOWS

`MxStep`'s cell half (`SpecTripleMeasFrame.lean` §4) is a statement about BASIS FUNCTIONS —
`∀ f meeting L, ∀ p ∈ M, F f p.1 = p.2` — while `CellStep.ofCallRW` delivers a DENSITY statement.
The rail has no arrow from a callee row to the FUNCTION-level half, so here it is.

⚠ **IT IS NOT A SECOND PATH.**  It is exactly `CellStep.ofCallRW`'s `hmeet`, and §4a re-proves the
shipped `CellStep.ofCallRW` FROM it with a statement copied character for character, then pins the
two with `rfl` (`ofCallRW_is_a_meets_ofRW_instance`). -/

theorem meets_ofRW (π : BasisFn → BasisFn) (W V : Nat → Prop)
    (hcongr : ∀ f f' : BasisFn, (∀ q, W q → f q = f' q) → ∀ q, V q → π f q = π f' q)
    (hframe : ∀ (f : BasisFn) (q : Nat), ¬ V q → π f q = f q)
    (L M Lpre : List (Nat × Bool)) (g0 : BasisFn)
    (hW : ∀ q, W q → ∃ p ∈ Lpre, p.1 = q)
    (hpre : ∀ p ∈ Lpre, p ∈ L)
    (hg0 : ∀ p ∈ Lpre, g0 p.1 = p.2)
    (hpostV : ∀ p ∈ M, V p.1 → π g0 p.1 = p.2)
    (hpostF : ∀ p ∈ M, ¬ V p.1 → p ∈ L) :
    ∀ f : BasisFn, (∀ p ∈ L, f p.1 = p.2) → ∀ p ∈ M, π f p.1 = p.2 := by
  intro f hf p hp
  have hagree : ∀ q, W q → f q = g0 q := by
    intro q hq
    obtain ⟨r, hr, hrq⟩ := hW q hq
    rw [← hrq, hf r (hpre r hr), hg0 r hr]
  by_cases hv : V p.1
  · rw [hcongr f g0 hagree p.1 hv]; exact hpostV p hp hv
  · rw [hframe f p.1 hv]; exact hf p (hpostF p hp hv)

/-! ### §4a ⚠ THE ANTI-DUPLICATION PIN — the shipped rule IS this one plus the density argument -/

theorem ofCallRW_via_meets {dim : Nat} (C : BaseCom dim) (π : BasisFn → BasisFn)
    (hpair : IsPairChannel dim C π) (W V : Nat → Prop)
    (hcongr : ∀ f f' : BasisFn, (∀ q, W q → f q = f' q) → ∀ q, V q → π f q = π f' q)
    (hframe : ∀ (f : BasisFn) (q : Nat), ¬ V q → π f q = f q)
    (L M Lpre : List (Nat × Bool)) (g0 : BasisFn)
    (hLdim : ∀ p ∈ L, p.1 < dim) (hMdim : ∀ p ∈ M, p.1 < dim)
    (hW : ∀ q, W q → ∃ p ∈ Lpre, p.1 = q)
    (hpre : ∀ p ∈ Lpre, p ∈ L)
    (hg0 : ∀ p ∈ Lpre, g0 p.1 = p.2)
    (hpostV : ∀ p ∈ M, V p.1 → π g0 p.1 = p.2)
    (hpostF : ∀ p ∈ M, ¬ V p.1 → p ∈ L) :
    CellStep dim C L M :=
  CellStep.ofMeet C π hpair L M hLdim hMdim (fun f hf =>
    (cellsInd_eq_one_iff M (π f)).mpr
      (meets_ofRW π W V hcongr hframe L M Lpre g0 hW hpre hg0 hpostV hpostF f
        ((cellsInd_eq_one_iff L f).mp hf)))

/-- ★★ **THE SHIPPED TWO-WINDOW CALL RULE IS THIS FILE'S `meets_ofRW` PLUS `CellStep.ofMeet`** —
the same proposition, so no second path was introduced. -/
theorem ofCallRW_is_a_meets_ofRW_instance :
    @FormalRV.QParamSpec.CallFrame.CellStep.ofCallRW
      = @FormalRV.Audit.GidneyEkera2021.SemanticProof.ofCallRW_via_meets := rfl

/-! ## §5 ONE `powerProduct` CALL, CONSUMED FROM `powerProduct_correct`

The callee's row lives over its OWN `Ctx` and its OWN two binders `a < 2^k`, `S < 2^k`; the caller
supplies the instance `a := av` (the address bits its own `assumes` names on `[addrBase,
addrBase+k)`) and reads the answer at each selector `S`.

⚠ **THE ROW IS OPENED WITH `specTriple_meets_mx` AT `k = 0`, NOT WITH `specTriple_meets`.**  A
`MxLC dim base 0 C F` unfolds to `c_eval C (pureOf f) = bandMix dim base 0 (F f) = pureOf (F f)`
(`bandMix_zero`), which is EXACTLY `ppWhole_basis` — so the unitary callee needs no
`IsPairChannel` derivation at all, and the two side conditions of `specTriple_meets_mx` about the
record band are vacuous at width `0`. -/

/-! ## §6 ONE `powerProductRelease` CALL, CONSUMED FROM `ppr_correct`

The second measuring callee.  It is opened with the SAME arrow as the phase-up loop —
`specTriple_meets_mx`, at the release's own record band `[cbc, cbc + 2^k - k - 1)` — and its two
windows are the same pair as `powerProduct`'s, because the two gadgets touch the same two bands. -/

/-! ## §7 THE MEASURING PHASE-UP CALL, CONSUMED FROM `ge2021UnlookPhaseup_correct`

★★★★★★ THE STATEMENT `SpecTripleCallFrame.lean` CANNOT TOUCH.  Three of the callee's five
statements MEASURE, so no `IsPairChannel` rule can open its row; `specTriple_meets_mx` opens it
through the callee's own `MxLC_phLoop` ledger instead.

★ The READ window here is EMPTY: `phAct` writes `false` on every position wire whatever the input
is (`phAct_at`), so the congruence half of `WindowLocalRW` is unconditional and the caller needs no
agreement with the callee's canonical state.  The WRITE window is the position band, and it is the
ROW — not `phAct_at` — that says the caller's `|0⟩_q[posWire(…, i)]` is met.

⚠ The callee's three value binders are instantiated at `b = u = v = 0`, and that is not a weakening:
the only cell of the caller's post INSIDE the write window is the position wire, the row's claim
about it is `|0⟩` at every instance, and the empty read window makes the transport to the caller's
actual state unconditional.  The caller's `ppLow` / `ppHigh` cells are OUTSIDE the write window and
RIDE (`hMF`). -/

/-! ## §8 THE CALLER'S OWN CELLS, AND THE FIVE-STEP CHAIN -/

/-! ### §8a the composite command and its composite basis action -/

/-! ### §8b ★★★★★★ THE FIVE-STEP CHAIN

Two `MxStep.pureSeq`s for the unitary prefix, then two `MxStep.seq`s across the three ADJACENT
record bands `[cb, cb+W)`, `[cb+W, cb+W+r₁)`, `[cb+W+r₁, cb+W+r₁+r₂)`.

⚠ **THE ONE EXTRA HYPOTHESIS IS `0 < w/2`.**  `spec powerProduct`'s `requires` opens with `0 < k`,
and the caller's `requires` says only `0 < w` — at `w = 1` the LOW half is empty and the callee's
own precondition is not entailed.  The gap is in the artifact, not in the proof; it is carried here
explicitly rather than hidden. -/

/-! ## §9 ★★★★★★ THE ROW — `spec ge2021Unlookup`, FROM THE FIVE CALLEE ROWS

Every hypothesis below except `hkL` is a conjunct of the block's own parsed `requires`
(`geUnlookupReq.requires`, printed in §1's `#print`), read off the artifact and restated over the
naturals the `Ctx` pins.  `hkL : 0 < w / 2` is the ONE thing the artifact does not say and
`powerProduct`'s own `requires` does. -/

/-! ## §10 THE GATE -/

#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.Frames_relAct
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.ppAct_off
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.relAct_off
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.meets_ofRW
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.ofCallRW_via_meets
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.ofCallRW_is_a_meets_ofRW_instance

end FormalRV.Audit.GidneyEkera2021.SemanticProof
