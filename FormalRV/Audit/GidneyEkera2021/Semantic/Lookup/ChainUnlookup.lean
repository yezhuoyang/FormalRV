import FormalRV.Audit.GidneyEkera2021.Semantic.Lookup.UnlookPhaseup
import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.PhaseProducts.PowerProductRelease
import FormalRV.Audit.Gidney2025.Semantic.Lookup.LookupPPRow
import FormalRV.QParamSpec.CallFrameTwoWindow
import FormalRV.QParamSpec.Triple.SpecTripleMeasFrame
import FormalRV.Verifier.ProofGate

/-!
# Window-local callee actions and the two-window cell rule for `ge2021Unlookup`

The gadget `ge2021Unlookup` of `GE2021.prog` mixes a unitary prefix with a measuring tail: two
`powerProduct` calls, then the measuring `ge2021UnlookPhaseup` and two measuring `powerProductRelease`
calls.

    gadget ge2021Unlookup[q: dim, c: cb + W + (2^(w//2) - w//2 - 1) + (2^(w - w//2) - …)]
                         (W, posBase, posStride, segLen, segStride,
                          w, addrBase, ppLow, ppHigh, tOff, cb):
      powerProduct((w//2), addrBase, ppLow)                         @ id()
      powerProduct((w - w//2), addrBase + (w//2), ppHigh)           @ id()
      ge2021UnlookPhaseup(…)                                        @ id()
      powerProductRelease((w//2), addrBase, ppLow, cb + W)          @ id()
      powerProductRelease((w - w//2), addrBase + (w//2), ppHigh, …) @ id()

This module proves the window facts a chain through these five callee rows needs. The `powerProduct`
and `powerProductRelease` actions read the address band and the power-product band and write only the
latter (`ppOut`, `Frames_relAct`, `ppAct_off`, `relAct_off`), so the caller's address band rides the
call. `meets_ofRW` gives the cell half of an `MxStep` from a callee row with a read window and a write
window, and `ofCallRW_is_a_meets_ofRW_instance` shows that the call rule `CellStep.ofCallRW` is this rule
plus the density argument (`ofCallRW_via_meets`).

## Scope

This module does not prove the chain through the five callee rows or the row `spec ge2021Unlookup`.
That chain needs one hypothesis the source does not state, `0 < w / 2`: `powerProduct`'s `requires`
opens with `0 < k` while `ge2021Unlookup`'s says only `0 < w`, so at `w = 1` the low half is empty and
the callee's precondition is not entailed.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 8000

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

/-! ## §3 The two unitary/release callee actions are window-local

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

/-- the WRITE window: the power-product band alone.  THIS IS THE WHOLE POINT OF THE TWO-WINDOW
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

/-! ## §4 The cell half of an `MxStep`, from a callee row and two windows

`MxStep`'s cell half (`SpecTripleMeasFrame.lean` §4) is a statement about BASIS FUNCTIONS —
`∀ f meeting L, ∀ p ∈ M, F f p.1 = p.2` — while `CellStep.ofCallRW` delivers a DENSITY statement.
The rail has no arrow from a callee row to the FUNCTION-level half, so here it is.

**IT IS NOT A SECOND PATH.**  It is exactly `CellStep.ofCallRW`'s `hmeet`, and §4a re-proves the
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

/-! ### §4a THE ANTI-DUPLICATION PIN — the shipped rule IS this one plus the density argument -/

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

/-- **THE SHIPPED TWO-WINDOW CALL RULE IS THIS FILE'S `meets_ofRW` PLUS `CellStep.ofMeet`** —
the same proposition, so no second path was introduced. -/
theorem ofCallRW_is_a_meets_ofRW_instance :
    @FormalRV.QParamSpec.CallFrame.CellStep.ofCallRW
      = @FormalRV.Audit.GidneyEkera2021.SemanticProof.ofCallRW_via_meets := rfl

/-! ## §10 The gate -/

#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.Frames_relAct
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.ppAct_off
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.relAct_off
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.meets_ofRW
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.ofCallRW_via_meets
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.ofCallRW_is_a_meets_ofRW_instance

end FormalRV.Audit.GidneyEkera2021.SemanticProof
