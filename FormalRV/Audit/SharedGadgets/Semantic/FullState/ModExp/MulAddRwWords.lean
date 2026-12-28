import FormalRV.Audit.Semantic.Shared.FullState.Runway.RwWords
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Core.WordContract
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.QromFrame
import FormalRV.Audit.SharedGadgets.Semantic.FullState.ModExp.MarginalLoop
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Runway.RwWindow

/-!
# The words of one runway multiply-add pass: the part that reads no program

The declarations of `FormalRV.Audit.GidneyEkera2021.Semantic.FullState.ModExp.MulAddRwWords` that
read no program: `mrClrN`, `mrPreN`, `mrPreN_testBit_out`, `bandFrame_mrPreN`. Beverland2022,
GidneyEkera2021 and Zhou2025 use them.
`FormalRV.Audit.GidneyEkera2021.Semantic.FullState.ModExp.MulAddRwWords` keeps the rest.
-/

set_option autoImplicit false

/-! ## `gMultiplyAddRwLoaded` with runways: the words of one pass

The source register is folded, each window's `gLaRwAtLoaded` row adds its entry into the target
piece by piece, and the source is unfolded. -/

namespace FormalRV.Audit.SharedGadgets.Runway

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.SharedGadgets.FullState FormalRV.Audit.Shared.WordContract
  FormalRV.Audit.SharedGadgets.WordContract
open Matrix
open scoped ComplexOrder

/-! ### The pass's words -/

/-- both registers' carry cells, the lookup-output area, the zones and the control -/
def mrClrN (P L pb wb ob az nZ ctrl z : Nat) : Nat :=
  setRegN (setRegN (setRegN (setRegN (setRegN z (pb + P * L) P 0) (wb + P * L) P 0) ob
    (P * (L + 1)) 0) az nZ 0) ctrl 1 1

def mrPreN (P L pb wb ob az nZ ctrl cb nR z : Nat) : Nat :=
  setRegN (mrClrN P L pb wb ob az nZ ctrl z) cb nR 0

/-- Clearing the arithmetic workspace leaves every wire outside its written bands unchanged. -/
theorem mrClrN_testBit_out {P L pb wb ob az nZ ctrl z q : Nat}
    (hp : q < pb + P * L ∨ pb + P * L + P ≤ q)
    (hw : q < wb + P * L ∨ wb + P * L + P ≤ q)
    (ho : q < ob ∨ ob + P * (L + 1) ≤ q)
    (ha : q < az ∨ az + nZ ≤ q) (hc : q ≠ ctrl) :
    (mrClrN P L pb wb ob az nZ ctrl z).testBit q = z.testBit q := by
  simp (disch := omega) only [mrClrN, testBit_setRegN_out]

/-- Admitting a multiplication input also leaves wires outside its fresh record band unchanged. -/
theorem mrPreN_testBit_out {P L pb wb ob az nZ ctrl cb nR z q : Nat}
    (hp : q < pb + P * L ∨ pb + P * L + P ≤ q)
    (hw : q < wb + P * L ∨ wb + P * L + P ≤ q)
    (ho : q < ob ∨ ob + P * (L + 1) ≤ q)
    (ha : q < az ∨ az + nZ ≤ q) (hc : q ≠ ctrl)
    (hr : q < cb ∨ cb + nR ≤ q) :
    (mrPreN P L pb wb ob az nZ ctrl cb nR z).testBit q = z.testBit q := by
  rw [mrPreN, testBit_setRegN_out hr, mrClrN_testBit_out hp hw ho ha hc]

/-- The fixed arithmetic workspace writes neither read nor write a disjoint band. -/
theorem bandFrame_mrClrN {P L pb wb ob az nZ ctrl lo hi : Nat}
    (hp : pb + P * L + P ≤ lo ∨ hi ≤ pb + P * L)
    (hw : wb + P * L + P ≤ lo ∨ hi ≤ wb + P * L)
    (ho : ob + P * (L + 1) ≤ lo ∨ hi ≤ ob)
    (ha : az + nZ ≤ lo ∨ hi ≤ az)
    (hc : ctrl + 1 ≤ lo ∨ hi ≤ ctrl) :
    BandFrame (mrClrN P L pb wb ob az nZ ctrl) lo hi := by
  unfold mrClrN
  exact ((((bandFrame_setRegN _ _ 0 _ _ hp).comp
    (bandFrame_setRegN _ _ 0 _ _ hw)).comp
    (bandFrame_setRegN _ _ 0 _ _ ho)).comp
    (bandFrame_setRegN _ _ 0 _ _ ha)).comp
    (bandFrame_setRegN _ _ 1 _ _ hc)

/-- Input admission neither reads nor writes a band disjoint from its six fixed writes. -/
theorem bandFrame_mrPreN {P L pb wb ob az nZ ctrl cb nR lo hi : Nat}
    (hp : pb + P * L + P ≤ lo ∨ hi ≤ pb + P * L)
    (hw : wb + P * L + P ≤ lo ∨ hi ≤ wb + P * L)
    (ho : ob + P * (L + 1) ≤ lo ∨ hi ≤ ob)
    (ha : az + nZ ≤ lo ∨ hi ≤ az)
    (hc : ctrl + 1 ≤ lo ∨ hi ≤ ctrl) (hr : cb + nR ≤ lo ∨ hi ≤ cb) :
    BandFrame (mrPreN P L pb wb ob az nZ ctrl cb nR) lo hi :=
  (bandFrame_mrClrN hp hw ho ha hc).comp
    (bandFrame_setRegN _ _ 0 _ _ hr)

end FormalRV.Audit.SharedGadgets.Runway
