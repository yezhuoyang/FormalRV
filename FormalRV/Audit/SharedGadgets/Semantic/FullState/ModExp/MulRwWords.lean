import FormalRV.Audit.Semantic.Shared.FullState.Runway.RwWords
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Core.WordContract
import FormalRV.Audit.SharedGadgets.Semantic.FullState.ModExp.MulAddRwWords

/-!
# The words of the two passes of a runway multiplication: the part that reads no program

The declarations of `FormalRV.Audit.GidneyEkera2021.Semantic.FullState.ModExp.MulRwWords` that read
no program: `rmQN`, `rmQN_testBit_out`. Beverland2022, GidneyEkera2021 and Zhou2025 use them.
`FormalRV.Audit.GidneyEkera2021.Semantic.FullState.ModExp.MulRwWords` keeps the rest.
-/

set_option autoImplicit false

/-! ## `gMultiplicationRwLoaded` with runways: the words of the two passes

Pass `0` adds into the register `(m + 1) % 2` selects, pass `1` into the other one, reading the
register pass `0` wrote. The source defines `rwMulP`/`rwMulW` name the two results by the parity
of `m`. -/

namespace FormalRV.Audit.SharedGadgets.Runway

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.SharedGadgets.FullState FormalRV.Audit.Shared.WordContract
  FormalRV.Audit.SharedGadgets.WordContract
open Matrix
open scoped ComplexOrder

section RMWords

def rmQN (T : Nat → Nat) (P g L pb wb ob az nZ ctrl eW m nW tSize wE wM z : Nat) : Nat :=
  setRegN (setRegN (mrClrN P L pb wb ob az nZ ctrl z) pb (P * L)
      (Shared.Runway.rmPN T P g L wE wM (getRegN z pb (P * L)) (getRegN z wb (P * L))
        (getRegN z eW wE) m nW
        tSize))
    wb (P * L) (Shared.Runway.rmWN T P g L wE wM (getRegN z pb (P * L)) (getRegN z wb (P * L))
      (getRegN z eW wE) m nW tSize)

/-- The loaded multiplication's output word changes only its two arithmetic registers and
workspace. In particular, it preserves separate readout records for every lookup table. -/
theorem rmQN_testBit_out {T : Nat → Nat}
    {P g L pb wb ob az nZ ctrl eW m nW tSize wE wM z q : Nat}
    (hp : q < pb ∨ pb + P * (L + 1) ≤ q)
    (hw : q < wb ∨ wb + P * (L + 1) ≤ q)
    (ho : q < ob ∨ ob + P * (L + 1) ≤ q)
    (ha : q < az ∨ az + nZ ≤ q) (hc : q ≠ ctrl) :
    (rmQN T P g L pb wb ob az nZ ctrl eW m nW tSize wE wM z).testBit q =
      z.testBit q := by
  have hwidth : P * (L + 1) = P * L + P := by ring
  rw [rmQN, testBit_setRegN_out (by omega), testBit_setRegN_out (by omega)]
  exact mrClrN_testBit_out (by omega) (by omega) ho ha hc

variable {dim W P g L pb wb ob tg sr az eb ew m nW wE wM ctrl cb tSize : Nat} {T : Nat → Nat}

end RMWords

end FormalRV.Audit.SharedGadgets.Runway
