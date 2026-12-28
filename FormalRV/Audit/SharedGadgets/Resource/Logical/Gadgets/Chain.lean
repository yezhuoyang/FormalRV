import FormalRV.Audit.SharedGadgets.Resource.Logical.Gadgets.Loops.QromSegCoh
import FormalRV.QParamSpec.QParam.QParamCompose

/-!
# The GE2021 composition chain, root to modular exponentiation: the part that reads no program

The declarations of `FormalRV.Audit.GidneyEkera2021.Resource.Logical.Gadgets.Chain` that read no
program: `regWidthN`, `measUnlookN`, `phPos`, `toffLookupAddN`, `measLookupAddN`, `measLaChainN`.
CainXu2026, GidneyEkera2021, GidneyEkera2021Fixed and Zhou2025 use them.
`FormalRV.Audit.GidneyEkera2021.Resource.Logical.Gadgets.Chain` keeps the rows that read
`GE2021.prog`.
-/

open FormalRV.QParamSpec.BasisCostAlgebra

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.ResourceProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)

/-! Shared width evaluation for gadget assertions and program resource formulas. -/

def regWidthN (b g p : Nat) : Nat := (b + g - 1) / g * (p + 1)

/-! ### §19b The `Ctx`-general value lemmas — §12's two, and the four the halves reach -/

/-- the phase grid's `CZ` count: one per cell -/
def czUnlookN (kL kH : Nat) : Nat := 2 ^ kL * 2 ^ kH

/-- the `clifford` line's ℕ value, spelled in the `define`'s own left-associated order. -/
def cliffUnlookN (Wv wv : Nat) : Nat :=
  2 * Wv + (wv / 2 + 1) + ((wv - wv / 2) + 1)
    + (5 * (2 ^ (wv / 2) - wv / 2 - 1) + wv / 2 + 1)
    + (5 * (2 ^ (wv - wv / 2) - (wv - wv / 2) - 1) + (wv - wv / 2) + 1)
    + 3 * czUnlookN (wv / 2) (wv - wv / 2)

def measUnlookN (Wv wv : Nat) : Nat :=
  Wv + (2 ^ (wv / 2) - wv / 2 - 1) + (2 ^ (wv - wv / 2) - (wv - wv / 2) - 1)

def toffPhaseupN (wv : Nat) : Nat :=
  (2 ^ (wv / 2) - wv / 2 - 1) + (2 ^ (wv - wv / 2) - (wv - wv / 2) - 1)

/-! ### §19c The two new circuits — `powerProductRelease` and `ge2021UnlookPhaseup`

Neither has a `spec` block.  They are internal to `ge2021Unlookup`; there is no column here and
none is claimed.  `CZ a b` is `.ctrl a (.Rz b (.lit 0))`
(`FormalRV/QParam/GateLang/CircAndGadgets.lean`) and a `.ctrl` costs its body at one more control,
so the frozen price is `crzCost 0 = { cliff := 3 }` — the same leaf §13 spends. -/

/-- the measured position wire — `posBase + segStride·(i//segLen) + posStride·(i%segLen)`. -/
abbrev phPos (PB SS SL PS : GExpr) : GExpr :=
  .add (.add PB (.mul SS (.div (.var "i") SL))) (.mul PS (.mod (.var "i") SL))

/-! ### §20b The `define`s `toffLookupAdd`, `cliffLookupAdd` and `measLookupAdd` -/

def toffLookupAddN (wv b g p : Nat) : Nat :=
  (2 ^ wv - 1) + ((b + g - 1) / g) * (2 * p) + toffPhaseupN wv

def cliffLookupAddN (wv Wv b g p tOffv : Nat) (tT : Nat → Nat) : Nat :=
  (7 * (2 ^ wv - 1) + qromLeafSum Wv tOffv tT 0 wv) + ((b + g - 1) / g) * (4 * p)
    + cliffUnlookN Wv wv

def measLookupAddN (wv Wv : Nat) : Nat := (2 ^ wv - 1) + measUnlookN Wv wv

/-! ### §23c The cost witness, spelled to match `measLaChain` -/

def measLaChainN (weV wmV Wv nm nwm : Nat) : Nat :=
  2 * nm * nwm * measLookupAddN (weV + wmV) Wv

end FormalRV.Audit.GidneyEkera2021.ResourceProof
