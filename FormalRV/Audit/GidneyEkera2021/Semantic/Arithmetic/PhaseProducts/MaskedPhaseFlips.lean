import FormalRV.Audit.GidneyEkera2021.Semantic.Bindings.Bindings
import FormalRV.QParamSpec.Basis.CZBasis
import FormalRV.QParamSpec.Hoare.FiniteFamilyWriter

/-!
# The `maskedPhaseFlips` grid: lowering, cell sign and witness

The parsed masked-phase gadget `maskedPhaseFlips` applies a table-selected `CZ` grid. This module defines
its lowering `mpfCom`: the source's two loops are the two ascending levels of `BasisCZ.czGridCom`, and
the mask is evaluated at elaboration time, so the absent cells are `Com.cskip` and nothing is
controlled. It proves the sign one cell contributes (`mpf_cell_count`) and gives a witness table and
context (`mpfTbl`, `mpfCtx`) at which a component's sign is negative (`mpf_witness_sign_is_negative`).
The source contract quantifies over an arbitrary coherent family of both register values, so a wrong
relative sign would change the asserted density matrix; circuit and specification table bindings refer
to the same `Tbar` array.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.SemanticProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisAsc
open FormalRV.QParamSpec.BasisCZ
open FormalRV.QParam (elabAt)
open FormalRV.Framework.BaseCom
open scoped BigOperators
open FormalRV.QParamSpec.Hoare.FiniteFamilyWriter (sum_toVec)

/-! ## §1 THE ARTIFACT, AS PARSED -/

/-! ## §2 THE LOWERING

The `.prog`'s two `for`s ARE the two `BasisAsc.ascCom` levels of `BasisCZ.czGridCom`; the mask
is the elaboration-time `GPred`, so the absent cells are `Com.cskip` and nothing is controlled. -/

noncomputable def mpfCom (dim : Nat) (msk : Nat → Nat → Bool) (ppLow ppHigh nL nH : Nat) :
    BaseCom dim :=
  czGridCom dim msk (fun i => ppLow + i) (fun j => ppHigh + j) nL nH

/-! ## §3 THE ENCODED INPUT

Two contiguous bands, and the ONLY thing the row needs of them is what each wire holds.  `hsep`
is the block's own `ppLow + 2^kL ≤ ppHigh`; without it the high band's write would sit on top of
the low band's and `mpfEnc_low` would be false. -/

/-- ONE CELL OF THE EXPONENT.  The circuit contributes a minus sign exactly when all three bits
    are set; the `.prog` writes that as a PRODUCT of three `bit`s.  Same number, and this is the
    line that says so. -/
theorem mpf_cell_count (T u v i j : Nat) :
    (if Nat.testBit T j && Nat.testBit u i && Nat.testBit v j then 1 else 0)
      = bitN T j * bitN u i * bitN v j := by
  simp only [bitN]
  cases Nat.testBit T j <;> cases Nat.testBit u i <;> cases Nat.testBit v j <;> rfl

/-! ## §4 THE EXPONENT, AS THE ARTIFACT WRITES IT

`harr` is the clause that makes this about `Tbar` AND NOT ABOUT AN EMPTY TABLE: `Ctx.lookupArr`
returns the constant `0` family for a name it does not carry, so without it every `bit(Tbar[..])`
would evaluate to `0` and the exponent would be `0` — green, and about nothing. -/

/-! ## §5 THE ROW -/

/-! ## §6 THE ANTI-VACUITY WITNESSES -/

/-- the probe table: row `0` is `3 = 11₂`, every other row empty.  Chosen so that SOME `(u, v)`
    gives an ODD exponent — see `mpf_witness_sign_is_negative`. -/
def mpfTbl : Nat → Nat := fun j => if j = 0 then 3 else 0

/-- the witness context.  BOTH `requires` BOUNDS ARE TIGHT: `ppLow + 2^kL = 2 = ppHigh` and
    `ppHigh + 2^kH = 4 = dim`, so neither is met with room to spare. -/
noncomputable def mpfCtx : Ctx :=
  { vars := [("kL", ((1 : Nat) : ℂ)), ("kH", ((1 : Nat) : ℂ)), ("ppLow", ((0 : Nat) : ℂ)),
             ("ppHigh", ((2 : Nat) : ℂ)), ("tOff", ((0 : Nat) : ℂ)), ("dim", ((4 : Nat) : ℂ))],
    arrs := [("Tbar", fun j => ((mpfTbl j : Nat) : ℂ))] }

/-- A component with a negative sign, used alongside a positive component in the
coherent regression. A negative global sign alone does not distinguish density matrices. -/
theorem mpf_witness_sign_is_negative :
    (-1 : ℂ) ^ (∑ i ∈ Finset.range (2 ^ 1), ∑ j ∈ Finset.range (2 ^ 1),
        bitN (mpfTbl (0 + i)) j * bitN 1 i * bitN 1 j) = -1 := by
  rw [show (∑ i ∈ Finset.range (2 ^ 1), ∑ j ∈ Finset.range (2 ^ 1),
      bitN (mpfTbl (0 + i)) j * bitN 1 i * bitN 1 j) = 1 from by decide]
  norm_num

end FormalRV.Audit.GidneyEkera2021.SemanticProof

-- reparse-2026-08-29
