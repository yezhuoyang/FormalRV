import FormalRV.Audit.Semantic.Shared.FullState.Arithmetic.Swap
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Arithmetic.MulAcc

/-!
# Full-state rows of `cxCascade` and `accYSwapG`: the part that reads no program

The declarations of `FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Arithmetic.Cascade` that read
no program: `stridedBinds`, `ccBinds`. GidneyEkera2021 use them.
`FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Arithmetic.Cascade` keeps the rows that read
`GE2021.prog`.
-/

set_option autoImplicit false

/-! ## `cxCascade` (leaf) and `accYSwapG` (from three `cxCascade` rows)

The cascade xors a strided control register into a strided target register; the swap is three
cascades. Both rows are stated with the shared strided words `getRegS`/`xorRegS`, at every stride
the `requires` admits. -/

namespace FormalRV.Audit.SharedGadgets.FullState

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.GateLang FormalRV.Arithmetic
open FormalRV.QParam (elabAt unrollAsc)
open FormalRV.Audit.Shared.WordContract

/-! ### The two strided `requires`, one shape -/

abbrev stridedBinds (nN cSN cBN tSN tBN : String) (dim n cS cB tS tB : Nat) :
    List (String × Nat) :=
  [("dim", dim), (nN, n), (cSN, cS), (cBN, cB), (tSN, tS), (tBN, tB)]

/-! ### The cascade's word arithmetic -/

theorem cx_gate_bits (c t w q : Nat) :
    Gate.applyNat (Gate.CX c t) (Nat.testBit w) q =
      (if w.testBit c then w ^^^ 2 ^ t else w).testBit q := by
  show update (Nat.testBit w) t (xor (Nat.testBit w t) (Nat.testBit w c)) q = _
  by_cases hq : q = t
  · subst hq
    rw [FormalRV.Core.update_eq]
    cases hc : w.testBit c <;> simp
  · rw [FormalRV.Core.update_neq _ _ _ _ hq]
    cases hc : w.testBit c <;> simp [Ne.symm hq]

/-! ### The `cxCascade` leaf -/

abbrev ccBinds (dim n cS cB tS tB : Nat) : List (String × Nat) :=
  stridedBinds "n" "cStride" "cBase" "tStride" "tBase" dim n cS cB tS tB

end FormalRV.Audit.SharedGadgets.FullState
