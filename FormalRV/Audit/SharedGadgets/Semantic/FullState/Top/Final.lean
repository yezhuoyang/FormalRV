import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.LoadedWords

/-!
# Helper quantities for the `ge2021Ideal` top row

This module defines quantities the top row of `ge2021Ideal` reads: the mod-exp records' count
`topMR` and the address zones' length `topNZ`. It evaluates the amplitude of the prepared state,
`1/2^cm · (√2/2)^n` (`topB4_eq`), and proves and that the zero ket is the zero word
(`zeroKet_word`).
-/

set_option autoImplicit false

/-! ## Record count, zone length and prepared amplitude -/

namespace FormalRV.Audit.SharedGadgets.FullState

open FormalRV.Audit.Shared.FullState
open scoped ComplexOrder BigOperators
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.QParam.GateLang
open FormalRV.Shor.ProgramAdapters.BaseComCPTP
open FormalRV.QParam (elabAt)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Audit.Shared.WordContract
open Matrix

/-- the mod-exp records' count -/
abbrev topMR (v : String → Nat) : Nat :=
  v "numMults" * (2 * v "numWinMul" * laM (v "wExp" + v "wMul") (v "W"))

/-- the address zones' length -/
abbrev topNZ (v : String → Nat) : Nat := lwS (v "wExp") (v "wMul")

/-- the amplitude of the prepared state is `1/2^cm · (√2/2)^n` -/
theorem topB4_eq (cm n : Nat) :
    topB4 cm n = (1 / (2 ^ cm : Nat) : ℂ) * (Real.sqrt 2 / 2 : ℂ) ^ n := by
  have h2 : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hh : (Real.sqrt 2 / 2 : ℂ) ^ 2 = 1 / 2 := by
    rw [div_pow, h2]; norm_num
  unfold topB4 hadS
  rw [← pow_add, show cm + cm = 2 * cm by ring, pow_mul, hh]
  push_cast
  rw [_root_.one_div_pow]

theorem zeroKet_word (dim : Nat) : FormalRV.QParam.Ex1.zeroKet dim = word dim 0 := by
  unfold FormalRV.QParam.Ex1.zeroKet word
  congr 1
  funext q
  simp

end FormalRV.Audit.SharedGadgets.FullState
