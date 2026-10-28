import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Top.Row
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Lookup.LoadedWords

/-!
# Helper quantities for the `ge2021Ideal` top row

This module defines quantities the top row of `ge2021Ideal` reads: the mod-exp records' count `topMR`
and the address zones' length `topNZ`. It proves that the rows' prepared amplitude is production's
(`topB4_eq`) and that the zero ket is the zero word (`zeroKet_word`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## `ge2021Ideal` from its eight statements' rows

The whole parsed program lowers to the eight commands its calls export; each command meets its
callee's row, and nothing else about it is used (besides the two measuring leaves'
well-formedness, which their calls export). Every callee `requires` is derived from the top
`requires`. The retained state is the production reference state, whose exponent distribution
the production bound `iqft_pure_bound_of_requires` controls. -/

namespace GEFullStatePilot

open scoped ComplexOrder BigOperators
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.BaseComCPTP
open FormalRV.QParam (elabAt)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Audit.GidneyEkera2021
open FormalRV.Audit.GidneyEkera2021.SemanticProof (geGadgets)
open CxIQFT (iqftState IQFTPar)
open GEWordContract
open Matrix

/-- the mod-exp records' count -/
abbrev topMR (v : String → Nat) : Nat :=
  v "numMults" * (2 * v "numWinMul" * laM (v "wExp" + v "wMul") (v "W"))

/-- the address zones' length -/
abbrev topNZ (v : String → Nat) : Nat := lwS (v "wExp") (v "wMul")

/-- the rows' prepared amplitude is production's -/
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

end GEFullStatePilot
