import FormalRV.Audit.Semantic.Shared.FullState.Core.WordContract
import FormalRV.Audit.SharedGadgets.Resource.Logical.Gadgets.Chain

/-!
# The coherent lookup-add family from the parsed assertions: the part that reads no program

The declarations of `FormalRV.Audit.GidneyEkera2021.Semantic.Lookup.HoareLookupAddWriters` that read no
program: `rangeZero_at`. Gidney2025 use them.
`FormalRV.Audit.GidneyEkera2021.Semantic.Lookup.HoareLookupAddWriters` keeps the rows that read `GE2021.prog`.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.GidneyEkera2021.HoareLookupAddWriters

open FormalRV.Framework
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.BasisTransport
open FormalRV.Shor.ProgramAdapters.CircPairRail
open Matrix

private abbrev rangeZero (lo hi : SExpr) : Writer := .ketConst false (.range .q lo hi)

/-- Read a parsed clean contiguous writer by the existing constant-write lemmas. -/
theorem rangeZero_at (de : DefEnv) (fuel : Nat) (c : Ctx)
    (lo hi : SExpr) (l h q : Nat) (f : BasisFn)
    (hl : SExpr.evalF de fuel c lo = (l : ℂ))
    (hh : SExpr.evalF de fuel c hi = (h : ℂ)) :
    basisOf de fuel c (rangeZero lo hi) f q =
      if l ≤ q ∧ q < h then false else f q := by
  simp only [basisOf, wires_range_q de fuel c lo hi l h hl hh]
  by_cases hq : l ≤ q ∧ q < h
  · rw [ite_eq_left hq]
    apply foldl_setAtBit_mem
    simp only [strideWires, List.mem_map, List.mem_range]
    exact ⟨q - l, by omega, by omega⟩
  · rw [ite_eq_right hq]
    apply foldl_setAtC_notMem
    intro x hx
    simp only [strideWires, List.mem_map, List.mem_range] at hx
    rcases hx with ⟨i, hi, rfl⟩
    omega

end FormalRV.Audit.GidneyEkera2021.HoareLookupAddWriters
