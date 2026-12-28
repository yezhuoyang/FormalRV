import FormalRV.Audit.SharedGadgets.Semantic.FullState.Core.BasisRow
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Readout.ReadoutRow

/-!
# The whole row of `gExpAllMeasure` with its outcomes: the part that reads no program

The declarations of `FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Readout.ExpMeasureSemantic`
that read no program: `valid_allCells`, `bandReadsProb_word`. CainXu2026 and GidneyEkera2021 use
them. `FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Readout.ExpMeasureSemantic` keeps the rows
that read `GE2021.prog`.
-/

set_option autoImplicit false

/-! ## `gExpAllMeasure`'s whole row: `ensures` and `outcomes` on valid inputs

At each word the row's input is that word alone (a valid state on every cell of it), so the leaf's
output is the post word: the records read the exponent word with probability `1`. The record band
`c[cb − (expWire + n), cb + n − (expWire + n))` is read from the row's record base, the gadget's
declared width `expWire + n`. -/

namespace FormalRV.Audit.SharedGadgets.FullState

open scoped ComplexOrder
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.Shor.ProgramAdapters.BaseComCPTP
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract
open Matrix

/-- a valid state on every cell of a word is that word -/
theorem valid_allCells {dim e : Nat} (he : e < 2 ^ dim) {ρ : DensityMat dim}
    (hv : ValidState ρ) (h : satCells dim (allCells dim e) ρ) :
    ρ = word dim e * (word dim e)ᴴ := by
  have hs := satCells_allCells he h
  have htr := congrArg Matrix.trace hs
  rw [Matrix.trace_smul, trace_word_outer dim e he, smul_eq_mul, mul_one, hv.2] at htr
  rw [hs, ← htr, one_smul]

/-- a word reads its own band with probability `1` -/
theorem bandReadsProb_word {dim : Nat} (b n x w : Nat) (hb : b + n ≤ dim)
    (h : ∀ i, i < n → x.testBit (b + i) = w.testBit i) :
    bandReadsProb dim ((List.range n).map (fun j ↦ b + j)) w (word dim x * (word dim x)ᴴ) = 1 := by
  have hc : ∀ p ∈ ((List.range n).map (fun j ↦ b + j)).zipIdx,
      Nat.testBit x p.1 = Nat.testBit w p.2 := by
    intro p hp
    rw [← strideWires_one_eq, zipIdx_strideWires] at hp
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
    simp only [Nat.one_mul]
    exact h i (List.mem_range.mp hi)
  change bandReadsProb dim _ w (FormalRV.Shor.ProgramAdapters.CircPairRail.outerOf dim
    (Nat.testBit x) (Nat.testBit x)) = 1
  rw [FormalRV.QParamSpec.BasisExpMeasureReadout.bandReadsProb_outerOf dim _ _ _ _
    (fun q hq ↦ by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
      have := List.mem_range.mp hj
      omega)]
  exact ite_eq_left ⟨hc, rfl⟩

end FormalRV.Audit.SharedGadgets.FullState
