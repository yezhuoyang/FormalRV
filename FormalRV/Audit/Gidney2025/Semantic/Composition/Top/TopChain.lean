import FormalRV.Audit.Gidney2025.Semantic.Composition.Top.TopStart
import FormalRV.Audit.Gidney2025.Semantic.Composition.TopStages.TopMz

/-!
# Top-level chain: stage values, record bases and readout instances

This module sets up the top's six statements composed on the branch invariant, from the callees' parsed
rows alone: the Hadamards and `gApproxModexp` (`start_inv`), `mzDescending` with its records forgotten,
and in the gradient frame `gGradientPrep` and the two `gQftMeasure` readouts. It defines the record bases
`mzB`, `q1B` and `q2B`, the stage values `vM`, `v1` and `v2`, the readout instances `Q1` and `Q2`, the
forgotten records `B6` and record wires `W6`, and the branch amplitude `amp6` and label `lab6` of
reading `M`, with their layout facts (`vM_geo`, `v1_num`, `v2_num`). The composed result is keyed on the
two readout words; each branch is the uniform family over the exponent and the mask, each member
weighted by its two readout phases.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.Gidney2025.TopFramed

open HoareDlogTables (Tables)
open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open HoareLoop3Coherent (BrInv)
open ResourceProof (gDefs)
open OnePrimeFramed (pW)
open HoareTailRow (tailWidth)
open HoareMzFramedRow (mzRow)
open QftMeasureFramed (mrow Wr Bn Named)
open HoareReadoutContracts (Geometry)

/-- the approximate modexp's record width -/
def cWA (u : String → Nat) : Nat := u "P" * pW u + tailWidth u

/-- the measured accumulator's records -/
def mzB (u : String → Nat) : Nat := u "top" + cWA u

/-- the two readouts' record bases -/
def q1B (u : String → Nat) : Nat := u "top" + u "cb"
def q2B (u : String → Nat) : Nat :=
  q1B u + u "mx" + (u "mx" - 1) * (u "gradBits" - 1)

/-- the measured stage's values -/
def vM (u : String → Nat) : String → Nat := fun s ↦
  if s = "W" then u "f" + 1 else if s = "base" then u "accBase" + 1
  else if s = "stride" then 3 else if s = "cb" then mzB u else u s

/-- the readouts' values -/
def v1 (u : String → Nat) : String → Nat := fun s ↦
  if s = "base" then u "expBase" else if s = "w" then u "mx" else if s = "g" then u "gradBits"
  else if s = "cb" then q1B u else u s
def v2 (u : String → Nat) : String → Nat := fun s ↦
  if s = "base" then u "expBase" + u "mx" else if s = "w" then u "my"
  else if s = "g" then u "gradBits" else if s = "cb" then q2B u else u s

/-- the readout instances -/
def Q1 (u : String → Nat) : HoareQftMeasureState.Inst := HoareQftMeasureValues.inst (v1 u) 0
def Q2 (u : String → Nat) : HoareQftMeasureState.Inst := HoareQftMeasureValues.inst (v2 u) 0

/-- the label after the measured stage -/
noncomputable def L3 (T : Tables) (u : String → Nat) (x : Nat × Nat) : Nat → Bool :=
  mzOut (vM u) (L2 u x.1 (eA T u x))

/-- the records forgotten through the readouts -/
def B6 (u : String → Nat) : List Nat :=
  Bn (Q2 u) (u "my" - 1) ++ (Bn (Q1 u) (u "mx" - 1) ++ (mzR (vM u) ++ RAw u))

/-- the two readouts' record wires -/
def W6 (u : String → Nat) : List Nat := ([] ++ Wr (Q1 u) (u "mx")) ++ Wr (Q2 u) (u "my")

/-- the branch amplitude and label of reading `M` -/
noncomputable def amp6 (T : Tables) (u : String → Nat) (M : Nat) (x : Nat × Nat) : ℂ :=
  c0 u * qφ (Q1 u) (M % 2 ^ u "mx") (L3 T u x) *
    qφ (Q2 u) (M / 2 ^ u "mx") (qπ (Q1 u) (M % 2 ^ u "mx") (L3 T u x))
noncomputable def lab6 (T : Tables) (u : String → Nat) (M : Nat) (x : Nat × Nat) : Nat → Bool :=
  qπ (Q2 u) (M / 2 ^ u "mx") (qπ (Q1 u) (M % 2 ^ u "mx") (L3 T u x))

section layout
variable (u : String → Nat) (N : TopNum u)
include N

theorem cb_eq : u "cb" = cWA u + u "f" + 1 := by rw [N.cbv]; rfl

/-- the chain of bases from the exponent to the records -/
theorem res_top : u "resBase" ≤ u "top" := by
  have := N.resHelp; have := N.helpAddr; have := N.addrPP
  have : u "ppBase" ≤ u "top" := le_trans (Nat.le_add_right _ _) N.ppTop
  omega

theorem vM_geo : Geometry (vM u) := by
  have := N.accDim; have := N.accRes; have := res_top u N; have := N.recs; have := N.recTop
  have := N.recDim; have := cb_eq u N
  refine ⟨by simp [vM], fun k hk ↦ ?_, ?_, fun i j hi hj ↦ ?_⟩
  · simp only [vM] at hk ⊢; simp at hk ⊢; omega
  · simp only [vM, mzB]; simp; omega
  · simp only [vM, mzB] at hi hj ⊢; simp at hi hj ⊢; omega

theorem v1_num : QNum (v1 u) := by
  have := N.expDlog; have := N.dlogAcc; have := N.accRes; have := res_top u N
  have := N.recs; have := N.recTop; have := N.recDim; have := N.mxy; have := N.mx1
  have := N.g2; have := N.gb; have := N.gD; have := N.topDim; have := N.resHelp
  have := N.helpAddr; have := N.addrPP; have := N.ppTop; have := Nat.one_le_two_pow (n := u "w1")
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [v1, q1B] <;> omega

theorem v2_num : QNum (v2 u) := by
  have := N.expDlog; have := N.dlogAcc; have := N.accRes; have := res_top u N
  have := N.recs; have := N.recTop; have := N.recDim; have := N.mxy; have := N.my1
  have := N.g2; have := N.gb; have := N.gD; have := N.topDim; have := N.resHelp
  have := N.helpAddr; have := N.addrPP; have := N.ppTop; have := Nat.one_le_two_pow (n := u "w1")
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [v2, q2B, q1B] <;> omega

end layout

end FormalRV.Audit.Gidney2025.TopFramed
