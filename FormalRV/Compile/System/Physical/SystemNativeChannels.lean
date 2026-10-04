import FormalRV.Compile.System.Physical.WireObservationNative
import FormalRV.Compile.System.Physical.SystemPhysicalBinding
import FormalRV.Compile.System.Physical.SystemFramedInstrument

/-! Native addressed gate and allocation channels refine caller framing through a checked chart.
The operators on the left are the existing padded physical matrices, not defined by transport. -/
namespace FormalRV.Compile.SystemNativeChannels

set_option autoImplicit false

open Matrix FormalRV.Framework FormalRV.QParamSpecSys FormalRV.QParamPPM.Instrument
open SystemPhysicalArena SystemPhysicalInstrument ObservedPreparationExecution
open SystemInstrumentTransport SystemInstrumentQuantum
open scoped Kronecker

variable {n : Nat} {space : Space} {arena : SystemEncoder.Block n}

noncomputable def operator (c : Certificate space arena) (a : SignedEncoderTableau.Instruction n) :=
  match a.gate with
  | .control g => pad_u space.width (space.width - (c.ports a.control).val - 1)
      (SignedEncoderPrimitives.gate g)
  | .target g => pad_u space.width (space.width - (c.ports a.target).val - 1)
      (SignedEncoderPrimitives.gate g)
  | .cnot => FormalRV.PauliRotation.applyMat space.width
      (.CX (c.ports a.control).val (c.ports a.target).val)

theorem operator_chart (c : Certificate space arena) (a : SignedEncoderTableau.Instruction n) :
    (operator c a).submatrix c.chart.index c.chart.index =
      (1 : Matrix _ _ ℂ) ⊗ₖ EncoderExecution.operator a := by
  have bounds : n + 2 ≤ space.width := by have h := c.bound; omega
  rcases a with ⟨control, target, distinct, gate⟩
  cases gate with
  | control g => exact WireObservationNative.single c.chart bounds c.ports_injective control _
  | target g => exact WireObservationNative.single c.chart bounds c.ports_injective target _
  | cnot =>
    exact WireObservationNative.cnot c.chart bounds c.ports_injective control target distinct

theorem conjugation {P Q : Type*} [Fintype P] [Fintype Q]
    (e : P ≃ Q) (K ρ : Matrix Q Q ℂ) :
    (K * ρ * Kᴴ).submatrix e e =
      K.submatrix e e * ρ.submatrix e e * (K.submatrix e e)ᴴ := by
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv]

theorem reset_chart (c : Certificate space arena) (q : Fin (n + 2))
    (ρ : Matrix (Fin (2 ^ space.width)) (Fin (2 ^ space.width)) ℂ) :
    (resetAt (c.ports q) ρ).submatrix c.chart.index c.chart.index =
      (SystemChannelFrame.frame (SystemPhysicalKraus.reset q)).run
        (ρ.submatrix c.chart.index c.chart.index) := by
  have channels : PreparationLayout.transport (SystemPhysicalKraus.reset (c.ports q))
      c.chart.index c.chart.index = SystemChannelFrame.frame (SystemPhysicalKraus.reset q) := by
    unfold PreparationLayout.transport SystemPhysicalKraus.reset SystemPhysicalKraus.ofList
      SystemChannelFrame.frame
    congr 1
    funext i
    simpa only [List.get_eq_getElem, List.getElem_map] using
      WireObservationNative.single c.chart (by have h := c.bound; omega)
        c.ports_injective q (resetTerms.get i)
  have h := SystemChannelFrameLayout.transport_run (SystemPhysicalKraus.reset (c.ports q))
    c.chart.index c.chart.index (ρ.submatrix c.chart.index c.chart.index)
  rw [channels] at h
  simpa [SystemPhysicalKraus.reset_run] using h.symm

theorem resets_chart (c : Certificate space arena) (qs : List (Fin (n + 2)))
    (ρ : Matrix (Fin (2 ^ space.width)) (Fin (2 ^ space.width)) ℂ) :
    (resetWires (qs.map c.ports) ρ).submatrix c.chart.index c.chart.index =
      (SystemChannelFrame.frame (SystemPhysicalKraus.resets qs)).run
        (ρ.submatrix c.chart.index c.chart.index) := by
  induction qs generalizing ρ with
  | nil =>
    simp [SystemPhysicalKraus.resets, SystemChannelFrame.frame,
      SystemPhysicalKraus.singleton, Kraus.run, resetWires]
  | cons q qs ih =>
    rw [SystemPhysicalKraus.resets, SystemChannelFrame.frame_compose]
    change (resetWires (qs.map c.ports) (resetAt (c.ports q) ρ)).submatrix _ _ = _
    rw [ih, reset_chart]

#verify_clean operator_chart
#verify_clean conjugation
#verify_clean reset_chart
#verify_clean resets_chart

end FormalRV.Compile.SystemNativeChannels
