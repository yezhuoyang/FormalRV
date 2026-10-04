import FormalRV.Compile.System.Physical.SystemNativeCommutation

/-! Native gate and channel locality. Every matrix is the existing physical operator; the
proofs apply to arbitrary incoming matrices, including entangled caller blocks. -/
namespace FormalRV.Compile.SystemNativeLocality

set_option autoImplicit false

open Matrix FormalRV.Framework FormalRV.PauliRotation FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpecSys FormalRV.QParamPPM.Instrument
open SystemPhysicalInstrument SystemInstrumentQuantum SystemInstrumentTransport
open SystemInstrumentOutcomes FormalRV.QEC.Semantics.Instr

variable {width : Nat}

theorem reverse_different (q p : Fin width) (different : q ≠ p) :
    width - q.val - 1 ≠ width - p.val - 1 := by
  intro h
  apply different
  apply Fin.ext
  have hq := q.isLt
  have hp := p.isLt
  omega

theorem single_pad (q p : Fin width) (different : q ≠ p) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    PadComm width (width - p.val - 1) (pad_u width (width - q.val - 1) A) :=
  PadComm.of_pad (reverse_different q p different) A

theorem cnot_pad (c t q : Fin width) (distinct : c ≠ t) (control : q ≠ c) (target : q ≠ t) :
    PadComm width (width - q.val - 1) (applyMat width (.CX c.val t.val)) := by
  rw [← SystemPhasePrimitive.controlledMatrix_x_eq_applyMat width c.val t.val
    (fun h ↦ distinct (Fin.ext h)) c.isLt t.isLt]
  exact SystemPrimitiveChannels.primitive_pad_comm width (.controlled c.val t.val .x)
    ⟨(fun h ↦ distinct (Fin.ext h)), c.isLt, t.isLt⟩ q (by
      simp [SystemPrimitiveIndependence.operands]
      exact ⟨fun h ↦ control (Fin.ext h), fun h ↦ target (Fin.ext h)⟩)

theorem cnot_right (A : Square width) (c t : Fin width) (distinct : c ≠ t)
    (control : PadComm width (width - c.val - 1) A)
    (target : PadComm width (width - t.val - 1) A) :
    Commute A (applyMat width (.CX c.val t.val)) := by
  rw [← SystemPhasePrimitive.controlledMatrix_x_eq_applyMat width c.val t.val
    (fun h ↦ distinct (Fin.ext h)) c.isLt t.isLt,
    SystemPhasePrimitive.controlledMatrix_projector width c.val t.val .x
      (fun h ↦ distinct (Fin.ext h)) c.isLt]
  have hc : Commute A (axisMat width [⟨c.val, .z⟩]) := by
    rw [CanonicalInjectionAxes.axis width c .z]
    exact control _
  have ht : Commute A (axisMat width [⟨t.val, .x⟩]) := by
    rw [CanonicalInjectionAxes.axis width t .x]
    exact target _
  exact ((((Commute.one_right A).add_right hc).add_right ht).sub_right
    (hc.mul_right ht)).smul_right _

theorem unitaries (A B : Square width) (commutes : Commute A B) :
    SystemInstrumentOutcomes.Commutes (unitary A) (unitary B) :=
  SystemInstrumentCommutation.channels (fun ρ ↦ A * ρ * Aᴴ) (fun ρ ↦ B * ρ * Bᴴ)
    (KrausCommutation.conjugations commutes)

theorem unitary_resets (A : Square width) (qs : List (Fin width))
    (outside : ∀ q ∈ qs, PadComm width (width - q.val - 1) A) :
    Function.Commute (fun ρ ↦ A * ρ * Aᴴ) (resetWires qs) := by
  intro ρ
  induction qs generalizing ρ with
  | nil => rfl
  | cons q qs ih =>
    have one := KrausCommutation.pads_commute [A] resetTerms
      (fun K member ↦ by
        obtain rfl := List.mem_singleton.mp member
        exact outside q (by simp)) ρ
    have atom : A * resetAt q ρ * Aᴴ = resetAt q (A * ρ * Aᴴ) := by
      simpa only [krausApply_cons, krausApply_nil, add_zero, resetAt] using one
    change A * resetWires qs (resetAt q ρ) * Aᴴ = resetWires qs (resetAt q (A * ρ * Aᴴ))
    have rest := ih (fun p hp ↦ outside p (by simp [hp])) (resetAt q ρ)
    dsimp only at rest
    rw [rest, atom]

theorem unitary_measurement (A P : Square width) (hermitian : Pᴴ = P)
    (commutes : Commute A P) (reg : FormalRV.QParamPPM.CReg) (index : Nat) :
    SystemInstrumentOutcomes.Commutes (unitary A)
      (SystemInstrumentQuantum.measure P reg index) := by
  intro state
  exact congrArg unordered (SystemInstrumentCommutation.channel_measure
    (fun ρ ↦ A * ρ * Aᴴ) P reg index (by
      intro bit ρ
      have projector : Commute (projHalf P bit) A := by
        rw [projHalf_norm]
        exact ((Commute.one_left A).smul_left _).add_left (commutes.symm.smul_left _)
      simpa only [SystemReadoutRetirement.branch,
        PreparationPositivity.projector_hermitian P hermitian bit] using
        KrausCommutation.conjugations projector ρ) state)

theorem reset_single (q p : Fin width) (different : q ≠ p) :
    Function.Commute (resetAt q) (resetAt p) :=
  KrausCommutation.distinct_pads (reverse_different q p different) resetTerms resetTerms

theorem reset_many (q : Fin width) (ps : List (Fin width)) (outside : q ∉ ps) :
    Function.Commute (resetAt q) (resetWires ps) := by
  intro ρ
  induction ps generalizing ρ with
  | nil => rfl
  | cons p ps ih =>
    have different : q ≠ p := fun h ↦ outside (by simp [h])
    change resetAt q (resetWires ps (resetAt p ρ)) = resetWires ps (resetAt p (resetAt q ρ))
    rw [ih (fun h ↦ outside (by simp [h])), reset_single q p different ρ]

theorem resets (qs ps : List (Fin width)) (disjoint : List.Disjoint qs ps) :
    Function.Commute (resetWires qs) (resetWires ps) := by
  intro ρ
  induction qs generalizing ρ with
  | nil => rfl
  | cons q qs ih =>
    change resetWires qs (resetAt q (resetWires ps ρ)) =
      resetWires ps (resetWires qs (resetAt q ρ))
    rw [reset_many q ps (fun h ↦ disjoint (by simp) h)]
    exact ih (fun p hq hp ↦ disjoint (by simp [hq]) hp) _

#verify_clean reverse_different
#verify_clean single_pad
#verify_clean cnot_pad
#verify_clean cnot_right
#verify_clean unitaries
#verify_clean unitary_resets
#verify_clean unitary_measurement
#verify_clean reset_single
#verify_clean reset_many
#verify_clean resets

end FormalRV.Compile.SystemNativeLocality
