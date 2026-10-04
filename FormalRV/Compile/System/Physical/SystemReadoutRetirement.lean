import FormalRV.Compile.System.Physical.SystemPhysicalChannels
import FormalRV.Compile.System.Physical.SystemPrimitiveChannels

/-! A retained measurement outcome commutes with retirement of disjoint wires. These are
ideal channel equalities on the original schedule, not permission to move service timestamps.
The outcome and its unnormalized weight are retained; retirement is never identity. -/
namespace FormalRV.Compile.SystemReadoutRetirement

open Matrix FormalRV.Framework FormalRV.PauliRotation FormalRV.PPM.Prog
open FormalRV.QParamSpec.Hoare SystemPhysicalInstrument
open FormalRV.QEC.Semantics.Instr
open FormalRV.QParamPPM.Instrument FormalRV.QParamSpecSys
open SystemInstrumentTransport SystemInstrumentQuantum

theorem projector_pad_comm {width w : Nat}
    (P : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ) (b : Bool)
    (separated : PadComm width w P) : PadComm width w (projHalf P b) := by
  intro N
  simp only [projHalf_norm, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul,
    Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, separated N]

noncomputable def branch {d : Type*} [Fintype d] [DecidableEq d]
    (P : Matrix d d ℂ) (b : Bool) (ρ : Matrix d d ℂ) := projHalf P b * ρ * projHalf P b

theorem reset_branch {width : Nat} (q : Fin width)
    (P : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ) (b : Bool)
    (hermitian : Pᴴ = P) (separated : PadComm width (width - q.val - 1) P)
    (ρ : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ) :
    branch P b (resetAt q ρ) = resetAt q (branch P b ρ) := by
  have h := KrausCommutation.pads_commute [projHalf P b] resetTerms
    (fun K member ↦ by
      rw [List.mem_singleton] at member
      subst K
      exact projector_pad_comm P b separated) ρ
  simpa only [krausApply_cons, krausApply_nil, add_zero,
    PreparationPositivity.projector_hermitian P hermitian b] using h

theorem resets_branch {width : Nat} (qs : List (Fin width))
    (P : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ) (b : Bool)
    (hermitian : Pᴴ = P)
    (separated : ∀ q ∈ qs, PadComm width (width - q.val - 1) P)
    (ρ : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ) :
    branch P b (resetWires qs ρ) = resetWires qs (branch P b ρ) := by
  induction qs generalizing ρ with
  | nil => rfl
  | cons q qs ih =>
    change branch P b (resetWires qs (resetAt q ρ)) =
      resetWires qs (resetAt q (branch P b ρ))
    rw [ih (fun j member ↦ separated j (by simp [member])),
      reset_branch q P b hermitian (separated q (by simp))]

/-- The exported readout/retirement rule depends only on the declared wire footprints. -/
theorem disjoint_readout {width : Nat} (measured : Fin width) (kind : PKind)
    (retired : List (Fin width)) (outside : measured ∉ retired) (b : Bool)
    (ρ : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ) :
    branch (axisMat width [⟨measured.val, kind⟩]) b (resetWires retired ρ) =
      resetWires retired (branch (axisMat width [⟨measured.val, kind⟩]) b ρ) := by
  apply resets_branch
  · exact SignedPauliMatrix.opsMat_hermitian _ _
  · intro q member
    exact SystemPrimitiveChannels.axis_pad_comm width measured q kind
      (fun equal ↦ outside (equal ▸ member))

/-- A checked stabilizer gives an exact zero or retained branch, without renormalization. -/
theorem fixed_branch {d : Type*} [Fintype d] [DecidableEq d]
    (P ρ : Matrix d d ℂ) (b : Bool) (left : P * ρ = ρ) (right : ρ * P = ρ) :
    branch P b ρ = if b then 0 else ρ := by
  simp only [branch, projHalf_norm, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, left, right]
  cases b <;> simp only [sgn_false, sgn_true, Bool.false_eq_true, if_false, if_true] <;> module

/-- Retained classical records and both ordered branches are part of the commutation law. -/
theorem measured_retirement {width : Nat} (measured : Fin width) (kind : PKind)
    (retired : List (Fin width)) (outside : measured ∉ retired)
    (reg : FormalRV.QParamPPM.CReg) (index : Nat)
    (state : DensityState (Fin (2 ^ width))) :
    follow (channel (resetWires retired) state)
        (SystemInstrumentQuantum.measure (axisMat width [⟨measured.val, kind⟩]) reg index) =
      follow (SystemInstrumentQuantum.measure
        (axisMat width [⟨measured.val, kind⟩]) reg index state)
        (channel (resetWires retired)) := by
  have commute := fun b ↦ disjoint_readout measured kind retired outside b state.quantum
  dsimp only [branch] at commute
  simp only [follow, collect, channel, SystemInstrumentQuantum.measure, List.map_cons,
    List.map_nil, measuredState, State.write,
    List.append_nil, List.cons_append, List.nil_append]
  simp only [commute]

#verify_clean projector_pad_comm
#verify_clean reset_branch
#verify_clean resets_branch
#verify_clean disjoint_readout
#verify_clean fixed_branch
#verify_clean measured_retirement

end FormalRV.Compile.SystemReadoutRetirement
