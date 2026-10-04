import FormalRV.QParamSpec.Hoare.KrausCommutation
import FormalRV.Compile.Injection.CanonicalInjectionAxes
import FormalRV.Compile.System.Physical.SystemPrimitiveIndependence

/-!
The existing phase-correct controlled primitives commute with arbitrary single-wire Kraus
operators outside their operands, not just with Pauli unitaries. The conversion to the older
circuit padding convention explicitly reverses the wire index. Consequently the same local
proof handles resets, retained readout branches, and Hadamards without a new interpreter.
-/

namespace FormalRV.Compile.SystemPrimitiveChannels

open FormalRV.Framework FormalRV.PauliRotation FormalRV.PPM.Prog
open FormalRV.QParamSpec.Hoare
open SystemCheckPhase SystemPrimitiveIndependence SystemPhasePrimitive Matrix

theorem axis_pad_comm (width : Nat) (i q : Fin width) (kind : PKind)
    (different : i ≠ q) : PadComm width (width - q.val - 1)
      (axisMat width [⟨i.val, kind⟩]) := by
  rw [CanonicalInjectionAxes.axis width i kind]
  apply PadComm.of_pad
  intro equal
  apply different
  apply Fin.ext
  have hi := i.isLt
  have hq := q.isLt
  omega

/-- Every local matrix is allowed, including nonunitary reset and readout Kraus operators. -/
theorem primitive_pad_comm (width : Nat) (primitive : Resolved)
    (valid : Valid width primitive) (q : Fin width)
    (outside : q.val ∉ operands primitive) :
    PadComm width (width - q.val - 1) (primitive.matrix width) := by
  cases primitive with
  | phase control =>
    change PadComm _ _ (phaseMatrix width control)
    rw [phaseMatrix_eq_axis]
    apply axis_pad_comm width ⟨control, valid⟩ q .z
    intro equal
    exact outside (by simp [operands, ← congrArg Fin.val equal])
  | controlled control target kind =>
    obtain ⟨different, hc, ht⟩ := valid
    have cp := axis_pad_comm width ⟨control, hc⟩ q .z (by
      intro equal
      exact outside (by simp [operands, ← congrArg Fin.val equal]))
    have tp := axis_pad_comm width ⟨target, ht⟩ q kind (by
      intro equal
      exact outside (by simp [operands, ← congrArg Fin.val equal]))
    change PadComm _ _ (controlledMatrix width control target kind)
    rw [controlledMatrix_projector width control target kind different hc]
    intro N
    have base := ((PadComm.one.add cp).add tp).sub (cp.mul tp) N
    simpa only [Matrix.smul_mul, Matrix.mul_smul] using
      congrArg (fun M ↦ (2 : ℂ)⁻¹ • M) base

theorem primitive_channel_commute (width : Nat) (primitive : Resolved)
    (valid : Valid width primitive) (q : Fin width)
    (outside : q.val ∉ operands primitive)
    (singleWire : List (Matrix (Fin 2) (Fin 2) ℂ)) :
    Function.Commute (krausApply [primitive.matrix width])
      (krausApply (singleWire.map (pad_u width (width - q.val - 1)))) := by
  apply KrausCommutation.pads_commute
  intro K hK
  rw [List.mem_singleton] at hK
  rw [hK]
  exact primitive_pad_comm width primitive valid q outside

/-- The repository's complete reset channel commutes, even on an entangled incoming state. -/
theorem primitive_reset_commute (width : Nat) (primitive : Resolved)
    (valid : Valid width primitive) (q : Fin width)
    (outside : q.val ∉ operands primitive) :
    Function.Commute (krausApply [primitive.matrix width])
      (BaseCom.c_eval (FormalRV.QParamSpec.QParamSpec.Meaning.resetAt
        width (width - q.val - 1))) := by
  intro ρ
  simpa only [krausApply, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    using (c_eval_resetAt_conj_comm (primitive_pad_comm width primitive valid q outside) ρ).symm

/-- Every existing physical reset Kraus term crosses a disjoint controlled primitive. -/
theorem physical_reset_term (width : Nat) (primitive : Resolved)
    (valid : Valid width primitive) (q : Fin width)
    (outside : q.val ∉ operands primitive) (ψ : Fin 2 → ℂ) (old : Fin 2) :
    let partition := CanonicalPreparation.partition width q.val 1 (by omega)
    Commute (primitive.matrix width)
      ((PreparationExecution.resetKraus ψ old).submatrix partition partition) := by
  dsimp only
  rw [CanonicalPaddedOperator.reset_operator]
  exact primitive_pad_comm width primitive valid q outside _

#verify_clean axis_pad_comm
#verify_clean primitive_pad_comm
#verify_clean primitive_channel_commute
#verify_clean primitive_reset_commute
#verify_clean physical_reset_term

end FormalRV.Compile.SystemPrimitiveChannels
