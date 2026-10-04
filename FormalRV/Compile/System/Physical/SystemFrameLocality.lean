import FormalRV.Compile.System.Physical.SystemNativePairs
import FormalRV.Compile.System.Physical.SystemSinglePermutation
import FormalRV.Compile.System.Physical.SystemFrameNative

/-! A signed frame commutes with every existing physical primitive outside its support.
The arbitrary single-wire matrix law includes nonunitary reset Kraus terms. No matrix
commutation premise, separability assumption or numerical matrix comparison is needed. -/
namespace FormalRV.Compile.SystemFrameLocality

open Matrix FormalRV.Framework FormalRV.Framework.PauliSem FormalRV.PauliRotation
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpecSys FormalRV.QParamPPM.Instrument
open SignedPauliMatrix SystemNativeIdentity SystemNativePairs SystemNativeLocality
open SystemInstrumentQuantum SystemInstrumentTransport
set_option autoImplicit false

variable {width : Nat}

theorem axis (word : PauliString) (q : Fin width) (kind : FormalRV.PPM.Prog.PKind)
    (outside : pauliAt word q.val = .I) :
    Commute (signedMatrix width word) (axisMat width [⟨q.val, kind⟩]) := by
  have disjoint : (fun i ↦ pauliAC (pauliBQ (pauliAt word i))
      (kindFn [⟨q.val, kind⟩] i)) = fun _ ↦ false := by
    funext i
    rw [kindFn_single]
    by_cases same : q.val = i
    · rw [if_pos same, ← same, outside]
      cases kind <;> rfl
    · rw [if_neg same]
      cases pauliAt word i <;> rfl
  have commutes := opsMat_mul_sign width (fun i ↦ pauliBQ (pauliAt word i))
    (kindFn [⟨q.val, kind⟩])
  rw [disjoint] at commutes
  simp only [List.countP_false, Function.const_apply, pow_zero, one_smul] at commutes
  show signedMatrix width word * axisMat width [⟨q.val, kind⟩] =
    axisMat width [⟨q.val, kind⟩] * signedMatrix width word
  simpa only [signedMatrix, axisMat, Matrix.smul_mul, Matrix.mul_smul] using
    congrArg (fun matrix ↦ phaseScalar word.phase • matrix) commutes

theorem pad (word : PauliString) (q : Fin width) (outside : pauliAt word q.val = .I) :
    PadComm width (width - q.val - 1) (signedMatrix width word) := by
  intro matrix
  rw [SystemSinglePermutation.padded_expansion width q matrix]
  exact ((((Commute.one_right _).smul_right _).add_right
    ((axis word q .x outside).smul_right _)).add_right
    ((axis word q .y outside).smul_right _)).add_right
    ((axis word q .z outside).smul_right _)

theorem physical (word : PauliString) (action : Identity width) (valid : Valid action)
    (outside : ∀ q ∈ wires action, pauliAt word q.val = .I) :
    SystemInstrumentOutcomes.Commutes (unitary (signedMatrix width word)) action.step := by
  cases action with
  | single q gate =>
    exact unitaries _ _ (pad word q (outside q (by simp [wires])) _)
  | cnot control target =>
    exact unitaries _ _ (cnot_right _ control target valid
      (pad word control (outside control (by simp [wires])))
      (pad word target (outside target (by simp [wires]))))
  | prepare qs | retire qs =>
    exact SystemInstrumentCommutation.channels _ _
      (unitary_resets _ qs (fun q member ↦ pad word q (outside q member)))
  | measure q reg index =>
    exact unitary_measurement _ _ (opsMat_hermitian _ _)
      (axis word q .z (outside q (by simp [wires]))) reg index
  | service => exact SystemNativeCommutation.service_right _

theorem frames (left right : PauliString)
    (outside : ∀ q : Fin width, pauliAt left q.val = .I ∨ pauliAt right q.val = .I) :
    Commute (signedMatrix width left) (signedMatrix width right) := by
  have count : (List.range width).countP (fun i ↦
      pauliAC (pauliBQ (pauliAt left i)) (pauliBQ (pauliAt right i))) = 0 := by
    apply List.countP_eq_zero.mpr
    intro i member
    obtain first | second := outside ⟨i, List.mem_range.mp member⟩
    · rw [first]
      cases pauliAt right i <;> simp [pauliBQ, pauliAC]
    · rw [second]
      cases pauliAt left i <;> simp [pauliBQ, pauliAC]
  have commutes := opsMat_mul_sign width (fun i ↦ pauliBQ (pauliAt left i))
    (fun i ↦ pauliBQ (pauliAt right i))
  rw [count, pow_zero, one_smul] at commutes
  show signedMatrix width left * signedMatrix width right =
    signedMatrix width right * signedMatrix width left
  simp only [signedMatrix, Matrix.smul_mul, Matrix.mul_smul, smul_smul, commutes]
  rw [mul_comm (phaseScalar left.phase) (phaseScalar right.phase)]

#verify_clean axis
#verify_clean pad
#verify_clean physical
#verify_clean frames

end FormalRV.Compile.SystemFrameLocality
