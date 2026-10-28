import FormalRV.QParamPPM.Pauli.PauliBasisConjugation

/-!
# Adjoints and resource commutation of emitted Pauli products

This module proves adjoint and commutation facts for the same emitted Pauli product: the Pauli matrices
are self-adjoint (`pauliMatrix_adjoint`, `paulis_adjoint`), products compose by `paulis_append` and
`paulis_append_za`, a single X is `paulis_x`, and `halfProj_comm_resource` commutes the measurement
half-projector with a resource away from its support.
-/

set_option autoImplicit false

namespace FormalRV.QParamPPM.PauliProductResources

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.PPM.Prog
open FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.QParamPPM.PauliBasisConjugation
open FormalRV.QParamSpecPPM.GateDictionary FormalRV.QParamSpecPPM.Junk
open Matrix

theorem pauliMatrix_adjoint (k : PKind) : (pauliMatrix k)ᴴ = pauliMatrix k := by
  cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauliMatrix, σx, σy, σz, Matrix.conjTranspose_apply]

theorem paulis_adjoint (dim : Nat) (P : PauliProduct)
    (hd : (P.map PFactor.qubit).Nodup) : (paulis dim P)ᴴ = paulis dim P := by
  induction P with
  | nil => simp
  | cons f P ih =>
    obtain ⟨hf, ht⟩ := List.nodup_cons.mp hd
    rw [paulis_cons, Matrix.conjTranspose_mul, ih ht, pad_u_conjTranspose,
      pauliMatrix_adjoint]
    exact pad_comm_product dim f.qubit (pauliMatrix f.kind) P
      (fun f ↦ pauliMatrix f.kind) hf

theorem paulis_append (dim : Nat) (P Q : PauliProduct) :
    paulis dim (P ++ Q) = paulis dim Q * paulis dim P := by
  simp [paulis, List.map_append, List.reverse_append, List.prod_append]

theorem paulis_append_za (dim A : Nat) (P : PauliProduct) :
    paulis dim (P ++ [⟨A, .z⟩]) = pad_u dim A σz * paulis dim P := by
  simp [paulis_append, paulis_cons, pauliMatrix]

theorem paulis_x (dim A : Nat) : paulis dim [⟨A, .x⟩] = pad_u dim A σx := by
  simp [paulis_cons, pauliMatrix]

theorem halfProj_comm_resource (dim w : Nat) (P : PauliProduct)
    (hw : w ∉ P.map PFactor.qubit) (N : Matrix (Fin 2) (Fin 2) ℂ) (b : Bool) :
    halfProj dim (FormalRV.QParamPPM.LadderConjugation.signOf b) (paulis dim P) *
      pad_u dim w N = pad_u dim w N *
      halfProj dim (FormalRV.QParamPPM.LadderConjugation.signOf b) (paulis dim P) := by
  apply halfProj_comm
  exact (pad_comm_product dim w N P (fun f ↦ pauliMatrix f.kind) hw).symm

#verify_clean FormalRV.QParamPPM.PauliProductResources.paulis_adjoint
#verify_clean FormalRV.QParamPPM.PauliProductResources.paulis_append_za
#verify_clean FormalRV.QParamPPM.PauliProductResources.halfProj_comm_resource

end FormalRV.QParamPPM.PauliProductResources
