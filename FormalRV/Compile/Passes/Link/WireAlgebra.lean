import FormalRV.Compile.Passes.Fuse.FusionAlgebra
import FormalRV.Compile.Injection.NamedInjectionPreparation
import FormalRV.QParamPPM.CczTeleport.Capsule
import FormalRV.QParamPPM.Pauli.PauliMeasurementChannel

/-!
# Channel states read through a wiring

`c_eval` acts on states whose first wire is the most significant bit; the branch semantics of
`.qppm` acts on states whose first wire is the least significant one.  `rv` converts between them.
Pauli products survive the conversion (`rv_paulis`), and an operator on wires that a wiring
(`WireView.Wiring`) carries to logical wires acts there as the logical operator (`view_conj`).
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Link

open Matrix
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.PPM.Prog (PKind PFactor PauliProduct)
open FormalRV.QParamPPM (MagicSpecies)
open FormalRV.QParamPPM.CczTeleport (rv rv_mul rv_one rv_add rv_smul rv_zero rv_rv rv_conjTranspose
  rv_wireOp)
open FormalRV.QParamPPM.MeasureResetCore FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.QParamPPM.PauliBasisConjugation (paulis pad_comm_product)
open FormalRV.QParamSpecPPM.GateDictionary (pauliMatrix)
open FormalRV.QParamSpecPPM.Junk
open FormalRV.Compile.Passes.WireView
open FormalRV.Compile.Passes.Fusion (col)
open FormalRV.Compile.CanonicalSourceExecution (Word product)
open FormalRV.Compile.PreparationExecution (arity ket)

variable {dim lw : Nat}

/-! ## Conjugation and Pauli products -/

theorem rv_conjBy (M : Square dim) (τ : DensityMat dim) :
    rv dim (conjBy M τ) = rv dim M * rv dim τ * (rv dim M)ᴴ := by
  simp only [conjBy, rv_mul, rv_conjTranspose]

theorem pauliBQ_matrix (k : PKind) :
    (FormalRV.Compile.SignedPauliMatrix.pauliBQ
    (FormalRV.Compile.CodeInterpretation.kindPauli k)).toMatrix =
      pauliMatrix k := by
  cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;> rfl

/-- The Pauli words of a list of channel wires. -/
def groundWords (P : PauliProduct) : List Word := P.map fun f ↦ (f.kind, f.qubit)

theorem rv_product (P : PauliProduct) (hw : ∀ f ∈ P, f.qubit < dim) :
    rv dim (product dim (groundWords P)) =
      (P.map fun f ↦ pad_u dim f.qubit (pauliMatrix f.kind)).prod := by
  induction P with
  | nil => simp [groundWords, product, rv_one]
  | cons f P ih =>
      have hf := hw f (List.mem_cons_self ..)
      have ih := ih fun g hg ↦ hw g (List.mem_cons_of_mem _ hg)
      simp only [groundWords, product, List.map_cons, List.prod_cons, List.map_map] at ih ⊢
      rw [rv_mul, ih]
      congr 1
      have := signedMatrix_logicalWord dim f.kind ⟨f.qubit, hf⟩
      simp only at this
      rw [this, rv_wireOp, pauliBQ_matrix]

/-- On distinct wires the emitted order of a Pauli product is the written order. -/
theorem paulis_eq_prod (P : PauliProduct) (hd : (P.map PFactor.qubit).Nodup) :
    paulis dim P = (P.map fun f ↦ pad_u dim f.qubit (pauliMatrix f.kind)).prod := by
  induction P with
  | nil => simp [paulis]
  | cons f P ih =>
      rw [List.map_cons, List.nodup_cons] at hd
      have hc := pad_comm_product dim f.qubit (pauliMatrix f.kind) P
        (fun f ↦ pauliMatrix f.kind) hd.1
      have ih := ih hd.2
      simp only [paulis, List.map_cons, List.reverse_cons, List.prod_append, List.prod_cons,
        List.prod_nil, Matrix.mul_one] at ih hc ⊢
      rw [← hc, ih]

theorem rv_paulis (P : PauliProduct) (hd : (P.map PFactor.qubit).Nodup)
    (hw : ∀ f ∈ P, f.qubit < dim) : rv dim (paulis dim P) = product dim (groundWords P) := by
  rw [paulis_eq_prod P hd, ← rv_product P hw, rv_rv]

/-- An operator of the channel semantics that a wiring lifts, read through the wiring. -/
theorem view_conj {ω : Wiring lw dim} {M : Square dim} {A : Matrix (Fin (2 ^ lw)) (Fin (2 ^ lw)) ℂ}
    (h : ω.Lifts (rv dim M) A) (τ : DensityMat dim) :
    ω.view (rv dim (conjBy M τ)) = A * ω.view (rv dim τ) * Aᴴ := by
  rw [rv_conjBy, ω.lifts_conj h (ω.lifts_conjTranspose h)]

end FormalRV.Compile.Passes.Link
