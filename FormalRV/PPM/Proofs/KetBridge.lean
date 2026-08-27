/-
  FormalRV.PPM.Proofs.KetBridge
  ─────────────────────────────
  **FROM "THE CIRCUIT IMPLEMENTS `U`" TO "THE `ensures` KET HOLDS".**

  Every channel result in this lane has the shape

      forgetRest dim rs (c_eval C ρ)  =  U · ρ · U†

  and every `ensures` column is a `Ket`.  `satisfiesKetStab` is the arm that joins them:

      forgetRest dim rs ρ  =  forgetRest dim rs (toVec kt · toVec ktᴴ)

  ★ THE BRIDGE IS ONE STEP, AND IT IS THE SAME STEP EVERY ROW NEEDS: if the gate maps the `assumes`
  VECTOR to the `ensures` VECTOR, then the channel maps the `assumes` DENSITY to the `ensures`
  density, because `U (ψ ψᴴ) U† = (Uψ)(Uψ)ᴴ`.  What remains per row is a statement about VECTORS —
  `CNOT |u,v⟩ = |u, u⊕v⟩`, `H |v⟩ = Σ_b (−1)^{vb}/√2 |b⟩` — which is ordinary linear algebra and
  carries no circuit, no branch and no record.

  ## ⚠ WHY THE HYPOTHESIS IS STATED UNDER `forgetRest` ON BOTH SIDES

  A version taking `forgetRest rs (c_eval C ρ) = U ρ U†` on the nose would additionally need
  `forgetRest rs (toVec · toVecᴴ) = toVec · toVecᴴ` — true (the ket gives every unnamed wire `|0⟩`)
  but an extra obligation at every call site.  Forgetting on both sides costs nothing and discharges
  it structurally.
-/
import FormalRV.QParamSpec.QParamMeaning

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.PPM.Proofs.KetBridge

open FormalRV.Framework
open Matrix
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning

/-! ## §1 ★★★★★★ **THE BRIDGE** -/

/-- A conjugation of a pure state is the outer product of the transformed vector. -/
theorem conj_pure (dim : Nat) (U : Square dim) (ψ : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) :
    U * (ψ * ψᴴ) * Uᴴ = (U * ψ) * (U * ψ)ᴴ := by
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- ★★★★★★ **IF THE GATE MAPS THE `assumes` VECTOR TO THE `ensures` VECTOR, THE KET ARM HOLDS.** -/
theorem satisfiesKetStab_of_vec (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (kt : Ket)
    (ρ : DensityMat dim) (U : Square dim) (ψ : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ)
    (hU : U * ψ = Ket.toVec de fuel c dim kt)
    (hchan : forgetRest dim (restWires dim (Ket.wires de fuel c kt)) ρ
      = forgetRest dim (restWires dim (Ket.wires de fuel c kt)) (U * (ψ * ψᴴ) * Uᴴ)) :
    satisfiesKetStab de fuel c dim kt ρ := by
  show forgetRest dim (restWires dim (Ket.wires de fuel c kt)) ρ
      = forgetRest dim (restWires dim (Ket.wires de fuel c kt))
        (Ket.toVec de fuel c dim kt * (Ket.toVec de fuel c dim kt)ᴴ)
  rw [hchan, conj_pure, hU]

/-- ★ The composite form: a gate that is the product of per-trip unitaries (what the loop rule
returns) meets the ket arm as soon as the PRODUCT maps the input vector to the target. -/
theorem satisfiesKetStab_of_prod (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (kt : Ket)
    (ρ : DensityMat dim) (U V : Square dim) (ψ : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ)
    (hUV : (U * V) * ψ = Ket.toVec de fuel c dim kt)
    (hchan : forgetRest dim (restWires dim (Ket.wires de fuel c kt)) ρ
      = forgetRest dim (restWires dim (Ket.wires de fuel c kt))
        ((U * V) * (ψ * ψᴴ) * (U * V)ᴴ)) :
    satisfiesKetStab de fuel c dim kt ρ :=
  satisfiesKetStab_of_vec de fuel c dim kt ρ (U * V) ψ hUV hchan

/-! ## §2 ⚠ ANTI-VACUITY — the bridge is not the identity relation

★★ `satisfiesKetStab` would be worthless if it held of every state.  It does not: at a ket that
names EVERY wire the arm is plain density equality (`satisfiesKetStab_eq_full`), so a `U` that maps
`ψ` somewhere else fails it.  §2 records that the bridge's hypothesis `hU` is doing real work by
exhibiting the shape of its failure — the arm reduces to an equation between VECTORS, which is
exactly where a wrong gate shows up. -/

theorem bridge_reduces_to_vectors (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (kt : Ket)
    (U : Square dim) (ψ : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ)
    (hfull : restWires dim (Ket.wires de fuel c kt) = []) :
    satisfiesKetStab de fuel c dim kt (U * (ψ * ψᴴ) * Uᴴ)
      ↔ (U * ψ) * (U * ψ)ᴴ
          = Ket.toVec de fuel c dim kt * (Ket.toVec de fuel c dim kt)ᴴ := by
  rw [satisfiesKetStab_eq_full de fuel c dim kt _ hfull, conj_pure]

#print axioms satisfiesKetStab_of_vec
#print axioms bridge_reduces_to_vectors

end FormalRV.PPM.Proofs.KetBridge
