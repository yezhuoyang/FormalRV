import FormalRV.QParam.EmbedIsAMap
import FormalRV.Core.UnitarySem.WirePermutation
import FormalRV.Core.DensitySem

/-!
# Renaming wires conjugates the semantics

For a permutation `σ` of the `dim` wires (`permWire σ`, the identity beyond `dim`), renaming every
wire of a unitary circuit conjugates its matrix by the basis permutation `permOp σ`
(`uc_eval_renameWires`), and renaming every wire of a program, its measured wires included,
conjugates its channel (`c_eval_renameWires`):

    c_eval (Com.renameWires (permWire σ) C) (P ρ P†) = P (c_eval C ρ) P†,   P = permOp σ.

This is the semantic half of a placement through a non-affine wire map: a placed callee is its
body with its qubit wires renamed (`EmbedIsAMap.Com.renameWires`), and its action transports.
-/

set_option autoImplicit false

namespace FormalRV.QParam.EmbedMap

open Matrix
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParam.EmbedMap.FormalRV.Framework.UCom (renameWires)
open FormalRV.QParam.EmbedMap.FormalRV.Framework.Com (renameWires)

section

variable {dim : Nat} (σ : Equiv.Perm (Fin dim))

/-- **Renaming a circuit's wires conjugates its matrix.** -/
theorem uc_eval_renameWires :
    ∀ u : BaseUCom dim,
      uc_eval (UCom.renameWires (permWire σ) u) = permOp σ * uc_eval u * (permOp σ)ᴴ
  | .seq a b => by
      simp only [UCom.renameWires, uc_eval]
      rw [uc_eval_renameWires a, uc_eval_renameWires b]
      exact (permOp_conj_mul σ _ _).symm
  | .app1 u n => by
      cases u with
      | R θ ϕ lam =>
          simp only [UCom.renameWires, uc_eval, ueval_r]
          exact (permOp_pad_u σ n _).symm
  | .app2 _ m n => by
      simp only [UCom.renameWires, uc_eval, ueval_cnot]
      exact (permOp_pad_ctrl σ m n _).symm
  | .app3 _ _ _ _ => by
      simp only [UCom.renameWires, uc_eval, Matrix.mul_zero, Matrix.zero_mul]

/-- **Renaming a program's wires conjugates its channel.** -/
theorem c_eval_renameWires :
    ∀ (C : BaseCom dim) (ρ : DensityMat dim),
      c_eval (Com.renameWires (permWire σ) C) (permOp σ * ρ * (permOp σ)ᴴ) =
        permOp σ * c_eval C ρ * (permOp σ)ᴴ
  | .cskip, ρ => rfl
  | .useq a b, ρ => by
      simp only [Com.renameWires, c_eval]
      rw [c_eval_renameWires a ρ, c_eval_renameWires b]
  | .embedU u, ρ => by
      simp only [Com.renameWires, c_eval, uc_eval_renameWires σ u]
      have h := permOp_conjTranspose_mul σ
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc permOp σ * uc_eval u * (permOp σ)ᴴ * (permOp σ * ρ * (permOp σ)ᴴ) *
            (permOp σ * ((uc_eval u)ᴴ * (permOp σ)ᴴ))
          = permOp σ * uc_eval u * ((permOp σ)ᴴ * permOp σ) * ρ * ((permOp σ)ᴴ * permOp σ) *
            (uc_eval u)ᴴ * (permOp σ)ᴴ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [h, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  | .meas n c₁ c₂, ρ => by
      simp only [Com.renameWires, c_eval]
      have h := permOp_conjTranspose_mul σ
      have hp : ∀ b : Bool, BaseUCom.proj (permWire σ n) dim b * (permOp σ * ρ * (permOp σ)ᴴ) *
          (BaseUCom.proj (permWire σ n) dim b)ᴴ =
          permOp σ * (BaseUCom.proj n dim b * ρ * (BaseUCom.proj n dim b)ᴴ) * (permOp σ)ᴴ := by
        intro b
        rw [← permOp_proj σ n b, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose]
        calc permOp σ * BaseUCom.proj n dim b * (permOp σ)ᴴ * (permOp σ * ρ * (permOp σ)ᴴ) *
              (permOp σ * ((BaseUCom.proj n dim b)ᴴ * (permOp σ)ᴴ))
            = permOp σ * BaseUCom.proj n dim b * ((permOp σ)ᴴ * permOp σ) * ρ *
              ((permOp σ)ᴴ * permOp σ) * (BaseUCom.proj n dim b)ᴴ * (permOp σ)ᴴ := by
                simp only [Matrix.mul_assoc]
          _ = _ := by rw [h, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      rw [hp true, hp false, c_eval_renameWires c₁, c_eval_renameWires c₂, Matrix.mul_add,
        Matrix.add_mul]

end

#verify_clean uc_eval_renameWires
#verify_clean c_eval_renameWires

end FormalRV.QParam.EmbedMap
