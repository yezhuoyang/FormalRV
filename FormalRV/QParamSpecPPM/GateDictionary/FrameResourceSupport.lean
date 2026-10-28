import FormalRV.QParamSpecPPM.GateDictionary.FrameDictionary
import FormalRV.QParamPPM.Quarter.GenericQuarterChannel

/-!
# Address obligations discharge the resource premises of Pauli capsules

The actual emitted frame operator commutes with every operation on a resource wire outside
its evaluated factor list. Bounds and distinctness also establish its involution, by reuse of
the sparse Pauli dictionary.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.FrameDictionary

open FormalRV.Framework FormalRV.PauliRotation
open FormalRV.Descent FormalRV.QParamSpecPPM.GateDictionary
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc
open FormalRV.QParamPPM.GenericQuarterChannel
open Matrix

theorem frameMatrix_commutesAt (aenv : ArrEnv) (dim : Nat) (env : VarEnv)
    (ancBase off : GExpr) (P : List PFactorS) (r : Nat)
    (hr : ∀ f ∈ P, (wireOf ancBase off f).eval env aenv ≠ r) :
    CommutesAt (frameMatrix aenv dim env ancBase off P) r := by
  induction P with
  | nil => intro V; simp [frameMatrix]
  | cons f P ih =>
    have hrest : ∀ g ∈ P, (wireOf ancBase off g).eval env aenv ≠ r :=
      fun g hg ↦ hr g (List.mem_cons_of_mem f hg)
    have hf := hr f (List.mem_cons_self)
    have hc : frameMatrix aenv dim env ancBase off (f :: P) =
        frameMatrix aenv dim env ancBase off P *
          pad_u dim ((wireOf ancBase off f).eval env aenv) (pauliMatrix f.kind) := by
      simp [frameMatrix]
    rw [hc]
    intro V
    rw [Matrix.mul_assoc, pad_u_disjoint_comm' _ _ _ _ _ hf,
      ← Matrix.mul_assoc, ih hrest V, Matrix.mul_assoc]

theorem frameMatrix_involution (aenv : ArrEnv) (dim : Nat) (env : VarEnv)
    (ancBase off : GExpr) (P : List PFactorS)
    (hd : (P.map (fun f ↦ (wireOf ancBase off f).eval env aenv)).Nodup)
    (hw : ∀ f ∈ P, (wireOf ancBase off f).eval env aenv < dim) :
    frameMatrix aenv dim env ancBase off P * frameMatrix aenv dim env ancBase off P = 1 := by
  rw [frameMatrix_axis aenv dim env ancBase off P hd hw]
  let R := Dictionary.revPerm dim
  let U := axisMat dim (P.map (fun f ↦
    ⟨(wireOf ancBase off f).eval env aenv, f.kind⟩))
  have hR : R * R = 1 := Dictionary.revPerm_mul_self dim
  have hU : U * U = 1 := axisMat_mul_self dim _
  have hRR : ∀ M : Square dim, R * (R * M) = M := by
    intro M; rw [← Matrix.mul_assoc, hR, Matrix.one_mul]
  have hUU : ∀ M : Square dim, U * (U * M) = M := by
    intro M; rw [← Matrix.mul_assoc, hU, Matrix.one_mul]
  change (R * U * R) * (R * U * R) = 1
  simp only [Matrix.mul_assoc, hRR, hUU, hR]

#verify_clean FormalRV.QParamSpecPPM.FrameDictionary.frameMatrix_commutesAt
#verify_clean FormalRV.QParamSpecPPM.FrameDictionary.frameMatrix_involution

end FormalRV.QParamSpecPPM.FrameDictionary
