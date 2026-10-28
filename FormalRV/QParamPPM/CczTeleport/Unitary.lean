import FormalRV.QParamPPM.CczTeleport.Capsule

/-!
# `CCZ` on three padded `Z`s is a unitary on its three wires

`cczP a b c` is Hermitian and an involution, so unitary (`cczP_unitary`); it commutes with every
operator on another wire (`cczP_within`).
-/

set_option autoImplicit false

namespace FormalRV.QParamPPM.CczTeleport

open Matrix
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.QParamPPM.GenericQuarterChannel
open FormalRV.Compile.Passes.Fusion FormalRV.QParamPPM.CczTeleport
open FormalRV.Framework.EightTToCCZ (cczPhase)

variable {n : Nat}

theorem eproj_herm {P : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hP : Pᴴ = P) (b : Bool) :
    (eproj P b)ᴴ = eproj P b := by
  cases b <;>
    simp [eproj, eigP, eigM, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_sub, hP]

theorem E3_herm {A B C : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (h : Tri A B C) (hA : Aᴴ = A)
    (hB : Bᴴ = B) (hC : Cᴴ = C) (a b c : Bool) : (E3 A B C a b c)ᴴ = E3 A B C a b c := by
  simp only [E3, Matrix.conjTranspose_mul, eproj_herm hA, eproj_herm hB, eproj_herm hC]
  rw [eproj_comm h.ab, ← Matrix.mul_assoc, eproj_comm h.ac, Matrix.mul_assoc, eproj_comm h.bc,
    ← Matrix.mul_assoc]

theorem cczPhase_star (a b c : Bool) : star (cczPhase a b c) = cczPhase a b c := by
  cases a <;> cases b <;> cases c <;> simp [cczPhase]

theorem cczPhase_sq (a b c : Bool) : cczPhase a b c * cczPhase a b c = 1 := by
  cases a <;> cases b <;> cases c <;> simp [cczPhase]

theorem ccz3_herm {A B C : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (h : Tri A B C) (hA : Aᴴ = A)
    (hB : Bᴴ = B) (hC : Cᴴ = C) : (ccz3 A B C)ᴴ = ccz3 A B C := by
  simp only [ccz3, diag3, Fintype.sum_bool, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    E3_herm h hA hB hC, cczPhase_star]

theorem ccz3_sq {A B C : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (h : Tri A B C) :
    ccz3 A B C * ccz3 A B C = 1 := by
  rw [ccz3, diag3_mul h, ← diag3_one h]
  exact diag3_congr fun a b c ↦ cczPhase_sq a b c

theorem tri_pad3 {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Tri (pad_u n a σz) (pad_u n b σz) (pad_u n c σz) :=
  have nx : ∀ {u v : Fin n}, u ≠ v → (u : Nat) ≠ v := fun h e ↦ h (Fin.ext e)
  ⟨pad_u_σz_sq a.2, pad_u_σz_sq b.2, pad_u_σz_sq c.2,
    pad_u_disjoint_comm' n b a σz σz (Ne.symm (nx hab)),
    pad_u_disjoint_comm' n c a σz σz (Ne.symm (nx hac)),
    pad_u_disjoint_comm' n c b σz σz (Ne.symm (nx hbc))⟩

/-- `CCZ` on three distinct wires is unitary. -/
theorem cczP_unitary {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (cczP a b c)ᴴ * cczP a b c = 1 := by
  have hz : ∀ q : Fin n, (pad_u n q σz)ᴴ = pad_u n q σz := fun q ↦ by
    rw [pad_u_conjTranspose, σz_conjTranspose]
  rw [cczP, ccz3_herm (tri_pad3 hab hac hbc) (hz a) (hz b) (hz c), ccz3_sq (tri_pad3 hab hac hbc)]

/-- `CCZ` acts within its three wires. -/
theorem cczP_within (a b c : Fin n) : Within [(a : Nat), b, c] (cczP a b c) :=
  Within.diag3' (Within.pad (by simp) _) (Within.pad (by simp) _) (Within.pad (by simp) _) _

end FormalRV.QParamPPM.CczTeleport
