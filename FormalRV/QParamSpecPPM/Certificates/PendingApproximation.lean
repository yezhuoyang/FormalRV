import FormalRV.QParamSpecPPM.Semantics.Approximation
import FormalRV.Descent.CoherentPPM
import FormalRV.Descent.DictionaryLeg

/-!
# Quantum invariant for the actual compiler's pending rotations

An open run has its existing `RotN.denoteSeq` semantics. It is not synthesized at a sequence
boundary. The invariant compares the emitted prefix followed by this ideal residual with the
source followed by resource junk. Consequently a rotation is charged only when it is flushed.
All physical commands below use the existing `BaseCom.c_eval`; final frame corrections belong
to the local flush capsule and cannot be left as a caller obligation.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.PendingApproximation

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.Descent
open FormalRV.QParamSpecPPM.Junk
open Matrix
open scoped Matrix.Norms.L2Operator

/-- The existing rotation-list matrix acting on a full density matrix, including spectators.
`Dictionary.revPerm` is the existing LSB-to-MSB basis bridge; physical wire labels stay fixed. -/
noncomputable def idealRotations (dim : Nat) (env : VarEnv) (aenv : ArrEnv) (off : Nat)
    (rs : List RotSym) (ρ : DensityMat dim) : DensityMat dim :=
  let U := Dictionary.revPerm dim *
    RotN.denoteSeq dim (rs.map (RotSym.eval env aenv off)) * Dictionary.revPerm dim
  U * ρ * Uᴴ

/-- Only the rotations of an open run affect its ideal quantum semantics. -/
noncomputable def ideal (dim : Nat) (env : VarEnv) (aenv : ArrEnv) (off : Nat)
    (p : PendingRun) : DensityMat dim → DensityMat dim :=
  idealRotations dim env aenv off p.rots

@[simp] theorem idealRotations_nil (dim : Nat) (env : VarEnv) (aenv : ArrEnv)
    (off : Nat) (ρ : DensityMat dim) : idealRotations dim env aenv off [] ρ = ρ := by
  simp [idealRotations, Dictionary.revPerm_mul_self]

@[simp] theorem ideal_emptyAt (dim : Nat) (env : VarEnv) (aenv : ArrEnv)
    (off : Nat) (base : GExpr) (ρ : DensityMat dim) :
    ideal dim env aenv off (.emptyAt base) ρ = ρ := by
  simp [ideal, PendingRun.emptyAt]

theorem idealRotations_append (dim : Nat) (env : VarEnv) (aenv : ArrEnv) (off : Nat)
    (rs ss : List RotSym) (ρ : DensityMat dim) :
    idealRotations dim env aenv off (rs ++ ss) ρ =
      idealRotations dim env aenv off ss (idealRotations dim env aenv off rs ρ) := by
  simp only [idealRotations, List.map_append, RotN.denoteSeq_append]
  rw [← Dictionary.revPerm_conj_mul]
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem ideal_push (dim : Nat) (env : VarEnv) (aenv : ArrEnv) (off : Nat)
    (p : PendingRun) (c : Circ) (rs : List RotSym) (ρ : DensityMat dim) :
    ideal dim env aenv off (p.push c rs) ρ =
      idealRotations dim env aenv off rs (ideal dim env aenv off p ρ) :=
  idealRotations_append dim env aenv off p.rots rs ρ

/-- The residual is ideal on BOTH sides of a recursive compiler step. In particular, the
intermediate residual in `seq` cancels by substitution, not by inverting an approximation. -/
noncomputable def PendingBound (dim : Nat) (env : VarEnv) (aenv : ArrEnv) (off : Nat)
    (W : List Nat) (pin pout : PendingRun) (Cp Cs : BaseCom dim)
    (J : DensityMat dim → DensityMat dim) (ε : ℝ) : Prop :=
  ∀ ρ, CleanOn dim W ρ →
    ‖ideal dim env aenv off pout (c_eval Cp ρ) -
      J (c_eval Cs (ideal dim env aenv off pin ρ))‖ ≤ ε * ‖ρ‖

variable {dim : Nat} {env : VarEnv} {aenv : ArrEnv} {off : Nat}

/-- With no residual at either end, this is exactly the existing lowering relation. -/
theorem empty_iff {W : List Nat} {b₁ b₂ : GExpr} {Cp Cs : BaseCom dim}
    {J : DensityMat dim → DensityMat dim} {ε : ℝ} :
    PendingBound dim env aenv off W (.emptyAt b₁) (.emptyAt b₂) Cp Cs J ε ↔
      ApproxLowersUpToJunkOn W Cp Cs J ε := by
  simp only [PendingBound, ideal_emptyAt, ApproxLowersUpToJunkOn]

/-- A source skip leaves the ideal residual unchanged and emits no command. -/
theorem skip (W : List Nat) (p : PendingRun) :
    PendingBound dim env aenv off W p p Com.cskip Com.cskip id 0 := by
  intro ρ _
  simp [c_eval]

/-- The only quantum obligation at a run leaf is its dictionary identity on arbitrary inputs.
It is local to the leaf, independent of the pending prefix and of all surrounding syntax. -/
theorem push {W : List Nat} (p : PendingRun) (c : Circ) (rs : List RotSym)
    (Cs : BaseCom dim)
    (hdict : ∀ ρ, idealRotations dim env aenv off rs ρ = c_eval Cs ρ) :
    PendingBound dim env aenv off W p (p.push c rs) Com.cskip Cs id 0 := by
  intro ρ _
  simp [ideal_push, hdict, c_eval]

/-- Sequence two actual emitted prefixes. The residual in the middle is never flushed, so
its synthesis error is not counted twice. Resource freshness and amplification remain explicit. -/
theorem seq {W W₁ W₂ : List Nat} {p₀ p₁ p₂ : PendingRun}
    {Cp₁ Cp₂ Cs₁ Cs₂ : BaseCom dim} {J₁ J₂ : DensityMat dim → DensityMat dim}
    {ε₁ ε₂ K₁ L₂ : ℝ}
    (h₁ : PendingBound dim env aenv off W₁ p₀ p₁ Cp₁ Cs₁ J₁ ε₁)
    (h₂ : PendingBound dim env aenv off W₂ p₁ p₂ Cp₂ Cs₂ J₂ ε₂)
    (hcomm : JunkCommutesWith J₁ Cs₂)
    (hW₁ : ∀ ρ, CleanOn dim W ρ → CleanOn dim W₁ ρ)
    (hpres : ∀ ρ, CleanOn dim W ρ → CleanOn dim W₂ (c_eval Cp₁ ρ))
    (hε₂ : 0 ≤ ε₂) (hL₂ : 0 ≤ L₂)
    (hbound : ∀ ρ, CleanOn dim W ρ → ‖c_eval Cp₁ ρ‖ ≤ K₁ * ‖ρ‖)
    (hlip : ∀ σ τ, ‖J₂ (c_eval Cs₂ σ) - J₂ (c_eval Cs₂ τ)‖ ≤ L₂ * ‖σ - τ‖) :
    PendingBound dim env aenv off W p₀ p₂ (Com.useq Cp₁ Cp₂) (Com.useq Cs₁ Cs₂)
      (J₂ ∘ J₁) (L₂ * ε₁ + ε₂ * K₁) := by
  intro ρ hρ
  change ‖ideal dim env aenv off p₂ (c_eval Cp₂ (c_eval Cp₁ ρ)) -
    J₂ (J₁ (c_eval Cs₂ (c_eval Cs₁ (ideal dim env aenv off p₀ ρ))))‖ ≤ _
  rw [← hcomm]
  calc
    _ ≤ ‖ideal dim env aenv off p₂ (c_eval Cp₂ (c_eval Cp₁ ρ)) -
          J₂ (c_eval Cs₂ (ideal dim env aenv off p₁ (c_eval Cp₁ ρ)))‖ +
        ‖J₂ (c_eval Cs₂ (ideal dim env aenv off p₁ (c_eval Cp₁ ρ))) -
          J₂ (c_eval Cs₂ (J₁ (c_eval Cs₁ (ideal dim env aenv off p₀ ρ))))‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ε₂ * ‖c_eval Cp₁ ρ‖ + L₂ *
        ‖ideal dim env aenv off p₁ (c_eval Cp₁ ρ) -
          J₁ (c_eval Cs₁ (ideal dim env aenv off p₀ ρ))‖ :=
      add_le_add (h₂ _ (hpres ρ hρ)) (hlip _ _)
    _ ≤ ε₂ * (K₁ * ‖ρ‖) + L₂ * (ε₁ * ‖ρ‖) :=
      add_le_add (mul_le_mul_of_nonneg_left (hbound ρ hρ) hε₂)
        (mul_le_mul_of_nonneg_left (h₁ ρ (hW₁ ρ hρ)) hL₂)
    _ = (L₂ * ε₁ + ε₂ * K₁) * ‖ρ‖ := by ring

/-- A flush is the sole point where an ideal pending run is replaced by its physical PPM
implementation. Its local capsule must include the final software-frame correction. -/
theorem flush {W : List Nat} (p : PendingRun) (base : GExpr) (Cp : BaseCom dim)
    (J : DensityMat dim → DensityMat dim) (ε : ℝ)
    (hlocal : ∀ ρ, CleanOn dim W ρ →
      ‖c_eval Cp ρ - J (ideal dim env aenv off p ρ)‖ ≤ ε * ‖ρ‖) :
    PendingBound dim env aenv off W p (.emptyAt base) Cp Com.cskip J ε := by
  simpa only [PendingBound, ideal_emptyAt, c_eval] using! hlocal

/-- Close the compiler's final residual and obtain the ordinary approximation relation used
by parsed QParamSpecPPM rows. There is no whole-program lowering premise here. -/
theorem finish {W W₁ W₂ : List Nat} {p : PendingRun} {base : GExpr}
    {Cp Cf Cs : BaseCom dim} {J Jf : DensityMat dim → DensityMat dim}
    {ε εf K L : ℝ}
    (hprefix : PendingBound dim env aenv off W₁ PendingRun.empty p Cp Cs J ε)
    (hflush : PendingBound dim env aenv off W₂ p (.emptyAt base) Cf Com.cskip Jf εf)
    (hW₁ : ∀ ρ, CleanOn dim W ρ → CleanOn dim W₁ ρ)
    (hpres : ∀ ρ, CleanOn dim W ρ → CleanOn dim W₂ (c_eval Cp ρ))
    (hεf : 0 ≤ εf) (hL : 0 ≤ L)
    (hbound : ∀ ρ, CleanOn dim W ρ → ‖c_eval Cp ρ‖ ≤ K * ‖ρ‖)
    (hlip : ∀ σ τ, ‖Jf σ - Jf τ‖ ≤ L * ‖σ - τ‖) :
    ApproxLowersUpToJunkOn W (Com.useq Cp Cf) Cs (Jf ∘ J) (L * ε + εf * K) := by
  have h := seq hprefix hflush (fun _ => rfl) hW₁ hpres hεf hL hbound hlip
  have hh := empty_iff.mp h
  simpa only [ApproxLowersUpToJunkOn, c_eval_useq, c_eval] using! hh

#verify_clean FormalRV.QParamSpecPPM.PendingApproximation.push
#verify_clean FormalRV.QParamSpecPPM.PendingApproximation.seq
#verify_clean FormalRV.QParamSpecPPM.PendingApproximation.finish

end FormalRV.QParamSpecPPM.PendingApproximation
