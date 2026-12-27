import FormalRV.QParamSpecPPM.Certificates.RunDictionary
import FormalRV.QParamPPM.RotMergeSoundness
import FormalRV.QParamPPM.Synthesis
import FormalRV.QParamSpecPPM.Certificates.StructuralCertificate

/-!
# Emitted-run approximation from single-rotation capsules

The proof tree composes ONE-rotation implementations. Its error is constructed at each sequence
step; a bound for the complete run is never a premise. The endpoint pins the constructed command
to the existing synthesis adapter and actual pending-run emitter. Thus a certificate for a
different command cannot certify the compiler output.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.FlushCertificate

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM
open FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.PendingApproximation
open scoped Matrix.Norms.L2Operator

/-- A certificate whose sole quantum leaves implement single rotations. The resource wires of
each new leaf must be clean after the physical prefix; only data wires may be reused freely. -/
inductive Certificate (dim : Nat) (env : VarEnv) (aenv : ArrEnv) (off : Nat) :
    List RotSym → List Nat → BaseCom dim → (DensityMat dim → DensityMat dim) → ℝ → Prop where
  | nil (W : List Nat) : Certificate dim env aenv off [] W Com.cskip id 0
  | single (r : RotSym) {W : List Nat} {Cp : BaseCom dim}
      {J : DensityMat dim → DensityMat dim} {ε : ℝ}
      (hlocal : ∀ ρ, CleanOn dim W ρ →
        ‖c_eval Cp ρ - J (idealRotations dim env aenv off [r] ρ)‖ ≤ ε * ‖ρ‖) :
      Certificate dim env aenv off [r] W Cp J ε
  | congr {rs W Cp Cq J ε}
      (h : Certificate dim env aenv off rs W Cp J ε)
      (heq : ∀ ρ, c_eval Cq ρ = c_eval Cp ρ) :
      Certificate dim env aenv off rs W Cq J ε
  | snoc_exact {rs : List RotSym} (r : RotSym) {W W₁ W₂ : List Nat}
      {Cp₁ Cp₂ : BaseCom dim} {J₁ J₂ : DensityMat dim → DensityMat dim}
      (hprefix : Certificate dim env aenv off rs W₁ Cp₁ J₁ 0)
      (hlocal : Certificate dim env aenv off [r] W₂ Cp₂ J₂ 0)
      (commutes : ∀ ρ, idealRotations dim env aenv off [r] (J₁ ρ) =
        J₁ (idealRotations dim env aenv off [r] ρ))
      (initial : ∀ ρ, CleanOn dim W ρ → CleanOn dim W₁ ρ)
      (preserves : ∀ ρ, CleanOn dim W ρ → CleanOn dim W₂ (c_eval Cp₁ ρ)) :
      Certificate dim env aenv off (rs ++ [r]) W (Com.useq Cp₁ Cp₂) (J₂ ∘ J₁) 0
  | snoc {rs : List RotSym} (r : RotSym) {W W₁ W₂ : List Nat}
      {Cp₁ Cp₂ : BaseCom dim} {J₁ J₂ : DensityMat dim → DensityMat dim}
      {ε₁ ε₂ K₁ L₂ : ℝ}
      (hprefix : Certificate dim env aenv off rs W₁ Cp₁ J₁ ε₁)
      (hlocal : ∀ ρ, CleanOn dim W₂ ρ →
        ‖c_eval Cp₂ ρ - J₂ (idealRotations dim env aenv off [r] ρ)‖ ≤ ε₂ * ‖ρ‖)
      (commutes : ∀ ρ, idealRotations dim env aenv off [r] (J₁ ρ) =
        J₁ (idealRotations dim env aenv off [r] ρ))
      (initial : ∀ ρ, CleanOn dim W ρ → CleanOn dim W₁ ρ)
      (preserves : ∀ ρ, CleanOn dim W ρ → CleanOn dim W₂ (c_eval Cp₁ ρ))
      (error_nonneg : 0 ≤ ε₂) (ideal_amp_nonneg : 0 ≤ L₂)
      (target_bound : ∀ ρ, CleanOn dim W ρ → ‖c_eval Cp₁ ρ‖ ≤ K₁ * ‖ρ‖)
      (ideal_lipschitz : ∀ σ τ,
        ‖J₂ (idealRotations dim env aenv off [r] σ) -
          J₂ (idealRotations dim env aenv off [r] τ)‖ ≤ L₂ * ‖σ - τ‖) :
      Certificate dim env aenv off (rs ++ [r]) W (Com.useq Cp₁ Cp₂)
        (J₂ ∘ J₁) (L₂ * ε₁ + ε₂ * K₁)

/-- Encapsulate the single-rotation library into the whole emitted run. -/
theorem Certificate.sound {dim : Nat} {env : VarEnv} {aenv : ArrEnv} {off : Nat}
    {rs : List RotSym} {W : List Nat} {Cp : BaseCom dim}
    {J : DensityMat dim → DensityMat dim} {ε : ℝ}
    (h : Certificate dim env aenv off rs W Cp J ε) :
    ∀ ρ, CleanOn dim W ρ →
      ‖c_eval Cp ρ - J (idealRotations dim env aenv off rs ρ)‖ ≤ ε * ‖ρ‖ := by
  induction h with
  | nil W => intro ρ _; simp [c_eval]
  | single r hlocal => exact hlocal
  | congr h heq ih => intro ρ hρ; rw [heq]; exact ih ρ hρ
  | @snoc_exact rs r W W₁ W₂ Cp₁ Cp₂ J₁ J₂ hp hl hc hi hpres ihp ihl =>
      intro ρ hρ
      have exact_of_zero {a b : DensityMat dim} (h : ‖a - b‖ ≤ 0) : a = b :=
        sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
      have hp' := exact_of_zero (by simpa only [zero_mul] using! ihp ρ (hi ρ hρ))
      have hl' := exact_of_zero
        (by simpa only [zero_mul] using! ihl (c_eval Cp₁ ρ) (hpres ρ hρ))
      rw [c_eval_useq, hl', hp', hc]
      simp only [idealRotations_append, Function.comp_apply, sub_self, norm_zero,
        zero_mul, le_refl]
  | @snoc rs r W W₁ W₂ Cp₁ Cp₂ J₁ J₂ ε₁ ε₂ K₁ L₂ hp hl hc hi hpres he hL hb hli ih =>
      intro ρ hρ
      simp only [c_eval_useq, Function.comp_apply, idealRotations_append]
      rw [← hc]
      calc
        _ ≤ ‖c_eval Cp₂ (c_eval Cp₁ ρ) -
            J₂ (idealRotations dim env aenv off [r] (c_eval Cp₁ ρ))‖ +
            ‖J₂ (idealRotations dim env aenv off [r] (c_eval Cp₁ ρ)) -
              J₂ (idealRotations dim env aenv off [r]
                (J₁ (idealRotations dim env aenv off rs ρ)))‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ ε₂ * ‖c_eval Cp₁ ρ‖ + L₂ *
            ‖c_eval Cp₁ ρ - J₁ (idealRotations dim env aenv off rs ρ)‖ :=
          add_le_add (hl _ (hpres ρ hρ)) (hli _ _)
        _ ≤ ε₂ * (K₁ * ‖ρ‖) + L₂ * (ε₁ * ‖ρ‖) :=
          add_le_add (mul_le_mul_of_nonneg_left (hb ρ hρ) he)
            (mul_le_mul_of_nonneg_left (ih ρ (hi ρ hρ)) hL)
        _ = (L₂ * ε₁ + ε₂ * K₁) * ‖ρ‖ := by ring

/-- The proved actual merger can be transported through the existing basis conversion. -/
theorem ideal_merge (dim : Nat) (env : VarEnv) (aenv : ArrEnv) (off : Nat)
    (rs : List RotSym) (ds : PauliAlgebra.DistinctWires) (Good : List PFactorS → Prop)
    (hg : RotMergeSoundness.GoodRun Good rs)
    (hc : RotMergeSoundness.AxesCommute ds Good dim env aenv off) (ρ : DensityMat dim) :
    idealRotations dim env aenv off (RotMerge.mergeCliffords ds rs) ρ =
      idealRotations dim env aenv off rs ρ := by
  unfold idealRotations
  rw [RotMergeSoundness.mergeCliffords_denoteSeq ds Good dim env aenv off rs hg hc]

/-- Supply the pending compiler invariant's flush obligation from single-rotation capsules. -/
theorem pending_flush {dim : Nat} {env : VarEnv} {aenv : ArrEnv} {off : Nat}
    (p : PendingRun) {W : List Nat} {Cp : BaseCom dim}
    {J : DensityMat dim → DensityMat dim} {ε : ℝ}
    (hf : Certificate dim env aenv off (RotMerge.mergeCliffords p.distinct p.rots) W Cp J ε)
    (Good : List PFactorS → Prop) (hg : RotMergeSoundness.GoodRun Good p.rots)
    (hc : RotMergeSoundness.AxesCommute p.distinct Good dim env aenv off) :
    PendingBound dim env aenv off W p (.emptyAt p.flushAt.2) Cp Com.cskip J ε := by
  apply PendingApproximation.flush
  intro ρ hρ
  have h := hf.sound ρ hρ
  rw [ideal_merge dim env aenv off p.rots p.distinct Good hg hc] at h
  exact h

/-- Correctness of the ACTUAL compilation of an arbitrary straight-line source run. Source
identities are per gate, target approximations are per surviving rotation, and merging is
proved by local algebraic rules. The target command is pinned to the real PPM interpreter. -/
theorem compiled_run {dim : Nat} {env : VarEnv} {aenv : ArrEnv}
    {c : Circ} {rs : List RotSym} {ds : PauliAlgebra.DistinctWires}
    {Cs Cp : BaseCom dim} {W : List Nat} {J : DensityMat dim → DensityMat dim} {ε : ℝ}
    (hd : RunDictionary.Certificate dim env aenv 0 c rs ds Cs)
    (hf : Certificate dim env aenv 0 (RotMerge.mergeCliffords ds rs) W Cp J ε)
    (Good : List PFactorS → Prop) (hg : RotMergeSoundness.GoodRun Good rs)
    (hc : RotMergeSoundness.AxesCommute ds Good dim env aenv 0)
    (policy : Synthesis.Policy) (genv : PPMGadgetEnv) (ifuel : Nat)
    (ab mb ma : GExpr)
    (ht : Synthesis.denote policy genv ifuel aenv dim ab mb ma env
      (PendingRun.flush ⟨rs, ds, .lit 0⟩) = some Cp) :
    ∃ p, Circ.toQParamPPMAST c = some p ∧
      c.toBaseCom aenv dim env 0 = some Cs ∧
      Synthesis.denote policy genv ifuel aenv dim ab mb ma env p = some Cp ∧
      ApproxLowersUpToJunkOn W Cp Cs J ε := by
  refine ⟨_, hd.compile_closed, hd.source_denote, ht, ?_⟩
  intro ρ hρ
  have h := hf.sound ρ hρ
  rw [ideal_merge dim env aenv 0 rs ds Good hg hc, hd.ideal_eq] at h
  exact h

/-- A concrete local library for the structural induction: each leaf is a source run whose
gate identities and emitted rotation capsules are themselves constructed locally. It cannot
contain a source loop or call, since `RunDictionary.Certificate` has no such constructor. -/
def RunLeaf (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (po so : Nat)
    (W : List Nat) (p src : Circ) (Cp Cs : BaseCom dim)
    (J : DensityMat dim → DensityMat dim) (ε : ℝ) : Prop :=
  ∃ (rs : List RotSym) (ds : PauliAlgebra.DistinctWires) (Good : List PFactorS → Prop),
    RunDictionary.Certificate dim env aenv so src rs ds Cs ∧
    p.toBaseCom aenv dim env po = some Cp ∧
    Certificate dim env aenv so (RotMerge.mergeCliffords ds rs) W Cp J ε ∧
    RotMergeSoundness.GoodRun Good rs ∧
    RotMergeSoundness.AxesCommute ds Good dim env aenv so

/-- Instantiate the structural induction with the actual merged-run proof library. -/
theorem runLeaf_sound (dim : Nat) (aenv : ArrEnv) :
    ∀ env po so W p src Cp Cs J ε, RunLeaf dim aenv env po so W p src Cp Cs J ε →
      StructuralApproximation.Capsule aenv dim env po so W p src Cp Cs J ε := by
  intro env po so W p src Cp Cs J ε h
  obtain ⟨rs, ds, Good, hd, ht, hf, hg, hc⟩ := h
  refine ⟨ht, hd.source_denote, ?_⟩
  intro ρ hρ
  have hr := hf.sound ρ hρ
  rw [ideal_merge dim env aenv so rs ds Good hg hc, hd.ideal_eq] at hr
  exact hr

#verify_clean FormalRV.QParamSpecPPM.FlushCertificate.Certificate.sound
#verify_clean FormalRV.QParamSpecPPM.FlushCertificate.compiled_run
#verify_clean FormalRV.QParamSpecPPM.FlushCertificate.runLeaf_sound
#verify_clean FormalRV.QParamSpecPPM.FlushCertificate.pending_flush

end FormalRV.QParamSpecPPM.FlushCertificate
