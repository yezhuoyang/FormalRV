import FormalRV.QParamSpecPPM.CertifiedObligation
import FormalRV.Examples.Primer.RzLadderApproximation

/-!
# The actual Primer ladder using the general structural certificate theorem

The local library contains only the proved truncation rule for ONE `Rz`. The loop error is
constructed by `Derivation.sound`; the target postcondition is then inherited from the proved
source row. The source, target, and `within n*synthEps[j+1]` are read from the existing files.
-/

set_option autoImplicit false

namespace FormalRV.Examples.Primer.RzLadderCertificate

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.StructuralApproximation
open FormalRV.QParamSpecPPM.StructuralCertificate
open FormalRV.QParamSpecPPM.CertifiedObligation
open FormalRV.QParamSpecPPM.ApproximateSpec
open FormalRV.QParamSpecPPM.DJTransport
open FormalRV.QParamPPM
open FormalRV.QParamSpec.CorpusPrimer
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Examples.Primer.RzLadderApproximation
open FormalRV.Examples.Primer.RzDropApproximation
open scoped Matrix.Norms.L2Operator

/-- One local rule, independent of every enclosing loop and gadget. -/
inductive DropRzLeaf (dim : Nat) : LeafRule dim where
  | rz (env : VarEnv) (po so : Nat) (q k : GExpr) (hq : so + q.eval env [] < dim) :
      DropRzLeaf dim env po so [] .skip (.Rz q k) Com.cskip
        (Com.embedU (BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ k.eval env []))
          (so + q.eval env []))) id (2 * |-(Real.pi / (2 : ℝ) ^ k.eval env [])|)

/-- The local library is proved once using the existing full-register Rz capsule. -/
theorem dropRzLeaf_sound (dim : Nat) :
    ∀ env po so W p s Cp Cs J ε, DropRzLeaf dim env po so W p s Cp Cs J ε →
      Capsule [] dim env po so W p s Cp Cs J ε := by
  intro env po so W p s Cp Cs J ε h
  cases h
  exact ⟨rfl, rfl, dropRz_capsule_at _ _ (by assumption) _⟩

private theorem junk_id (dim : Nat) (l : List Nat)
    (J : DensityMat dim → DensityMat dim) : junkFoldL (fun _ => id) l J = J := by
  induction l with
  | nil => rfl
  | cons k ks ih => simpa only [junkFoldL, Function.id_comp] using ih

/-- A complete certificate for the parsed ladder, generated from the one-instruction rule.
No statement about the whole ladder's error is supplied as an input. -/
theorem ladder_derivation (dim q n j : Nat) (hq : q < dim) :
    Derivation dim [] (DropRzLeaf dim) (runEnv q n j) 0 0 []
      (.forRange "i" (.lit 0) (.var "n") .skip) sourceBody (skipLoop dim n)
      (FormalRV.QParam.ExB.rzChainCom dim q (fun _ => -(Real.pi / (2 : ℝ) ^ j)) n)
      id ((n : ℝ) * (2 * |-(Real.pi / (2 : ℝ) ^ j)|)) := by
  let θ : ℝ := -(Real.pi / (2 : ℝ) ^ j)
  let F : Nat → BaseCom dim := fun _ => Com.cskip
  let S : Nat → BaseCom dim := fun _ => Com.embedU (BaseUCom.Rz θ q)
  have hb : ∀ k ∈ List.range n,
      Derivation dim [] (DropRzLeaf dim) (("i", k) :: runEnv q n j) 0 0 []
        .skip (.Rz (.var "q0") (.var "j")) (F k) (S k) id (2 * |θ|) := by
    intro k _
    apply Derivation.leaf
    have hlocal := DropRzLeaf.rz (dim := dim) (("i", k) :: runEnv q n j) 0 0
      (.var "q0") (.var "j") (by simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, runEnv] using hq)
    simpa [F, S, θ, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, runEnv] using hlocal
  have hc : LoopConditions (List.range n) F S (fun _ => id) (fun _ => [])
      (fun _ => 2 * |θ|) (fun _ => 1) (fun _ => 1) [] := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk m hm; exact junkCommutesWith_id _
    · intro k hk m hm hne ρ hρ hρ'; exact cleanOn_nil _
    · intro k hk; positivity
    · intro k hk; exact zero_le_one
    · intro k hk; exact zero_le_one
    · intro k hk ρ hρ; simp [F, c_eval]
    · intro k hk σ τ
      simpa only [S, id_eq, one_mul] using rz_channel_lipschitz_at dim q hq θ σ τ
    · intro k hk w hw; simp at hw
  have h := Derivation.forRange (dim := dim) (aenv := []) (Leaf := DropRzLeaf dim)
    (env := runEnv q n j) (po := 0) (so := 0) "i" (.lit 0) (.var "n")
    F S (fun _ => id) (fun _ => []) (fun _ => 2 * |θ|) (fun _ => 1) (fun _ => 1) []
    (by simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, runEnv] using hb) (by simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, runEnv] using hc)
  simpa [source_body_pin, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, runEnv, F, S, θ, skipLoop,
    rzChainCom_eq_fold, junk_id, errorFoldL_one] using h

/-- The carried target row is obtained through the general certificate-to-spec theorem. -/
theorem target_spec_from_certificate (dim q n j fuel : Nat) (hq : q < dim) :
    approxSpecTriple targetSpec targetSpec_defs fuel (specCtx dim q n j) dim (skipLoop dim n) := by
  apply spec_of_certificate clauses_preserved targetSpec_defs fuel (specCtx dim q n j)
    dim (runEnv q n j) [] (DropRzLeaf dim)
    (.forRange "i" (.lit 0) (.var "n") .skip) sourceBody (skipLoop dim n) _
    (fun _ => id) (fun _ => [])
    (fun _ => (n : ℝ) * (2 * |-(Real.pi / (2 : ℝ) ^ j)|))
    (dropRzLeaf_sound dim) (source_spec dim q n j fuel hq)
  unfold certificateConditions
  rw [target_binders_pin]
  change errorWellFormed targetSpec_defs fuel (specCtx dim q n j) targetPost ∧ _
  refine ⟨parsed_error_wellFormed dim q n j fuel, cleanOn_nil _,
    ladder_derivation dim q n j hq, ?_, ?_⟩
  · rfl
  · change (n : ℝ) * (2 * |-(Real.pi / (2 : ℝ) ^ j)|) ≤
      errorValue targetSpec_defs fuel (specCtx dim q n j) targetPost
    rw [parsed_error_value]

/-- The real artifact equation, both successful interpretations, and both parsed rows together.
The target row here uses the NEW structural certificate, not the older loop-specific bound. -/
theorem certified_compilation (dim q n j fuel : Nat) (hq : q < dim) (ab mb ma : GExpr) :
    (compilePPM sourceBody).map railNorm = some targetBody ∧
      ∃ Cs Cp : BaseCom dim,
        sourceBody.toBaseCom [] dim (runEnv q n j) 0 = some Cs ∧
        Synthesis.denote Synthesis.truncate [] 0 [] dim ab mb ma
          (runEnv q n j) targetBody = some Cp ∧
        specTriple rzLadderReq targetSpec_defs fuel (specCtx dim q n j) dim Cs ∧
        approxSpecTriple targetSpec targetSpec_defs fuel (specCtx dim q n j) dim Cp :=
  ⟨artifact_is_compilation, _, _, source_denote_pin dim q n j,
    target_denote_pin dim q n j ab mb ma, source_spec dim q n j fuel hq,
    target_spec_from_certificate dim q n j fuel hq⟩

#verify_clean FormalRV.Examples.Primer.RzLadderCertificate.dropRzLeaf_sound
#verify_clean FormalRV.Examples.Primer.RzLadderCertificate.ladder_derivation
#verify_clean FormalRV.Examples.Primer.RzLadderCertificate.target_spec_from_certificate
#verify_clean FormalRV.Examples.Primer.RzLadderCertificate.certified_compilation

end FormalRV.Examples.Primer.RzLadderCertificate
