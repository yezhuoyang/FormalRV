import FormalRV.QParamSpecPPM.PendingCertifiedSpec
import FormalRV.QParamSpecPPM.RzDictionary
import FormalRV.Examples.Primer.RzLadderApproximation

/-!
# The parsed Primer ladder through the production pending-compiler certificate

The source and target specification are the existing artifacts. The body proof starts from
one Rz dictionary rule, uses one rotation's truncation proof at its actual flush, and lifts
that proof through the retained parametric loop. It does not use the older whole-ladder error
theorem. The raw compiler output and the printed target both resolve to the same loop.
-/

set_option autoImplicit false

namespace FormalRV.Examples.Primer.RzLadderPendingCertificate

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.PendingApproximation
open FormalRV.QParamSpecPPM.StructuralApproximation
open FormalRV.QParamSpecPPM.StructuralCertificate
open FormalRV.QParamSpecPPM.PendingCertificate
open FormalRV.QParamSpecPPM.PendingCertifiedSpec
open FormalRV.QParamSpecPPM.ApproximateSpec
open FormalRV.QParamSpecPPM.DJTransport
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Examples.Primer.RzLadderApproximation
open FormalRV.Examples.Primer.RzDropApproximation
open scoped Matrix.Norms.L2Operator

def gate : Circ := .Rz (.var "q0") (.var "j")
def gateRun (site : GExpr) : PendingRun :=
  (PendingRun.emptyAt site).push gate [rzRotSym (.var "q0") (.var "j")]
def initial : PendingRun := .emptyAt (.lit 0)
def bodySite : GExpr := .add initial.flushAt.2
  (.mul (.var "i") (.lit ((gateRun (.lit 0)).flushAt.2.eval [] [])))
def finalRun : PendingRun := .emptyAt (.add initial.flushAt.2
  (.mul (.sub (.var "n") (.lit 0)) (.lit ((gateRun (.lit 0)).flushAt.2.eval [] []))))
def rawTarget : QParamPPMAST :=
  .forRange "i" (.lit 0) (.var "n") (gateRun bodySite).flush

private theorem junk_id (dim : Nat) (l : List Nat)
    (J : DensityMat dim → DensityMat dim) : junkFoldL (fun _ => id) l J = J := by
  induction l with
  | nil => rfl
  | cons k ks ih => simpa only [junkFoldL, Function.id_comp] using ih

/-- Single-gate dictionary and single-rotation synthesis, with its complete local frame. -/
theorem gate_certificate (dim q n j k : Nat) (hq : q < dim) (site : GExpr) :
    Certificate dim [] (.closed site (gateRun site)) (("i", k) :: runEnv q n j) 0
      gate (gateRun site).flush [] Com.cskip
      (Com.embedU (BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ j)) q)) id
      (2 * |-(Real.pi / (2 : ℝ) ^ j)|) := by
  let env := ("i", k) :: runEnv q n j
  let Cs : BaseCom dim := Com.embedU (BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ j)) q)
  let δ : ℝ := 2 * |-(Real.pi / (2 : ℝ) ^ j)|
  have hd : ∀ ρ, idealRotations dim env [] 0 [rzRotSym (.var "q0") (.var "j")] ρ =
      c_eval Cs ρ := by
    intro ρ
    simpa [env, Cs, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, runEnv, neg_div] using
      FormalRV.QParamSpecPPM.RzDictionary.ideal_rz dim env [] 0
        (.var "q0") (.var "j") (by simpa [env, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, runEnv] using hq) ρ
  have hp : Certificate dim [] (.pending (.emptyAt site) (gateRun site)) env 0
      gate .nop [] Com.cskip Cs id 0 := Certificate.run rfl hd
  have hf : Flush dim env [] 0 (gateRun site) [] Com.cskip id δ := by
    simpa [env, δ, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, runEnv, neg_div] using
      FormalRV.QParamSpecPPM.RzDictionary.truncate_flush dim env [] 0
        (gateRun site) (.var "q0") (.var "j") rfl
        (by simpa [env, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, runEnv] using hq)
  have hc : SeqConditions [] [] [] (Com.cskip : BaseCom dim) Com.cskip id id δ 1 1 := by
    refine ⟨junkCommutesWith_id _, ?_, ?_, ?_, zero_le_one, ?_, ?_⟩
    · intro ρ _; exact cleanOn_nil _
    · intro ρ _; exact cleanOn_nil _
    · dsimp [δ]; positivity
    · intro ρ _; simp [c_eval]
    · intro σ τ; simp [c_eval]
  have h := Certificate.close hp hf hc
  have hh := Certificate.congr h (Cq := Com.cskip) (Ct := Cs)
    (fun _ => rfl) (fun _ => rfl)
  simpa only [Function.id_comp, one_mul, mul_zero, zero_add, mul_one,
    QParamPPMAST.appS] using hh

/-- The actual compiler's loop graph, with both counting and body passes, carries the
error obtained from the single-gate certificate at every admitted parameter value. -/
theorem ladder_certificate (dim q n j : Nat) (hq : q < dim) :
    Certificate dim [] (.closed (.lit 0) finalRun) (runEnv q n j) 0
      sourceBody rawTarget [] (skipLoop dim n)
      (FormalRV.QParam.ExB.rzChainCom dim q (fun _ => -(Real.pi / (2 : ℝ) ^ j)) n)
      id ((n : ℝ) * (2 * |-(Real.pi / (2 : ℝ) ^ j)|)) := by
  let θ : ℝ := -(Real.pi / (2 : ℝ) ^ j)
  let F : Nat → BaseCom dim := fun _ => Com.cskip
  let S : Nat → BaseCom dim := fun _ => Com.embedU (BaseUCom.Rz θ q)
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
  have hloop := Certificate.forRange (dim := dim) (aenv := [])
    (env := runEnv q n j) (off := 0) (pin := initial)
    "i" (.lit 0) (.var "n") F S (fun _ => id) (fun _ => [])
    (fun _ => 2 * |θ|) (fun _ => 1) (fun _ => 1) []
    (show PendingDerivation (.emptyAt (.lit 0)) gate .nop (gateRun (.lit 0)) from
      .rz _ _ _)
    (show Graph (.closed bodySite (gateRun bodySite)) gate (gateRun bodySite).flush from
      ⟨.nop, .rz _ _ _, rfl⟩)
    (by
      intro k hk
      simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, runEnv, F, S, θ] using gate_certificate dim q n j k hq bodySite)
    (by simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, runEnv] using hc)
  have h := Certificate.close_empty (Certificate.enter_empty hloop)
  simpa [source_body_pin, gate, rawTarget, finalRun, initial, F, S, θ, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, runEnv,
    skipLoop, rzChainCom_eq_fold, junk_id, errorFoldL_one] using h

theorem raw_compilation : Circ.toQParamPPMAST sourceBody = some rawTarget := by decide

theorem raw_resolved : Synthesis.resolve Synthesis.truncate rawTarget =
    some (.forRange "i" (.lit 0) (.var "n") .nop) := rfl

/-- Raw output and the printed artifact use exactly the same policy-relative interpreter. -/
theorem raw_denote (dim q n j : Nat) (ab mb ma : GExpr) :
    Synthesis.denote Synthesis.truncate [] 0 [] dim ab mb ma (runEnv q n j) rawTarget =
      some (skipLoop dim n) := by
  have he : Synthesis.denote Synthesis.truncate [] 0 [] dim ab mb ma
      (runEnv q n j) rawTarget =
      Synthesis.denote Synthesis.truncate [] 0 [] dim ab mb ma (runEnv q n j) targetBody := by
    unfold Synthesis.denote
    rw [raw_resolved, resolved_body_pin]
  rw [he]
  exact target_denote_pin dim q n j ab mb ma

def finalCursor : FormalRV.QParamSpecPPM.ContextualAllocation.Cursor :=
  ⟨.add (.lit 0) (.mul (.sub (.var "n") (.lit 0)) (.lit 0)), []⟩

/-- Pin the actual allocator and its returned state, not just an intended target model. -/
theorem raw_realizes (dim q n j : Nat) (ab mb ma : GExpr) :
    FormalRV.QParamSpecPPM.ContextualAllocation.Realizes Synthesis.truncate [] 0
      ⟨ab, mb, ma, .lit 0⟩ ⟨.lit 0, []⟩ finalCursor [] dim (runEnv q n j)
      rawTarget (skipLoop dim n) := by
  refine ⟨_, raw_resolved, .forRange "i" (.lit 0) (.var "n") .skip,
    skipLoop dim n, rfl, ?_, fun _ => rfl⟩
  simpa [Circ.toBaseCom, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, runEnv, skipLoop] using
    FormalRV.QParamSpecPPM.FoldInduction.foldl_option_some
      (fun _ => (Com.cskip : BaseCom dim)) (List.range n) Com.cskip

/-- The target specification still comes from the same `.qppm` file as its program. -/
theorem target_spec_from_pending (dim q n j fuel : Nat) (hq : q < dim) :
    approxSpecTriple targetSpec targetSpec_defs fuel (specCtx dim q n j) dim (skipLoop dim n) := by
  apply spec_of_certificates clauses_preserved targetSpec_defs fuel (specCtx dim q n j)
    dim (runEnv q n j) [] finalRun sourceBody rawTarget (skipLoop dim n) _ (skipLoop dim n)
    (fun _ => id) (fun _ => []) (fun _ => (n : ℝ) * (2 * |-(Real.pi / (2 : ℝ) ^ j)|))
    (source_spec dim q n j fuel hq) ?_ (fun _ => rfl)
  unfold conditions
  rw [target_binders_pin]
  change errorWellFormed targetSpec_defs fuel (specCtx dim q n j) targetPost ∧ _
  refine ⟨parsed_error_wellFormed dim q n j fuel, cleanOn_nil _,
    ladder_certificate dim q n j hq, ?_, ?_⟩
  · rfl
  · change (n : ℝ) * (2 * |-(Real.pi / (2 : ℝ) ^ j)|) ≤
      errorValue targetSpec_defs fuel (specCtx dim q n j) targetPost
    rw [parsed_error_value]

/-- The general pending-compiler correctness theorem, instantiated on the real parametric
source, together with the printed target and both parsed specification rows. -/
theorem certified_compilation (dim q n j fuel : Nat) (hq : q < dim) (ab mb ma : GExpr) :
    Circ.toQParamPPMAST sourceBody = some rawTarget ∧
      (compilePPM sourceBody).map railNorm = some targetBody ∧
      ∃ Cs Cp : BaseCom dim,
        sourceBody.toBaseCom [] dim (runEnv q n j) 0 = some Cs ∧
        Synthesis.denote Synthesis.truncate [] 0 [] dim ab mb ma
          (runEnv q n j) rawTarget = some Cp ∧
        Synthesis.denote Synthesis.truncate [] 0 [] dim ab mb ma
          (runEnv q n j) targetBody = some Cp ∧
        ApproxLowersUpToJunkOn [] Cp Cs id
          ((n : ℝ) * (2 * |-(Real.pi / (2 : ℝ) ^ j)|)) ∧
        specTriple FormalRV.QParamSpec.CorpusPrimer.rzLadderReq
          targetSpec_defs fuel (specCtx dim q n j) dim Cs ∧
        approxSpecTriple targetSpec targetSpec_defs fuel (specCtx dim q n j) dim Cp := by
  have h := compiler_correct (gs := []) (sfuel := 0) (rawGenv := []) rfl
    (ladder_certificate dim q n j hq) (source_denote_pin dim q n j)
    (raw_realizes dim q n j ab mb ma)
  obtain ⟨hcompile, hs, Cp, hp, he⟩ := h
  have hp' := raw_denote dim q n j ab mb ma
  rw [hp] at hp'
  cases Option.some.inj hp'
  exact ⟨hcompile, artifact_is_compilation, _, _, hs, hp,
    target_denote_pin dim q n j ab mb ma, he, source_spec dim q n j fuel hq,
    target_spec_from_pending dim q n j fuel hq⟩

#verify_clean FormalRV.Examples.Primer.RzLadderPendingCertificate.gate_certificate
#verify_clean FormalRV.Examples.Primer.RzLadderPendingCertificate.ladder_certificate
#verify_clean FormalRV.Examples.Primer.RzLadderPendingCertificate.target_spec_from_pending
#verify_clean FormalRV.Examples.Primer.RzLadderPendingCertificate.certified_compilation

end FormalRV.Examples.Primer.RzLadderPendingCertificate
