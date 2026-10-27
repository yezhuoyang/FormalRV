import FormalRV.Descent.Passes.Noise.LogicalNoise
import FormalRV.Descent.Passes.Ground.GroundSpec
import FormalRV.Descent.Passes.TraceNormSpec

/-!
# A printed row on the noisy machine

`groundDenote` is the ideal per-parameter semantics.  `NoisyGround` is the machine's: any
realisation (`NoisyAs`) of the same instantiated, resolved and scoped program on a machine with the
noise rates `ns`.  `noisyGround_close`: every such realisation is within `F − 1` of the ideal
channel on every observable, `F = (1 + pL)^N_L · (1 + pT)^N_T` with `N_L`, `N_T` counted on the
scoped program.

A row printed for the noisy machine reads

    ensures   A  within ||Tr_anc(.)||_1 <= E + L
    outcomes  Pr[ P ] ≥ q - E - L

with `E` the synthesis budget and `L` the logical-error term, printed as two separate terms.
`NoisyRow` is its meaning for a realisation `N`; `noisyRow_of` derives it from the pass chain's
approximate contract (error `ε ≤ E`) and the realisation's closeness (`L`).
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ScopedCalls FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpecPPM
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpecPPM.ContextualAllocation (Placement AllocatedAs)
open scoped ComplexOrder

local notation "ACursor" => FormalRV.QParamSpecPPM.ContextualAllocation.Cursor

variable {dim : Nat}

/-! ## The noisy per-parameter semantics -/

/-- ★ **The machine's realisations of a `.qppm` program at a parameter point**: instantiate,
resolve the synthesis requests by the policy, scope — as `groundDenote` does — and realise the
scoped program on a machine with the noise rates `ns`. -/
def NoisyGround (ns : NoiseRates) (policy : Synthesis.Policy) (genv : PPMGadgetEnv) (f F : Nat)
    (ae : ArrEnv) (dim ab mb ma : Nat) (env : VarEnv) (p : QParamPPMAST)
    (N : Square dim → Square dim) : Prop :=
  ∃ (G G' outs : List QParamPPMAST) (bx : GExpr) (am : AMap) (s' : ACursor),
    inst genv ae f env p = some G ∧ rsv policy G = some G' ∧
    scopeL genv F (.lit 0) [] G' = some (outs, bx, am) ∧
    NoisyAs ns ae dim [] (rootCfg ab mb ma) rootCursor s' (QParamPPMAST.seqAll outs) N

/-- ★★★ **A realisation is within `F − 1` of the ideal program.** -/
theorem noisyGround_close {ns : NoiseRates} (hns : ns.Nonneg) {policy : Synthesis.Policy}
    {genv : PPMGadgetEnv} {f F : Nat} {ae : ArrEnv} {ab mb ma : Nat} {env : VarEnv}
    {p : QParamPPMAST} {actual : BaseCom dim} {N : Square dim → Square dim}
    (hden : groundDenote policy genv f F ae dim ab mb ma env p = some actual)
    (hN : NoisyGround ns policy genv f F ae dim ab mb ma env p N) :
    Chan N ∧ ∃ (G G' outs : List QParamPPMAST) (bx : GExpr) (am : AMap),
      inst genv ae f env p = some G ∧ rsv policy G = some G' ∧
      scopeL genv F (.lit 0) [] G' = some (outs, bx, am) ∧
      ∀ ρ : Square dim, ρ.PosSemidef → ∀ O : Square dim, Obs O →
        ‖(O * (N ρ - c_eval actual ρ)).trace‖ ≤
          (noiseFactor ns (QParamPPMAST.seqAll outs) - 1) * ρ.trace.re := by
  obtain ⟨G, G', outs, bx, am, s', hi, hv, hs, hn⟩ := hN
  obtain ⟨C, hC, cN, -, err⟩ := hn.close hns
  refine ⟨cN, G, G', outs, bx, am, hi, hv, hs, fun ρ hρ O hO ↦ ?_⟩
  simp only [groundDenote, hi, hv, hs, Option.bind_eq_bind, Option.bind_some] at hden
  cases hc : toCircFresh (.lit ab) (.lit mb) (.lit ma) (QParamPPMAST.seqAll outs) with
  | none => simp [hc] at hden
  | some c =>
    simp only [hc, Option.bind_some] at hden
    unfold toCircFresh at hc
    cases ha : allocCircAt (.lit ab) (.lit mb) (.lit ma) (.lit 0) (.lit 0) []
        (QParamPPMAST.seqAll outs) with
    | none => simp [ha] at hc
    | some r =>
      obtain ⟨c', next, cm⟩ := r
      simp only [ha, Option.map_some, Option.some.injEq] at hc
      subst hc
      have hA : AllocatedAs (rootCfg ab mb ma) rootCursor ⟨next, cm⟩ ae dim []
          (QParamPPMAST.seqAll outs) actual := ⟨c', actual, ha, hden, fun _ ↦ rfl⟩
      obtain ⟨-, e⟩ := hC.unique hA
      rw [← e ρ]
      exact err ρ hρ O hO

/-! ## The noisy row -/

/-- ★ **The meaning of a row on the noisy machine**, for a realisation `N`: `TraceNormRow` with
`N` for the channel. -/
def NoisyRow (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx) (dim D : Nat)
    (pool : List Nat) (E : Option SExpr) (N : Square dim → Square dim) : Prop :=
  ExactAssertion b.assumes ∧ ExactAssertion b.ensures ∧
    ∀ ρ : DensityMat dim, ValidState ρ → StateAssertionHolds de fuel c dim b.assumes ρ →
      FormalRV.QParamSpecPPM.Junk.CleanOn dim pool ρ →
      (∃ σ : DensityMat dim, ValidState σ ∧ StateAssertionHolds de fuel c dim b.ensures σ ∧
        TraceNormLe (forgetRest dim (ancWires D dim) (N ρ - σ)) (boundValue de fuel c E)) ∧
      outcomesHolds de fuel c dim (N ρ) b.outcomes

/-- A probability within `ε + λ` of the exact bound meets the bound relaxed by `E`, then by `L`. -/
theorem widen_widen_holds (de : DefEnv) (fuel : Nat) (c : Ctx) (E L : SExpr) {ε lam : ℝ}
    (hε : ε ≤ (SExpr.evalF de fuel c E).re) (hlam : lam ≤ (SExpr.evalF de fuel c L).re)
    (ρ : DensityMat dim) :
    ∀ o : Outcomes, NoNe o → outcomesWithin de fuel c dim (ε + lam) ρ o →
      outcomesHolds de fuel c dim ρ (widen L (widen E o))
  | .none, _, _ => trivial
  | .prCmp band val op q, hne, ⟨p, hp, hx⟩ => by
      have h := relR_widen hne hp hx (add_le_add hε hlam)
      cases op <;> simp only [widen, widenCmp, outcomesHolds, SExpr.evalF, Complex.sub_re,
        Complex.add_re] at h ⊢
      all_goals first
        | exact absurd rfl hne
        | (simp only [CmpOp.relR] at h ⊢; constructor <;> linarith)
        | (simp only [CmpOp.relR] at h ⊢; linarith)
  | .prPred pr op q, hne, ⟨p, hp, hx⟩ => by
      have h := relR_widen hne hp hx (add_le_add hε hlam)
      cases op <;> simp only [widen, widenCmp, outcomesHolds, SExpr.evalF, Complex.sub_re,
        Complex.add_re] at h ⊢
      all_goals first
        | exact absurd rfl hne
        | (simp only [CmpOp.relR] at h ⊢; constructor <;> linarith)
        | (simp only [CmpOp.relR] at h ⊢; linarith)
  | .and l r, hne, hw =>
      ⟨widen_widen_holds de fuel c E L hε hlam ρ l hne.1 hw.1,
        widen_widen_holds de fuel c E L hε hlam ρ r hne.2 hw.2⟩

/-- ★★★ **The noisy row, from the pass chain and the logical-error bound.**  `h` is the pass
chain's approximate contract for the ideal program `C`, within the synthesis error `ε`; `hN`
bounds the realisation `N` against `C` by `lam` on every observable.  The printed row relaxes the
outcomes by `E`, then by `L`, and bounds the trace norm by `Et`. -/
theorem noisyRow_of {src row : SpecBlock} {de : DefEnv} {fuel : Nat} {c : Ctx} {D : Nat}
    {pool : List Nat} {ε lam : ℝ} {C : BaseCom dim} {N : Square dim → Square dim}
    {Et : Option SExpr} {E L : SExpr}
    (h : ApproxSemanticAt src de fuel c dim D pool ε C) (cN : Chan N)
    (hN : ∀ ρ : Square dim, ρ.PosSemidef → ∀ O : Square dim, Obs O →
      ‖(O * (N ρ - c_eval C ρ)).trace‖ ≤ lam * ρ.trace.re)
    (hdim : D ≤ dim)
    (ha : row.assumes = src.assumes) (he : row.ensures = src.ensures)
    (ho : row.outcomes = widen L (widen E src.outcomes)) (hne : NoNe src.outcomes)
    (hd : OutcomesOnData de fuel c D src.outcomes)
    (hEt : ε + lam ≤ boundValue de fuel c Et) (hE : ε ≤ (SExpr.evalF de fuel c E).re)
    (hL : lam ≤ (SExpr.evalF de fuel c L).re) :
    NoisyRow row de fuel c dim D pool Et N := by
  refine ⟨ha ▸ h.1, he ▸ h.2.1, fun ρ hv hassm hcl ↦ ?_⟩
  rw [ha] at hassm
  obtain ⟨σ, hσ, hpost, hclose⟩ := h.2.2 ρ hv hassm hcl
  have hclose' : DClose D (ε + lam) (N ρ) σ := fun O hO ↦ by
    have e : N ρ - σ = (N ρ - c_eval C ρ) + (c_eval C ρ - σ) := by abel
    have b1 := hN ρ hv.1 O hO.1
    rw [hv.2, Complex.one_re, mul_one] at b1
    rw [e, Matrix.mul_add, Matrix.trace_add]
    calc _ ≤ ‖(O * (N ρ - c_eval C ρ)).trace‖ + ‖(O * (c_eval C ρ - σ)).trace‖ := norm_add_le _ _
      _ ≤ lam + ε := add_le_add b1 (hclose O hO)
      _ = ε + lam := add_comm _ _
  have hH : (N ρ - σ).IsHermitian := (cN.psd ρ hv.1).isHermitian.sub hσ.1.isHermitian
  refine ⟨⟨σ, hσ, he ▸ hpost.1, ((dClose_iff_traceNormLe hH (ε + lam)).mp hclose').mono hEt⟩, ?_⟩
  rw [ho]
  exact widen_widen_holds de fuel c E L hE hL _ _ hne
    (outcomes_transport de fuel c hdim hclose' _ hd hpost.2)

#verify_clean noisyGround_close
#verify_clean noisyRow_of

end FormalRV.Descent.Passes
