import FormalRV.Descent.Passes.Noise.NoiseRender
import FormalRV.Descent.Passes.Noise.NoisyCongr
import FormalRV.Descent.Passes.CliffordT.CliffordTNoise
import FormalRV.Descent.Passes.CliffordT.CliffordTEndpoint
import FormalRV.QParamSpecPPM.Surface.SpecSyntaxEquality

/-!
# The printed logical-error term

A row printed for the noisy machine bounds its logical error by

    (1 + pL)^(N_L) * (1 + pT)^(N_T) - 1

with `N_L`, `N_T` the program's count expressions (`renderLin`), calling the gadgets' count
functions `NL_g`, `NT_g`.  `ltermE` is that expression; `lterm_value` bounds its value below.
`noisy_counts_printed` is the argument for the Clifford+T policy: every realisation of the program
on a machine with rates `pL`, `pT` is within the noise factor of its step counts of the ideal
program, on every observable, and the counts are at most the values of the printed expressions. It
assumes a valid table of count functions (`tableOKB`, a computation) and synthesis arrays at least
the policy's depth tables. -/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpecPPM.SpecSyntaxEquality
open FormalRV.Descent.Passes.CliffordT
  (ctPolicy ctDepthL ctDepthT ctPolicy_within ctPolicy_callFree)
open scoped ComplexOrder

/-! ## The table, by computation -/

/-- `TableOK`, computed. -/
def tableOKB (k : CountKind) (genv : PPMGadgetEnv) (de : DefEnv) (S A : List String) : Bool :=
  genv.all fun g ↦
    match renderLin k g.body with
    | .ok l =>
        (match de.find? (fun p ↦ p.1 == k.fname g.name) with
          | some (n, d) =>
              n == k.fname g.name && d.params == g.params && d.second == [] &&
                d.body == l.toExpr
          | none => false) && pOK S A g.body
    | .error _ => false

theorem tableOK_of {k : CountKind} {genv : PPMGadgetEnv} {de : DefEnv} {S A : List String}
    (h : tableOKB k genv de S A = true) : TableOK k genv de S A := by
  intro g hg
  have hg' := List.all_eq_true.mp h g hg
  cases hr : renderLin k g.body with
  | error e => simp [hr] at hg'
  | ok l =>
    simp only [hr, Bool.and_eq_true] at hg'
    obtain ⟨hf, hp⟩ := hg'
    refine ⟨l, rfl, ?_, hp⟩
    cases hd : de.find? (fun p ↦ p.1 == k.fname g.name) with
    | none => simp [hd] at hf
    | some nd =>
      obtain ⟨n, d⟩ := nd
      simp only [hd, Bool.and_eq_true, beq_iff_eq] at hf
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hf
      subst h1
      cases d
      simp_all

/-! ## The printed term -/

/-- `(1 + pL)^(N_L) * (1 + pT)^(N_T) - 1`, the rates and counts named by the global noise
specification. -/
def ltermE : SExpr :=
  .sub (.mul (.pow (.add (.lit 1) (.var "pL")) (.var "N_L"))
    (.pow (.add (.lit 1) (.var "pT")) (.var "N_T"))) (.lit 1)

theorem zpow_ge_pow {x : ℝ} (hx : 1 ≤ x) {n : Nat} {m : ℤ} (hm : (n : ℤ) ≤ m) :
    x ^ n ≤ x ^ m := by
  have hm0 : 0 ≤ m := le_trans (Int.natCast_nonneg n) hm
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm0
  rw [zpow_natCast]
  exact pow_le_pow_right₀ hx (by exact_mod_cast hm)

/-- **The printed term is at least the noise factor minus one**, at any counts its `N_L`,
`N_T` bound. -/
theorem lterm_value (de : DefEnv) (F : Nat) (c : Ctx) (pL pT : ℝ) (xL xT : ℂ) (hL0 : 0 ≤ pL)
    (hT0 : 0 ≤ pT) (hpL : c.lookupVar "pL" = (pL : ℂ)) (hpT : c.lookupVar "pT" = (pT : ℂ))
    (hxL : c.lookupVar "N_L" = xL) (hxT : c.lookupVar "N_T" = xT)
    (nL nT : Nat) (hL : (nL : ℝ) ≤ xL.re) (hT : (nT : ℝ) ≤ xT.re) :
    (1 + pL) ^ nL * (1 + pT) ^ nT - 1 ≤ (SExpr.evalF de F c ltermE).re := by
  have iL : (nL : ℤ) ≤ toI xL := by
    unfold toI; exact Int.le_floor.mpr (by exact_mod_cast hL)
  have iT : (nT : ℤ) ≤ toI xT := by
    unfold toI; exact Int.le_floor.mpr (by exact_mod_cast hT)
  have e : SExpr.evalF de F c ltermE =
      (((1 + pL) ^ toI xL * (1 + pT) ^ toI xT - 1 : ℝ) : ℂ) := by
    simp only [ltermE, SExpr.evalF, hpL, hpT, hxL, hxT]
    push_cast
    ring
  rw [e, Complex.ofReal_re]
  have a := zpow_ge_pow (show (1 : ℝ) ≤ 1 + pL by linarith) iL
  have b := zpow_ge_pow (show (1 : ℝ) ≤ 1 + pT by linarith) iT
  have a0 : 0 ≤ (1 + pL) ^ nL := by positivity
  have b0 : 0 ≤ (1 + pT) ^ nT := by positivity
  have : (1 + pL) ^ nL * (1 + pT) ^ nT ≤ (1 + pL) ^ toI xL * (1 + pT) ^ toI xT := by
    gcongr
  linarith

/-! ## The row's context, with the noise specification's names -/

/-- The names the global noise specification binds. -/
def noiseNames : List String := ["pL", "pT", "N_L", "N_T"]

/-- **A row's context with the noise specification's names bound**: the rates `pL`, `pT` and
the program's step counts `N_L`, `N_T`. -/
noncomputable def withNoise (c : Ctx) (pL pT : ℝ) (xL xT : ℂ) : Ctx :=
  (((c.withVar "N_T" xT).withVar "N_L" xL).withVar "pT" (pT : ℂ)).withVar "pL" (pL : ℂ)

open FormalRV.QParamSpec.QParamSpec.CtxCongr in
theorem withNoise_agree (c : Ctx) (pL pT : ℝ) (xL xT : ℂ) :
    CtxAgreeOff noiseNames (withNoise c pL pT xL xT) c := by
  refine ⟨fun s hs ↦ ?_, rfl, rfl, rfl, rfl⟩
  simp only [noiseNames, List.mem_cons, List.not_mem_nil, or_false, not_or] at hs
  obtain ⟨h1, h2, h3, h4⟩ := hs
  simp only [withNoise, lookupVar_withVar]
  rw [ite_eq_right (Ne.symm h1), ite_eq_right (Ne.symm h2), ite_eq_right (Ne.symm h3),
    ite_eq_right (Ne.symm h4)]

open FormalRV.QParamSpec.QParamSpec.CtxCongr in
theorem withNoise_lookups (c : Ctx) (pL pT : ℝ) (xL xT : ℂ) :
    (withNoise c pL pT xL xT).lookupVar "pL" = (pL : ℂ) ∧
      (withNoise c pL pT xL xT).lookupVar "pT" = (pT : ℂ) ∧
      (withNoise c pL pT xL xT).lookupVar "N_L" = xL ∧
      (withNoise c pL pT xL xT).lookupVar "N_T" = xT := by
  simp [withNoise, lookupVar_withVar]

theorem withNoise_arr (c : Ctx) (pL pT : ℝ) (xL xT : ℂ) :
    (withNoise c pL pT xL xT).lookupArr = c.lookupArr := rfl

theorem withNoise_recBase (c : Ctx) (pL pT : ℝ) (xL xT : ℂ) :
    (withNoise c pL pT xL xT).recBase = c.recBase := rfl

/-! ## The whole argument, for the Clifford+T policy -/

/-- **A realisation is within the noise factor of its counted steps.**  On a machine with the
noise rates `ns`, every realisation `N` of the program under the Clifford+T policy is a channel
within `(1 + pL)^nL * (1 + pT)^nT - 1` of the ideal program on every observable, for step counts
`nL`, `nT` at most the values of the program's count expressions `lL`, `lT` — read in the noise
specification's own definitions `de`, at a fuel `Fe` at which the program instantiates. -/
theorem noisy_counts_printed {dim : Nat} {ns : NoiseRates} (hns : ns.Nonneg)
    {genv : PPMGadgetEnv} {f F' : Nat} {ae : ArrEnv} {ab mb ma : Nat} {env : VarEnv}
    {p : QParamPPMAST} {actual : BaseCom dim} {N : Square dim → Square dim}
    (hden : groundDenote (ctPolicy ae) genv f F' ae dim ab mb ma env p = some actual)
    (hN : NoisyGround ns (ctPolicy ae) genv f F' ae dim ab mb ma env p N)
    {de : DefEnv} {S A : List String} {c : Ctx} {lL lT : Lin}
    (hTL : TableOK .L genv de S A) (hTT : TableOK .T genv de S A)
    (hrL : renderLin .L p = .ok lL) (hrT : renderLin .T p = .ok lT) (hp : pOK S A p = true)
    (hc : AgreeOff S A env ae c)
    (hwL : ∀ d, (ctDepthL d : ℝ) ≤ (c.lookupArr "synthBits" d).re)
    (hwT : ∀ d, (ctDepthT d : ℝ) ≤ (c.lookupArr "tSynth" d).re)
    (Fe f₀ : Nat) (G₀ : List QParamPPMAST) (hf₀ : inst genv ae f₀ env p = some G₀)
    (hfe : f₀ ≤ Fe) :
    Chan N ∧ ∃ nL nT : Nat,
      (nL : ℝ) ≤ (SExpr.evalF de Fe c lL.toExpr).re ∧
      (nT : ℝ) ≤ (SExpr.evalF de Fe c lT.toExpr).re ∧
      ∀ ρ : Square dim, ρ.PosSemidef → ∀ O : Square dim, Obs O →
        ‖(O * (N ρ - c_eval actual ρ)).trace‖ ≤
          ((1 + ns.pL) ^ nL * (1 + ns.pT) ^ nT - 1) * ρ.trace.re := by
  obtain ⟨cN, G, hi, hb⟩ := noisyGround_counts hns (ctPolicy_callFree ae) (ctPolicy_within ae)
    hden hN
  have hG : G₀ = G := Inst.unique ⟨f₀, hf₀⟩ ⟨f, hi⟩
  subst hG
  have sL := renderLin_sound .L hTL ctDepthL f₀ env p G₀ hf₀ lL hrL hp c hc hwL Fe hfe
  have sT := renderLin_sound .T hTT ctDepthT f₀ env p G₀ hf₀ lT hrT hp c hc hwT Fe hfe
  rw [← Lin.toExpr_val] at sL sT
  exact ⟨cN, _, _, sL, sT, hb⟩

#verify_clean tableOK_of
#verify_clean lterm_value
#verify_clean noisy_counts_printed

end FormalRV.Descent.Passes
