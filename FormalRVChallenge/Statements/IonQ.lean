import FormalRV.Audit.IonQ.Semantic.Compilation.MeanSuccess

/-!
# IonQ: headline theorems, as statements

Each theorem is stated as the library states it, with `sorry` in place of the proof.
`FormalRVChallenge/IonQ.json` configures `lake comparator`, which checks them against
`FormalRVChallenge.Proofs.IonQ`.
-/

set_option warn.sorry false

namespace FormalRV.Headline.IonQ

section

open FormalRV.Audit.IonQ.Compilation FormalRV.Audit.IonQ FormalRV.Audit
open scoped BigOperators
open FormalRV.Shor.Program.GateLang FormalRV.QParam FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open FormalRV.Descent.Passes.CliffordT (ctPolicy ctDepthEps ctDepthL ctDepthT)
open FormalRV.Audit.IonQ.Semantic.Bindings (iqDefs iqTop)
open FormalRV.Audit.IonQ.Driver
open FormalRV.Audit.IonQ.Success (Pair expWord)
open scoped Classical

/-- **The mean success for the model the runs define**: `ionq_mean_success` with the callees'
named premise discharged (`Exact/ModelAdd.iq_contracts` for `Exact/Model.iqMdl`) and the curve
discharged (`Exact/Curve.iq_curve`): a window is exact when its chain of steps meets its
conditions and computes the reduced affine sum of the table's entry, and the tables hold the
masked multiples of a generator of order `ordR` on a curve over the prime field.  Left: the masks'
failure bound `hp` for that model, the fault budget `Λ`, and four facts of the point the runs on
words use. -/
theorem ionq_mean_success_runs {Ω : Type*} [Fintype Ω]
    (F : Nat) (v0 : String → Nat) (num : Ω → Nat)
    (aenv : Ω → ArrEnv) (env : Ω → VarEnv) (c : Ω → Ctx)
    (hv : ∀ ω name, (c ω).lookupVar name = (withNum v0 (num ω) name : ℂ))
    (hargs : ∀ ω name, name ≠ "dim" →
      (GExpr.var name).eval (env ω) (aenv ω) = withNum v0 (num ω) name)
    (hrecord : ∀ ω, ∃ width, iqRow.qWidth = some width ∧
      (c ω).recBase = toN (SExpr.evalF iqRow_defs (F + 6) (c ω) width))
    (harr : ∀ ω nm, countA.contains nm = true → ∀ r,
      (c ω).lookupArr nm r = (FormalRV.Symbolic.tableOf (aenv ω) nm r : ℂ))
    (hreq : ∀ ω, SProp'.holds iqRow_defs (F + 6) (c ω) iqRow.requires)
    (hsynEq : ∀ ω k, ((c ω).lookupArr "synthEps" k).re = ctDepthEps k)
    (hwL : ∀ ω d, (ctDepthL d : ℝ) ≤ ((c ω).lookupArr "synthBits" d).re)
    (hwT : ∀ ω d, (ctDepthT d : ℝ) ≤ ((c ω).lookupArr "tSynth" d).re)
    (hfuel : ∀ ω, ∃ f₀ G₀,
      inst iqArtifact.gadgets (aenv ω) f₀ (env ω) iqArtifact.prog = some G₀ ∧ f₀ ≤ F + 6)
    -- four facts of the paper's point the runs on words use
    (hk2 : 2 ≤ v0 "kappa") (hd2 : 2 ≤ v0 "delta") (ht2 : 2 ≤ v0 "gTr")
    (hth : v0 "tcD0" ≤ v0 "hwid")
    -- the curve: a prime field, a curve with `a₁ = a₂ = a₃ = 0`, a generator of order `ordR`, and
    -- the tables of each choice of the masks holding its masked multiples (masks `off ω`)
    [Fact (Exact.iqP v0).Prime] (W : WeierstrassCurve.Affine (ZMod (Exact.iqP v0)))
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) (Gpt : W.Point)
    (hord : addOrderOf Gpt = v0 "ordR") (off : Ω → Nat → Nat)
    (htab : ∀ ω, Exact.TablesOk (aenv ω) v0 W Gpt (off ω))
    (w : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (p : ℝ)
    (hp : ∀ e : Pair (iqNA v0) (iqNE v0 - iqNA v0),
      ∑ ω, w ω * (if iqExact v0 (Exact.iqMdl (aenv ω) v0 (v0 "dim")) e then 0 else 1) ≤ p)
    -- the command each run's source eventually lowers to, and the run's bound
    (Cs : Ω → BaseCom (v0 "dim"))
    (hCs : ∀ ω, GAt iqInlinedGadgets (aenv ω) (v0 "dim") (env ω) 0 iqInlinedProgram (Cs ω))
    (hnum : ∀ ω, (num ω : ℝ) ≤ (v0 "pGoodDen" : ℝ) * iqGoodProb v0 (Cs ω) ∧
      (v0 "pGoodDen" : ℝ) * iqGoodProb v0 (Cs ω) < num ω + 1)
    -- the machine, each run's footprint and realisation
    (D Bmax Rmax ab mb ma : Nat)
    (hdata : iqR0 v0 + iqNE v0 ≤ D)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < v0 "dim")
    (f F' sites r : Ω → Nat)
    (hfit : ∀ ω, groundFit (ctPolicy (aenv ω)) iqArtifact.gadgets (f ω) (F' ω) (aenv ω) ab mb ma
      (env ω) iqArtifact.prog = some (sites ω, r ω))
    (hsites : ∀ ω, sites ω ≤ Bmax) (hrec : ∀ ω, r ω ≤ Rmax)
    (N : Ω → Square (v0 "dim") → Square (v0 "dim")) (qs : Ω → List ℝ)
    (hN : ∀ ω, FaultGround (ctPolicy (aenv ω)) iqArtifact.gadgets (f ω) (F' ω) (aenv ω)
      (v0 "dim") ab mb ma (env ω) iqArtifact.prog (N ω) (qs ω))
    (hlt : ∀ ω, ∀ q ∈ qs ω, q < 1) (Λ : ℝ)
    (hΛ : ∀ ω, ((qs ω).map (fun q ↦ q / (1 - q))).sum ≤ Λ)
    (ρ : Ω → DensityMat (v0 "dim")) (hvρ : ∀ ω, ValidState (ρ ω))
    (ha : ∀ ω, StateAssertionHolds iqRow_defs (F + 6) (zeroCtx F (c ω)) (v0 "dim")
      iqRow.assumes (ρ ω))
    (hcl : ∀ ω, FormalRV.QParamSpecPPM.Junk.CleanOn (v0 "dim") (pool ma mb (mb + r ω)) (ρ ω)) :
    Real.exp (-Λ) *
        ((max 0 (Real.sqrt (((v0 "ordR" : ℝ) - 1) / v0 "ordR" * (8 / Real.pi ^ 2) ^ 2) -
            2 * p)) ^ 2 - 1 / (v0 "pGoodDen" : ℝ) -
          ((v0 "w0" + v0 "nWin" * v0 "wWin" : ℕ) : ℝ) * (29 / 10 ^ 9 + 1 / 2 ^ 28)) ≤
      ∑ ω, w ω *
        (eventProb iqRow_defs (F + 6) (zeroCtx F (c ω)) (v0 "dim") (N ω (ρ ω)) iqEvent).re := sorry

end

section

open FormalRV.Audit.IonQ.Compilation FormalRV.Audit.IonQ FormalRV.Audit
open scoped BigOperators
open FormalRV.Shor.Program.GateLang FormalRV.QParam FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open FormalRV.Descent.Passes.CliffordT (ctPolicy ctDepthEps ctDepthL ctDepthT)
open FormalRV.Audit.IonQ.Semantic.Bindings (iqDefs iqTop)
open FormalRV.Audit.IonQ.Driver
open FormalRV.Audit.IonQ.Success (Pair expWord)
open scoped Classical

/-- **The paper's point over the paper's masks, the replays proved**: as
`ionq_mean_at_point_masks`, with the recorded GCD's division and multiplication bounded by their
records (`Failure/GcdCount.card_QD_le`, `card_QM_le`): the only premise left is that the binary
GCD's record of `u` is inexact or not generic (`Failure/GcdCount.RecGen`) on at most the paper's
fraction `0.000149304` of the inputs `u ≠ 0` (`Failure/GcdCount.RB`, a statement about the GCD of
`p` and `u` alone), and the failure bound is `0.03353` (`Failure/Secp.pf_rec_secp`).  At
secp256k1's values and with the budget `0.30731`: at least `0.4065`. -/
theorem ionq_mean_at_point_rec
    (F : Nat) (v0 : String → Nat) [Fact (Exact.iqP v0).Prime]
    (num : Failure.Omega v0 (v0 "ordR") → Nat)
    (aenv : Failure.Omega v0 (v0 "ordR") → ArrEnv) (env : Failure.Omega v0 (v0 "ordR") → VarEnv)
    (c : Failure.Omega v0 (v0 "ordR") → Ctx)
    (hv : ∀ ω name, (c ω).lookupVar name = (withNum v0 (num ω) name : ℂ))
    (hargs : ∀ ω name, name ≠ "dim" →
      (GExpr.var name).eval (env ω) (aenv ω) = withNum v0 (num ω) name)
    (hrecord : ∀ ω, ∃ width, iqRow.qWidth = some width ∧
      (c ω).recBase = toN (SExpr.evalF iqRow_defs (F + 6) (c ω) width))
    (harr : ∀ ω nm, countA.contains nm = true → ∀ r,
      (c ω).lookupArr nm r = (FormalRV.Symbolic.tableOf (aenv ω) nm r : ℂ))
    (hreq : ∀ ω, SProp'.holds iqRow_defs (F + 6) (c ω) iqRow.requires)
    (hsynEq : ∀ ω k, ((c ω).lookupArr "synthEps" k).re = ctDepthEps k)
    (hwL : ∀ ω d, (ctDepthL d : ℝ) ≤ ((c ω).lookupArr "synthBits" d).re)
    (hwT : ∀ ω d, (ctDepthT d : ℝ) ≤ ((c ω).lookupArr "tSynth" d).re)
    (hfuel : ∀ ω, ∃ f₀ G₀,
      inst iqArtifact.gadgets (aenv ω) f₀ (env ω) iqArtifact.prog = some G₀ ∧ f₀ ≤ F + 6)
    -- the values of secp256k1's run the arithmetic reads
    (hS : Exact.IqSecp v0)
    -- the curve: a prime field, a curve with `a₁ = a₂ = a₃ = 0`, a generator of order `ordR`
    (W : WeierstrassCurve.Affine (ZMod (Exact.iqP v0)))
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) (Gpt : W.Point)
    (hord : addOrderOf Gpt = v0 "ordR")
    -- the paper's arrays for each sample of the masks
    (hmask : ∀ ω, Failure.MaskedArrays (aenv ω) v0 W Gpt (Failure.offOf ω) (Failure.ROf ω))
    -- the one premise left: the binary GCD's record of `u` is inexact or not generic on at most a
    -- fraction `0.000149304` of the inputs `u ≠ 0` (the paper's Monte Carlo fraction)
    (hRB : (Failure.RB (Failure.winPar v0) : ℝ) ≤ 149304 / 10 ^ 9 * ((Exact.iqP v0 : ℝ) - 1))
    -- the command each run's source eventually lowers to, and the run's bound
    (Cs : Failure.Omega v0 (v0 "ordR") → BaseCom (v0 "dim"))
    (hCs : ∀ ω, GAt iqInlinedGadgets (aenv ω) (v0 "dim") (env ω) 0 iqInlinedProgram (Cs ω))
    (hnum : ∀ ω, (num ω : ℝ) ≤ (v0 "pGoodDen" : ℝ) * iqGoodProb v0 (Cs ω) ∧
      (v0 "pGoodDen" : ℝ) * iqGoodProb v0 (Cs ω) < num ω + 1)
    -- the machine, each run's footprint and realisation
    (D Bmax Rmax ab mb ma : Nat)
    (hdata : iqR0 v0 + iqNE v0 ≤ D)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < v0 "dim")
    (f F' sites r : Failure.Omega v0 (v0 "ordR") → Nat)
    (hfit : ∀ ω, groundFit (ctPolicy (aenv ω)) iqArtifact.gadgets (f ω) (F' ω) (aenv ω) ab mb ma
      (env ω) iqArtifact.prog = some (sites ω, r ω))
    (hsites : ∀ ω, sites ω ≤ Bmax) (hrec : ∀ ω, r ω ≤ Rmax)
    (N : Failure.Omega v0 (v0 "ordR") → Square (v0 "dim") → Square (v0 "dim"))
    (qs : Failure.Omega v0 (v0 "ordR") → List ℝ)
    (hN : ∀ ω, FaultGround (ctPolicy (aenv ω)) iqArtifact.gadgets (f ω) (F' ω) (aenv ω)
      (v0 "dim") ab mb ma (env ω) iqArtifact.prog (N ω) (qs ω))
    (hlt : ∀ ω, ∀ q ∈ qs ω, q < 1)
    (hΛ : ∀ ω, ((qs ω).map (fun q ↦ q / (1 - q))).sum ≤ 30731 / 100000)
    (ρ : Failure.Omega v0 (v0 "ordR") → DensityMat (v0 "dim")) (hvρ : ∀ ω, ValidState (ρ ω))
    (ha : ∀ ω, StateAssertionHolds iqRow_defs (F + 6) (zeroCtx F (c ω)) (v0 "dim")
      iqRow.assumes (ρ ω))
    (hcl : ∀ ω, FormalRV.QParamSpecPPM.Junk.CleanOn (v0 "dim") (pool ma mb (mb + r ω)) (ρ ω))
    -- the paper's point
    (hW0 : v0 "w0" = 18) (hnW : v0 "nWin" = 28) (hwW : v0 "wWin" = 16)
    (hordR : v0 "ordR" = Resource.Logical.secpOrder) (hden : v0 "pGoodDen" = 10 ^ 6) :
    (4065 : ℝ) / 10 ^ 4 ≤
      ∑ ω, (1 / (Fintype.card (Failure.Omega v0 (v0 "ordR")) : ℝ)) *
        (eventProb iqRow_defs (F + 6) (zeroCtx F (c ω)) (v0 "dim") (N ω (ρ ω)) iqEvent).re := sorry

end

end FormalRV.Headline.IonQ
