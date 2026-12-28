import FormalRV.Audit.IonQFixed.Semantic.Compilation.MeanSuccess

/-!
# IonQ, repaired program: headline theorems, as statements

Each theorem is stated as the library states it, with `sorry` in place of the proof.
`FormalRVChallenge/IonQFixed.json` configures `lake comparator`, which checks them against
`FormalRVChallenge.Proofs.IonQFixed`.
-/

set_option warn.sorry false

namespace FormalRV.Headline.IonQFixed

section

open FormalRV.Audit.IonQFixed.Compilation FormalRV.Audit.IonQFixed FormalRV.Audit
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
open FormalRV.Audit.IonQ.Compilation
open FormalRV.Audit.IonQ
open scoped Classical

/-- **The point of IonQFixed over the paper's masks**: as `ionq_mean_at_point_rec`, at the point
where the binary GCD's record is exact on every input (`Failure/Point.IqFixed`), so with no premise
on the GCD; the failure bound is `1.08·10⁻⁴` (`Failure/Point.pf_fixed`).  With a fault budget `Λ`
and `exp Λ ≤ e`: at least any `val` with `val·e ≤ 0.65665`. -/
theorem ionq_fixed_mean
    (F : Nat) (v0 : String → Nat) [Fact (Exact.iqP v0).Prime]
    (num : IonQ.Failure.Omega v0 (v0 "ordR") → Nat)
    (aenv : IonQ.Failure.Omega v0 (v0 "ordR") → ArrEnv)
    (env : IonQ.Failure.Omega v0 (v0 "ordR") → VarEnv) (c : IonQ.Failure.Omega v0 (v0 "ordR") → Ctx)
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
    -- the point of IonQFixed on secp256k1's field
    (hS : Failure.IqFixed v0)
    -- the curve: a prime field, a curve with `a₁ = a₂ = a₃ = 0`, a generator of order `ordR`
    (W : WeierstrassCurve.Affine (ZMod (Exact.iqP v0)))
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) (Gpt : W.Point)
    (hord : addOrderOf Gpt = v0 "ordR")
    -- the paper's arrays for each sample of the masks
    (hmask : ∀ ω, IonQ.Failure.MaskedArrays (aenv ω) v0 W Gpt (IonQ.Failure.offOf ω)
    (IonQ.Failure.ROf ω))
    -- the command each run's source eventually lowers to, and the run's bound
    (Cs : IonQ.Failure.Omega v0 (v0 "ordR") → BaseCom (v0 "dim"))
    (hCs : ∀ ω, GAt iqInlinedGadgets (aenv ω) (v0 "dim") (env ω) 0 iqInlinedProgram (Cs ω))
    (hnum : ∀ ω, (num ω : ℝ) ≤ (v0 "pGoodDen" : ℝ) * iqGoodProb v0 (Cs ω) ∧
      (v0 "pGoodDen" : ℝ) * iqGoodProb v0 (Cs ω) < num ω + 1)
    -- the machine, each run's footprint and realisation
    (D Bmax Rmax ab mb ma : Nat)
    (hdata : iqR0 v0 + iqNE v0 ≤ D)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < v0 "dim")
    (f F' sites r : IonQ.Failure.Omega v0 (v0 "ordR") → Nat)
    (hfit : ∀ ω, groundFit (ctPolicy (aenv ω)) iqArtifact.gadgets (f ω) (F' ω) (aenv ω) ab mb ma
      (env ω) iqArtifact.prog = some (sites ω, r ω))
    (hsites : ∀ ω, sites ω ≤ Bmax) (hrec : ∀ ω, r ω ≤ Rmax)
    (N : IonQ.Failure.Omega v0 (v0 "ordR") → Square (v0 "dim") → Square (v0 "dim"))
    (qs : IonQ.Failure.Omega v0 (v0 "ordR") → List ℝ)
    (hN : ∀ ω, FaultGround (ctPolicy (aenv ω)) iqArtifact.gadgets (f ω) (F' ω) (aenv ω)
      (v0 "dim") ab mb ma (env ω) iqArtifact.prog (N ω) (qs ω))
    (hlt : ∀ ω, ∀ q ∈ qs ω, q < 1)
    -- the fault budget, and the value it leaves
    (Λ eΛ val : ℝ) (hexp : Real.exp Λ ≤ eΛ) (hval0 : 0 ≤ val) (hval : val * eΛ ≤ 65665 / 100000)
    (hΛ : ∀ ω, ((qs ω).map (fun q ↦ q / (1 - q))).sum ≤ Λ)
    (ρ : IonQ.Failure.Omega v0 (v0 "ordR") → DensityMat (v0 "dim")) (hvρ : ∀ ω, ValidState (ρ ω))
    (ha : ∀ ω, StateAssertionHolds iqRow_defs (F + 6) (zeroCtx F (c ω)) (v0 "dim")
      iqRow.assumes (ρ ω))
    (hcl : ∀ ω, FormalRV.QParamSpecPPM.Junk.CleanOn (v0 "dim") (pool ma mb (mb + r ω)) (ρ ω))
    -- the paper's point
    (hW0 : v0 "w0" = 18) (hnW : v0 "nWin" = 28) (hwW : v0 "wWin" = 16)
    (hordR : v0 "ordR" = Resource.Logical.secpOrder) (hden : v0 "pGoodDen" = 10 ^ 6) :
    val ≤
      ∑ ω, (1 / (Fintype.card (IonQ.Failure.Omega v0 (v0 "ordR")) : ℝ)) *
        (eventProb iqRow_defs (F + 6) (zeroCtx F (c ω)) (v0 "dim") (N ω (ρ ω)) iqEvent).re := sorry

end

end FormalRV.Headline.IonQFixed
