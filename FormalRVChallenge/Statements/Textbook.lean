import FormalRV.Audit.Textbook.Semantic.Compilation.ArtifactMeetsPrintedSpec
import FormalRV.Audit.Textbook.Semantic.Compilation.IdealRun

/-!
# Textbook Shor: headline theorems, as statements

Each theorem is stated as the library states it, with `sorry` in place of the proof.
`FormalRVChallenge/Textbook.json` configures `lake comparator`, which checks them against
`FormalRVChallenge.Proofs.Textbook`.
-/

set_option warn.sorry false

namespace FormalRV.Headline.Textbook

section

open FormalRV.Audit.Vanilla.Compilation FormalRV.Audit.Vanilla FormalRV.Audit
open FormalRV.QParamSpec.CorpusShorRow.ReqDecode (sh_outcomes_pin)
open FormalRV.Audit.ShorSucceedsWithBoundedProbability (vanillaShorBound)
open FormalRV.Shor.Program.GateLang FormalRV.QParam FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open FormalRV.Descent.Passes.CliffordT (ctPolicy ctEps ctDepthEps ctDepthL ctDepthT
  ground_endpoint_ct)
open FormalRV.Descent.Passes.P2b
open FormalRV.QParamSpec.CorpusShor FormalRV.QParamSpec.CorpusShorRow
open FormalRV.QParamSpec.CorpusShorRow.ReqDecode
open FormalRV.QParamSpec.CorpusShorRow.ChainOutcomes (shPred_width)
open FormalRV.QParamSpec.QParamSpec.CtxCongr (lookupVar_withVar)
open FormalRV.Audit.Vanilla.CtrlDescend (shSlots shAnc)
open FormalRV.Examples.Shor.Compilation (sourceGadgets sourceProgram elaborated ctrlElim_accepts
  gadgets_ok shift_free)
open FormalRV.Audit.Vanilla.Compilation.Admission (elaborated_admitted four_le_exponent)

/-- **`Textbook.qppm` meets its own printed `spec program:` row on a machine with located
logical errors**, as parsed from the file.

At every parameter point where `j` is the order of `a` (the row's guard) and the row's parsed
`requires` holds, with the context's `synthEps` table at least the certified error of a request of
each depth (`ctDepthEps`), its `synthBits` and `tSynth` tables at least the Clifford+T policy's
steps of each depth, and the row read at a fuel at which the program instantiates, whenever the
artifact's footprint fits the machine:

* the ideal program denotes a channel;
* for all rates `pL, pT, pI ≥ 0`, every idle bound `V` and every located realisation `N'` of the
  program with at most `V` idle locations (`LocatedGround`), the row holds of `N'` in the row's
  context with `pL`, `pT`, `pI`, the program's step counts `N_L`, `N_T` and `N_I = V` bound as
  the noise specification defines them:
  `ensures … within ||Tr_anc(.)||_1 <= E + 2 * (pL * N_L + pT * N_T + pI * N_I)` and
  `outcomes Pr[ rFound(…) ] ≥ 4 / (pi^2 * K(N)) - E - (pL * N_L + pT * N_T + pI * N_I)`, with
  `E = Σ i < m . Σ s < i . 3·synthEps[i - s + 2]`.

No trace preservation is assumed of `N'`: it follows from the model. -/
theorem artifact_meets_printed_spec
    (Fs dim m bits N aa ainv rec : Nat) (c : Ctx)
    (hv : ∀ name, name ≠ "dim" →
      c.lookupVar name = (((GExpr.var name).eval (shorEnv m bits N aa ainv rec) [] : Nat) : ℂ))
    (hd : c.lookupVar "dim" = (dim : ℂ))
    (hrecord : ∃ width, vaRow.qWidth = some width ∧
      c.recBase = toN (SExpr.evalF vaRow_defs Fs c width))
    (hFb : bits + 2 ≤ Fs) (hFm : 2 * m + 7 ≤ Fs)
    (j : Nat) (hj : j < N)
    (hreq : SProp'.holds vaRow_defs Fs (c.withVar "r" ((j : Nat) : ℂ)) vaRow.requires)
    (hg : SProp'.holds vaRow_defs Fs (c.withVar "r" ((j : Nat) : ℂ)) vaRow.requires.guard)
    (hsyn : ∀ k, ctDepthEps k ≤ (c.lookupArr "synthEps" k).re)
    (hwL : ∀ d, (ctDepthL d : ℝ) ≤ (c.lookupArr "synthBits" d).re)
    (hwT : ∀ d, (ctDepthT d : ℝ) ≤ (c.lookupArr "tSynth" d).re)
    (hfuel : ∃ f₀ G₀, inst vaArtifact.gadgets [] f₀ (shorEnv m bits N aa ainv rec)
      vaArtifact.prog = some G₀ ∧ f₀ ≤ Fs)
    (Bmax Rmax ab mb ma : Nat)
    (hD : rec + m + m ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < dim) :
    (∃ f F' sites r, groundFit (ctPolicy []) vaArtifact.gadgets f F' [] ab mb ma
      (shorEnv m bits N aa ainv rec) vaArtifact.prog = some (sites, r)) ∧
    ∀ f F' sites r, groundFit (ctPolicy []) vaArtifact.gadgets f F' [] ab mb ma
      (shorEnv m bits N aa ainv rec) vaArtifact.prog = some (sites, r) → sites ≤ Bmax → r ≤ Rmax →
    (∃ actual : BaseCom dim,
      groundDenote (ctPolicy []) vaArtifact.gadgets f F' [] dim ab mb ma
        (shorEnv m bits N aa ainv rec) vaArtifact.prog = some actual) ∧
    ∀ (rs : LocRates), rs.Nonneg → ∀ (V : Nat) (N' : Square dim → Square dim),
      LocatedGround rs (ctPolicy []) vaArtifact.gadgets f F' [] dim ab mb ma
        (shorEnv m bits N aa ainv rec) vaArtifact.prog N' V →
      NoisyRow vaRow vaRow_defs Fs
        (withLoc (c.withVar "r" ((j : Nat) : ℂ)) rs.pL rs.pT rs.pI
          (SExpr.evalF vaNoise.defs Fs c vaNoise.nL) (SExpr.evalF vaNoise.defs Fs c vaNoise.nT)
          (V : ℂ))
        dim (rec + m + m) (pool ma mb (mb + r)) vaRow_traceNormError N' := sorry

end

section

open FormalRV.Audit.Vanilla.Compilation FormalRV.Audit.Vanilla FormalRV.Audit
open FormalRV.QParamSpec.CorpusShorRow.ReqDecode (sh_outcomes_pin)
open FormalRV.Audit.ShorSucceedsWithBoundedProbability (vanillaShorBound)
open FormalRV.Shor.Program.GateLang FormalRV.QParam FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open FormalRV.Descent.Passes.CliffordT (ctPolicy ctEps ctDepthEps)
open FormalRV.QParamSpec.CorpusShor FormalRV.QParamSpec.CorpusShorRow
open FormalRV.QParamSpec.CorpusShorRow.ReqDecode
open FormalRV.QParamSpec.CorpusShorRow.ChainOutcomes (shPred_width shBound_re)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (c_eval_psd_preserving)
open FormalRV.Audit.Vanilla.ErrorBudget (rowApproxError)
open FormalRV.SQIRPort (invFact)
open scoped ComplexOrder

/-- **One run without logical error.**  The stage's ideal channel finds the order with
probability at least `4 / (π²·K(N)) − rowApproxError m`, and at most `1`. -/
theorem ideal_run_success
    (Fs dim m bits N aa ainv rec : Nat) (c : Ctx)
    (hv : ∀ name, name ≠ "dim" →
      c.lookupVar name = (((GExpr.var name).eval (shorEnv m bits N aa ainv rec) [] : Nat) : ℂ))
    (hd : c.lookupVar "dim" = (dim : ℂ))
    (hrecord : ∃ width, vaRow.qWidth = some width ∧
      c.recBase = toN (SExpr.evalF vaRow_defs Fs c width))
    (hFb : bits + 2 ≤ Fs) (hFm : 2 * m + 7 ≤ Fs)
    (j : Nat) (hj : j < N)
    (hreq : SProp'.holds vaRow_defs Fs (c.withVar "r" ((j : Nat) : ℂ)) vaRow.requires)
    (hg : SProp'.holds vaRow_defs Fs (c.withVar "r" ((j : Nat) : ℂ)) vaRow.requires.guard)
    (Bmax Rmax ab mb ma : Nat)
    (hD : rec + m + m ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < dim) :
    ∀ f F' sites r, groundFit (ctPolicy []) vaArtifact.gadgets f F' [] ab mb ma
      (shorEnv m bits N aa ainv rec) vaArtifact.prog = some (sites, r) → sites ≤ Bmax → r ≤ Rmax →
    ∃ actual : BaseCom dim,
      groundDenote (ctPolicy []) vaArtifact.gadgets f F' [] dim ab mb ma
        (shorEnv m bits N aa ainv rec) vaArtifact.prog = some actual ∧
      ∀ ρ : DensityMat dim, ValidState ρ →
        StateAssertionHolds vaRow_defs Fs (c.withVar "r" ((j : Nat) : ℂ)) dim vaRow.assumes ρ →
        FormalRV.QParamSpecPPM.Junk.CleanOn dim (pool ma mb (mb + r)) ρ →
        4 / (Real.pi ^ 2 * (invFact N : ℝ)) - rowApproxError m ≤
            (eventProb vaRow_defs Fs (c.withVar "r" ((j : Nat) : ℂ)) dim (c_eval actual ρ)
              shPred).re ∧
          (eventProb vaRow_defs Fs (c.withVar "r" ((j : Nat) : ℂ)) dim (c_eval actual ρ)
            shPred).re ≤ 1 := sorry

end

end FormalRV.Headline.Textbook
