import FormalRV.Audit.Vanilla.Semantic.Compilation.ArtifactIsTheCompilation
import FormalRV.Audit.Vanilla.Semantic.Contracts.RequiresDecode
import FormalRV.QParamSpecPPM.Surface.TraceNormSurface
import FormalRV.QParamSpecPPM.Surface.NoiseSurface
import FormalRV.Descent.Passes.LocatedAdmit

/-!
# The printed row of `Vanilla.qppm`, read from the file

The artifact's global `noise` specification (`qppm_noise_def`) and its `spec program:` row
(`qppm_tracenorm_def`) are read from the file and pinned here:

    noise   measure, prepare |Y+>      : Φ~ = N∘Φ, ||(N - id)(ρ)||_1 <= 2·pL·tr(ρ)
            prepare |T>, prepare |CCZ> : Φ~ = N∘Φ, ||(N - id)(ρ)||_1 <= 2·pT·tr(ρ)
            idle                       : ||(N - id)(ρ)||_1 <= 2·pI·tr(ρ)
            frame                      : Φ~ = Φ
            N_L = …        N_T = …        N_I = V        NL_g(…) = …        NT_g(…) = …

    ∀ r < N .
    requires  …                                  (the source row's, verbatim)
    assumes   {{ … }}
    ensures   {{ … }}  within ||Tr_anc(.)||_1 <= E + 2 * (pL * N_L + pT * N_T + pI * N_I)
    outcomes  Pr[ rFound(…) ]  ≥  4 / (pi^2 * K(N)) - E - (pL * N_L + pT * N_T + pI * N_I)

with `E = Σ i < m . Σ s < i . 3·synthEps[i - s + 2]` the synthesis error of the inverse Fourier
transform (`qftBound`).

* `row_clauses`, `row_defs`, `row_bounds`: the row states the source row's clauses and definitions
  (`shShorReq`, `shDefs`), its outcome bound relaxed by `qftBound`, then by the located
  logical-error term, and its trace-norm bound is `qftBound + 2·L`.
* `noise_tables`, `noise_program`: the printed count functions `NL_g`, `NT_g` are the gadgets' and
  the printed `N_L`, `N_T` the program's — the kernel renders the counts of every gadget of the
  artifact, the 21 controlled twins included, and compares them with the noise block.
* `noise_fresh`: the row's clauses and definitions read no name of the noise specification.

This is the parse and its pins.  That a located realisation of the artifact MEETS the row is the
further theorem `artifact_meets_printed_spec` of the three paper audits; it is not proved for this
program yet.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.Vanilla.Compilation

open FormalRV.Shor.Program.GateLang FormalRV.QParam FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.CorpusShor
open FormalRV.QParamSpec.CorpusShorRow.ReqDecode

qppm_tracenorm_def vaRow from "FormalRV/Audit/Vanilla/Vanilla.qppm" for "program"
qppm_noise_def vaNoise from "FormalRV/Audit/Vanilla/Vanilla.qppm"

/-! ## The printed row -/

/-- The printed synthesis budget: three synthesized rotations for every controlled rotation of the
inverse Fourier transform, `Σ i < m . Σ s < i . 3·synthEps[i - s + 2]`. -/
def qftBound : SExpr :=
  .sum "rv_i" (.var "m")
    (.sum "rv_s" (.var "rv_i")
      (.mul (.lit 3) (.idx "synthEps" (.add (.sub (.var "rv_i") (.var "rv_s")) (.lit 2)))))

/-- The artifact's row states the source row's clauses, text for text, and its outcome bound
relaxed by the synthesis budget, then by the located logical-error term. -/
theorem row_clauses :
    vaRow.binders = shShorReq.binders ∧ vaRow.requires = shShorReq.requires ∧
      vaRow.assumes = shShorReq.assumes ∧ vaRow.ensures = shShorReq.ensures ∧
      vaRow.outcomes = widen lsumE (widen qftBound shShorReq.outcomes) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- …against the source's `define` table. -/
theorem row_defs : vaRow_defs = shDefs := rfl

/-- The printed trace-norm bound is the transform's synthesis budget plus twice the located
logical-error term, and the row carries no other error suffix. -/
theorem row_bounds :
    vaRow_traceNormError = some (.add qftBound (.mul (.lit 2) lsumE)) ∧
      vaRow_outcomeError = none :=
  ⟨rfl, rfl⟩

/-- The source outcome: `Pr[ rFound(…) ] ≥ 4 / (pi^2 · K(N))`. -/
theorem source_outcomes :
    shShorReq.outcomes = .prPred shPred .ge shBound := sh_outcomes_pin

/-! ## The printed noise specification -/

/-- The context names the program's count expressions agree on: every name but `dim`. -/
def countS : List String := ["dim"]

/-- The tables the count expressions read: the program has none. -/
def countA : List String := []

/-- ★ **The printed rate declarations** are the ones the located-noise theorems assume. -/
theorem noise_rates : vaNoise.rates = NoiseSurface.paperRates := by decide

/-- ★ **The printed count functions are the gadgets'**: the kernel renders every gadget's counts,
the controlled twins' included, and compares them with the noise block's definitions. -/
theorem noise_tables :
    tableOKB .L vaArtifact.gadgets vaNoise.defs countS countA = true ∧
      tableOKB .T vaArtifact.gadgets vaNoise.defs countS countA = true := by
  constructor <;> qppm_kernel_rfl

/-- ★ **The printed `N_L`, `N_T` are the program's counts.** -/
theorem noise_program :
    (renderLin .L vaArtifact.prog).map Lin.toExpr = .ok vaNoise.nL ∧
      (renderLin .T vaArtifact.prog).map Lin.toExpr = .ok vaNoise.nT ∧
      pOK countS countA vaArtifact.prog = true := by
  refine ⟨?_, ?_, ?_⟩ <;> qppm_kernel_rfl

/-- ★ **The printed `N_I` is the idle bound `V`**, a free name of the noise specification. -/
theorem noise_idle : vaNoise.nI = .var "V" := rfl

open FormalRV.QParamSpec.QParamSpec.CtxCongr in
/-- The row's clauses and definitions read no name of the noise specification. -/
theorem noise_fresh :
    DefEnvFresh vaRow_defs locNames ∧
      FreshOff locNames (stateVarsOf shShorReq.assumes) ∧
      FreshOff locNames (stateVarsOf shShorReq.ensures) ∧
      FreshOff locNames (outcomesVarsOf shShorReq.outcomes) := by
  refine ⟨defEnvFresh_ofK ?_, stateFresh_ofK ?_, stateFresh_ofK ?_, outcomesFresh_ofK ?_⟩ <;>
    qppm_kernel_rfl

#verify_clean row_clauses
#verify_clean row_bounds
#verify_clean noise_tables
#verify_clean noise_program
#verify_clean noise_fresh

end FormalRV.Audit.Vanilla.Compilation
