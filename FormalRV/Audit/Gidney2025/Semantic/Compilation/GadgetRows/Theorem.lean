import FormalRV.Audit.Gidney2025.Semantic.Compilation.GadgetRows.Facts
import FormalRV.Audit.Gidney2025.Semantic.Compilation.Admission.Top
import FormalRV.Audit.Gidney2025.Semantic.Compilation.ArtifactMeansSource

/-!
# Gidney2025: every gadget row of `Gidney2025.qppm` meets its printed located row, given its source row

`lib_row_located_with` at the pass option `S-ACCX` and `S-ACCX-OPEN` (`compileKW false .autoOpen`)
instantiated for the Gidney2025 library (`Facts`: the rows read from the
regenerated artifact and the source, P8, the library facts, the define tables, the regenerated
library).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.Gidney2025.Compilation.GadgetRows

open FormalRV.Shor.Program.GateLang FormalRV.QParam FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.Descent.Passes.SpecText
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open FormalRV.Descent.Passes.CliffordT (ctPolicy ctEps ctDepthL ctDepthT)
open FormalRV.Descent.Passes.GadgetRowGiven FormalRV.Descent.Passes.LibRows
open FormalRV.Audit.Gidney2025.Compilation

/-- **Every gadget row of `Gidney2025.qppm` meets its printed located row, conditional on its
source row.**  For every gadget row `d` of the artifact (`g25Rows`, `g25_names`), at every parameter
point where the gadget's source row holds of its elaborated call in the source's `define` table
(`hsrc`), the call meets the paper's admission contract `Admission.K Q D` (`hpre`, `Q ≤ D`), the
outcome records are data, the context agrees with the call's environment on the count tables and
holds the Clifford+T step tables, the row is read at a fuel at which the call instantiates, and —
for the rows printed with a synthesis budget only (`g25_budgeted`) — the call's synthesis error is
at most that budget: the call's footprint is computed, and at every fitting fuel every located
realisation with at most `V` idle locations meets the artifact's parsed row for `d`, read in the
artifact's table `xG25_defs`. -/
theorem gidney2025_gadget_rows
    {d : GRow} (hd : d ∈ g25Rows) {dim : Nat} {ae : ArrEnv} {env : VarEnv} {c : Ctx}
    {F Q D Bmax Rmax ab mb ma : Nat} (hQD : Q ≤ D)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < dim)
    (hpre : (Admission.K Q D d.g).pre (callEnv ae env d.xs) 0)
    (hsrc : ∀ Cs : BaseCom dim, GAt g25SourceGadgets ae dim env 0 (cgOf d.g d.xs) Cs →
      SourceSemanticAt (blockOf d.src) xG25_srcDefs F c dim Cs)
    (hdata : OutcomesOnData xG25_srcDefs F c D d.src.outcomes)
    (hc : AgreeOff countS countA env ae c)
    (hwL : ∀ k, (ctDepthL k : ℝ) ≤ (c.lookupArr "synthBits" k).re)
    (hwT : ∀ k, (ctDepthT k : ℝ) ≤ (c.lookupArr "tSynth" k).re)
    (Tg : QParamPPMAST) (hTg : compileKW false .autoOpen (cgOf d.g d.xs) = some Tg)
    (hfuel : ∃ f₀ G₀, inst g25Artifact.gadgets ae f₀ env (printed Tg) = some G₀ ∧ f₀ ≤ F)
    (hbud : d.E.isSome = true → ∀ f Gp, inst g25Artifact.gadgets ae f env (printed Tg) = some Gp →
      budget (ctEps ae) Gp ≤ boundValue xG25_defs F c d.E) :
    (∃ f F' sites r, groundFit (ctPolicy ae) g25Artifact.gadgets f F' ae ab mb ma env (printed Tg) =
      some (sites, r)) ∧
    ∀ f F' sites r, groundFit (ctPolicy ae) g25Artifact.gadgets f F' ae ab mb ma env (printed Tg) =
      some (sites, r) → sites ≤ Bmax → r ≤ Rmax →
    ∀ (rs : LocRates), rs.Nonneg → ∀ (V : Nat) (xL xT : ℂ) (N : Square dim → Square dim),
      LocatedGround rs (ctPolicy ae) g25Artifact.gadgets f F' ae dim ab mb ma env (printed Tg) N V →
      LocatedRowGiven (blockOf d.art) xG25_defs F (withLoc c rs.pL rs.pT rs.pI xL xT (V : ℂ)) dim D
        (pool ma mb (mb + r)) d.art.bound N := by
  have hg := gadgets_are_the_compilation
  rw [compileGadgetsW_raw false .autoOpen] at hg
  obtain ⟨L, hL, hLp⟩ := Option.map_eq_some_iff.mp hg
  have hlib : LibCompiledW false .autoOpen g25SourceGadgets L :=
    libCompiledW_raw false .autoOpen g25SourceGadgets L hL
      (fun d hd ↦ List.all_eq_true.mp source_shift_free.2 d hd)
  rw [g25_defs] at hbud ⊢
  have H := lib_row_located_with false .autoOpen (gadgetsOK_of_b source_gadgets_ok) hlib hLp
    g25_transport g25_facts
    (Admission.libK Q D ae hQD) hd hD hA hR hM hpre hsrc hdata hc hwL hwT Tg hTg hfuel hbud
  exact H

#verify_clean gidney2025_gadget_rows

end FormalRV.Audit.Gidney2025.Compilation.GadgetRows
