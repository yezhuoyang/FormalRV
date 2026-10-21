import FormalRV.Audit.Jacinto2026.Semantic.Compilation.GadgetRows.Facts
import FormalRV.Audit.Jacinto2026.Semantic.Compilation.EndToEnd

/-!
# Jacinto2026: every gadget row of `Jacinto2026.qppm` meets its printed located row, given its source row

`lib_row_located_with` instantiated for the Jacinto2026 library (`Facts`: the rows read from the
artifact and the source, P8, the library facts), the inlined source the artifact compiles, its
admission contracts (`Admission.libKP`), and the plain-CCZ Toffoli form (`compileKW false .plainOpen`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.Jacinto2026.Compilation.GadgetRows

open FormalRV.Shor.Program.GateLang FormalRV.QParam FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.Descent.Passes.SpecText
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open FormalRV.Descent.Passes.CliffordT (ctPolicy ctEps ctDepthL ctDepthT)
open FormalRV.Descent.Passes.GadgetRowGiven FormalRV.Descent.Passes.LibRows
open FormalRV.Audit.Jacinto2026.Compilation

/-- ★★★★★★★ **Every gadget row of `Jacinto2026.qppm` meets its printed located row, conditional on
its source row.**  For every gadget row `d` of the artifact (`jcRows`, `jc_names`), at every
parameter point where the gadget's source row holds of its elaborated call in the inlined source
(`hsrc`; `Inlined.inlined_gAt` carries a source fact there), the call meets the gadget's admission
contract `Admission.K Q D` (`hpre`, `Q ≤ D`), the outcome records are data, the context agrees with
the call's environment on the count tables and holds the Clifford+T step tables, the row is read
at a fuel at which the call instantiates, and — for `jcRecycled`, the one row printed with a
synthesis budget (`jc_budgeted`) — the call's synthesis error is at most that budget: the call's
footprint is computed, and at every fitting fuel every located realisation with at most `V` idle
locations meets the artifact's parsed row for `d`, read in the artifact's table `xJC_defs`. -/
theorem jacinto2026_gadget_rows
    {d : GRow} (hd : d ∈ jcRows) {dim : Nat} {ae : ArrEnv} {env : VarEnv} {c : Ctx}
    {F Q D Bmax Rmax ab mb ma : Nat} (hQD : Q ≤ D)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < dim)
    (hpre : (Admission.K Q D d.g).pre (callEnv ae env d.xs) 0)
    (hsrc : ∀ Cs : BaseCom dim, GAt jcInlinedGadgets ae dim env 0 (cgOf d.g d.xs) Cs →
      SourceSemanticAt (blockOf d.src) xJC_srcDefs F c dim Cs)
    (hdata : OutcomesOnData xJC_srcDefs F c D d.src.outcomes)
    (hc : AgreeOff countS countA env ae c)
    (hwL : ∀ k, (ctDepthL k : ℝ) ≤ (c.lookupArr "synthBits" k).re)
    (hwT : ∀ k, (ctDepthT k : ℝ) ≤ (c.lookupArr "tSynth" k).re)
    (Tg : QParamPPMAST) (hTg : compileKW false .plainOpen (cgOf d.g d.xs) = some Tg)
    (hfuel : ∃ f₀ G₀, inst jcArtifact.gadgets ae f₀ env (printed Tg) = some G₀ ∧ f₀ ≤ F)
    (hbud : d.E.isSome = true → ∀ f Gp, inst jcArtifact.gadgets ae f env (printed Tg) = some Gp →
      budget (ctEps ae) Gp ≤ boundValue xJC_defs F c d.E) :
    (∃ f F' sites r, groundFit (ctPolicy ae) jcArtifact.gadgets f F' ae ab mb ma env (printed Tg) =
      some (sites, r)) ∧
    ∀ f F' sites r, groundFit (ctPolicy ae) jcArtifact.gadgets f F' ae ab mb ma env (printed Tg) =
      some (sites, r) → sites ≤ Bmax → r ≤ Rmax →
    ∀ (rs : LocRates), rs.Nonneg → ∀ (V : Nat) (xL xT : ℂ) (N : Square dim → Square dim),
      LocatedGround rs (ctPolicy ae) jcArtifact.gadgets f F' ae dim ab mb ma env (printed Tg) N V →
      LocatedRow (blockOf d.art) xJC_defs F (withLoc c rs.pL rs.pT rs.pI xL xT (V : ℂ)) dim D
        (pool ma mb (mb + r)) d.art.bound N := by
  have hg := gadgets_are_the_compilation
  rw [compileGadgetsW_raw false .plainOpen] at hg
  obtain ⟨L, hL, hLp⟩ := Option.map_eq_some_iff.mp hg
  have hlib : LibCompiledW false .plainOpen jcInlinedGadgets L :=
    libCompiledW_raw false .plainOpen jcInlinedGadgets L hL
      (fun d hd ↦ List.all_eq_true.mp inlined_shift_free.2 d hd)
  have hK : LibKP jcInlinedGadgets (SynthOK D ae) D ae (Admission.K Q D) := by
    rw [inlined_lit]
    exact Admission.libKP Q D ae hQD
  rw [jc_defs] at hbud ⊢
  have H := lib_row_located_with false .plainOpen (gadgetsOK_of_b inlined_gadgets_ok) hlib hLp
    jc_transport jc_facts hK hd hD hA hR hM hpre hsrc hdata hc hwL hwT Tg hTg hfuel hbud
  have hgiven : d.art.given = none := by
    rw [gadgetRow_given jc_transport jc_facts hd]; exact given_none_of jc_givenRows hd
  refine ⟨H.1, fun f F' sites r hfit hs hr rs hrs V xL xT N hN ↦ ?_⟩
  exact (locatedRowGiven_none (b := blockOf d.art) hgiven _ _ _ _ _ _ _).mp
    (H.2 f F' sites r hfit hs hr rs hrs V xL xT N hN)

#verify_clean jacinto2026_gadget_rows

end FormalRV.Audit.Jacinto2026.Compilation.GadgetRows
