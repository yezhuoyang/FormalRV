import FormalRV.Audit.Zhou2025.Semantic.Compilation.GadgetRows.Facts
import FormalRV.Audit.Zhou2025.Semantic.Compilation.EndToEnd

/-!
# Zhou2025: every gadget row of `Zhou2025.qppm` meets its printed located row, given its source row

`lib_row_located_with` instantiated for the Zhou2025 library (`Facts`: the rows read from the
artifact and the source, P8, the library facts), its admission contracts (`Admission.libKP`, the
GE2021 members' contracts carried over and the driver's), and the pass chain with the
auto-corrected Toffoli form (`compileKW false .autoOpen`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.Zhou2025.Compilation.GadgetRows

open FormalRV.Shor.Program.GateLang FormalRV.QParam FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.Descent.Passes.SpecText
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open FormalRV.Descent.Passes.CliffordT (ctPolicy ctEps ctDepthL ctDepthT)
open FormalRV.Descent.Passes.GadgetRowGiven FormalRV.Descent.Passes.LibRows
open FormalRV.Audit.Zhou2025.Compilation
open FormalRV.Audit.GidneyEkera2021.Compilation (countS countA)

/-- ★★★★★★★ **Every gadget row of `Zhou2025.qppm` meets its printed located row, conditional on its
source row.**  For every gadget row `d` of the artifact (`zhRows`, `zh_names`), at every parameter
point where the gadget's source row holds of its elaborated call (`hsrc`), the call meets the
gadget's admission contract `Admission.ZK Q D` (`hpre`, `Q ≤ D`), the outcome records are data,
the context agrees with the call's environment on the count tables and holds the Clifford+T step
tables, the row is read at a fuel at which the call instantiates, and — for `zhRecycled`, the one
row printed with a synthesis budget (`zh_budgeted`) — the call's synthesis error is at most that
budget: the call's footprint is computed, and at every fitting fuel every located realisation with
at most `V` idle locations meets the artifact's parsed row for `d`, read in `xZH_defs`. -/
theorem zhou2025_gadget_rows
    {d : GRow} (hd : d ∈ zhRows) {dim : Nat} {ae : ArrEnv} {env : VarEnv} {c : Ctx}
    {F Q D Bmax Rmax ab mb ma : Nat} (hQD : Q ≤ D)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < dim)
    (hpre : (Admission.ZK Q D d.g).pre (callEnv ae env d.xs) 0)
    (hsrc : ∀ Cs : BaseCom dim, GAt zhSourceGadgets ae dim env 0 (cgOf d.g d.xs) Cs →
      SourceSemanticAt (blockOf d.src) xZH_srcDefs F c dim Cs)
    (hdata : OutcomesOnData xZH_srcDefs F c D d.src.outcomes)
    (hc : AgreeOff countS countA env ae c)
    (hwL : ∀ k, (ctDepthL k : ℝ) ≤ (c.lookupArr "synthBits" k).re)
    (hwT : ∀ k, (ctDepthT k : ℝ) ≤ (c.lookupArr "tSynth" k).re)
    (Tg : QParamPPMAST) (hTg : compileKW false .autoOpen (cgOf d.g d.xs) = some Tg)
    (hfuel : ∃ f₀ G₀, inst zhArtifact.gadgets ae f₀ env (printed Tg) = some G₀ ∧ f₀ ≤ F)
    (hbud : d.E.isSome = true → ∀ f Gp, inst zhArtifact.gadgets ae f env (printed Tg) = some Gp →
      budget (ctEps ae) Gp ≤ boundValue xZH_defs F c d.E) :
    (∃ f F' sites r, groundFit (ctPolicy ae) zhArtifact.gadgets f F' ae ab mb ma env (printed Tg) =
      some (sites, r)) ∧
    ∀ f F' sites r, groundFit (ctPolicy ae) zhArtifact.gadgets f F' ae ab mb ma env (printed Tg) =
      some (sites, r) → sites ≤ Bmax → r ≤ Rmax →
    ∀ (rs : LocRates), rs.Nonneg → ∀ (V : Nat) (xL xT : ℂ) (N : Square dim → Square dim),
      LocatedGround rs (ctPolicy ae) zhArtifact.gadgets f F' ae dim ab mb ma env (printed Tg) N V →
      LocatedRow (blockOf d.art) xZH_defs F (withLoc c rs.pL rs.pT rs.pI xL xT (V : ℂ)) dim D
        (pool ma mb (mb + r)) d.art.bound N := by
  have hg := gadgets_are_the_compilation
  rw [compileGadgetsW_raw false .autoOpen] at hg
  obtain ⟨L, hL, hLp⟩ := Option.map_eq_some_iff.mp hg
  have hlib : LibCompiledW false .autoOpen zhSourceGadgets L :=
    libCompiledW_raw false .autoOpen zhSourceGadgets L hL
      (fun d hd ↦ List.all_eq_true.mp source_shift_free.2 d hd)
  have hK : LibKP zhSourceGadgets (SynthOK D ae) D ae (Admission.ZK Q D) := Admission.libKP Q D ae hQD
  rw [zh_defs] at hbud ⊢
  have H := lib_row_located_with false .autoOpen (gadgetsOK_of_b source_gadgets_ok) hlib hLp
    zh_transport zh_facts hK hd hD hA hR hM hpre hsrc hdata hc hwL hwT Tg hTg hfuel hbud
  have hgiven : d.art.given = none := by
    rw [gadgetRow_given zh_transport zh_facts hd]; exact given_none_of zh_givenRows hd
  refine ⟨H.1, fun f F' sites r hfit hs hr rs hrs V xL xT N hN ↦ ?_⟩
  exact (locatedRowGiven_none (b := blockOf d.art) hgiven _ _ _ _ _ _ _).mp
    (H.2 f F' sites r hfit hs hr rs hrs V xL xT N hN)

#verify_clean zhou2025_gadget_rows

end FormalRV.Audit.Zhou2025.Compilation.GadgetRows
