import FormalRV.Audit.CainXu2026.Semantic.Compilation.ArtifactMeetsSpec
import FormalRV.Descent.Passes.CliffordTEndpoint

/-!
# `CainXu2026.qppm` meets `cainxu2026` under the Clifford+T policy

`artifact_meets_spec` with the synthesis policy fixed to `CliffordT.ctPolicy`, which is certified
with no hypothesis (`ct_cert_checked`, from kernel-checked word certificates) and whose bodies call
no gadget (`ctPolicy_callFree`).  The approximation error is at most `2·10⁻⁹` per synthesis request
of the instantiated artifact (`ct_budget_le`), in place of the abstract `Σ eps`.

Independent numerical checks (a gate-level simulation of a compiled artifact, a mutation test, and
a 60-digit recomputation of every word's error) are recorded in
`docs/design/PROG_TO_QPPM_PASSES.md`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.CainXu2026.Compilation

open FormalRV.Shor.Program.GateLang FormalRV.QParam FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Descent.Passes.CliffordT
  (ctPolicy ctEps ctPolicy_callFree ct_cert_checked ct_budget_le)

/-- ★★★★★★ **`CainXu2026.qppm` meets `cainxu2026` under the Clifford+T policy**, within
`2·10⁻⁹` per synthesis request of its instantiation, at every parameter point meeting the
row's `requires` where admission and the footprint check pass.  No synthesis hypothesis
remains.

Conditional on `CxLA.LaRunwayRow`: the lookup-add step `cxLaRunwayAt`, over the decoded
lookup, meets its row (the open obligation of the decoded-lookup program). -/
theorem artifact_meets_spec_ct (hLA : CxLA.LaRunwayRow)
    (F : Nat) (env venv : VarEnv) (aenv : ArrEnv) (c : Ctx) (v : String → Nat)
    (T tb : Nat → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env aenv = v name)
    (hrecord : ∃ width, CxTop.sTop.qWidth = some width ∧
      c.recBase = toN (SExpr.evalF CxFullLeaves.cxNewDefs (F + 6) c width))
    (hTT : ∀ row, arrAt aenv "T" row = T row)
    (hTB : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
    (hT : ∀ row, c.lookupArr "T" row = (T row : ℂ))
    (hB : ∀ row, c.lookupArr "Tbar" row = (tb row : ℂ))
    (hreq : SProp'.holds CxFullLeaves.cxNewDefs (F + 6) c CxTop.sTop.requires)
    (D Bmax Rmax ab mb ma n : Nat)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < v "dim")
    (hadm : (dict cxSourceProgram).map (fun R ↦ admitLB D aenv
      (admitCallB cxSourceGadgets D aenv (synthOKB D aenv) n) (synthOKB D aenv) env 0 R) =
        some true)
    (f F' sites r : Nat)
    (hfit : groundFit (ctPolicy aenv) cxArtifact.gadgets f F' aenv ab mb ma env cxArtifact.prog =
      some (sites, r))
    (hsites : sites ≤ Bmax) (hrec : r ≤ Rmax) :
    ∃ (actual : BaseCom (v "dim")) (ε : ℝ) (Gp : List QParamPPMAST),
      groundDenote (ctPolicy aenv) cxArtifact.gadgets f F' aenv (v "dim") ab mb ma env
        cxArtifact.prog = some actual ∧
      inst cxArtifact.gadgets aenv f env cxArtifact.prog = some Gp ∧
      ε ≤ 2 / 10 ^ 9 * countAll Gp ∧
      ApproxSemanticAt CxTop.sTop CxFullLeaves.cxNewDefs (F + 6) c (v "dim") D
        (pool ma mb (mb + r)) ε actual := by
  obtain ⟨actual, ε, Gp, hden, hinst, hε, happ⟩ :=
    artifact_meets_spec hLA (ctPolicy aenv) (ctEps aenv) (ctPolicy_callFree aenv) F env venv aenv c v
      T tb hv hargs hrecord hTT hTB hT hB hreq D Bmax Rmax ab mb ma n
      (fun genv ↦ ct_cert_checked genv aenv (v "dim") D Bmax Rmax) hD hA hR hM hadm f F' sites r
      hfit hsites hrec
  exact ⟨actual, ε, Gp, hden, hinst, hε.trans (ct_budget_le _ _ _ _ _ _ hinst), happ⟩

#verify_clean artifact_meets_spec_ct

end FormalRV.Audit.CainXu2026.Compilation
