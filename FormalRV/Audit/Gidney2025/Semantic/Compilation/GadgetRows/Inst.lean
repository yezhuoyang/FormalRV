import FormalRV.Audit.Gidney2025.Semantic.Compilation.GadgetRows.Theorem
import FormalRV.Audit.Gidney2025.Semantic.Compilation.GadgetRows.InstFacts

/-!
# The Gidney2025 library theorem, discharged at `ventCorrectAt`

`gidney2025_gadget_rows` applied to a gadget whose source row has a full-strength proof
(`HoareVent.semantic_of_requires`, lowered by `HoareVent.call_lower`): the conditional premise `hsrc`
is discharged, the contract precondition of `ventCorrectAt` is stated as the contract table defines
it, the row has no `outcomes` (`hdata` trivial) and no synthesis budget.  What remains: the context's
values and the row's `requires` (at the binder instance the context carries), the count-table
agreement, the Clifford+T tables, the contract's layout, the machine layout and a fuel.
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
open FormalRV.Audit.Gidney2025.Compilation
open FormalRV.Descent.Passes.GadgetRowGiven FormalRV.Descent.Passes.LibRows

theorem vent_args (aenv : ArrEnv) (env : VarEnv) (v : String → Nat)
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env aenv = v name) :
    (ventXs.map GExpr.var).map (fun e ↦ e.eval env aenv) =
      [v "mBase", v "stride", v "width", v "tgtBase", v "tgtStride"] := by
  simp only [ventXs, List.map_cons, List.map_nil]
  rw [hargs "mBase" (by simp), hargs "stride" (by simp), hargs "width" (by simp),
    hargs "tgtBase" (by simp), hargs "tgtStride" (by simp)]

/-- ★★★★★★ **`ventCorrectAt` meets its printed located row, from the library theorem.** -/
theorem vent_row_lib
    (d : GRow) (hfind : g25Rows.find? (·.g == ventName) = some d)
    (F : Nat) (c : Ctx) (v : String → Nat) (hv : FormalRV.Audit.Gidney2025.HoareVent.Values c v)
    (hr : SProp'.holds FormalRV.Audit.Gidney2025.ResourceProof.gDefs (F + 2) c
      FormalRV.Audit.Gidney2025.SemanticProof.gVentReq.requires)
    (aenv : ArrEnv) (env : VarEnv)
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env aenv = v name)
    (hc : AgreeOff countS countA env aenv c)
    (hwL : ∀ k, (ctDepthL k : ℝ) ≤ (c.lookupArr "synthBits" k).re)
    (hwT : ∀ k, (ctDepthT k : ℝ) ≤ (c.lookupArr "tSynth" k).re)
    (Q D Bmax Rmax ab mb ma : Nat) (hQD : Q ≤ D)
    (hpre : ∀ b < v "width", v "mBase" + v "stride" * b < D ∧ v "tgtBase" + v "tgtStride" * b < Q)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < v "dim")
    (Tg : QParamPPMAST) (hTg : compileKW false .autoOpen (cgOf d.g d.xs) = some Tg)
    (hfuel : ∃ f₀ G₀, inst g25Artifact.gadgets aenv f₀ env (printed Tg) = some G₀ ∧ f₀ ≤ F + 2) :
    (∃ f F' sites r, groundFit (ctPolicy aenv) g25Artifact.gadgets f F' aenv ab mb ma env
      (printed Tg) = some (sites, r)) ∧
    ∀ f F' sites r, groundFit (ctPolicy aenv) g25Artifact.gadgets f F' aenv ab mb ma env
      (printed Tg) = some (sites, r) → sites ≤ Bmax → r ≤ Rmax →
    ∀ (rs : LocRates), rs.Nonneg → ∀ (V : Nat) (xL xT : ℂ)
      (N : Square (v "dim") → Square (v "dim")),
      LocatedGround rs (ctPolicy aenv) g25Artifact.gadgets f F' aenv (v "dim") ab mb ma env
        (printed Tg) N V →
      LocatedRow (blockOf d.art) xG25_defs (F + 2) (withLoc c rs.pL rs.pT rs.pI xL xT (V : ℂ))
        (v "dim") D (pool ma mb (mb + r)) d.art.bound N := by
  have hfacts := vent_found
  rw [hfind] at hfacts
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hfacts
  obtain ⟨hg, hxs, hE, ha, he, ho, hgv⟩ := hfacts
  have hd : d ∈ g25Rows := List.mem_of_find?_eq_some hfind
  have hargsx := vent_args aenv env v hargs
  have hgiven : FormalRV.Audit.Gidney2025.SemanticProof.gVentReq.given = none := by
    qppm_kernel_rfl
  have H := gidney2025_gadget_rows (d := d) (dim := v "dim") (ae := aenv) (env := env) (c := c)
    (F := F + 2) hd hQD hD hA hR hM ?pre ?src ?data hc hwL hwT Tg hTg hfuel ?bud
  case pre =>
    rw [hg, hxs]
    simp only [callEnv, hargsx]
    simp only [ventName, ventXs, Admission.K, Admission.val, FormalRV.Symbolic.ScalarEnv.get_varEnv,
      List.zip, List.zipWith, List.cons_append, List.nil_append, List.find?]
    simpa using hpre
  case src =>
    intro Cs hCs
    rw [hg, hxs] at hCs
    refine (sourceSemanticAt_fields (b := blockOf d.src)
      (b' := FormalRV.Audit.Gidney2025.SemanticProof.gVentReq) ha he
      (by show d.src.outcomes = _; rw [ho, vent_outcomes])
      hgv _ _ _ _).mpr ?_
    rw [sourceSemanticAt_none _ _ _ _ _ _ hgiven, src_defs_paper]
    refine semanticAt_of_gAt (k := 5) (reader := env) (fun f ↦ ⟨_, ?_,
      FormalRV.Audit.Gidney2025.HoareVent.semantic_of_requires F c v hv hr⟩) hCs
    exact FormalRV.Audit.Gidney2025.HoareVent.call_lower f v aenv env _ hargsx
  case data =>
    rw [ho]; trivial
  case bud =>
    intro h
    rw [hE] at h
    cases h
  have hartg : d.art.given = none := by
    rw [gadgetRow_given g25_transport g25_facts hd, hgv, hgiven]
  refine ⟨H.1, fun f F' sites r hfit hs hrr rs hrs V xL xT N hN ↦ ?_⟩
  exact (locatedRowGiven_none (b := blockOf d.art) hartg _ _ _ _ _ _ _).mp
    (H.2 f F' sites r hfit hs hrr rs hrs V xL xT N hN)

#verify_clean vent_row_lib

end FormalRV.Audit.Gidney2025.Compilation.GadgetRows
