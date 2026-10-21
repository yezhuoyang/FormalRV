import FormalRV.Audit.GidneyEkera2021.Semantic.Compilation.GadgetRows.Theorem
import FormalRV.Audit.GidneyEkera2021.Semantic.Compilation.GadgetRows.InstFacts

/-!
# The GE2021 library theorem, discharged at `ge2021UnlookPhaseup`

`ge2021_gadget_rows` applied to the gadget whose source row has a full-strength proof
(`GEFullStatePilot.upp_parsedCall`): the conditional premise `hsrc` is discharged by the paper's
proof, the contract precondition by `Admission.prePhaseup`, the data window, the count-table
agreement and the zero budget as in `UppRow.lean`.  What remains are the model's hypotheses: the
binder instance and the row's `requires`, the context and tables, the contract's wire/record layout
`prePhaseup Q D …`, the machine layout, and a fuel at which the call instantiates.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.GidneyEkera2021.Compilation.GadgetRows

open FormalRV.Shor.Program.GateLang FormalRV.QParam FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.Descent.Passes.SpecText
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Descent.Passes.CliffordT (ctPolicy ctEps ctDepthL ctDepthT)
open FormalRV.Audit.GidneyEkera2021.Compilation
open FormalRV.Descent.Passes.GadgetRowGiven FormalRV.Descent.Passes.LibRows

/-- The row's context at one instance of its binders `∀ i < W . ∀α .`. -/
def bctx (c : Ctx) (i : Nat) (α : Nat → ℂ) : Ctx :=
  { c.withVar "i" (i : ℂ) with amps := ("α", α) :: (c.withVar "i" (i : ℂ)).amps }

theorem bctx_var (c : Ctx) (i : Nat) (α : Nat → ℂ) (s : String) (hs : s ≠ "i") :
    (bctx c i α).lookupVar s = c.lookupVar s := by
  have h : ("i" == s) = false := by simpa using (Ne.symm hs)
  simp [bctx, Ctx.lookupVar, Ctx.withVar, h]

theorem bctx_i (c : Ctx) (i : Nat) (α : Nat → ℂ) : (bctx c i α).lookupVar "i" = (i : ℂ) := by
  simp [bctx, Ctx.lookupVar, Ctx.withVar]

/-- The call's arguments at the parameter point. -/
theorem upp_args (dim W pb ps sl ss kL kH pl ph tv cb : Nat) (c : Ctx)
    (hc : GEWordContract.Binds c (GEFullStatePilot.uppBinds dim W pb ps sl ss kL kH pl ph tv cb))
    (aenv : ArrEnv) (i : Nat) (α : Nat → ℂ) (env : VarEnv) (v : String → Nat)
    (hv : ∀ name, (bctx c i α).lookupVar name = (v name : ℂ))
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env aenv = v name) :
    (uppXs.map GExpr.var).map (fun e ↦ e.eval env aenv) =
      [W, pb, ps, sl, ss, kL, kH, pl, ph, tv, cb] := by
  have hval : ∀ p ∈ GEFullStatePilot.uppBinds dim W pb ps sl ss kL kH pl ph tv cb, p.1 ≠ "i" →
      v p.1 = p.2 := by
    intro p hp hpi
    have h1 := hv p.1
    rw [bctx_var c i α p.1 hpi, hc p hp] at h1
    exact_mod_cast h1.symm
  have vW := hval ("W", W) (by simp) (by simp)
  have vpb := hval ("posBase", pb) (by simp) (by simp)
  have vps := hval ("posStride", ps) (by simp) (by simp)
  have vsl := hval ("segLen", sl) (by simp) (by simp)
  have vss := hval ("segStride", ss) (by simp) (by simp)
  have vkL := hval ("kL", kL) (by simp) (by simp)
  have vkH := hval ("kH", kH) (by simp) (by simp)
  have vpl := hval ("ppLow", pl) (by simp) (by simp)
  have vph := hval ("ppHigh", ph) (by simp) (by simp)
  have vtv := hval ("tOff", tv) (by simp) (by simp)
  have vcb := hval ("cb", cb) (by simp) (by simp)
  simp only [uppXs, List.map_cons, List.map_nil]
  rw [hargs "W" (by simp), hargs "posBase" (by simp), hargs "posStride" (by simp),
    hargs "segLen" (by simp), hargs "segStride" (by simp), hargs "kL" (by simp),
    hargs "kH" (by simp), hargs "ppLow" (by simp), hargs "ppHigh" (by simp),
    hargs "tOff" (by simp), hargs "cb" (by simp), vW, vpb, vps, vsl, vss, vkL, vkH, vpl, vph,
    vtv, vcb]

/-- ★★★★★★ **`ge2021UnlookPhaseup` meets its printed located row, from the library theorem.**
The gadget's row `d` of the list (`hfind`), at every binder instance `i < W`, `α`, in a context
binding the gadget's formals, with the record base at `cb`, the tables, the row's `requires`, the
contract precondition `prePhaseup Q D …` and the machine layout: the conclusion of
`ge2021_gadget_rows` with every premise but the model's discharged. -/
theorem upp_row_lib
    (d : GRow) (hfind : geRows.find? (·.g == uppName) = some d)
    (F dim W pb ps sl ss kL kH pl ph tv cb : Nat) (T tb : Nat → Nat) (c : Ctx)
    (hc : GEWordContract.Binds c (GEFullStatePilot.uppBinds dim W pb ps sl ss kL kH pl ph tv cb))
    (hrb : c.recBase = cb) (aenv : ArrEnv)
    (htb : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : Nat) : ℂ))
    (hTT : ∀ row, arrAt aenv "T" row = T row) (hT : ∀ row, c.lookupArr "T" row = (T row : ℂ))
    (hwL : ∀ k, (ctDepthL k : ℝ) ≤ (c.lookupArr "synthBits" k).re)
    (hwT : ∀ k, (ctDepthT k : ℝ) ≤ (c.lookupArr "tSynth" k).re)
    (i : Nat) (hi : i < W) (α : Nat → ℂ) (env : VarEnv) (v : String → Nat)
    (hv : ∀ name, (bctx c i α).lookupVar name = (v name : ℂ))
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env aenv = v name)
    (hreq : SProp'.holds GEFullStatePilot.newDefs (F + 2 * W + 5) (bctx c i α)
      GEFullStatePilot.newUPP.requires)
    (Q D Bmax Rmax ab mb ma : Nat) (hQD : Q ≤ D)
    (hpre : Admission.prePhaseup Q D W pb ps sl ss kL kH pl ph cb)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < dim)
    (Tg : QParamPPMAST) (hTg : compileKW false .autoOpen (cgOf d.g d.xs) = some Tg)
    (hfuel : ∃ f₀ G₀, inst geArtifact.gadgets aenv f₀ env (printed Tg) = some G₀ ∧
      f₀ ≤ F + 2 * W + 5) :
    (∃ f F' sites r, groundFit (ctPolicy aenv) geArtifact.gadgets f F' aenv ab mb ma env
      (printed Tg) = some (sites, r)) ∧
    ∀ f F' sites r, groundFit (ctPolicy aenv) geArtifact.gadgets f F' aenv ab mb ma env
      (printed Tg) = some (sites, r) → sites ≤ Bmax → r ≤ Rmax →
    ∀ (rs : LocRates), rs.Nonneg → ∀ (V : Nat) (xL xT : ℂ) (N : Square dim → Square dim),
      LocatedGround rs (ctPolicy aenv) geArtifact.gadgets f F' aenv dim ab mb ma env (printed Tg)
        N V →
      LocatedRow (blockOf d.art) xGE_defs (F + 2 * W + 5)
        (withLoc (bctx c i α) rs.pL rs.pT rs.pI xL xT (V : ℂ)) dim D (pool ma mb (mb + r))
        d.art.bound N := by
  have hfacts := upp_found
  rw [hfind] at hfacts
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hfacts
  obtain ⟨hg, hxs, hE, ha, he, ho, hgv⟩ := hfacts
  have hd : d ∈ geRows := List.mem_of_find?_eq_some hfind
  have hargsx := upp_args dim W pb ps sl ss kL kH pl ph tv cb c hc aenv i α env v hv hargs
  have hwL' : ∀ k, (ctDepthL k : ℝ) ≤ ((bctx c i α).lookupArr "synthBits" k).re := hwL
  have hwT' : ∀ k, (ctDepthT k : ℝ) ≤ ((bctx c i α).lookupArr "tSynth" k).re := hwT
  refine ge2021_gadget_rows (d := d) (dim := dim) (ae := aenv) (env := env) (c := bctx c i α)
    (F := F + 2 * W + 5) hd hQD hD hA hR hM ?_ ?_ ?_ ?_ hwL' hwT' Tg hTg hfuel ?_
  · -- the contract precondition
    rw [hg, hxs]
    simp only [callEnv, hargsx]
    simp only [uppName, uppXs, Admission.K, Admission.val, FormalRV.Symbolic.ScalarEnv.get_varEnv,
      List.zip, List.zipWith, List.cons_append, List.nil_append, List.find?]
    simp only [Admission.prePhaseup, Admission.preFlips, Admission.Disj, Admission.pos] at hpre ⊢
    simpa using hpre
  · -- the source row, from the paper's proof
    intro Cs hCs
    rw [hg, hxs] at hCs
    have hgiven : GEFullStatePilot.newUPP.given = none := rfl
    refine (sourceSemanticAt_fields (b := blockOf d.src) (b' := GEFullStatePilot.newUPP) ha he ho
      hgv _ _ _ _).mpr ?_
    rw [sourceSemanticAt_none _ _ _ _ _ _ hgiven, src_defs_paper]
    refine semanticAt_of_gAt (k := 12) (reader := env) (fun f ↦ ?_) hCs
    obtain ⟨C, hlow, -, hrw⟩ := GEFullStatePilot.upp_parsedCall F f dim W pb ps sl ss kL kH pl ph
      tv cb tb c hc aenv htb harr env env
    obtain ⟨dd, hdd⟩ : ∃ dd, GadgetEnv.find FormalRV.Audit.GidneyEkera2021.SemanticProof.geGadgets
        uppName = some dd := Option.isSome_iff_exists.mp (by qppm_kernel_rfl)
    refine ⟨C, ?_, ?_⟩
    · have e := GEFullStatePilot.call_lit_bridge hdd (f + 11) aenv env (uppXs.map GExpr.var) .idM rfl
      have e2 : (uppXs.map GExpr.var).map (fun e ↦ GExpr.lit (e.eval env aenv)) =
          [GExpr.lit W, GExpr.lit pb, GExpr.lit ps, GExpr.lit sl, GExpr.lit ss, GExpr.lit kL,
            GExpr.lit kH, GExpr.lit pl, GExpr.lit ph, GExpr.lit tv, GExpr.lit cb] := by
        have := congrArg (List.map GExpr.lit) hargsx
        simpa [List.map_map, Function.comp_def] using this
      rw [e2] at e
      rw [← gadgets_are_the_rows, show f + 12 = f + 11 + 1 from rfl,
        show cgOf uppName uppXs = Circ.call uppName (uppXs.map GExpr.var) MapExpr.idM from rfl, e]
      exact hlow
    · have hU := hrw hrb
      rw [GEFullStatePilot.upp_binders] at hU
      have hWv : toN (SExpr.evalF GEFullStatePilot.newDefs (F + 2 * W + 5) c (.var "W")) = W := by
        rw [evalF_var_any, hc.get "W" W, FormalRV.QParamSpec.BasisRail.toN_cast]
      exact hU i (by rw [hWv]; exact hi) α hreq
  · -- the outcome records are data
    rw [ho]
    show OutcomesOnData xGE_srcDefs (F + 2 * W + 5) (bctx c i α) D
      (.prCmp (.one .c (.var "i")) (.lit 1) .eq (.div (.lit 1) (.lit 2)))
    simp only [OutcomesOnData]
    intro w hw
    simp only [Band.wires, beq_self_eq_true, if_true, List.mem_singleton] at hw
    have hrbc : (bctx c i α).recBase = cb := hrb
    rw [hw, hrbc, evalF_var_any, bctx_i, FormalRV.QParamSpec.BasisRail.toN_cast]
    have := hpre.2.2.2
    omega
  · -- the count tables agree
    refine ⟨fun s hs ↦ ?_, fun nm hn j ↦ ?_⟩
    · have : s ≠ "dim" := by simpa [countS] using hs
      rw [hv s, hargs s this]
    · simp only [countA, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
        beq_iff_eq] at hn
      rcases hn with rfl | rfl
      · show c.lookupArr "T" j = _
        rw [hT, ← hTT]; rfl
      · show c.lookupArr "Tbar" j = _
        rw [harr]; simp [nexpr_eval, htb]
  · -- no synthesis budget
    intro h
    rw [hE] at h
    cases h

#verify_clean upp_row_lib

theorem unl_args (dim W pb ps sl ss w adr pl ph tv cb : Nat) (c : Ctx)
    (hc : GEWordContract.Binds c (GEFullStatePilot.unlBinds dim W pb ps sl ss w adr pl ph tv cb))
    (aenv : ArrEnv) (i : Nat) (α : Nat → ℂ) (env : VarEnv) (v : String → Nat)
    (hv : ∀ name, (bctx c i α).lookupVar name = (v name : ℂ))
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env aenv = v name) :
    (unlXs.map GExpr.var).map (fun e ↦ e.eval env aenv) =
      [W, pb, ps, sl, ss, w, adr, pl, ph, tv, cb] := by
  have hval : ∀ p ∈ GEFullStatePilot.unlBinds dim W pb ps sl ss w adr pl ph tv cb, p.1 ≠ "i" →
      v p.1 = p.2 := by
    intro p hp hpi
    have h1 := hv p.1
    rw [bctx_var c i α p.1 hpi, hc p hp] at h1
    exact_mod_cast h1.symm
  have vW := hval ("W", W) (by simp) (by simp)
  have vpb := hval ("posBase", pb) (by simp) (by simp)
  have vps := hval ("posStride", ps) (by simp) (by simp)
  have vsl := hval ("segLen", sl) (by simp) (by simp)
  have vss := hval ("segStride", ss) (by simp) (by simp)
  have vkL := hval ("w", w) (by simp) (by simp)
  have vkH := hval ("addrBase", adr) (by simp) (by simp)
  have vpl := hval ("ppLow", pl) (by simp) (by simp)
  have vph := hval ("ppHigh", ph) (by simp) (by simp)
  have vtv := hval ("tOff", tv) (by simp) (by simp)
  have vcb := hval ("cb", cb) (by simp) (by simp)
  simp only [unlXs, List.map_cons, List.map_nil]
  rw [hargs "W" (by simp), hargs "posBase" (by simp), hargs "posStride" (by simp),
    hargs "segLen" (by simp), hargs "segStride" (by simp), hargs "w" (by simp),
    hargs "addrBase" (by simp), hargs "ppLow" (by simp), hargs "ppHigh" (by simp),
    hargs "tOff" (by simp), hargs "cb" (by simp), vW, vpb, vps, vsl, vss, vkL, vkH, vpl, vph,
    vtv, vcb]

/-- ★★★★★★ **`ge2021Unlookup` meets its printed located row, from the library theorem.**
The gadget's row `d` of the list (`hfind`), at every binder instance `i < W`, `α`, in a context
binding the gadget's formals, with the record base at `cb`, the tables, the row's `requires`, the
contract precondition `preUnlookup Q D …` and the machine layout: the conclusion of
`ge2021_gadget_rows` with every premise but the model's discharged. -/
theorem unl_row_lib
    (d : GRow) (hfind : geRows.find? (·.g == unlName) = some d)
    (F dim W pb ps sl ss w adr pl ph tv cb : Nat) (T tb : Nat → Nat) (c : Ctx)
    (hc : GEWordContract.Binds c (GEFullStatePilot.unlBinds dim W pb ps sl ss w adr pl ph tv cb))
    (hrb : c.recBase = cb) (aenv : ArrEnv)
    (htb : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : Nat) : ℂ))
    (hTT : ∀ row, arrAt aenv "T" row = T row) (hT : ∀ row, c.lookupArr "T" row = (T row : ℂ))
    (hwL : ∀ k, (ctDepthL k : ℝ) ≤ (c.lookupArr "synthBits" k).re)
    (hwT : ∀ k, (ctDepthT k : ℝ) ≤ (c.lookupArr "tSynth" k).re)
    (i : Nat) (hi : i < W) (α : Nat → ℂ) (env : VarEnv) (v : String → Nat)
    (hv : ∀ name, (bctx c i α).lookupVar name = (v name : ℂ))
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env aenv = v name)
    (hreq : SProp'.holds GEFullStatePilot.newDefs (F + 2 * W + 5) (bctx c i α)
      GEFullStatePilot.newUNL.requires)
    (Q D Bmax Rmax ab mb ma : Nat) (hQD : Q ≤ D)
    (hpre : Admission.preUnlookup Q D W pb ps sl ss w adr pl ph cb)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < dim)
    (Tg : QParamPPMAST) (hTg : compileKW false .autoOpen (cgOf d.g d.xs) = some Tg)
    (hfuel : ∃ f₀ G₀, inst geArtifact.gadgets aenv f₀ env (printed Tg) = some G₀ ∧
      f₀ ≤ F + 2 * W + 5) :
    (∃ f F' sites r, groundFit (ctPolicy aenv) geArtifact.gadgets f F' aenv ab mb ma env
      (printed Tg) = some (sites, r)) ∧
    ∀ f F' sites r, groundFit (ctPolicy aenv) geArtifact.gadgets f F' aenv ab mb ma env
      (printed Tg) = some (sites, r) → sites ≤ Bmax → r ≤ Rmax →
    ∀ (rs : LocRates), rs.Nonneg → ∀ (V : Nat) (xL xT : ℂ) (N : Square dim → Square dim),
      LocatedGround rs (ctPolicy aenv) geArtifact.gadgets f F' aenv dim ab mb ma env (printed Tg)
        N V →
      LocatedRow (blockOf d.art) xGE_defs (F + 2 * W + 5)
        (withLoc (bctx c i α) rs.pL rs.pT rs.pI xL xT (V : ℂ)) dim D (pool ma mb (mb + r))
        d.art.bound N := by
  have hfacts := unl_found
  rw [hfind] at hfacts
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hfacts
  obtain ⟨hg, hxs, hE, ha, he, ho, hgv⟩ := hfacts
  have hd : d ∈ geRows := List.mem_of_find?_eq_some hfind
  have hargsx := unl_args dim W pb ps sl ss w adr pl ph tv cb c hc aenv i α env v hv hargs
  have hwL' : ∀ k, (ctDepthL k : ℝ) ≤ ((bctx c i α).lookupArr "synthBits" k).re := hwL
  have hwT' : ∀ k, (ctDepthT k : ℝ) ≤ ((bctx c i α).lookupArr "tSynth" k).re := hwT
  refine ge2021_gadget_rows (d := d) (dim := dim) (ae := aenv) (env := env) (c := bctx c i α)
    (F := F + 2 * W + 5) hd hQD hD hA hR hM ?_ ?_ ?_ ?_ hwL' hwT' Tg hTg hfuel ?_
  · -- the contract precondition
    rw [hg, hxs]
    simp only [callEnv, hargsx]
    simp only [unlName, unlXs, Admission.K, Admission.val, FormalRV.Symbolic.ScalarEnv.get_varEnv,
      List.zip, List.zipWith, List.cons_append, List.nil_append, List.find?]
    simp only [Admission.preUnlookup, Admission.pos] at hpre ⊢
    simpa using hpre
  · -- the source row, from the paper's proof
    intro Cs hCs
    rw [hg, hxs] at hCs
    have hgiven : GEFullStatePilot.newUNL.given = none := rfl
    refine (sourceSemanticAt_fields (b := blockOf d.src) (b' := GEFullStatePilot.newUNL) ha he ho
      hgv _ _ _ _).mpr ?_
    rw [sourceSemanticAt_none _ _ _ _ _ _ hgiven, src_defs_paper]
    refine semanticAt_of_gAt (k := 16) (reader := env) (fun f ↦ ?_) hCs
    obtain ⟨C, hlow, -, hrw⟩ := GEFullStatePilot.unl_parsedCall F f dim W pb ps sl ss w adr pl ph
      tv cb T tb c hc aenv htb hT harr env env
    obtain ⟨dd, hdd⟩ : ∃ dd, GadgetEnv.find FormalRV.Audit.GidneyEkera2021.SemanticProof.geGadgets
        unlName = some dd := Option.isSome_iff_exists.mp (by qppm_kernel_rfl)
    refine ⟨C, ?_, ?_⟩
    · have e := GEFullStatePilot.call_lit_bridge hdd (f + 15) aenv env (unlXs.map GExpr.var) .idM rfl
      have e2 : (unlXs.map GExpr.var).map (fun e ↦ GExpr.lit (e.eval env aenv)) =
          [GExpr.lit W, GExpr.lit pb, GExpr.lit ps, GExpr.lit sl, GExpr.lit ss, GExpr.lit w,
            GExpr.lit adr, GExpr.lit pl, GExpr.lit ph, GExpr.lit tv, GExpr.lit cb] := by
        have := congrArg (List.map GExpr.lit) hargsx
        simpa [List.map_map, Function.comp_def] using this
      rw [e2] at e
      rw [← gadgets_are_the_rows, show f + 16 = f + 15 + 1 from rfl,
        show cgOf unlName unlXs = Circ.call unlName (unlXs.map GExpr.var) MapExpr.idM from rfl, e]
      exact hlow
    · have hU := hrw hrb
      rw [GEFullStatePilot.unl_binders] at hU
      have hWv : toN (SExpr.evalF GEFullStatePilot.newDefs (F + 2 * W + 5) c (.var "W")) = W := by
        rw [evalF_var_any, hc.get "W" W, FormalRV.QParamSpec.BasisRail.toN_cast]
      exact hU i (by rw [hWv]; exact hi) α hreq
  · -- the outcome records are data
    rw [ho, unl_outcomes]
    simp only [OutcomesOnData]
    intro w hw
    simp only [Band.wires, beq_self_eq_true, if_true, List.mem_singleton] at hw
    have hrbc : (bctx c i α).recBase = cb := hrb
    rw [hw, hrbc, evalF_var_any, bctx_i, FormalRV.QParamSpec.BasisRail.toN_cast]
    have h1 := hpre.2.2.2.2.2.1
    have h2 := hpre.2.2.2.2.2.2
    omega
  · -- the count tables agree
    refine ⟨fun s hs ↦ ?_, fun nm hn j ↦ ?_⟩
    · have : s ≠ "dim" := by simpa [countS] using hs
      rw [hv s, hargs s this]
    · simp only [countA, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
        beq_iff_eq] at hn
      rcases hn with rfl | rfl
      · show c.lookupArr "T" j = _
        rw [hT, ← hTT]; rfl
      · show c.lookupArr "Tbar" j = _
        rw [harr]; simp [nexpr_eval, htb]
  · -- no synthesis budget
    intro h
    rw [hE] at h
    cases h

#verify_clean unl_row_lib

end FormalRV.Audit.GidneyEkera2021.Compilation.GadgetRows
