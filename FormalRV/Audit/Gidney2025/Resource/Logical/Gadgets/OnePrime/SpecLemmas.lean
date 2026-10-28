import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.OnePrime.Parse

/-!
# Gidney2025 resource proof: `gOnePrime`, the spec lemmas

The ten spec lemmas restated at an arbitrary `Ctx`, because the earlier ones were pinned to one
context: `pAt` (`pAtN`, `pAt_app_value`), the `L2`/`U2` lines (`toffL2_app_value`,
`toffU2_app_value`, `cliffL2_app_value`, `cliffU2_app_value`), the `L3` lines
(`toffL3_app_value`, `measL3_app_value`, `cliffL3_app_value`) and the `U3` lines
(`toffU3_app_value`, `measU3_app_value`, `cliffU3_app_value`, with `u3_double_sum_app`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 8000

namespace FormalRV.Audit.Gidney2025.ResourceProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParam (elabAt)

/-! ### §31b The ten spec lemmas, re-stated `Ctx`-general, and `pAt` -/

theorem evalF_iteCmp_any (de : DefEnv) (f : Nat) (c : Ctx) (op : CmpOp) (l r a b : SExpr) :
    SExpr.evalF de f c (.iteCmp op l r a b)
      = (if cmpHolds op (SExpr.evalF de f c l) (SExpr.evalF de f c r)
         then SExpr.evalF de f c a else SExpr.evalF de f c b) := by
  simp [SExpr.evalF]

def pAtN (i : Nat) : Nat :=
  if i % 6 = 0 then 35597 else if i % 6 = 1 then 44071 else if i % 6 = 2 then 46103
  else if i % 6 = 3 then 53719 else if i % 6 = 4 then 55819 else 65171

theorem gPAt_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "pAt") = some ("pAt", d)
      ∧ d.params = ["i"]
      ∧ d.body = SExpr.idx "Pmod" (.var "i") :=
  ⟨_, rfl, rfl, rfl⟩

/-- `pAt(i)` reads the prime table `Pmod` of the context: at every context whose `Pmod` is the
function `pr`, it is `pr i`. -/
theorem pAt_app_value (F : Nat) (c : Ctx) (iE : SExpr) (iv : Nat)
    (hi : SExpr.evalF gDefs (F + 1) c iE = ((iv : ℕ) : ℂ)) (pr : Nat → Nat)
    (hP : ∀ n, c.lookupArr "Pmod" n = ((pr n : ℕ) : ℂ)) :
    SExpr.evalF gDefs (F + 2) c (SExpr.app "pAt" [iE]) = ((pr iv : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gPAt_lookup
  rw [show F + 2 = (F + 1) + 1 from rfl,
      evalF_app_any gDefs (F + 1) c "pAt" "pAt" [iE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["i"].zip ([iE].map (fun a => SExpr.evalF gDefs (F + 1) c a))) ++ c.vars } with hc1
  have hiv : c1.lookupVar "i" = ((iv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hi]
  rw [evalF_idx_any, evalF_var_any, hiv, toN_natCast]
  exact hP iv

/-! §31b-i `toffL2` / `toffU2` / `cliffL2` / `cliffU2` at an ARBITRARY `Ctx` and ARBITRARY
argument `SExpr`s.  §16d's four are pinned to `gCtxD`, which `gOnePrime`'s callee context is not. -/

theorem toffL2_app_value (F : Nat) (c : Ctx) (DE clE : SExpr) (Dv clv mdv : Nat)
    (hD : SExpr.evalF gDefs (F + 1) c DE = ((Dv : ℕ) : ℂ))
    (hcl : SExpr.evalF gDefs (F + 1) c clE = ((clv : ℕ) : ℂ))
    (hcl2 : 2 ≤ clv) (hclD : clv ≤ Dv) :
    SExpr.evalF gDefs (F + 2) c (.app "toffL2" [DE, clE])
      = ((∑ k ∈ Finset.range (Dv - clv), (l2Trip Dv clv mdv k).toff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gToffL2_lookup
  have hDW : (calleeCtx gDefs (F + 1) c d [DE, clE]).lookupVar "DW" = ((Dv : ℕ) : ℂ) := by
    simp [calleeCtx, hparams, Ctx.lookupVar, hD]
  have hclW : (calleeCtx gDefs (F + 1) c d [DE, clE]).lookupVar "clW" = ((clv : ℕ) : ℂ) := by
    simp [calleeCtx, hparams, Ctx.lookupVar, hcl]
  refine evalF_app_sum_nat gDefs (F + 1) c "toffL2" "toffL2" _ d "u" _ _
    (Dv - clv) (fun k => (l2Trip Dv clv mdv k).toff) hfind hbody ?_ ?_
  · rw [evalF_sub_nat gDefs (F + 1) _ _ _ Dv clv hclD (by rw [evalF_var_any, hDW])
      (by rw [evalF_var_any, hclW])]
    simp [toN]
  · intro i hi
    have hu : ((calleeCtx gDefs (F + 1) c d [DE, clE]).withVar "u"
        ((i : ℕ) : ℂ)).lookupVar "u" = ((i : ℕ) : ℂ) := by simp [Ctx.withVar, Ctx.lookupVar]
    have hDW' : ((calleeCtx gDefs (F + 1) c d [DE, clE]).withVar "u"
        ((i : ℕ) : ℂ)).lookupVar "DW" = ((Dv : ℕ) : ℂ) := by
      rw [Ctx.withVar]; rw [← hDW]; simp [Ctx.lookupVar]
    have hval : (fun k => (l2Trip Dv clv mdv k).toff) i = 2 * (Dv - 1 - i) - 1 := by
      simp only [l2Trip, l2j, loop2StepCost]; omega
    rw [hval]
    exact evalF_sub_nat gDefs (F + 1) _ _ _ (2 * (Dv - 1 - i)) 1 (by omega)
      (evalF_mul_nat gDefs (F + 1) _ _ _ 2 _ (evalF_lit_any _ _ _ _)
        (evalF_sub_nat gDefs (F + 1) _ _ _ (Dv - 1) i (by omega)
          (evalF_sub_nat gDefs (F + 1) _ _ _ Dv 1 (by omega)
            (by rw [evalF_var_any, hDW']) (evalF_lit_any _ _ _ _))
          (by rw [evalF_var_any, hu])))
      (evalF_lit_any _ _ _ _)

theorem toffU2_app_value (F : Nat) (c : Ctx) (DE clE : SExpr) (Dv clv mdv : Nat)
    (hD : SExpr.evalF gDefs (F + 1) c DE = ((Dv : ℕ) : ℂ))
    (hcl : SExpr.evalF gDefs (F + 1) c clE = ((clv : ℕ) : ℂ))
    (hcl2 : 2 ≤ clv) (hclD : clv ≤ Dv) :
    SExpr.evalF gDefs (F + 2) c (.app "toffU2" [DE, clE])
      = ((∑ k ∈ Finset.range (Dv - clv), (u2Trip clv mdv k).toff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gToffU2_lookup
  have hDW : (calleeCtx gDefs (F + 1) c d [DE, clE]).lookupVar "DW" = ((Dv : ℕ) : ℂ) := by
    simp [calleeCtx, hparams, Ctx.lookupVar, hD]
  have hclW : (calleeCtx gDefs (F + 1) c d [DE, clE]).lookupVar "clW" = ((clv : ℕ) : ℂ) := by
    simp [calleeCtx, hparams, Ctx.lookupVar, hcl]
  refine evalF_app_sum_nat gDefs (F + 1) c "toffU2" "toffU2" _ d "u" _ _
    (Dv - clv) (fun k => (u2Trip clv mdv k).toff) hfind hbody ?_ ?_
  · rw [evalF_sub_nat gDefs (F + 1) _ _ _ Dv clv hclD (by rw [evalF_var_any, hDW])
      (by rw [evalF_var_any, hclW])]
    simp [toN]
  · intro i hi
    have hu : ((calleeCtx gDefs (F + 1) c d [DE, clE]).withVar "u"
        ((i : ℕ) : ℂ)).lookupVar "u" = ((i : ℕ) : ℂ) := by simp [Ctx.withVar, Ctx.lookupVar]
    have hclW' : ((calleeCtx gDefs (F + 1) c d [DE, clE]).withVar "u"
        ((i : ℕ) : ℂ)).lookupVar "clW" = ((clv : ℕ) : ℂ) := by
      rw [Ctx.withVar]; rw [← hclW]; simp [Ctx.lookupVar]
    have hval : (fun k => (u2Trip clv mdv k).toff) i = 2 * (clv + i) - 1 := by
      simp only [u2Trip, u2j, loop2StepCost]; omega
    rw [hval]
    exact evalF_sub_nat gDefs (F + 1) _ _ _ (2 * (clv + i)) 1 (by omega)
      (evalF_mul_nat gDefs (F + 1) _ _ _ 2 _ (evalF_lit_any _ _ _ _)
        (evalF_add_nat gDefs (F + 1) _ _ _ clv i
          (by rw [evalF_var_any, hclW']) (by rw [evalF_var_any, hu])))
      (evalF_lit_any _ _ _ _)

set_option maxHeartbeats 1000000 in
theorem cliffL2_app_value (F : Nat) (c : Ctx) (DE clE mdE : SExpr) (Dv clv mdv : Nat)
    (hD : SExpr.evalF gDefs (F + 4) c DE = ((Dv : ℕ) : ℂ))
    (hcl : SExpr.evalF gDefs (F + 4) c clE = ((clv : ℕ) : ℂ))
    (hmd : SExpr.evalF gDefs (F + 4) c mdE = ((mdv : ℕ) : ℂ))
    (hcl2 : 2 ≤ clv) (hclD : clv ≤ Dv) (hmdlt : mdv < 2 ^ clv) :
    SExpr.evalF gDefs (F + 5) c (.app "cliffL2" [DE, clE, mdE])
      = ((∑ k ∈ Finset.range (Dv - clv), (l2Trip Dv clv mdv k).cliff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffL2_lookup
  have hDW : (calleeCtx gDefs (F + 4) c d [DE, clE, mdE]).lookupVar "DW" = ((Dv : ℕ) : ℂ) := by
    simp [calleeCtx, hparams, Ctx.lookupVar, hD]
  have hclW : (calleeCtx gDefs (F + 4) c d [DE, clE, mdE]).lookupVar "clW" = ((clv : ℕ) : ℂ) := by
    simp [calleeCtx, hparams, Ctx.lookupVar, hcl]
  have hmdW : (calleeCtx gDefs (F + 4) c d [DE, clE, mdE]).lookupVar "md" = ((mdv : ℕ) : ℂ) := by
    simp [calleeCtx, hparams, Ctx.lookupVar, hmd]
  refine evalF_app_sum_nat gDefs (F + 4) c "cliffL2" "cliffL2" _ d "u" _ _
    (Dv - clv) (fun k => (l2Trip Dv clv mdv k).cliff) hfind hbody ?_ ?_
  · rw [evalF_sub_nat gDefs (F + 4) _ _ _ Dv clv hclD (by rw [evalF_var_any, hDW])
      (by rw [evalF_var_any, hclW])]
    simp [toN]
  · intro i hi
    have hu : ((calleeCtx gDefs (F + 4) c d [DE, clE, mdE]).withVar "u"
        ((i : ℕ) : ℂ)).lookupVar "u" = ((i : ℕ) : ℂ) := by simp [Ctx.withVar, Ctx.lookupVar]
    have hDW' : ((calleeCtx gDefs (F + 4) c d [DE, clE, mdE]).withVar "u"
        ((i : ℕ) : ℂ)).lookupVar "DW" = ((Dv : ℕ) : ℂ) := by
      rw [Ctx.withVar]; rw [← hDW]; simp [Ctx.lookupVar]
    have hclW' : ((calleeCtx gDefs (F + 4) c d [DE, clE, mdE]).withVar "u"
        ((i : ℕ) : ℂ)).lookupVar "clW" = ((clv : ℕ) : ℂ) := by
      rw [Ctx.withVar]; rw [← hclW]; simp [Ctx.lookupVar]
    have hmdW' : ((calleeCtx gDefs (F + 4) c d [DE, clE, mdE]).withVar "u"
        ((i : ℕ) : ℂ)).lookupVar "md" = ((mdv : ℕ) : ℂ) := by
      rw [Ctx.withVar]; rw [← hmdW]; simp [Ctx.lookupVar]
    rw [cliffL2Step_app_value F _ _ _ _ (Dv - 1 - i) clv mdv
          (evalF_sub_nat gDefs (F + 3) _ _ _ (Dv - 1) i (by omega)
            (evalF_sub_nat gDefs (F + 3) _ _ _ Dv 1 (by omega)
              (by rw [evalF_var_any, hDW']) (evalF_lit_any _ _ _ _))
            (by rw [evalF_var_any, hu]))
          (by rw [evalF_var_any, hclW']) (by rw [evalF_var_any, hmdW'])
          (by omega) (by omega) (g_d2_lt mdv clv (Dv - 1 - i) hmdlt (by omega))]
    congr 1
    simp only [l2Trip, l2j, loop2StepCost]
    rw [show Dv - 3 - i + 3 = Dv - 1 - i + 1 from by omega,
        show Dv - 3 - i + 2 = Dv - 1 - i from by omega]
    omega

set_option maxHeartbeats 1000000 in
theorem cliffU2_app_value (F : Nat) (c : Ctx) (DE clE mdE : SExpr) (Dv clv mdv : Nat)
    (hD : SExpr.evalF gDefs (F + 4) c DE = ((Dv : ℕ) : ℂ))
    (hcl : SExpr.evalF gDefs (F + 4) c clE = ((clv : ℕ) : ℂ))
    (hmd : SExpr.evalF gDefs (F + 4) c mdE = ((mdv : ℕ) : ℂ))
    (hcl2 : 2 ≤ clv) (hclD : clv ≤ Dv) (hmdlt : mdv < 2 ^ clv) :
    SExpr.evalF gDefs (F + 5) c (.app "cliffU2" [DE, clE, mdE])
      = ((∑ k ∈ Finset.range (Dv - clv), (u2Trip clv mdv k).cliff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffU2_lookup
  have hDW : (calleeCtx gDefs (F + 4) c d [DE, clE, mdE]).lookupVar "DW" = ((Dv : ℕ) : ℂ) := by
    simp [calleeCtx, hparams, Ctx.lookupVar, hD]
  have hclW : (calleeCtx gDefs (F + 4) c d [DE, clE, mdE]).lookupVar "clW" = ((clv : ℕ) : ℂ) := by
    simp [calleeCtx, hparams, Ctx.lookupVar, hcl]
  have hmdW : (calleeCtx gDefs (F + 4) c d [DE, clE, mdE]).lookupVar "md" = ((mdv : ℕ) : ℂ) := by
    simp [calleeCtx, hparams, Ctx.lookupVar, hmd]
  refine evalF_app_sum_nat gDefs (F + 4) c "cliffU2" "cliffU2" _ d "u" _ _
    (Dv - clv) (fun k => (u2Trip clv mdv k).cliff) hfind hbody ?_ ?_
  · rw [evalF_sub_nat gDefs (F + 4) _ _ _ Dv clv hclD (by rw [evalF_var_any, hDW])
      (by rw [evalF_var_any, hclW])]
    simp [toN]
  · intro i hi
    have hu : ((calleeCtx gDefs (F + 4) c d [DE, clE, mdE]).withVar "u"
        ((i : ℕ) : ℂ)).lookupVar "u" = ((i : ℕ) : ℂ) := by simp [Ctx.withVar, Ctx.lookupVar]
    have hclW' : ((calleeCtx gDefs (F + 4) c d [DE, clE, mdE]).withVar "u"
        ((i : ℕ) : ℂ)).lookupVar "clW" = ((clv : ℕ) : ℂ) := by
      rw [Ctx.withVar]; rw [← hclW]; simp [Ctx.lookupVar]
    have hmdW' : ((calleeCtx gDefs (F + 4) c d [DE, clE, mdE]).withVar "u"
        ((i : ℕ) : ℂ)).lookupVar "md" = ((mdv : ℕ) : ℂ) := by
      rw [Ctx.withVar]; rw [← hmdW]; simp [Ctx.lookupVar]
    rw [cliffU2Step_app_value F _ _ _ _ (clv + i) clv mdv
          (evalF_add_nat gDefs (F + 3) _ _ _ clv i
            (by rw [evalF_var_any, hclW']) (by rw [evalF_var_any, hu]))
          (by rw [evalF_var_any, hclW']) (by rw [evalF_var_any, hmdW'])
          (by omega) (by omega) (g_d2_lt mdv clv (clv + i) hmdlt (by omega))]
    congr 1
    simp only [u2Trip, u2j, loop2StepCost]
    rw [show clv + i - 2 + 2 = clv + i from by omega,
        show clv + i - 2 + 3 = clv + i + 1 from by omega]
    omega

/-! §31b-ii `toffL3` / `measL3` / `cliffL3` at an ARBITRARY `Ctx`.  §23f's three are pinned to
`gCtxL3`. -/

set_option maxHeartbeats 1000000 in
theorem toffL3_app_value (F : Nat) (c : Ctx) (wE WAE WBE ellE : SExpr)
    (w3 W3a W3b e : Nat) (tv md : Nat) (tb : Nat → Nat)
    (hw : SExpr.evalF gDefs (F + 2) c wE = ((w3 : ℕ) : ℂ))
    (hWA : SExpr.evalF gDefs (F + 2) c WAE = ((W3a : ℕ) : ℂ))
    (hWB : SExpr.evalF gDefs (F + 2) c WBE = ((W3b : ℕ) : ℂ))
    (hell : SExpr.evalF gDefs (F + 2) c ellE = (((e + 1 : ℕ)) : ℂ))
    (hWa : 2 ≤ W3a) :
    SExpr.evalF gDefs (F + 3) c (.app "toffL3" [wE, WAE, WBE, ellE])
      = (((l3Total w3 W3a W3b e tv md tb).toff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gToffL3_lookup
  rw [show F + 3 = (F + 2) + 1 from rfl,
      evalF_app_any gDefs (F + 2) c "toffL3" "toffL3" [wE, WAE, WBE, ellE] d hfind,
      hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["wW", "WA", "WB", "ellW"].zip
        ([wE, WAE, WBE, ellE].map (fun a => SExpr.evalF gDefs (F + 2) c a))) ++ c.vars } with hc1
  have hw' : c1.lookupVar "wW" = ((w3 : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hw]
  have hWA' : c1.lookupVar "WA" = ((W3a : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hWA]
  have hWB' : c1.lookupVar "WB" = ((W3b : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hWB]
  have hell' : c1.lookupVar "ellW" = (((e + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hell]
  rw [evalF_add_nat gDefs (F + 2) c1 _ _ (2 ^ (2 * w3) - 2 * w3 - 1)
      ((W3a - 2) * W3b * (2 ^ (2 * w3) - 2 * w3 - 1 + 2 * (e + 1)))
      (toffLk_app_value (F + 1) c1 _ (2 * w3)
        (evalF_mul_nat gDefs (F + 1) c1 _ _ 2 w3 (evalF_lit_any _ _ _ _)
          (by rw [evalF_var_any, hw'])))
      (evalF_mul_nat gDefs (F + 2) c1 _ _ ((W3a - 2) * W3b)
        (2 ^ (2 * w3) - 2 * w3 - 1 + 2 * (e + 1))
        (evalF_mul_nat gDefs (F + 2) c1 _ _ (W3a - 2) W3b
          (evalF_sub_nat gDefs (F + 2) c1 _ _ W3a 2 hWa (by rw [evalF_var_any, hWA'])
            (evalF_lit_any _ _ _ _))
          (by rw [evalF_var_any, hWB']))
        (toffL3Step_app_value F c1 _ _ w3 (e + 1) (by rw [evalF_var_any, hw'])
          (by rw [evalF_var_any, hell'])))]
  rw [l3Total_toff]

set_option maxHeartbeats 1000000 in
theorem measL3_app_value (F : Nat) (c : Ctx) (wE WAE WBE ellE : SExpr)
    (w3 W3a W3b e : Nat) (tv md : Nat) (tb : Nat → Nat)
    (hw : SExpr.evalF gDefs (F + 2) c wE = ((w3 : ℕ) : ℂ))
    (hWA : SExpr.evalF gDefs (F + 2) c WAE = ((W3a : ℕ) : ℂ))
    (hWB : SExpr.evalF gDefs (F + 2) c WBE = ((W3b : ℕ) : ℂ))
    (hell : SExpr.evalF gDefs (F + 2) c ellE = (((e + 1 : ℕ)) : ℂ))
    (hWa : 2 ≤ W3a) :
    SExpr.evalF gDefs (F + 3) c (.app "measL3" [wE, WAE, WBE, ellE])
      = (((l3Total w3 W3a W3b e tv md tb).meas : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gMeasL3_lookup
  rw [show F + 3 = (F + 2) + 1 from rfl,
      evalF_app_any gDefs (F + 2) c "measL3" "measL3" [wE, WAE, WBE, ellE] d hfind,
      hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["wW", "WA", "WB", "ellW"].zip
        ([wE, WAE, WBE, ellE].map (fun a => SExpr.evalF gDefs (F + 2) c a))) ++ c.vars } with hc1
  have hw' : c1.lookupVar "wW" = ((w3 : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hw]
  have hWA' : c1.lookupVar "WA" = ((W3a : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hWA]
  have hWB' : c1.lookupVar "WB" = ((W3b : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hWB]
  have hell' : c1.lookupVar "ellW" = (((e + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hell]
  rw [evalF_add_nat gDefs (F + 2) c1 _ _
      (2 ^ (2 * w3) - 2 * w3 - 1
        + (W3a - 2) * (W3b * (2 ^ (2 * w3) - 2 * w3 - 1 + 3 * (e + 1) + 2) + (e + 1) + 1)
        + (e + 1)) 1
      (evalF_add_nat gDefs (F + 2) c1 _ _
        (2 ^ (2 * w3) - 2 * w3 - 1
          + (W3a - 2) * (W3b * (2 ^ (2 * w3) - 2 * w3 - 1 + 3 * (e + 1) + 2) + (e + 1) + 1))
        (e + 1)
        (evalF_add_nat gDefs (F + 2) c1 _ _ (2 ^ (2 * w3) - 2 * w3 - 1)
          ((W3a - 2) * (W3b * (2 ^ (2 * w3) - 2 * w3 - 1 + 3 * (e + 1) + 2) + (e + 1) + 1))
          (toffLk_app_value (F + 1) c1 _ (2 * w3)
            (evalF_mul_nat gDefs (F + 1) c1 _ _ 2 w3 (evalF_lit_any _ _ _ _)
              (by rw [evalF_var_any, hw'])))
          (evalF_mul_nat gDefs (F + 2) c1 _ _ (W3a - 2)
            (W3b * (2 ^ (2 * w3) - 2 * w3 - 1 + 3 * (e + 1) + 2) + (e + 1) + 1)
            (evalF_sub_nat gDefs (F + 2) c1 _ _ W3a 2 hWa (by rw [evalF_var_any, hWA'])
              (evalF_lit_any _ _ _ _))
            (evalF_add_nat gDefs (F + 2) c1 _ _
              (W3b * (2 ^ (2 * w3) - 2 * w3 - 1 + 3 * (e + 1) + 2) + (e + 1)) 1
              (evalF_add_nat gDefs (F + 2) c1 _ _
                (W3b * (2 ^ (2 * w3) - 2 * w3 - 1 + 3 * (e + 1) + 2)) (e + 1)
                (evalF_mul_nat gDefs (F + 2) c1 _ _ W3b
                  (2 ^ (2 * w3) - 2 * w3 - 1 + 3 * (e + 1) + 2)
                  (by rw [evalF_var_any, hWB'])
                  (measL3Step_app_value F c1 _ _ w3 (e + 1) (by rw [evalF_var_any, hw'])
                    (by rw [evalF_var_any, hell'])))
                (by rw [evalF_var_any, hell']))
              (evalF_lit_any _ _ _ _))))
        (by rw [evalF_var_any, hell']))
      (evalF_lit_any _ _ _ _)]
  rw [l3Total_meas]

set_option maxHeartbeats 4000000 in
theorem cliffL3_app_value (F : Nat) (c : Ctx) (wE WAE WBE ellE mdE tE : SExpr)
    (w3 W3a W3b e md tv : Nat) (tb : Nat → Nat)
    (harr : ∀ j, c.lookupArr "Tanf" j = ((tb j : ℕ) : ℂ))
    (hw : SExpr.evalF gDefs (F + 5) c wE = ((w3 : ℕ) : ℂ))
    (hWA : SExpr.evalF gDefs (F + 5) c WAE = ((W3a : ℕ) : ℂ))
    (hWB : SExpr.evalF gDefs (F + 5) c WBE = ((W3b : ℕ) : ℂ))
    (hell : SExpr.evalF gDefs (F + 5) c ellE = (((e + 1 : ℕ)) : ℂ))
    (hmd : SExpr.evalF gDefs (F + 5) c mdE = ((md : ℕ) : ℂ))
    (ht : SExpr.evalF gDefs (F + 5) c tE = ((tv : ℕ) : ℂ))
    (hWa : 2 ≤ W3a) :
    SExpr.evalF gDefs (F + 6) c (.app "cliffL3" [wE, WAE, WBE, ellE, mdE, tE])
      = (((l3Total w3 W3a W3b e tv md tb).cliff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffL3_lookup
  rw [show F + 6 = (F + 5) + 1 from rfl,
      evalF_app_any gDefs (F + 5) c "cliffL3" "cliffL3" [wE, WAE, WBE, ellE, mdE, tE] d hfind,
      hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["wW", "WA", "WB", "ellW", "md", "tOff"].zip
        ([wE, WAE, WBE, ellE, mdE, tE].map
          (fun a => SExpr.evalF gDefs (F + 5) c a))) ++ c.vars } with hc1
  have hw1 : c1.lookupVar "wW" = ((w3 : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hw]
  have hWA1 : c1.lookupVar "WA" = ((W3a : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hWA]
  have hWB1 : c1.lookupVar "WB" = ((W3b : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hWB]
  have hell1 : c1.lookupVar "ellW" = (((e + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hell]
  have hmd1 : c1.lookupVar "md" = ((md : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hmd]
  have ht1 : c1.lookupVar "tOff" = ((tv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, ht]
  have harr1 : ∀ j, c1.lookupArr "Tanf" j = ((tb j : ℕ) : ℂ) := by rw [hc1]; exact harr
  have hsum : SExpr.evalF gDefs (F + 5) c1
      (SExpr.sum "j" (SExpr.sub (.var "WA") (.lit 2))
        (SExpr.sum "k" (.var "WB")
          (SExpr.app "cliffL3Step"
            [.var "wW", .var "ellW", .var "md",
             SExpr.add
               (SExpr.add (.var "tOff") (SExpr.pow (.lit 2) (SExpr.mul (.lit 2) (.var "wW"))))
               (SExpr.mul
                 (SExpr.add (SExpr.mul (SExpr.add (.var "j") (.lit 2)) (.var "WB")) (.var "k"))
                 (SExpr.pow (.lit 2) (SExpr.mul (.lit 2) (.var "wW"))))])))
      = ((∑ u ∈ Finset.range (W3a - 2), ∑ v ∈ Finset.range W3b,
            (l3Inner w3 e W3b tv md tb u v).cliff : ℕ) : ℂ) := by
    refine evalF_sum_fin (F + 5) c1 "j" _ _ (W3a - 2)
      (fun u => ∑ v ∈ Finset.range W3b, (l3Inner w3 e W3b tv md tb u v).cliff) ?_ ?_
    · rw [evalF_sub_nat gDefs (F + 5) c1 _ _ W3a 2 hWa (by rw [evalF_var_any, hWA1])
        (evalF_lit_any _ _ _ _)]
      exact toN_natCast _
    · intro u _
      set c2 : Ctx := c1.withVar "j" ((u : ℕ) : ℂ) with hc2
      have hw2 : c2.lookupVar "wW" = ((w3 : ℕ) : ℂ) := by
        rw [hc2, Ctx.withVar]; rw [← hw1]; simp [Ctx.lookupVar]
      have hWB2 : c2.lookupVar "WB" = ((W3b : ℕ) : ℂ) := by
        rw [hc2, Ctx.withVar]; rw [← hWB1]; simp [Ctx.lookupVar]
      have hell2 : c2.lookupVar "ellW" = (((e + 1 : ℕ)) : ℂ) := by
        rw [hc2, Ctx.withVar]; rw [← hell1]; simp [Ctx.lookupVar]
      have hmd2 : c2.lookupVar "md" = ((md : ℕ) : ℂ) := by
        rw [hc2, Ctx.withVar]; rw [← hmd1]; simp [Ctx.lookupVar]
      have ht2 : c2.lookupVar "tOff" = ((tv : ℕ) : ℂ) := by
        rw [hc2, Ctx.withVar]; rw [← ht1]; simp [Ctx.lookupVar]
      have hj2 : c2.lookupVar "j" = ((u : ℕ) : ℂ) := by
        rw [hc2]; simp [Ctx.withVar, Ctx.lookupVar]
      have harr2 : ∀ j, c2.lookupArr "Tanf" j = ((tb j : ℕ) : ℂ) := fun j => harr1 j
      refine evalF_sum_fin (F + 5) c2 "k" _ _ W3b
        (fun v => (l3Inner w3 e W3b tv md tb u v).cliff) ?_ ?_
      · rw [evalF_var_any, hWB2]; exact toN_natCast _
      · intro v _
        set c3 : Ctx := c2.withVar "k" ((v : ℕ) : ℂ) with hc3
        have hw3 : c3.lookupVar "wW" = ((w3 : ℕ) : ℂ) := by
          rw [hc3, Ctx.withVar]; rw [← hw2]; simp [Ctx.lookupVar]
        have hWB3 : c3.lookupVar "WB" = ((W3b : ℕ) : ℂ) := by
          rw [hc3, Ctx.withVar]; rw [← hWB2]; simp [Ctx.lookupVar]
        have hell3 : c3.lookupVar "ellW" = (((e + 1 : ℕ)) : ℂ) := by
          rw [hc3, Ctx.withVar]; rw [← hell2]; simp [Ctx.lookupVar]
        have hmd3 : c3.lookupVar "md" = ((md : ℕ) : ℂ) := by
          rw [hc3, Ctx.withVar]; rw [← hmd2]; simp [Ctx.lookupVar]
        have ht3 : c3.lookupVar "tOff" = ((tv : ℕ) : ℂ) := by
          rw [hc3, Ctx.withVar]; rw [← ht2]; simp [Ctx.lookupVar]
        have hj3 : c3.lookupVar "j" = ((u : ℕ) : ℂ) := by
          rw [hc3, Ctx.withVar]; rw [← hj2]; simp [Ctx.lookupVar]
        have hk3 : c3.lookupVar "k" = ((v : ℕ) : ℂ) := by
          rw [hc3]; simp [Ctx.withVar, Ctx.lookupVar]
        have harr3 : ∀ j, c3.lookupArr "Tanf" j = ((tb j : ℕ) : ℂ) := fun j => harr2 j
        have hpow : SExpr.evalF gDefs (F + 4) c3
            (SExpr.pow (.lit 2) (SExpr.mul (.lit 2) (.var "wW")))
            = ((2 ^ (2 * w3) : ℕ) : ℂ) :=
          FormalRV.QParamSpec.BasisRail.valN_pow gDefs (F + 4) c3 _ _ 2 (2 * w3) (evalF_lit_any _ _ _ _)
            (evalF_mul_nat gDefs (F + 4) c3 _ _ 2 w3 (evalF_lit_any _ _ _ _)
              (by rw [evalF_var_any, hw3]))
        exact cliffL3Step_app_value F c3 _ _ _ _ w3 e md (l3InnerT w3 W3b tv u v) tb harr3
          (by rw [evalF_var_any, hw3]) (by rw [evalF_var_any, hell3])
          (by rw [evalF_var_any, hmd3])
          (evalF_add_nat gDefs (F + 4) c3 _ _ (tv + 2 ^ (2 * w3))
            (((u + 2) * W3b + v) * 2 ^ (2 * w3))
            (evalF_add_nat gDefs (F + 4) c3 _ _ tv (2 ^ (2 * w3))
              (by rw [evalF_var_any, ht3]) hpow)
            (evalF_mul_nat gDefs (F + 4) c3 _ _ ((u + 2) * W3b + v) (2 ^ (2 * w3))
              (evalF_add_nat gDefs (F + 4) c3 _ _ ((u + 2) * W3b) v
                (evalF_mul_nat gDefs (F + 4) c3 _ _ (u + 2) W3b
                  (evalF_add_nat gDefs (F + 4) c3 _ _ u 2 (by rw [evalF_var_any, hj3])
                    (evalF_lit_any _ _ _ _))
                  (by rw [evalF_var_any, hWB3]))
                (by rw [evalF_var_any, hk3]))
              hpow))
  rw [evalF_add_nat gDefs (F + 5) c1 _ _
      (4 * w3 + (lookupPPCost (2 * w3) (e + 2) tv tb).cliff
        + (∑ u ∈ Finset.range (W3a - 2), ∑ v ∈ Finset.range W3b,
             (l3Inner w3 e W3b tv md tb u v).cliff)
        + (W3a - 2) * 5 * (e + 1 + 1) + (e + 1)) 1
      (evalF_add_nat gDefs (F + 5) c1 _ _
        (4 * w3 + (lookupPPCost (2 * w3) (e + 2) tv tb).cliff
          + (∑ u ∈ Finset.range (W3a - 2), ∑ v ∈ Finset.range W3b,
               (l3Inner w3 e W3b tv md tb u v).cliff)
          + (W3a - 2) * 5 * (e + 1 + 1)) (e + 1)
        (evalF_add_nat gDefs (F + 5) c1 _ _
          (4 * w3 + (lookupPPCost (2 * w3) (e + 2) tv tb).cliff
            + (∑ u ∈ Finset.range (W3a - 2), ∑ v ∈ Finset.range W3b,
                 (l3Inner w3 e W3b tv md tb u v).cliff))
          ((W3a - 2) * 5 * (e + 1 + 1))
          (evalF_add_nat gDefs (F + 5) c1 _ _
            (4 * w3 + (lookupPPCost (2 * w3) (e + 2) tv tb).cliff)
            (∑ u ∈ Finset.range (W3a - 2), ∑ v ∈ Finset.range W3b,
               (l3Inner w3 e W3b tv md tb u v).cliff)
            (evalF_add_nat gDefs (F + 5) c1 _ _ (4 * w3)
              ((lookupPPCost (2 * w3) (e + 2) tv tb).cliff)
              (evalF_mul_nat gDefs (F + 5) c1 _ _ 4 w3 (evalF_lit_any _ _ _ _)
                (by rw [evalF_var_any, hw1]))
              (cliffLk_app_value (F + 1) c1 _ _ _ (2 * w3) (e + 2) tv tb harr1
                (evalF_mul_nat gDefs (F + 4) c1 _ _ 2 w3 (evalF_lit_any _ _ _ _)
                  (by rw [evalF_var_any, hw1]))
                (evalF_add_nat gDefs (F + 4) c1 _ _ (e + 1) 1 (by rw [evalF_var_any, hell1])
                  (evalF_lit_any _ _ _ _))
                (by rw [evalF_var_any, ht1])))
            hsum)
          (evalF_mul_nat gDefs (F + 5) c1 _ _ ((W3a - 2) * 5) (e + 1 + 1)
            (evalF_mul_nat gDefs (F + 5) c1 _ _ (W3a - 2) 5
              (evalF_sub_nat gDefs (F + 5) c1 _ _ W3a 2 hWa (by rw [evalF_var_any, hWA1])
                (evalF_lit_any _ _ _ _))
              (evalF_lit_any _ _ _ _))
            (evalF_add_nat gDefs (F + 5) c1 _ _ (e + 1) 1 (by rw [evalF_var_any, hell1])
              (evalF_lit_any _ _ _ _))))
        (by rw [evalF_var_any, hell1]))
      (evalF_lit_any _ _ _ _)]
  rw [l3Total_cliff]


/-! §31b-iii `toffU3` / `measU3` / `cliffU3` at an ARBITRARY `Ctx`.  §30h's three are pinned to
`gCtxU3`. -/

set_option maxHeartbeats 1000000 in
theorem toffU3_app_value (F : Nat) (c : Ctx) (wE WAE WBE ellE : SExpr)
    (w3 W3a W3b e md tv vC : Nat) (tanf tbar : Nat → Nat)
    (hw : SExpr.evalF gDefs (F + 3) c wE = ((w3 : ℕ) : ℂ))
    (hWA : SExpr.evalF gDefs (F + 3) c WAE = ((W3a : ℕ) : ℂ))
    (hWB : SExpr.evalF gDefs (F + 3) c WBE = ((W3b : ℕ) : ℂ))
    (hell : SExpr.evalF gDefs (F + 3) c ellE = (((e + 1 : ℕ)) : ℂ))
    (hWa : 2 ≤ W3a) :
    SExpr.evalF gDefs (F + 4) c (.app "toffU3" [wE, WAE, WBE, ellE])
      = (((u3Total w3 W3a W3b e md tv vC tanf tbar).toff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gToffU3_lookup
  rw [show F + 4 = (F + 3) + 1 from rfl,
      evalF_app_any gDefs (F + 3) c "toffU3" "toffU3" [wE, WAE, WBE, ellE] d hfind,
      hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["wW", "WA", "WB", "ellW"].zip
        ([wE, WAE, WBE, ellE].map (fun a => SExpr.evalF gDefs (F + 3) c a))) ++ c.vars } with hc1
  have hw' : c1.lookupVar "wW" = ((w3 : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hw]
  have hWA' : c1.lookupVar "WA" = ((W3a : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hWA]
  have hWB' : c1.lookupVar "WB" = ((W3b : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hWB]
  have hell' : c1.lookupVar "ellW" = (((e + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hell]
  rw [evalF_add_nat gDefs (F + 3) c1 _ _
      ((W3a - 2) * 2 * W3b
        * (2 * (2 ^ (2 * w3) - 2 * w3 - 1) + 3 * (e + 1) + 1 + 2 * (2 ^ w3 - w3 - 1)))
      (toffVentN (2 * w3))
      (evalF_mul_nat gDefs (F + 3) c1 _ _ ((W3a - 2) * 2 * W3b)
        (2 * (2 ^ (2 * w3) - 2 * w3 - 1) + 3 * (e + 1) + 1 + 2 * (2 ^ w3 - w3 - 1))
        (evalF_mul_nat gDefs (F + 3) c1 _ _ ((W3a - 2) * 2) W3b
          (evalF_mul_nat gDefs (F + 3) c1 _ _ (W3a - 2) 2
            (evalF_sub_nat gDefs (F + 3) c1 _ _ W3a 2 hWa (by rw [evalF_var_any, hWA'])
              (evalF_lit_any _ _ _ _))
            (evalF_lit_any _ _ _ _))
          (by rw [evalF_var_any, hWB']))
        (toffU3Step_app_value F c1 _ _ w3 (e + 1) (by rw [evalF_var_any, hw'])
          (by rw [evalF_var_any, hell'])))
      (toffVent_app_value (F + 1) c1 _ (2 * w3)
        (evalF_mul_nat gDefs (F + 2) c1 _ _ 2 w3 (evalF_lit_any _ _ _ _)
          (by rw [evalF_var_any, hw'])))]
  rw [toffVentN_two_mul, u3Total_toff_eq]

set_option maxHeartbeats 1000000 in
theorem measU3_app_value (F : Nat) (c : Ctx) (wE WAE WBE ellE : SExpr)
    (w3 W3a W3b e md tv vC : Nat) (tanf tbar : Nat → Nat)
    (hw : SExpr.evalF gDefs (F + 3) c wE = ((w3 : ℕ) : ℂ))
    (hWA : SExpr.evalF gDefs (F + 3) c WAE = ((W3a : ℕ) : ℂ))
    (hWB : SExpr.evalF gDefs (F + 3) c WBE = ((W3b : ℕ) : ℂ))
    (hell : SExpr.evalF gDefs (F + 3) c ellE = (((e + 1 : ℕ)) : ℂ))
    (hWa : 2 ≤ W3a) :
    SExpr.evalF gDefs (F + 4) c (.app "measU3" [wE, WAE, WBE, ellE])
      = (((u3Total w3 W3a W3b e md tv vC tanf tbar).meas : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gMeasU3_lookup
  rw [show F + 4 = (F + 3) + 1 from rfl,
      evalF_app_any gDefs (F + 3) c "measU3" "measU3" [wE, WAE, WBE, ellE] d hfind,
      hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["wW", "WA", "WB", "ellW"].zip
        ([wE, WAE, WBE, ellE].map (fun a => SExpr.evalF gDefs (F + 3) c a))) ++ c.vars } with hc1
  have hw' : c1.lookupVar "wW" = ((w3 : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hw]
  have hWA' : c1.lookupVar "WA" = ((W3a : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hWA]
  have hWB' : c1.lookupVar "WB" = ((W3b : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hWB]
  have hell' : c1.lookupVar "ellW" = (((e + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hell]
  rw [evalF_add_nat gDefs (F + 3) c1 _ _
      ((W3a - 2) * 2 * W3b
         * (2 * (2 ^ (2 * w3) - 2 * w3 - 1) + 5 * (e + 1) + 5 + 2 * (2 ^ w3 - w3 - 1))
       + 2 * (e + 1 + 1))
      (toffVentN (2 * w3))
      (evalF_add_nat gDefs (F + 3) c1 _ _
        ((W3a - 2) * 2 * W3b
          * (2 * (2 ^ (2 * w3) - 2 * w3 - 1) + 5 * (e + 1) + 5 + 2 * (2 ^ w3 - w3 - 1)))
        (2 * (e + 1 + 1))
        (evalF_mul_nat gDefs (F + 3) c1 _ _ ((W3a - 2) * 2 * W3b)
          (2 * (2 ^ (2 * w3) - 2 * w3 - 1) + 5 * (e + 1) + 5 + 2 * (2 ^ w3 - w3 - 1))
          (evalF_mul_nat gDefs (F + 3) c1 _ _ ((W3a - 2) * 2) W3b
            (evalF_mul_nat gDefs (F + 3) c1 _ _ (W3a - 2) 2
              (evalF_sub_nat gDefs (F + 3) c1 _ _ W3a 2 hWa (by rw [evalF_var_any, hWA'])
                (evalF_lit_any _ _ _ _))
              (evalF_lit_any _ _ _ _))
            (by rw [evalF_var_any, hWB']))
          (measU3Step_app_value F c1 _ _ w3 (e + 1) (by rw [evalF_var_any, hw'])
            (by rw [evalF_var_any, hell'])))
        (evalF_mul_nat gDefs (F + 3) c1 _ _ 2 (e + 1 + 1) (evalF_lit_any _ _ _ _)
          (evalF_add_nat gDefs (F + 3) c1 _ _ (e + 1) 1 (by rw [evalF_var_any, hell'])
            (evalF_lit_any _ _ _ _))))
      (toffVent_app_value (F + 1) c1 _ (2 * w3)
        (evalF_mul_nat gDefs (F + 2) c1 _ _ 2 w3 (evalF_lit_any _ _ _ _)
          (by rw [evalF_var_any, hw'])))]
  rw [toffVentN_two_mul, u3Total_meas_eq]

set_option maxHeartbeats 2000000 in
/-- ONE WORKER FOR BOTH DOUBLE Σs, fuel-general.  §30h's `u3_double_sum_evalF` is the same
    argument pinned to fuel `63`. -/
theorem u3_double_sum_app (F : Nat) (w3 W3a W3b e md tv : Nat) (tanf tbar : Nat → Nat)
    (c1 : Ctx) (midE : SExpr) (xtra : Nat)
    (hw1 : c1.lookupVar "wW" = ((w3 : ℕ) : ℂ))
    (hWA1 : c1.lookupVar "WA" = ((W3a : ℕ) : ℂ))
    (hWB1 : c1.lookupVar "WB" = ((W3b : ℕ) : ℂ))
    (hell1 : c1.lookupVar "ellW" = (((e + 1 : ℕ)) : ℂ))
    (hmd1 : c1.lookupVar "md" = ((md : ℕ) : ℂ))
    (ht1 : c1.lookupVar "tOff" = ((tv : ℕ) : ℂ))
    (hanf1 : ∀ j, c1.lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ))
    (hbar1 : ∀ j, c1.lookupArr "Tbar" j = ((tbar j : ℕ) : ℂ))
    (hWa : 2 ≤ W3a)
    (hmid : ∀ u k : Nat,
      SExpr.evalF gDefs (F + 4) ((c1.withVar "u" ((u : ℕ) : ℂ)).withVar "k" ((k : ℕ) : ℂ)) midE
        = (((u + 2) * (2 * W3b) + xtra : ℕ) : ℂ)) :
    SExpr.evalF gDefs (F + 5) c1
        (SExpr.sum "u" (SExpr.sub (.var "WA") (.lit 2))
          (SExpr.sum "k" (.var "WB")
            (SExpr.app "cliffU3Step"
              [.var "wW", .var "ellW", .var "md",
               SExpr.add (.var "tOff")
                 (SExpr.mul (SExpr.mul (.lit 2) (SExpr.add midE (.var "k")))
                   (SExpr.pow (.lit 2) (SExpr.mul (.lit 2) (.var "wW"))))])))
      = ((∑ u ∈ Finset.range (W3a - 2), ∑ k ∈ Finset.range W3b,
            (u3StepCost w3 e md
              (tv + 2 * ((u + 2) * (2 * W3b) + xtra + k) * 2 ^ (2 * w3)) tanf tbar).cliff : ℕ)
          : ℂ) := by
  refine evalF_sum_fin (F + 5) c1 "u" _ _ (W3a - 2)
    (fun u => ∑ k ∈ Finset.range W3b,
      (u3StepCost w3 e md (tv + 2 * ((u + 2) * (2 * W3b) + xtra + k) * 2 ^ (2 * w3))
        tanf tbar).cliff) ?_ ?_
  · rw [evalF_sub_nat gDefs (F + 5) c1 _ _ W3a 2 hWa (by rw [evalF_var_any, hWA1])
      (evalF_lit_any _ _ _ _)]
    exact toN_natCast _
  · intro u _
    set c2 : Ctx := c1.withVar "u" ((u : ℕ) : ℂ) with hc2
    have hw2 : c2.lookupVar "wW" = ((w3 : ℕ) : ℂ) := by
      rw [hc2, Ctx.withVar]; rw [← hw1]; simp [Ctx.lookupVar]
    have hWB2 : c2.lookupVar "WB" = ((W3b : ℕ) : ℂ) := by
      rw [hc2, Ctx.withVar]; rw [← hWB1]; simp [Ctx.lookupVar]
    have hell2 : c2.lookupVar "ellW" = (((e + 1 : ℕ)) : ℂ) := by
      rw [hc2, Ctx.withVar]; rw [← hell1]; simp [Ctx.lookupVar]
    have hmd2 : c2.lookupVar "md" = ((md : ℕ) : ℂ) := by
      rw [hc2, Ctx.withVar]; rw [← hmd1]; simp [Ctx.lookupVar]
    have ht2 : c2.lookupVar "tOff" = ((tv : ℕ) : ℂ) := by
      rw [hc2, Ctx.withVar]; rw [← ht1]; simp [Ctx.lookupVar]
    refine evalF_sum_fin (F + 5) c2 "k" _ _ W3b
      (fun k => (u3StepCost w3 e md
        (tv + 2 * ((u + 2) * (2 * W3b) + xtra + k) * 2 ^ (2 * w3)) tanf tbar).cliff) ?_ ?_
    · rw [evalF_var_any, hWB2]; exact toN_natCast _
    · intro k _
      set c3 : Ctx := c2.withVar "k" ((k : ℕ) : ℂ) with hc3
      have hw3 : c3.lookupVar "wW" = ((w3 : ℕ) : ℂ) := by
        rw [hc3, Ctx.withVar]; rw [← hw2]; simp [Ctx.lookupVar]
      have hell3 : c3.lookupVar "ellW" = (((e + 1 : ℕ)) : ℂ) := by
        rw [hc3, Ctx.withVar]; rw [← hell2]; simp [Ctx.lookupVar]
      have hmd3 : c3.lookupVar "md" = ((md : ℕ) : ℂ) := by
        rw [hc3, Ctx.withVar]; rw [← hmd2]; simp [Ctx.lookupVar]
      have ht3 : c3.lookupVar "tOff" = ((tv : ℕ) : ℂ) := by
        rw [hc3, Ctx.withVar]; rw [← ht2]; simp [Ctx.lookupVar]
      have hk3 : c3.lookupVar "k" = ((k : ℕ) : ℂ) := by
        rw [hc3]; simp [Ctx.withVar, Ctx.lookupVar]
      have hanf3 : ∀ j, c3.lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ) := fun j => hanf1 j
      have hbar3 : ∀ j, c3.lookupArr "Tbar" j = ((tbar j : ℕ) : ℂ) := fun j => hbar1 j
      have hpow : SExpr.evalF gDefs (F + 4) c3
          (SExpr.pow (.lit 2) (SExpr.mul (.lit 2) (.var "wW")))
          = ((2 ^ (2 * w3) : ℕ) : ℂ) :=
        FormalRV.QParamSpec.BasisRail.valN_pow gDefs (F + 4) c3 _ _ 2 (2 * w3) (evalF_lit_any _ _ _ _)
          (evalF_mul_nat gDefs (F + 4) c3 _ _ 2 w3 (evalF_lit_any _ _ _ _)
            (by rw [evalF_var_any, hw3]))
      exact cliffU3Step_app_value F c3 _ _ _ _ w3 e md
        (tv + 2 * ((u + 2) * (2 * W3b) + xtra + k) * 2 ^ (2 * w3)) tanf tbar hanf3 hbar3
        (by rw [evalF_var_any, hw3]) (by rw [evalF_var_any, hell3])
        (by rw [evalF_var_any, hmd3])
        (evalF_add_nat gDefs (F + 4) c3 _ _ tv
          (2 * ((u + 2) * (2 * W3b) + xtra + k) * 2 ^ (2 * w3))
          (by rw [evalF_var_any, ht3])
          (evalF_mul_nat gDefs (F + 4) c3 _ _
            (2 * ((u + 2) * (2 * W3b) + xtra + k)) (2 ^ (2 * w3))
            (evalF_mul_nat gDefs (F + 4) c3 _ _ 2 ((u + 2) * (2 * W3b) + xtra + k)
              (evalF_lit_any _ _ _ _)
              (evalF_add_nat gDefs (F + 4) c3 _ _ ((u + 2) * (2 * W3b) + xtra) k
                (hmid u k) (by rw [evalF_var_any, hk3])))
            hpow))

set_option maxHeartbeats 4000000 in
theorem cliffU3_app_value (F : Nat) (c : Ctx) (wE WAE WBE ellE mdE tE vAE vCE : SExpr)
    (w3 W3a W3b e md tv vA vC : Nat) (tanf tbar : Nat → Nat)
    (hanf : ∀ j, c.lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ))
    (hbar : ∀ j, c.lookupArr "Tbar" j = ((tbar j : ℕ) : ℂ))
    (hw : SExpr.evalF gDefs (F + 5) c wE = ((w3 : ℕ) : ℂ))
    (hWA : SExpr.evalF gDefs (F + 5) c WAE = ((W3a : ℕ) : ℂ))
    (hWB : SExpr.evalF gDefs (F + 5) c WBE = ((W3b : ℕ) : ℂ))
    (hell : SExpr.evalF gDefs (F + 5) c ellE = (((e + 1 : ℕ)) : ℂ))
    (hmd : SExpr.evalF gDefs (F + 5) c mdE = ((md : ℕ) : ℂ))
    (ht : SExpr.evalF gDefs (F + 5) c tE = ((tv : ℕ) : ℂ))
    (hvA : SExpr.evalF gDefs (F + 5) c vAE = ((vA : ℕ) : ℂ))
    (hvC : SExpr.evalF gDefs (F + 5) c vCE = ((vC : ℕ) : ℂ))
    (hWa : 2 ≤ W3a) (hWb : 1 ≤ W3b) :
    SExpr.evalF gDefs (F + 6) c (.app "cliffU3" [wE, WAE, WBE, ellE, mdE, tE, vAE, vCE])
      = (((u3Total w3 W3a W3b e md tv vC tanf tbar).cliff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffU3_lookup
  rw [show F + 6 = (F + 5) + 1 from rfl,
      evalF_app_any gDefs (F + 5) c "cliffU3" "cliffU3"
        [wE, WAE, WBE, ellE, mdE, tE, vAE, vCE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["wW", "WA", "WB", "ellW", "md", "tOff", "vA", "vC"].zip
        ([wE, WAE, WBE, ellE, mdE, tE, vAE, vCE].map
          (fun a => SExpr.evalF gDefs (F + 5) c a))) ++ c.vars } with hc1
  have hw1 : c1.lookupVar "wW" = ((w3 : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hw]
  have hWA1 : c1.lookupVar "WA" = ((W3a : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hWA]
  have hWB1 : c1.lookupVar "WB" = ((W3b : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hWB]
  have hell1 : c1.lookupVar "ellW" = (((e + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hell]
  have hmd1 : c1.lookupVar "md" = ((md : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hmd]
  have ht1 : c1.lookupVar "tOff" = ((tv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, ht]
  have hanf1 : ∀ j, c1.lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ) := by rw [hc1]; exact hanf
  have hbar1 : ∀ j, c1.lookupArr "Tbar" j = ((tbar j : ℕ) : ℂ) := by rw [hc1]; exact hbar
  have hmidA : ∀ u k : Nat,
      SExpr.evalF gDefs (F + 4) ((c1.withVar "u" ((u : ℕ) : ℂ)).withVar "k" ((k : ℕ) : ℂ))
          (SExpr.mul (SExpr.add (.var "u") (.lit 2)) (SExpr.mul (.lit 2) (.var "WB")))
        = (((u + 2) * (2 * W3b) + 0 : ℕ) : ℂ) := by
    intro u k
    have hu : ((c1.withVar "u" ((u : ℕ) : ℂ)).withVar "k" ((k : ℕ) : ℂ)).lookupVar "u"
        = ((u : ℕ) : ℂ) := by simp [Ctx.withVar, Ctx.lookupVar]
    have hWB : ((c1.withVar "u" ((u : ℕ) : ℂ)).withVar "k" ((k : ℕ) : ℂ)).lookupVar "WB"
        = ((W3b : ℕ) : ℂ) := by rw [← hWB1]; simp [Ctx.withVar, Ctx.lookupVar]
    simpa using
      evalF_mul_nat gDefs (F + 4) _ _ _ (u + 2) (2 * W3b)
        (evalF_add_nat gDefs (F + 4) _ _ _ u 2 (by rw [evalF_var_any, hu])
          (evalF_lit_any _ _ _ _))
        (evalF_mul_nat gDefs (F + 4) _ _ _ 2 W3b (evalF_lit_any _ _ _ _)
          (by rw [evalF_var_any, hWB]))
  have hmidB : ∀ u k : Nat,
      SExpr.evalF gDefs (F + 4) ((c1.withVar "u" ((u : ℕ) : ℂ)).withVar "k" ((k : ℕ) : ℂ))
          (SExpr.add
            (SExpr.mul (SExpr.add (.var "u") (.lit 2)) (SExpr.mul (.lit 2) (.var "WB")))
            (.var "WB"))
        = (((u + 2) * (2 * W3b) + W3b : ℕ) : ℂ) := by
    intro u k
    have hWB : ((c1.withVar "u" ((u : ℕ) : ℂ)).withVar "k" ((k : ℕ) : ℂ)).lookupVar "WB"
        = ((W3b : ℕ) : ℂ) := by rw [← hWB1]; simp [Ctx.withVar, Ctx.lookupVar]
    exact evalF_add_nat gDefs (F + 4) _ _ _ ((u + 2) * (2 * W3b)) W3b
      (by simpa using hmidA u k) (by rw [evalF_var_any, hWB])
  have hSA := u3_double_sum_app F w3 W3a W3b e md tv tanf tbar c1 _ 0
    hw1 hWA1 hWB1 hell1 hmd1 ht1 hanf1 hbar1 hWa hmidA
  have hSB := u3_double_sum_app F w3 W3a W3b e md tv tanf tbar c1 _ W3b
    hw1 hWA1 hWB1 hell1 hmd1 ht1 hanf1 hbar1 hWa hmidB
  simp only [Nat.add_zero] at hSA
  have hvent : SExpr.evalF gDefs (F + 5) c1
      (SExpr.app "cliffVent" [SExpr.mul (.lit 2) (.var "wW")])
      = ((cliffPPTotalN w3 + cliffPPTotalN w3 + 3 * (2 ^ w3 * 2 ^ w3) : ℕ) : ℂ) := by
    have hdiv : 2 * w3 / 2 = w3 := by omega
    have hsub2 : 2 * w3 - w3 = w3 := by omega
    simpa only [hdiv, hsub2] using
      cliffVent_app_value (F + 1) c1 _ (2 * w3)
        (evalF_mul_nat gDefs (F + 4) c1 _ _ 2 w3 (evalF_lit_any _ _ _ _)
          (by rw [evalF_var_any, hw1]))
  rw [evalF_add_nat gDefs (F + 5) c1 _ _ _
      (cliffPPTotalN w3 + cliffPPTotalN w3 + 3 * (2 ^ w3 * 2 ^ w3))
      (evalF_add_nat gDefs (F + 5) c1 _ _ _ (4 * w3)
        (evalF_add_nat gDefs (F + 5) c1 _ _ _ (3 * (e + 1 + 1))
          (evalF_add_nat gDefs (F + 5) c1 _ _ _ ((W3a - 2) * 4 * (e + 1 + 1))
            (evalF_add_nat gDefs (F + 5) c1 _ _ _ _ hSA hSB)
            (evalF_mul_nat gDefs (F + 5) c1 _ _ ((W3a - 2) * 4) (e + 1 + 1)
              (evalF_mul_nat gDefs (F + 5) c1 _ _ (W3a - 2) 4
                (evalF_sub_nat gDefs (F + 5) c1 _ _ W3a 2 hWa (by rw [evalF_var_any, hWA1])
                  (evalF_lit_any _ _ _ _))
                (evalF_lit_any _ _ _ _))
              (evalF_add_nat gDefs (F + 5) c1 _ _ (e + 1) 1 (by rw [evalF_var_any, hell1])
                (evalF_lit_any _ _ _ _))))
          (evalF_mul_nat gDefs (F + 5) c1 _ _ 3 (e + 1 + 1) (evalF_lit_any _ _ _ _)
            (evalF_add_nat gDefs (F + 5) c1 _ _ (e + 1) 1 (by rw [evalF_var_any, hell1])
              (evalF_lit_any _ _ _ _))))
        (evalF_mul_nat gDefs (F + 5) c1 _ _ 4 w3 (evalF_lit_any _ _ _ _)
          (by rw [evalF_var_any, hw1])))
      hvent]
  rw [u3Total_cliff_eq w3 W3a W3b e md tv vC tanf tbar hWa hWb]

end FormalRV.Audit.Gidney2025.ResourceProof
