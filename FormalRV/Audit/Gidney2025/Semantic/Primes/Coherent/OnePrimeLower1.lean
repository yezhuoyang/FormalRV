import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.EnvLower
import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Bindings
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop2.Composition.HoareLoop2Coherent
import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop2.Composition.HoareUnloop2Coherent
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Composition.HoareLoop3A2ParentContract
import FormalRV.QParamSpec.Hoare.LoweringEnv

/-!
# Lowering the second and third loop calls of `gOnePrime`

This module shows that the second loop's and its reversal's calls lower at the program's array environment
(`loop2_lower`, `unloop2_lower`), since their closure `R2` reads no table, and that the third loop's call
lowers to its parent command (`loop3_lower`), since its closure `R3` reads only parameters and binders and
elaborates completely at fuel 52.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.Gidney2025.OnePrimeFramed

open FormalRV.Framework
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt elab_call_idM groundAfter groundAfter_substE isGround_of_groundAfter
  elab_ge_of_groundAfter)
open ResourceProof (gGadgets)

/-- the second loops' gadget closure -/
def R2 : List String := ["gLoop2", "gUnloop2", "gLoop2Step", "gUnloop2Step", "addConstNoCarry",
  "conditionalAddPNC", "prepConst", "gidneyAddNoCarry", "prepMaskedP", "gidneyForwardProp",
  "finalCxCascade", "gidneyMeasInteriorRev", "gidneyMeasFirstRev", "gidneyInterior",
  "gidneyFirst"]

theorem R2_closed : ArrFreeLower.Closed gGadgets R2 := by decide

/-- the third loop's gadget closure -/
def R3 : List String := ["gLoop3", "cxCascade", "lookupPP", "gLoop3Step", "accYSwapG",
  "mxDescending", "mzDescending", "powerProduct", "powerProductRelease", "gidneyModAddSub",
  "gidneyModAddBackRec", "gidneyAddNoCarry", "conditionalAddPNC", "gidneyForwardProp",
  "finalCxCascade", "gidneyMeasInteriorRev", "gidneyMeasFirstRev", "prepMaskedP",
  "gidneyInterior", "gidneyFirst"]

theorem R3_closed : EnvLower.Closed gGadgets R3 := by decide

/-- a call whose arguments evaluate to `vals` elaborates as its literal call -/
theorem call_lits (aenv : ArrEnv) (f : Nat) (env : VarEnv) (n : String) (d : GadgetDef)
    (hd : GadgetEnv.find gGadgets n = some d) (hr : isRev n = false) (args : List GExpr)
    (vals : List Nat) (he : args.map (fun e ↦ e.eval env aenv) = vals) :
    elabAt gGadgets aenv (f + 1) env (.call n args .idM) =
      elabAt gGadgets aenv (f + 1) env (.call n (vals.map GExpr.lit) .idM) := by
  rw [elab_call_idM gGadgets aenv f env hd args rfl hr,
    elab_call_idM gGadgets aenv f env hd _ rfl hr]
  congr 3
  rw [← he, List.map_map, List.map_map]
  rfl

/-- the second loop's call at the program's array environment -/
theorem loop2_lower (F : Nat) (aenv : ArrEnv) (env : VarEnv) (dim D cl md db cb : Nat)
    (hcl : 2 ≤ cl) (hclD : cl ≤ D) (args : List GExpr)
    (he : args.map (fun e ↦ e.eval env aenv) = [D, cl, md, db, cb]) :
    (elabAt gGadgets aenv (F + 28) env (.call "gLoop2" args .idM)).toBaseCom aenv dim env 0 =
      some (HoareLoop2Coherent.command dim D cl md db cb) := by
  obtain ⟨d, hd⟩ : ∃ d, GadgetEnv.find gGadgets "gLoop2" = some d := ⟨_, rfl⟩
  have hn : ∀ n ∈ ArrFreeLower.callsOf (Circ.call "gLoop2" ([D, cl, md, db, cb].map GExpr.lit)
      MapExpr.idM), n ∈ R2 := fun n hn ↦ by
    simp only [ArrFreeLower.callsOf, List.mem_singleton] at hn; subst hn; decide
  rw [call_lits aenv (F + 27) env "gLoop2" d hd rfl args _ he,
    FormalRV.QParam.elabAt_eq_instantiate,
    ArrFreeLower.lower_congr gGadgets R2 R2_closed aenv [] _ env _ ⟨rfl, hn⟩ dim env 0]
  exact Loop2Row.gLoop2_lower dim D cl md db cb F hcl hclD env env

/-- the reverse second loop's call at the program's array environment -/
theorem unloop2_lower (F : Nat) (aenv : ArrEnv) (env : VarEnv) (dim D cl md db cb : Nat)
    (hcl : 2 ≤ cl) (hclD : cl ≤ D) (args : List GExpr)
    (he : args.map (fun e ↦ e.eval env aenv) = [D, cl, md, db, cb]) :
    (elabAt gGadgets aenv (F + 28) env (.call "gUnloop2" args .idM)).toBaseCom aenv dim env 0 =
      some (HoareUnloop2Coherent.command dim D cl md db cb) := by
  obtain ⟨d, hd⟩ : ∃ d, GadgetEnv.find gGadgets "gUnloop2" = some d := ⟨_, rfl⟩
  have hn : ∀ n ∈ ArrFreeLower.callsOf (Circ.call "gUnloop2" ([D, cl, md, db, cb].map GExpr.lit)
      MapExpr.idM), n ∈ R2 := fun n hn ↦ by
    simp only [ArrFreeLower.callsOf, List.mem_singleton] at hn; subst hn; decide
  rw [call_lits aenv (F + 27) env "gUnloop2" d hd rfl args _ he,
    FormalRV.QParam.elabAt_eq_instantiate,
    ArrFreeLower.lower_congr gGadgets R2 R2_closed aenv [] _ env _ ⟨rfl, hn⟩ dim env 0]
  exact Unloop2Row.gUnloop2_lower dim D cl md db cb F hcl hclD env env

/-- the third loop's parameters -/
def params3 : List String := ["w3", "W3a", "W3b", "ell", "modulus", "dlogBase", "resBase",
  "addrBase", "ppBase", "helpBase", "tOff", "recBase", "cb"]

theorem zip_litS (l : List String) (w : String → Nat) :
    l.zip ((l.map w).map GExpr.lit) = EnvLower.litS (l.map (fun s ↦ (s, w s))) := by
  induction l with
  | nil => rfl
  | cons s t ih => simp only [List.map_cons, List.zip_cons_cons, EnvLower.litS] at ih ⊢; rw [ih]

theorem get_append_mem (β E1 E2 : VarEnv) (s : String) (hs : s ∈ β.map Prod.fst) :
    EnvLower.get (β ++ E1) s = EnvLower.get (β ++ E2) s := by
  induction β with
  | nil => simp at hs
  | cons p t ih =>
      rw [List.cons_append, List.cons_append, EnvLower.get_cons, EnvLower.get_cons]
      split
      · rfl
      · rename_i hp
        rw [List.map_cons, List.mem_cons] at hs
        rcases hs with h | h
        · exact absurd h.symm hp
        · exact ih h

/-- the third loop's call lowers to its parent command -/
theorem loop3_lower (G : Nat) (w : String → Nat) (aenv : ArrEnv) (env : VarEnv)
    (args : List GExpr) (he : args.map (fun e ↦ e.eval env aenv) = params3.map w) :
    (elabAt gGadgets aenv (G + 53) env (.call "gLoop3" args .idM)).toBaseCom aenv (w "dim") env 0 =
      some (HoareLoop3A2ParentContract.command w aenv) := by
  obtain ⟨d, hd, hp, hb⟩ : ∃ d : GadgetDef, GadgetEnv.find gGadgets "gLoop3" = some d ∧
      d.params = params3 ∧ d.body = HoareLoop3A2ParentContract.statement := ⟨_, rfl, rfl, rfl⟩
  have hg : groundAfter gGadgets 52 d.body = true := by rw [hb]; decide
  obtain ⟨hc, hcalls⟩ := R3_closed "gLoop3" (by decide) d hd
  rw [hp] at hc
  have hz : d.params.zip (args.map (fun e ↦ GExpr.lit (e.eval env aenv))) =
      EnvLower.litS (HoareLoop3StepUse.parentEnv w) := by
    rw [hp, show args.map (fun e ↦ GExpr.lit (e.eval env aenv)) = (params3.map w).map GExpr.lit
      by rw [← he, List.map_map]; rfl, zip_litS]
    rfl
  rw [elab_call_idM gGadgets aenv (G + 52) env hd args rfl, hz,
    elab_ge_of_groundAfter gGadgets aenv 52 env _ (groundAfter_substE gGadgets 52 _ _ hg)
      (by omega), FormalRV.QParam.elabAt_eq_instantiate,
    EnvLower.bridge gGadgets R3 R3_closed aenv 52 env d.body params3 _ hg hc hcalls,
    EnvLower.inst_env_congr gGadgets R3 R3_closed aenv 52 _ (HoareLoop3StepUse.parentEnv w ++ [])
      d.body params3 hc hcalls (fun s hs ↦ get_append_mem _ _ _ s (by
        simp only [HoareLoop3StepUse.parentEnv, List.map_map]
        simpa [params3] using hs)),
    List.append_nil,
    FormalRV.QParamSpec.Hoare.toBaseCom_env_congr
      (Circ.instantiate gGadgets aenv 52 (HoareLoop3StepUse.parentEnv w) d.body)
      (isGround_of_groundAfter gGadgets aenv 52 _ hg _) (w "dim") aenv env
      (HoareLoop3StepUse.parentEnv w) 0,
    ← FormalRV.QParam.elabAt_eq_instantiate,
    ← elab_ge_of_groundAfter gGadgets aenv 52 _ _ hg (show 52 ≤ G + 52 by omega), hb]
  exact HoareLoop3A2ParentContract.lower G w aenv

end FormalRV.Audit.Gidney2025.OnePrimeFramed
