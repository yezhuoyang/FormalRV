import FormalRV.QParamSpecPPM.ProductionConditions
import FormalRV.QParamSpecPPM.ProductionArtifact
import FormalRV.Audit.CompilationApproximation_2026_09_05.ConstPrepData

/-! The same generated branch/loop rules certify actual constant-preparation gadgets from
the three Shor audits and the normal Examples/Shor artifact. These are whole gadget bodies,
parametric in their widths and constants. Source algorithmic specs remain source premises. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedConstPrepCorpus

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.ProductionDraft FormalRV.QParamSpecPPM.ProductionFrontend

def context (dim D : Nat) : Context :=
  ⟨[], [], [], Synthesis.truncate, 64, [], dim, D, D, .lit D, .lit D, .lit D⟩

noncomputable def cainGenerated (dim D : Nat) :
    Generated (context dim D) 3 ⟨.lit 0, []⟩ (.lit 0) cain_source.body :=
  (build (context dim D) 3 ⟨.lit 0, []⟩ (.lit 0) cain_source.body).get (by rfl)

noncomputable def gidneyGenerated (dim D : Nat) :
    Generated (context dim D) 3 ⟨.lit 0, []⟩ (.lit 0) gidney_source.body :=
  (build (context dim D) 3 ⟨.lit 0, []⟩ (.lit 0) gidney_source.body).get (by rfl)

noncomputable def shorGenerated (dim D : Nat) :
    Generated (context dim D) 3 ⟨.lit 0, []⟩ (.lit 0) shor_source.body :=
  (build (context dim D) 3 ⟨.lit 0, []⟩ (.lit 0) shor_source.body).get (by rfl)

theorem shared_ekera_body : ekera_source.body = cain_source.body := rfl
theorem shared_ekera_target : ekera_target.body = cain_target.body := rfl

theorem parameter_bindings :
    cain_source.params = cain_target.params ∧ ekera_source.params = ekera_target.params ∧
    gidney_source.params = gidney_target.params ∧ shor_source.params = shor_target.params :=
  ⟨rfl, rfl, rfl, rfl⟩

def cainEnv (base n cst : Nat) : VarEnv := [("addBase", base), ("n", n), ("cst", cst)]
def gidneyEnv (n cst : Nat) : VarEnv := [("W", n), ("d", cst)]
def shorEnv (base n cst : Nat) : VarEnv := [("base", base), ("bits", n), ("cst", cst)]

theorem cain_conditions (dim D base n cst : Nat) (hdata : base+n ≤ D) (hfit : D < dim) :
    (cainGenerated dim D).draft.conditions (cainEnv base n cst) := by
  qppm_reduce_conditions
  repeat' first | apply And.intro | intro
  all_goals first
    | rfl
    | (solve | simp [cainEnv, nexpr_eval] at * <;> omega)
    | (rename_i k hk
       simp [cainEnv, nexpr_eval] at hk
       qppm_decide_true
       change (0 + (base+(0+k))).succ ≤ D
       omega)

theorem gidney_conditions (dim D n cst : Nat) (hdata : 3*n ≤ D) (hfit : D < dim) :
    (gidneyGenerated dim D).draft.conditions (gidneyEnv n cst) := by
  qppm_reduce_conditions
  repeat' first | apply And.intro | intro
  all_goals first
    | rfl
    | (solve | simp [gidneyEnv, nexpr_eval] at * <;> omega)
    | (rename_i k hk
       simp [gidneyEnv, nexpr_eval] at hk
       qppm_decide_true
       change (0 + 3*(0+k)).succ ≤ D
       omega)

theorem shor_conditions (dim D base n cst : Nat) (hdata : base+2*n+1 ≤ D)
    (hfit : D < dim) :
    (shorGenerated dim D).draft.conditions (shorEnv base n cst) := by
  qppm_reduce_conditions
  repeat' first | apply And.intro | intro
  all_goals first
    | rfl
    | (solve | simp [shorEnv, nexpr_eval] at * <;> omega)
    | (rename_i k hk
       simp [shorEnv, nexpr_eval] at hk
       qppm_decide_true
       change (0 + (base+2*(0+k)+2)).succ ≤ D
       omega)

theorem cain_artifact (dim D : Nat) :
    allocation (context dim D) [] (cainGenerated dim D).stage.raw =
      allocation (context dim D) [] cain_target.body := by rfl

theorem gidney_artifact (dim D : Nat) :
    allocation (context dim D) [] (gidneyGenerated dim D).stage.raw =
      allocation (context dim D) [] gidney_target.body := by rfl

theorem shor_artifact (dim D : Nat) :
    allocation (context dim D) [] (shorGenerated dim D).stage.raw =
      allocation (context dim D) [] shor_target.body := by rfl

#verify_clean cainGenerated
#verify_clean gidneyGenerated
#verify_clean shorGenerated
#verify_clean shared_ekera_body
#verify_clean shared_ekera_target
#verify_clean parameter_bindings
#verify_clean cain_conditions
#verify_clean gidney_conditions
#verify_clean shor_conditions
#verify_clean cain_artifact
#verify_clean gidney_artifact
#verify_clean shor_artifact

end FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedConstPrepCorpus
