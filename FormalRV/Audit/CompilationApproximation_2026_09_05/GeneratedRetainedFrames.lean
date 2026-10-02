import FormalRV.QParamSpecPPM.ProductionSavedFrontend
import FormalRV.QParamSpecPPM.ProductionConditions
import FormalRV.Audit.CompilationApproximation_2026_09_05.RetainedFrameData

/-! Actual saved measurement/reset and classical phase-correction gadgets use the ordinary
automatic producer. Only syntax pins and symbolic address arithmetic remain as client proofs.
No local packet, channel equality or enclosing invariant is supplied by a program client. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedRetainedFrames

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.ProductionDraft FormalRV.QParamSpecPPM.ProductionSavedFrontend

def context (dim D : Nat) : Context :=
  ⟨[], [], [], Synthesis.truncate, 64, [], dim, D, D, .lit D, .lit D, .lit D⟩

noncomputable def primerGenerated (dim D : Nat) :
    Generated (context dim D) 3 primer_source.body [] primer_target.body :=
  (build (context dim D) 3 primer_source.body [] primer_target.body).get (by rfl)

noncomputable def shorGenerated (dim D : Nat) :
    Generated (context dim D) 4 shor_source.body [] shor_target.body :=
  (build (context dim D) 4 shor_source.body [] shor_target.body).get (by rfl)

noncomputable def gidneyGenerated (dim D : Nat) :
    Generated (context dim D) 4 gidney_source.body [] gidney_target.body :=
  (build (context dim D) 4 gidney_source.body [] gidney_target.body).get (by rfl)

noncomputable def ventGenerated (dim D : Nat) :
    Generated (context dim D) 3 vent_source.body [] vent_target.body :=
  (build (context dim D) 3 vent_source.body [] vent_target.body).get (by rfl)

def primerEnv (q cb : Nat) : VarEnv := [("q0", q), ("cb", cb)]
def shorEnv (n base rec cb : Nat) : VarEnv :=
  [("n", n), ("base", base), ("rec", rec), ("cb", cb)]
def gidneyEnv (n base stride cb : Nat) : VarEnv :=
  [("W", n), ("base", base), ("stride", stride), ("cb", cb)]
def ventEnv (cb stride n base step : Nat) : VarEnv :=
  [("mBase", cb), ("stride", stride), ("width", n), ("tgtBase", base), ("tgtStride", step)]

theorem parameter_bindings :
    primer_source.params = primer_target.params ∧ shor_source.params = shor_target.params ∧
    gidney_source.params = gidney_target.params ∧ vent_source.params = vent_target.params :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem primer_conditions (dim D q cb : Nat)
    (hq : q < D) (hc : cb < D) (hqc : cb ≠ q) (hfit : D < dim) :
    (primerGenerated dim D).draft.conditions (primerEnv q cb) := by
  qppm_reduce_conditions
  repeat' first | apply And.intro | intro
  all_goals first | rfl | (solve | simp [primerEnv, nexpr_eval] at * <;> omega)

theorem shor_conditions (dim D n base rec cb : Nat)
    (hq : base+n ≤ cb) (hc : cb+n ≤ D) (hfit : D < dim) :
    (shorGenerated dim D).draft.conditions (shorEnv n base rec cb) := by
  qppm_reduce_conditions
  repeat' first | apply And.intro | intro
  all_goals first | rfl | (solve | simp [shorEnv, nexpr_eval] at * <;> omega)

theorem gidney_conditions (dim D n base stride cb : Nat)
    (hq : ∀ k < n, base+stride*k < D) (hc : cb+n ≤ D)
    (hqc : ∀ k < n, cb+k ≠ base+stride*k) (hfit : D < dim) :
    (gidneyGenerated dim D).draft.conditions (gidneyEnv n base stride cb) := by
  qppm_reduce_conditions
  repeat' first | apply And.intro | intro
  all_goals first
    | rfl
    | (solve | simp [gidneyEnv, context, nexpr_eval] at * <;> omega)
    | (rename_i k hk
       simpa [gidneyEnv, context, nexpr_eval] using
         hq k (by simpa [gidneyEnv, context, nexpr_eval] using hk))
    | (rename_i k hk he
       apply hqc k (by simpa [gidneyEnv, context, nexpr_eval] using hk)
       simpa [gidneyEnv, context, nexpr_eval] using he)

theorem vent_conditions (dim D cb stride n base step : Nat)
    (hq : ∀ k < n, base+step*k < D) (hc : ∀ k < n, cb+stride*k < D)
    (hfit : D < dim) :
    (ventGenerated dim D).draft.conditions (ventEnv cb stride n base step) := by
  qppm_reduce_conditions
  repeat' first | apply And.intro | intro
  all_goals first
    | rfl
    | (solve | simp [ventEnv, context, nexpr_eval] at * <;> omega)
    | (rename_i k hk
       simpa [ventEnv, context, nexpr_eval] using
         hq k (by simpa [ventEnv, context, nexpr_eval] using hk))
    | (rename_i k hk
       simpa [ventEnv, context, nexpr_eval] using
         hc k (by simpa [ventEnv, context, nexpr_eval] using hk))

noncomputable def Correct (dim D sf : Nat) (env : VarEnv)
    (src : Circ) (saved : QParamPPMAST) : Prop :=
  ∃ S actual : BaseCom dim,
    PendingCompiler.SourceAt [] sf [] dim env 0 src S ∧
    ScopedInterpretation.denote Synthesis.truncate [] 64 [] dim (.lit D) (.lit D) (.lit D)
      env saved = some actual ∧
    ∃ J : DensityMat dim → DensityMat dim,
      Junk.ApproxLowersUpToJunkOn (RegionComposition.pool D D D) actual S J 0

theorem primer_correct (dim D q cb : Nat)
    (hq : q < D) (hc : cb < D) (hqc : cb ≠ q) (hfit : D < dim) :
    Correct dim D 3 (primerEnv q cb) primer_source.body primer_target.body := by
  let g := primerGenerated dim D
  simpa only [g.draft.error_zero rfl] using
    (g.correct (primerEnv q cb) (primer_conditions dim D q cb hq hc hqc hfit)).2

theorem shor_correct (dim D n base rec cb : Nat)
    (hq : base+n ≤ cb) (hc : cb+n ≤ D) (hfit : D < dim) :
    Correct dim D 4 (shorEnv n base rec cb) shor_source.body shor_target.body := by
  let g := shorGenerated dim D
  have hlo : g.draft.lo (shorEnv n base rec cb) = D := rfl
  have hhi : g.draft.hi (shorEnv n base rec cb) = D := by
    change D + 0 * (n-0) = D
    simp
  simpa only [g.draft.error_zero rfl, hlo, hhi] using
    (g.correct _ (shor_conditions dim D n base rec cb hq hc hfit)).2

theorem gidney_correct (dim D n base stride cb : Nat)
    (hq : ∀ k < n, base+stride*k < D) (hc : cb+n ≤ D)
    (hqc : ∀ k < n, cb+k ≠ base+stride*k) (hfit : D < dim) :
    Correct dim D 4 (gidneyEnv n base stride cb) gidney_source.body gidney_target.body := by
  let g := gidneyGenerated dim D
  have hlo : g.draft.lo (gidneyEnv n base stride cb) = D := rfl
  have hhi : g.draft.hi (gidneyEnv n base stride cb) = D := by
    change D + 0 * (n-0) = D
    simp
  simpa only [g.draft.error_zero rfl, hlo, hhi] using
    (g.correct _ (gidney_conditions dim D n base stride cb hq hc hqc hfit)).2

theorem vent_correct (dim D cb stride n base step : Nat)
    (hq : ∀ k < n, base+step*k < D) (hc : ∀ k < n, cb+stride*k < D)
    (hfit : D < dim) :
    Correct dim D 3 (ventEnv cb stride n base step) vent_source.body vent_target.body := by
  let g := ventGenerated dim D
  have hlo : g.draft.lo (ventEnv cb stride n base step) = D := rfl
  have hhi : g.draft.hi (ventEnv cb stride n base step) = D := by
    change D + 0 * (n-0) = D
    simp
  simpa only [g.draft.error_zero rfl, hlo, hhi] using
    (g.correct _ (vent_conditions dim D cb stride n base step hq hc hfit)).2

theorem nonvacuous :
    Correct 3 2 3 (primerEnv 0 1) primer_source.body primer_target.body ∧
    Correct 7 6 4 (shorEnv 3 0 3 3) shor_source.body shor_target.body ∧
    Correct 10 9 4 (gidneyEnv 3 0 2 6) gidney_source.body gidney_target.body ∧
    Correct 10 9 3 (ventEnv 6 1 3 0 2) vent_source.body vent_target.body :=
  ⟨primer_correct 3 2 0 1 (by omega) (by omega) (by omega) (by omega),
    shor_correct 7 6 3 0 3 3 (by omega) (by omega) (by omega),
    gidney_correct 10 9 3 0 2 6 (by omega) (by omega) (by omega) (by omega),
    vent_correct 10 9 6 1 3 0 2 (by omega) (by omega) (by omega)⟩

#verify_clean primerGenerated
#verify_clean shorGenerated
#verify_clean gidneyGenerated
#verify_clean ventGenerated
#verify_clean parameter_bindings
#verify_clean primer_conditions
#verify_clean shor_conditions
#verify_clean gidney_conditions
#verify_clean vent_conditions
#verify_clean primer_correct
#verify_clean shor_correct
#verify_clean gidney_correct
#verify_clean vent_correct
#verify_clean nonvacuous

end FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedRetainedFrames
