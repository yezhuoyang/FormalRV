import FormalRV.QParamSpecPPM.ProductionConditions

/-! Mixed source associations must use the actual merged run. Two inverse S gates need no
preparation after merging, even when surrounded by measurements. All addresses remain symbolic;
the middle case uses two distinct logical SSA names. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedMixedRuns

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.ProductionDraft FormalRV.QParamSpecPPM.ProductionFrontend

def context (dim D : Nat) : Context :=
  ⟨[], [], [], Synthesis.truncate, 64, [], dim, D, D, .lit D, .lit D, .lit D⟩

def gate : Circ := .Rz (.var "q") (.lit 1)
def measurement (r : String) : Circ := .measure (.var "q") (.var r)
def sourcePrefix : Circ := .seq gate (.seq gate (measurement "r0"))
def suffix : Circ := .seq (.seq (measurement "r0") gate) gate
def middle : Circ := .seq (.seq (measurement "r0") gate)
  (.seq gate (measurement "r1"))

noncomputable def prefixGenerated (dim D : Nat) :
    Generated (context dim D) 8 ⟨.lit 0, []⟩ (.lit 0) sourcePrefix :=
  (build (context dim D) 8 ⟨.lit 0, []⟩ (.lit 0) sourcePrefix).get (by rfl)

noncomputable def suffixGenerated (dim D : Nat) :
    Generated (context dim D) 8 ⟨.lit 0, []⟩ (.lit 0) suffix :=
  (build (context dim D) 8 ⟨.lit 0, []⟩ (.lit 0) suffix).get (by rfl)

noncomputable def middleGenerated (dim D : Nat) :
    Generated (context dim D) 8 ⟨.lit 0, []⟩ (.lit 0) middle :=
  (build (context dim D) 8 ⟨.lit 0, []⟩ (.lit 0) middle).get (by rfl)

def environment (q r0 r1 : Nat) : VarEnv := [("q", q), ("r0", r0), ("r1", r1)]

theorem prefix_conditions (dim D q r0 r1 : Nat)
    (hq : q < D) (hr : r0 < D) (hfit : D < dim) :
    (prefixGenerated dim D).draft.conditions (environment q r0 r1) := by
  qppm_reduce_conditions
  repeat' first | apply And.intro | intro
  all_goals first
    | rfl
    | (solve | simp [environment, nexpr_eval] at * <;> omega)
    | (qppm_and_true
       all_goals (qppm_decide_true; change (0+q).succ ≤ D; omega))

theorem suffix_conditions (dim D q r0 r1 : Nat)
    (hq : q < D) (hr : r0 < D) (hfit : D < dim) :
    (suffixGenerated dim D).draft.conditions (environment q r0 r1) := by
  qppm_reduce_conditions
  repeat' first | apply And.intro | intro
  all_goals first
    | rfl
    | (solve | simp [environment, nexpr_eval] at * <;> omega)
    | (qppm_and_true
       all_goals (qppm_decide_true; change (0+q).succ ≤ D; omega))

theorem middle_conditions (dim D q r0 r1 : Nat)
    (hq : q < D) (hr0 : r0 < D) (hr1 : r1 < D) (hfit : D < dim) :
    (middleGenerated dim D).draft.conditions (environment q r0 r1) := by
  qppm_reduce_conditions
  repeat' first | apply And.intro | intro
  all_goals first
    | rfl
    | (solve | simp [environment, nexpr_eval] at * <;> omega)
    | (qppm_and_true
       all_goals (qppm_decide_true; change (0+q).succ ≤ D; omega))

theorem prefix_correct (dim D q r0 r1 : Nat)
    (hq : q < D) (hr : r0 < D) (hfit : D < dim) :
    Circ.toQParamPPMAST sourcePrefix = some (prefixGenerated dim D).stage.raw ∧
      ∃ S actual : BaseCom dim,
        PendingCompiler.SourceAt [] 8 [] dim (environment q r0 r1) 0 sourcePrefix S ∧
        ScopedInterpretation.denote Synthesis.truncate [] 64 [] dim (.lit D) (.lit D)
          (.lit D) (environment q r0 r1) (prefixGenerated dim D).stage.raw = some actual ∧
        ∃ J : DensityMat dim → DensityMat dim,
          Junk.ApproxLowersUpToJunkOn (RegionComposition.pool D D D) actual S J 0 := by
  have h := (prefixGenerated dim D).correct [] rfl (environment q r0 r1)
    (prefix_conditions dim D q r0 r1 hq hr hfit)
  rw [(prefixGenerated dim D).draft.error_zero rfl] at h
  exact h

theorem compact_resources (dim D : Nat) :
    (prefixGenerated dim D).stage.next = .lit 0 ∧
    (suffixGenerated dim D).stage.next = .lit 0 ∧
    (middleGenerated dim D).stage.next = .lit 0 := ⟨rfl, rfl, rfl⟩

theorem suffix_correct (dim D q r0 r1 : Nat)
    (hq : q < D) (hr : r0 < D) (hfit : D < dim) :
    Circ.toQParamPPMAST suffix = some (suffixGenerated dim D).stage.raw ∧
      ∃ S actual : BaseCom dim,
        PendingCompiler.SourceAt [] 8 [] dim (environment q r0 r1) 0 suffix S ∧
        ScopedInterpretation.denote Synthesis.truncate [] 64 [] dim (.lit D) (.lit D)
          (.lit D) (environment q r0 r1) (suffixGenerated dim D).stage.raw = some actual ∧
        ∃ J : DensityMat dim → DensityMat dim,
          Junk.ApproxLowersUpToJunkOn (RegionComposition.pool D D D) actual S J 0 := by
  have h := (suffixGenerated dim D).correct [] rfl (environment q r0 r1)
    (suffix_conditions dim D q r0 r1 hq hr hfit)
  rw [(suffixGenerated dim D).draft.error_zero rfl] at h
  exact h

theorem middle_correct (dim D q r0 r1 : Nat)
    (hq : q < D) (hr0 : r0 < D) (hr1 : r1 < D) (hfit : D < dim) :
    Circ.toQParamPPMAST middle = some (middleGenerated dim D).stage.raw ∧
      ∃ S actual : BaseCom dim,
        PendingCompiler.SourceAt [] 8 [] dim (environment q r0 r1) 0 middle S ∧
        ScopedInterpretation.denote Synthesis.truncate [] 64 [] dim (.lit D) (.lit D)
          (.lit D) (environment q r0 r1) (middleGenerated dim D).stage.raw = some actual ∧
        ∃ J : DensityMat dim → DensityMat dim,
          Junk.ApproxLowersUpToJunkOn (RegionComposition.pool D D D) actual S J 0 := by
  have h := (middleGenerated dim D).correct [] rfl (environment q r0 r1)
    (middle_conditions dim D q r0 r1 hq hr0 hr1 hfit)
  rw [(middleGenerated dim D).draft.error_zero rfl] at h
  exact h

theorem insufficient_fuel_rejected :
    (SourceRunGrouping.normalize sourcePrefix).shape.check [] 2 = false := rfl

theorem nonvacuous : (middleGenerated 4 3).draft.conditions (environment 0 1 2) :=
  middle_conditions 4 3 0 1 2 (by omega) (by omega) (by omega) (by omega)

#verify_clean prefixGenerated
#verify_clean suffixGenerated
#verify_clean middleGenerated
#verify_clean prefix_conditions
#verify_clean suffix_conditions
#verify_clean middle_conditions
#verify_clean prefix_correct
#verify_clean compact_resources
#verify_clean suffix_correct
#verify_clean middle_correct
#verify_clean insufficient_fuel_rejected
#verify_clean nonvacuous

end FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedMixedRuns
