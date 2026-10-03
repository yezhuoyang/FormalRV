import FormalRV.QParamSpecPPM.ProductionConditions
import FormalRV.Audit.CompilationApproximation_2026_09_05.StructuralNparH

/-! Generate the entire admission for the actual Primer nparH call. The proof below uses
only generated syntax/arithmetic obligations and the already-proved source specification. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedNparHAdmission

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.ProductionDraft
open FormalRV.QParamSpecPPM.ProductionFrontend
open FormalRV.QParamSpecPPM.ScopedProductionCore
open FormalRV.QParamSpec.CorpusPrimer
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Examples.Primer
open FormalRV.Examples.Primer.ArtifactIsTheCompilation (primerQppm)
open FormalRV.Audit.CompilationApproximation_2026_09_05.StructuralNparH

def context (dim base n : Nat) : Context :=
  ⟨primerGadgets, compilerGs, resolvedGadgets, Synthesis.truncate, 64, [], dim,
    base+n, base+13*n, .lit (base+n), .lit (base+4*n), .lit (base+13*n)⟩

noncomputable def generated (dim base n : Nat) :
    Generated (context dim base n) 3 ⟨.lit 0, []⟩ (.lit 0) invocation :=
  (build (context dim base n) 3 ⟨.lit 0, []⟩ (.lit 0) invocation).get (by rfl)

theorem conditions (dim base n : Nat) (hfit : base+13*n < dim) :
    (generated dim base n).draft.conditions (env base n) := by
  qppm_reduce_conditions
  repeat' first | apply And.intro | intro
  all_goals
    first
    | rfl
    | (solve | simp [env, HLayerPacket.env, nexpr_eval, FormalRV.Symbolic.NExpr.subst,
        context, args] at * <;> omega)
    | rename_i k hk
      simp [env, HLayerPacket.env, nexpr_eval, FormalRV.Symbolic.NExpr.subst, context, args] at hk
      qppm_decide_true
      change (0+(base+(0+k))).succ ≤ base+n
      omega

theorem error_zero (dim base n : Nat) :
    ((generated dim base n).draft.bounds (env base n)).error = 0 :=
  (generated dim base n).draft.error_zero rfl (env base n)

theorem intervals (dim base n : Nat) :
    (generated dim base n).draft.lo (env base n) = base+4*n ∧
      (generated dim base n).draft.hi (env base n) = base+4*n+9*n := by
  exact ⟨rfl, rfl⟩

theorem source_inputs (dim base n F : Nat) (hfit : base+13*n < dim) :
    ScopedExactSpecTransport.Inputs targetSpec_defs F
      (Obligation.ctxOfEnv dim (env base n)) dim nparHReq none (base+n)
      (RegionComposition.pool (base+13*n) ((generated dim base n).draft.lo (env base n))
        ((generated dim base n).draft.hi (env base n)))
      ((generated dim base n).draft.bounds (env base n)).error := by
  rw [error_zero, (intervals dim base n).1, (intervals dim base n).2]
  exact NparHMechanical.inputs targetSpec_defs F dim base n hfit

theorem raw_pin (dim base n : Nat) : (generated dim base n).stage.raw = emitted :=
  Option.some.inj ((generated dim base n).stage.compilation.symm.trans pins.compilation)

theorem parsed_spec (dim base n F : Nat) (hfit : base+13*n < dim) :
    ∃ actual : BaseCom dim,
      ScopedInterpretation.denote Synthesis.truncate primerQppm.gadgets 64 [] dim
        (.lit (base+n)) (.lit (base+4*n)) (.lit (base+13*n)) (env base n) emitted = some actual ∧
      SpecErrorResolved.approxSpecTriple targetSpec targetSpec_defs F
        (Obligation.ctxOfEnv dim (env base n)) dim actual := by
  have h := (generated dim base n).exact_source primerQppm.gadgets rfl
    (env base n) (conditions dim base n hfit) targetSpec_defs F
    (Obligation.ctxOfEnv dim (env base n)) nparHReq none (.lit 1) (by
      intro S hs
      have he : S = HLayerPacket.sourceCommand dim base n :=
        Option.some.inj (hs.symm.trans (source_execution dim base n).source)
      rw [he]
      exact NparHMechanical.source_spec targetSpec_defs F dim base n (by omega))
    (source_inputs dim base n F hfit)
  rw [raw_pin] at h
  obtain ⟨_, _, actual, _, ht, hs⟩ := h
  exact ⟨actual, ht, hs⟩

theorem nonvacuous (F : Nat) :
    targetSpec.pre targetSpec_defs F (Obligation.ctxOfEnv 14 (env 0 1)) ∧
      (generated 14 0 1).draft.conditions (env 0 1) :=
  ⟨(StructuralNparH.nonvacuous F).1, conditions 14 0 1 (by omega)⟩

#verify_clean generated
#verify_clean conditions
#verify_clean error_zero
#verify_clean intervals
#verify_clean source_inputs
#verify_clean raw_pin
#verify_clean parsed_spec
#verify_clean nonvacuous

end FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedNparHAdmission
