import FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedConstPrepCorpus

/-! Actual saved-gadget conclusions for four Shor artifacts. Each certificate is assembled
by the same frontend and saved-file endpoint. These quantum compilation theorems can feed
exact or approximate source-spec transport; they do not assert the enclosing Shor algorithm. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedConstPrepCorrect

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.ProductionFrontend
open GeneratedConstPrepCorpus

noncomputable def Correct (dim D : Nat) (env : VarEnv) (src : Circ) (saved : QParamPPMAST) :
    Prop :=
  ∃ S actual : BaseCom dim,
    PendingCompiler.SourceAt [] 3 [] dim env 0 src S ∧
    ScopedInterpretation.denote Synthesis.truncate [] 64 [] dim (.lit D) (.lit D) (.lit D)
      env saved = some actual ∧
    ∃ J : DensityMat dim → DensityMat dim,
      Junk.ApproxLowersUpToJunkOn (RegionComposition.pool D D D) actual S J 0

theorem cain (dim D base n cst : Nat) (hdata : base+n ≤ D) (hfit : D < dim) :
    Correct dim D (cainEnv base n cst) cain_source.body cain_target.body := by
  let g := cainGenerated dim D
  have hlo : g.draft.lo (cainEnv base n cst) = D := rfl
  have hhi : g.draft.hi (cainEnv base n cst) = D := by
    change D + 0 * (n-0) = D
    simp
  simpa only [hlo, hhi, g.draft.error_zero rfl] using
    g.correct_artifact [] [] cain_target.body rfl (cain_artifact dim D)
      (cainEnv base n cst) (cain_conditions dim D base n cst hdata hfit)

theorem ekera (dim D base n cst : Nat) (hdata : base+n ≤ D) (hfit : D < dim) :
    Correct dim D (cainEnv base n cst) ekera_source.body ekera_target.body := by
  rw [shared_ekera_body, shared_ekera_target]
  exact cain dim D base n cst hdata hfit

theorem gidney (dim D n cst : Nat) (hdata : 3*n ≤ D) (hfit : D < dim) :
    Correct dim D (gidneyEnv n cst) gidney_source.body gidney_target.body := by
  let g := gidneyGenerated dim D
  have hlo : g.draft.lo (gidneyEnv n cst) = D := rfl
  have hhi : g.draft.hi (gidneyEnv n cst) = D := by
    change D + 0 * (n-0) = D
    simp
  simpa only [hlo, hhi, g.draft.error_zero rfl] using
    g.correct_artifact [] [] gidney_target.body rfl (gidney_artifact dim D)
      (gidneyEnv n cst) (gidney_conditions dim D n cst hdata hfit)

theorem shor (dim D base n cst : Nat) (hdata : base+2*n+1 ≤ D) (hfit : D < dim) :
    Correct dim D (shorEnv base n cst) shor_source.body shor_target.body := by
  let g := shorGenerated dim D
  have hlo : g.draft.lo (shorEnv base n cst) = D := rfl
  have hhi : g.draft.hi (shorEnv base n cst) = D := by
    change D + 0 * (n-0) = D
    simp
  simpa only [hlo, hhi, g.draft.error_zero rfl] using
    g.correct_artifact [] [] shor_target.body rfl (shor_artifact dim D)
      (shorEnv base n cst) (shor_conditions dim D base n cst hdata hfit)

/-- Mask 5 at width 3 executes both arms of the parametric branch. -/
theorem nonvacuous :
    Correct 5 4 (cainEnv 1 3 5) cain_source.body cain_target.body ∧
    Correct 5 4 (cainEnv 1 3 5) ekera_source.body ekera_target.body ∧
    Correct 10 9 (gidneyEnv 3 5) gidney_source.body gidney_target.body ∧
    Correct 9 8 (shorEnv 1 3 5) shor_source.body shor_target.body :=
  ⟨cain 5 4 1 3 5 (by omega) (by omega), ekera 5 4 1 3 5 (by omega) (by omega),
    gidney 10 9 3 5 (by omega) (by omega), shor 9 8 1 3 5 (by omega) (by omega)⟩

#verify_clean cain
#verify_clean ekera
#verify_clean gidney
#verify_clean shor
#verify_clean nonvacuous

end FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedConstPrepCorrect
