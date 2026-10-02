import FormalRV.QParamPPM.ToCirc

/-! Varying nested loops reserve records using a proved bound on the whole trip.
These regressions run the actual allocator; they do not duplicate its interpretation. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.RecordAllocationRegression

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc

private def inverseDepth : QParamPPMAST :=
  .forRange "j" (.lit 0) (.div (.lit 1) (.var "i")) (.prepMagic .yState (.lit 0))

private def program : QParamPPMAST :=
  .app (.forRange "i" (.lit 0) (.lit 2) inverseDepth) (.prepMagic .yState (.lit 1))

/-- Natural division by zero must not make the ceiling zero: iteration `i=1` uses a slot. -/
theorem inverse_depth_pitch :
    (recordPitch "i" (.lit 2) (mWidth inverseDepth)).eval [] [] = 1 := by decide

/-- The outer two-trip loop reserves two slots before the following preparation.
The old binder-dependent next cursor evaluated the free `i` as zero and reused slot zero. -/
theorem final_cursor :
    (allocCircAt (.lit 10) (.lit 20) (.lit 30) (.lit 0) (.lit 0) [] program).map
      (fun result => result.2.1.eval [] []) = some 3 := by decide

theorem nested_width_closed : (mWidth program).freeVars [] = [] := by decide

/-- The unavailable maximum of an arbitrary input array is a refusal, not a fabricated bound. -/
theorem dependent_array_refused :
    toCircFresh (.lit 10) (.lit 20) (.lit 30)
      (.forRange "i" (.lit 0) (.lit 2)
        (.forRange "j" (.lit 0) (.idx "T" (.var "i"))
          (.prepMagic .yState (.lit 0)))) = none := by decide

#verify_clean inverse_depth_pitch
#verify_clean final_cursor
#verify_clean nested_width_closed
#verify_clean dependent_array_refused

end FormalRV.QParamSpecPPM.RecordAllocationRegression
