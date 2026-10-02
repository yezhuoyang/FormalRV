import FormalRV.QParamPPM.ScopedCalls
import FormalRV.Audit.CompilationApproximation_2026_09_05.LoopOrdinal

set_option autoImplicit false
set_option maxRecDepth 8192

namespace FormalRV.Audit.ScopedCalls

open FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc FormalRV.QParamPPM.ScopedCalls
open FormalRV.Shor.Program.GateLang FormalRV.PPM.Prog
open FormalRV.Audit.LoopOrdinal (preparedSites)

def localQuarter : QParamPPMAST :=
  rotToPPM (.lit 0) ⟨false, .lit 2, [⟨.lit 0, .z, .q⟩]⟩

def g : PPMGadget := ⟨"g", [], localQuarter⟩

def repeated : QParamPPMAST :=
  .app localQuarter (.app (.call "g" [] MapExpr.idM) localQuarter)

theorem legacy_call_aliases : preparedSites [] (inlineCalls [g] 64 repeated) = [0, 0, 0] :=
  by decide

theorem call_scopes_are_fresh :
    (inlineCallsScoped [g] 64 repeated).map (fun r => preparedSites [] r.1) =
      some [0, 1, 2] := by decide

theorem repeated_scopes_need_three :
    (inlineCallsScoped [g] 64 repeated).map Prod.snd = some (.lit 3) := by decide

def callLoop : QParamPPMAST :=
  .app (.forRange "i" (.lit 1) (.lit 3) (.call "g" [] MapExpr.idM))
    (.call "g" [] MapExpr.idM)

theorem nonzero_loop_call_scopes :
    (inlineCallsScoped [g] 64 callLoop).map (fun r => preparedSites [] r.1) =
      some [0, 1, 2] := by decide

def callerRead : QParamPPMAST :=
  .app (.call "g" [] MapExpr.idM) (.measP [⟨.lit 0, .z, .anc⟩] ⟨.lit 7, .m⟩)

theorem reject_escaping_callee_ancilla : inlineCallsScoped [g] 64 callerRead = none := by decide

theorem reject_missing_arity :
    inlineCallsScoped [g] 64 (.call "g" [.lit 1] MapExpr.idM) = none := by decide

theorem reject_missing_callee :
    inlineCallsScoped [g] 64 (.call "other" [] MapExpr.idM) = none := by decide

theorem reject_unprepared_ancilla :
    inlineCallsScoped [] 64 (.measP [⟨.lit 0, .z, .anc⟩] ⟨.lit 0, .m⟩) = none := by decide

theorem reject_captured_lower_bound :
    inlineCallsScoped [g] 64 (.forRange "i" (.var "i") (.lit 3)
      (.call "g" [] MapExpr.idM)) = none := by decide

def varyingG : PPMGadget := ⟨"varying", ["n"],
  .forRange "j" (.lit 0) (.var "n") localQuarter⟩

theorem reject_varying_loop_pitch :
    inlineCallsScoped [varyingG] 64 (.forRange "i" (.lit 0) (.lit 3)
      (.call "varying" [.var "i"] MapExpr.idM)) = none := by decide

def symbolicLibrary : PPMGadgetEnv :=
  [⟨"symbolic", [], .rot ⟨false, .var "depth", [⟨.lit 0, .z, .q⟩]⟩⟩]

theorem reject_reached_symbolic_rotation :
    inlineCallsScoped symbolicLibrary 64 (.call "symbolic" [] MapExpr.idM) = none := by decide

theorem unused_symbolic_library_is_not_executed :
    inlineCallsScoped symbolicLibrary 64 localQuarter = inlineCallsScoped [] 64 localQuarter := by decide

#verify_clean legacy_call_aliases
#verify_clean call_scopes_are_fresh
#verify_clean nonzero_loop_call_scopes
#verify_clean reject_escaping_callee_ancilla
#verify_clean reject_captured_lower_bound
#verify_clean reject_varying_loop_pitch
#verify_clean reject_reached_symbolic_rotation
#verify_clean unused_symbolic_library_is_not_executed

end FormalRV.Audit.ScopedCalls
