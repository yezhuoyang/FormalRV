import FormalRV.QParamSpecPPM.Capsules.CXCompilerCertificate
import FormalRV.QParamSpecPPM.Resources.ResourceUsage
import FormalRV.QParamPPM.Render

open FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpecPPM FormalRV.QParamSpecPPM.CXCompilerCertificate

def main : IO Unit := do
  let body := axisBlock (.lit 0) (.lit 0) (.lit 1)
  IO.println (String.intercalate "\n" (Render.renderBody 2 body))
  IO.println (reprStr (ResourceUsage.reserved [] [] body))
  IO.println s!"record={(mWidth body).eval [] []}"
  match ScopedCalls.inlineCallsScoped [] 64 body with
  | some (p, anc) =>
    IO.println s!"ancilla={anc.eval [] []}, exact expanded body={p == body}"
  | none => throw (IO.userError "scoped expansion refused actual CX body")
