/-
  scripts/ProbeG25Leaves3.lean — SCRATCH PROBE #3.  COMPACT bodies for the g25_leaves packet.
-/
import FormalRV.Audit.Gidney2025.ResourceProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.Program.GateLang
open FormalRV.Audit.Gidney2025.ResourceProof
open FormalRV.QParam (elabAt)

partial def pe : GExpr → String
  | .lit n => toString n
  | .var v => v
  | .add a b => s!"({pe a}+{pe b})"
  | .sub a b => s!"({pe a}-{pe b})"
  | .mul a b => s!"({pe a}*{pe b})"
  | e => s!"‹{repr e}›"

partial def pp : GPred → String
  | .nonzero e => s!"nz({pe e})"
  | p => s!"‹{repr p}›"

partial def pc (ind : String) : Circ → String
  | .skip => ind ++ "skip"
  | .seq a b => pc ind a ++ "\n" ++ pc ind b
  | .X a => s!"{ind}X({pe a})"
  | .H a => s!"{ind}H({pe a})"
  | .CX a b => s!"{ind}CX({pe a},{pe b})"
  | .CCX a b c => s!"{ind}CCX({pe a},{pe b},{pe c})"
  | .Rz a k => s!"{ind}Rz({pe a},{pe k})"
  | .ctrl a c => s!"{ind}ctrl({pe a}):\n" ++ pc (ind ++ "  ") c
  | .measure a b => s!"{ind}measure({pe a})→c[{pe b}]"
  | .cif a c => s!"{ind}cif(c[{pe a}]):\n" ++ pc (ind ++ "  ") c
  | .ite p a b => s!"{ind}ite {pp p}:\n" ++ pc (ind ++ "  ") a ++ s!"\n{ind}else:\n" ++ pc (ind ++ "  ") b
  | .forRange v lo hi c => s!"{ind}for {pe lo} ≤ {v} < {pe hi}:\n" ++ pc (ind ++ "  ") c
  | .call nm args m => s!"{ind}call {nm}({String.intercalate ", " (args.map pe)}) @ {if m.isId then "id" else repr m |>.pretty}"
  | .embed b c => s!"{ind}embed({pe b}):\n" ++ pc (ind ++ "  ") c
  | c => s!"{ind}‹{(repr c).pretty}›"

def dumpBody (nm : String) : IO Unit := do
  match GadgetEnv.find gGadgets nm with
  | none => IO.println s!"── {nm}: NOT FOUND"
  | some d =>
      IO.println s!"── gadget {nm}({String.intercalate ", " d.params}):"
      IO.println (pc "     " d.body)

def main : IO Unit := do
  for nm in ["gidneyCompare", "gidneyForward", "gidneyForwardProp", "gidneyFirst",
             "gidneyInterior", "gidneyLast", "gidneyMeasReverse", "gidneyMeasLastRev",
             "gidneyMeasInteriorRev", "gidneyMeasFirstRev", "finalCxCascade",
             "gidneyModAddBack", "conditionalAddPNC", "prepMaskedP", "gidneyAddNoCarry",
             "lookupPP", "powerProduct", "powerProductRelease"] do
    dumpBody nm
