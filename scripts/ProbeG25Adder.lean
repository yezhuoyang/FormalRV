/-
  scripts/ProbeG25Adder.lean — SCRATCH PROBE (agent, 2026-08-25).

  Compact render of the adder-chain gadget bodies off `70_Gidney2025.prog`, so the `rfl` pins in
  `ResourceProof.lean` are written against the PARSE and not against a guess.
-/
import FormalRV.Audit.Gidney2025.ResourceProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.Program.GateLang
open FormalRV.Audit.Gidney2025.ResourceProof

partial def ge : GExpr → String
  | .lit n => s!"{n}"
  | .var v => s!"\"{v}\""
  | .add a b => s!"(add {ge a} {ge b})"
  | .sub a b => s!"(sub {ge a} {ge b})"
  | .mul a b => s!"(mul {ge a} {ge b})"
  | .div a b => s!"(div {ge a} {ge b})"
  | .mod a b => s!"(mod {ge a} {ge b})"
  | .pow a b => s!"(pow {ge a} {ge b})"
  | e => s!"(OTHER {repr e})"

partial def gp : GPred → String
  | .nonzero e => s!"(nonzero {ge e})"
  | p => s!"(PRED {repr p})"

partial def cc : Circ → String
  | .skip => "skip"
  | .seq a b => s!"(seq {cc a} {cc b})"
  | .X a => s!"(X {ge a})"
  | .H a => s!"(H {ge a})"
  | .CX a b => s!"(CX {ge a} {ge b})"
  | .CCX a b c => s!"(CCX {ge a} {ge b} {ge c})"
  | .Rz a b => s!"(Rz {ge a} {ge b})"
  | .ctrl a c => s!"(ctrl {ge a} {cc c})"
  | .measure a b => s!"(measure {ge a} {ge b})"
  | .cif a c => s!"(cif {ge a} {cc c})"
  | .ite p a b => s!"(ite {gp p} {cc a} {cc b})"
  | .forRange v lo hi c => s!"(forRange \"{v}\" {ge lo} {ge hi} {cc c})"
  | .call nm args _ => s!"(call \"{nm}\" [{String.intercalate ", " (args.map ge)}] id)"
  | c => s!"(OTHERCIRC {repr c})"

def dumpBody (nm : String) : IO Unit := do
  match GadgetEnv.find gGadgets nm with
  | none => IO.println s!"── {nm}: NOT FOUND"
  | some d =>
      IO.println s!"── {nm}  params={d.params}"
      IO.println s!"   {cc d.body}"

def main : IO Unit := do
  for nm in ["gidneyFirst", "gidneyInterior", "gidneyLast", "finalCxCascade",
             "gidneyForwardProp", "gidneyForward",
             "gidneyMeasLastRev", "gidneyMeasInteriorRev", "gidneyMeasFirstRev",
             "gidneyMeasReverse", "gidneyAddNoCarry", "gidneyAddMeasured",
             "gidneyCompare", "gidneyModAddBack", "gidneyModAddBackRec",
             "conditionalAddPNC", "prepMaskedP",
             "prepConst", "addConstNoCarry", "addConstMeasured", "gidneyModAddSub",
             "gGradientPrep", "gQftStage", "gQftMeasure", "powerProduct",
             "powerProductRelease", "lookupPP", "maskedPhaseFlips",
             "gLoop2Step", "gUnloop2Step"] do
    dumpBody nm
