/-
  scripts/ProbeG25Back.lean — SCRATCH PROBE (agent, 2026-08-25).

  Two jobs:
   (1) render the `prepMaskedP` / `prepConst` bodies with a GPred printer that does not fall
       through to `repr` (ProbeG25Adder's `gp` does), so the `*_defines` pins below are written
       against the PARSE;
   (2) MEASURE `Circ.cost?` of the elaborated calls for the adder chain at several widths, so the
       closed forms in `ResourceProof.lean` are read off rather than guessed.
-/
import FormalRV.Audit.Gidney2025.ResourceProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.Program.GateLang
open FormalRV.Audit.Gidney2025.ResourceProof
open FormalRV.QParam (elabAt)

partial def ge : GExpr → String
  | .lit n => s!"{n}"
  | .var v => s!"\"{v}\""
  | .add a b => s!"(add {ge a} {ge b})"
  | .sub a b => s!"(sub {ge a} {ge b})"
  | .mul a b => s!"(mul {ge a} {ge b})"
  | .div a b => s!"(div {ge a} {ge b})"
  | .mod a b => s!"(mod {ge a} {ge b})"
  | .pow a b => s!"(pow {ge a} {ge b})"
  | .ifLt a b c d => s!"(ifLt {ge a} {ge b} {ge c} {ge d})"
  | e => s!"(OTHER {repr e})"

partial def gp : GPred → String
  | .nonzero e => s!"(nonzero {ge e})"
  | .testBit c n => s!"(testBit {ge c} {ge n})"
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
  | .embed o b => s!"(embed {ge o} {cc b})"
  | c => s!"(OTHERCIRC {repr c})"

def dumpBody (nm : String) : IO Unit := do
  match GadgetEnv.find gGadgets nm with
  | none => IO.println s!"── {nm}: NOT FOUND"
  | some d =>
      IO.println s!"── {nm}  params={d.params}"
      IO.println s!"   {cc d.body}"

def showCost (c : Cost) : String :=
  s!"t={c.t} toff={c.toff} cliff={c.cliff} rot={c.rot} meas={c.meas}"

def meas1 (fuel : Nat) (nm : String) (args : List Nat) : IO Unit := do
  let call := Circ.call nm (args.map (fun a => GExpr.lit a)) MapExpr.idM
  match Circ.cost? [] [] (elabAt gGadgets [] fuel [] call) with
  | none => IO.println s!"   {nm}{args} : REFUSES TO PRICE (fuel {fuel})"
  | some c => IO.println s!"   {nm}{args} : {showCost c}"

def main : IO Unit := do
  for nm in ["prepMaskedP", "prepConst", "gLoop2Step", "gUnloop2Step"] do
    dumpBody nm
  IO.println "── MEASURED (fuel 60)"
  for n in [2, 3, 4, 5, 6] do
    meas1 60 "gidneyAddNoCarry" [n, 0]
  for n in [2, 3, 4, 5] do
    meas1 60 "conditionalAddPNC" [n, 100, 5, 0]
    meas1 60 "addConstNoCarry" [n, 5, 0]
  for b in [1, 2, 3, 4] do
    meas1 60 "gidneyModAddBack" [b, 5, 0]
    meas1 60 "gidneyModAddBackRec" [b, 5, 0, 0]
  IO.println "── SWEEP: gidneyModAddBack in BOTH bits and p"
  for b in [2, 3, 4, 5, 6] do
    for pp in [1, 5, 21, 63] do
      meas1 60 "gidneyModAddBack" [b, pp, 0]
  IO.println "── SWEEP: gLoop2Step in BOTH n and (cl, md)"
  for n in [3, 4, 5, 6] do
    for cl in [2, 3] do
      meas1 60 "gLoop2Step" [n, cl, 3, 0, 0]
      meas1 60 "gUnloop2Step" [n, cl, 3, 0, 0]
  IO.println "── gLoop2Step at n = 1 and n = 2 (D=6, cl=2: trips u<4 give n=5..2; u=4 gives n=1)"
  for n in [1, 2, 3] do
    meas1 60 "gLoop2Step" [n, 2, 3, 0, 0]
  IO.println "── prepMaskedP / prepConst at p = 5 (popcount 2), 7 (3), 0 (0)"
  for p in [0, 5, 7] do
    meas1 60 "prepMaskedP" [4, p, 40]
    meas1 60 "prepConst" [4, p]
