import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.GidneyPrograms (arrs)
open FormalRV.Shor.Program.GE2021Paper (fullEnvG)
open FormalRV.Shor.Program.GE2021IdealQFT
open FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics (idealEnvLive)

def envB : VarEnv := [("w",5),("wMul",3),("numWin",3)] ++ fullEnvG

def show1 (tag : String) (e : VarEnv) (f : Nat) : IO Unit := do
  let c := Circ.instantiate idealEnvLive arrs f e ge2021IdealQFTFullShor
  let cs : String :=
    match c.cost? e arrs with
    | none => "none"
    | some r => s!"toff={r.toff} cliff={r.cliff}"
  IO.println s!"  {tag} fuel {f}: hasCall={c.hasCall}  cost?: {cs}"

#eval do
  IO.println "-- SHIPPED idealEnvG (= fullEnvG, wMul=1) : PhysInstance.lean:187/194/240/258 pins --"
  show1 "A" idealEnvG 36
  show1 "A" idealEnvG 37
  show1 "A" idealEnvG 38
  IO.println "-- PROPOSED env (wMul=3, numWin=3) : the SAME statements --"
  show1 "B" envB 36
  show1 "B" envB 37
  show1 "B" envB 38
  show1 "B" envB 48
  show1 "B" envB 49
