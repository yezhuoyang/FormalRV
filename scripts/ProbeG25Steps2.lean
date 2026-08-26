/-
  scripts/ProbeG25Steps2.lean — SCRATCH PROBE #2 for the g25_steps packet.
-/
import FormalRV.Audit.Gidney2025.ResourceProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.Program.GateLang
open FormalRV.Audit.Gidney2025.ResourceProof
open FormalRV.QParam (elabAt)

def costOf (nm : String) (args : List GExpr) (env : VarEnv) (fuel : Nat := 60) : String :=
  match Circ.cost? env [] (elabAt gGadgets [] fuel env (Circ.call nm args MapExpr.idM)) with
  | none => "NONE"
  | some c => s!"t={c.t} toff={c.toff} cliff={c.cliff} rot={c.rot} meas={c.meas}"

def popc (n a : Nat) : Nat := (List.range n).foldl (fun acc i => acc + (a >>> i) % 2) 0
def toffLk (a : Nat) : Nat := 2^a - a - 1
def cliffPPTotal (k : Nat) : Nat := 3*(2^k - k - 1) + 2*k + 2
def cliffAddConstNC (W d : Nat) : Nat := 2*popc W d + 12*W - 13
def cliffCondAdd (W p : Nat) : Nat := 2*popc W p + 12*W - 13
def cliffL2Step (n cl md : Nat) : Nat :=
  cliffAddConstNC (n+1) (2^(n+1) - md*2^(n-cl)) + cliffCondAdd n (md*2^(n-cl))
def cliffU2Step (n cl md : Nat) : Nat :=
  cliffCondAdd n (2^n - md*2^(n-cl)) + cliffAddConstNC (n+1) (md*2^(n-cl))

def main : IO Unit := do
  IO.println "-- gLoop2Step(n, cl, modulus, dlogBase=0, cb=0) --"
  for (n, cl, md) in [(3,2,3),(4,2,3),(4,3,5),(5,3,5)] do
    IO.println s!"  n={n} cl={cl} md={md}: {costOf "gLoop2Step" [.lit n, .lit cl, .lit md, .lit 0, .lit 0] []}   DECLARED cliff={cliffL2Step n cl md}  toff={2*n-1} t={14*n-7} meas={2*n-1}"
  IO.println "-- gUnloop2Step --"
  for (n, cl, md) in [(3,2,3),(4,2,3),(4,3,5),(5,3,5)] do
    IO.println s!"  n={n} cl={cl} md={md}: {costOf "gUnloop2Step" [.lit n, .lit cl, .lit md, .lit 0, .lit 0] []}   DECLARED cliff={cliffU2Step n cl md}  toff={2*n-1} t={14*n-7} meas={2*n-1}"
  IO.println "-- powerProduct / powerProductRelease / lookupPP --"
  for k in [1,2,3] do
    IO.println s!"  powerProduct k={k}: {costOf "powerProduct" [.lit k, .lit 0, .lit 100] []}"
    IO.println s!"  powerProductRelease k={k}: {costOf "powerProductRelease" [.lit k, .lit 0, .lit 100, .lit 0] []}   cliffPPTotal={cliffPPTotal k} toffLk={toffLk k}"
  IO.println "-- gidneyModAddSub / gidneyModAddBackRec / gidneyCompare --"
  for b in [2,3,4] do
    IO.println s!"  gidneyModAddSub bits={b}: {costOf "gidneyModAddSub" [.lit b, .lit 0] []}"
    IO.println s!"  gidneyModAddBackRec bits={b} p=5: {costOf "gidneyModAddBackRec" [.lit b, .lit 5, .lit 50, .lit 0] []}   cliffBack={2*popc (b+1) 5 + 12*b + 2}"
    IO.println s!"  gidneyCompare n={b}: {costOf "gidneyCompare" [.lit b, .lit 0] []}   cliffCmp={11*b-3}"
