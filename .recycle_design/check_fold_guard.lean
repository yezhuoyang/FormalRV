import FormalRV.Shor.Program.GE2021Paper
open FormalRV.Shor.Program.GateLang
namespace FoldGuardCheck
open FormalRV.Shor.Program.GE2021Paper (fullEnvG)
private def rep (name : String) (ok : Bool) : Bool :=
  if ok then true else dbg_trace s!"FAIL {name}"; false
private def envOf (k : String) : Nat := ((fullEnvG.find? (fun p => p.1 == k)).map (·.2)).getD 0

#guard
  let pieceCount := (envOf "bits" + envOf "gSep" - 1) / envOf "gSep"
  let regWidth   := pieceCount * (2 * envOf "pieceLen" + 1)
  let ancNeed    := 2 * (pieceCount - 1)
  rep s!"env: the runway fold's ancillas fit above each accumulator (regWidth={regWidth}, need={ancNeed})"
    (envOf "pBase" + regWidth + ancNeed ≤ envOf "wBase"
      ∧ envOf "wBase" + regWidth + ancNeed ≤ envOf "addrZone")
end FoldGuardCheck
