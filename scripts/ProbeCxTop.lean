import FormalRV.Audit.CainXu2026.Semantic.Composition.ProgramProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Audit.CainXu2026.ProgramProof
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)

def dumpDef (nm : String) : IO Unit :=
  match cxDefs.find? (fun p => p.1 == nm) with
  | none => IO.println s!"── define {nm}: NOT FOUND"
  | some d => IO.println s!"── define {nm} params={d.2.params}\n     body={repr d.2.body}"

def main : IO Unit := do
  IO.println "════════ cxTopReq.resource"
  for (k, e) in cxTopReq.resource do
    IO.println s!"── key {repr k}\n     {repr e}"
  IO.println "════════ defines"
  for nm in [ "toffCosetPrep", "toffLaChain", "toffLookupAdd", "toffQROM", "toffRunwayQ",
              "toffPhaseup", "toffPP", "halfLo", "halfHi", "pieceCount", "ceilDiv",
              "cliffCosetPrep", "cliffLaChain", "cliffLookupAdd", "cliffQROM", "cliffRunwayQ",
              "cliffUnlookup", "cliffPP", "cliffPPRelease", "czUnlookup", "czMasked",
              "measLaChain", "measLookupAdd", "measQROM", "measUnlookup", "measPPRelease",
              "regWidth", "ladderLen", "tIdealRead", "rotIdealRead", "cliffIdealRead",
              "ipToff", "ipCliffD", "wgt", "popCount", "bit" ] do
    dumpDef nm
