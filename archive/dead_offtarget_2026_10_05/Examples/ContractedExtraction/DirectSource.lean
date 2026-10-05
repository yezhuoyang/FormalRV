import FormalRV.Compile.Extraction.ContractedExtraction
namespace FormalRV.Examples.ContractedExtraction
def source : FormalRV.QParamQEC.Syntax.File :=
{ params := ["r"], witness := [("r", 2)], codes := [{ name := "Steane", n := 7, k := 1, d := 3, stabs := [(.uniform .x [3, 4, 5, 6]), (.uniform .x [1, 2, 5, 6]), (.uniform .x [0, 2, 4, 6]), (.uniform .z [3, 4, 5, 6]), (.uniform .z [1, 2, 5, 6]), (.uniform .z [0, 2, 4, 6])], logX := [(.uniform .x [0, 1, 2])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [], gadgets := [], progFormals := [(.fam "Steane" (.lit 1) "LogicData")], progQ := (some (.lit 1)), progC := (some (.lit 0)), progAnc := (some (.mul (.var "r") (.lit 8))), body := (.seq (.stmt (.extract (.var "r") (some { eblk := { fam := "LogicData", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.mul (.var "r") (.lit 7)) }, eblocks := 1, eanc := (some { lo := (.lit 0), hi := (.mul (.var "r") (.lit 8)) }), eparents := (some [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) }))) (.stmt (.decode (.var "r") (some (.cSyn, { lo := (.lit 0), hi := (.mul (.var "r") (.lit 7)) }))))), ftotals := { tBits := (.mul (.var "r") (.lit 7)), tAnc := (.mul (.var "r") (.lit 8)), tQubits := (.lit 1) } }
def profile : FormalRV.Compile.ContractedExtraction.Contract :=
  { name := "illustrative-steane-contract", code := { name := "Steane", n := 7, k := 1, d := 3, stabs := [(.uniform .x [3, 4, 5, 6]), (.uniform .x [1, 2, 5, 6]), (.uniform .x [0, 2, 4, 6]), (.uniform .z [3, 4, 5, 6]), (.uniform .z [1, 2, 5, 6]), (.uniform .z [0, 2, 4, 6])], logX := [(.uniform .x [0, 1, 2])], logZ := [(.uniform .z [0, 1, 2])] }
    minimumRounds := 2, ancillasPerRound := 8
    recordsPerRound := 7, minimumRoundNs := 100
    services := {gates := 3, factories := 1, decoders := 2, classicalBitsPerUs := 4, routingQubitsPerUs := 5, ancillaQubitsPerUs := 6} }
end FormalRV.Examples.ContractedExtraction
