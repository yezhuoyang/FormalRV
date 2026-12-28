import FormalRV.Compile.Artifact.ArtifactRead
import FormalRV.Compile.Passes.CodeModel
import FormalRV.Verifier.ProofGate

/-!
# Code phase declarations in the Lean readers and printer

This module checks phases on a code declaration (`docs/design/YOKED_COLD_STORAGE_PROPOSAL.md`, P1)
in the Lean readers and printer, on the test files `phased`, `unphased` and `phasedExtract`.

* A code declaration with `phase NAME every E checks [lo,hi)` rows is read by the target reader
  (`targetPhases`) and by the source `codes:` reader (`sourcePhases`), and the printer writes the
  same lines back (`roundTrips`).
* A code without phase rows reads with `phases = []` and prints unchanged.
* `phase=NAME` on an extraction has no Lean form (`ExtractSite` has no phase field, since no
  verified pass emits a standalone extraction): the target reader rejects the file.
-/

namespace FormalRV.Examples.CodePhases
open FormalRV.Compile FormalRV.QParamQEC.Syntax

def header (phaseRows : String) : String :=
  "params rounds\nwitness rounds=1\n\ncodes:\n  Rep [[3,1,1]]:\n" ++
  "    stab    Z[0]Z[1]\n    stab    Z[1]Z[2]\n    logX[0] X[0]X[1]X[2]\n    logZ[0] Z[0]\n" ++
  phaseRows ++
  "\nprogram[LogicData: 1, c: 0, ancilla: 2*rounds] (Rep[1] LogicData):\n"

def phaseRows : String :=
  "    phase inner every 1 checks [0,1)\n    phase outer every 312*rounds checks [1,2)\n"

def body (selector : String) : String :=
  "  extract LogicData[0][0]" ++ selector ++
    " rounds=rounds using ancilla[0,2*rounds) -> syndrome[0,2*rounds)\n" ++
  "  decode rounds=rounds syndrome[0,2*rounds)\n"

/-- Phase rows on the code, no selector on the extraction. -/
def phased : String := header phaseRows ++ body ""
/-- The same file without phase rows. -/
def unphased : String := header "" ++ body ""
/-- Phase rows on the code and `phase=inner` on the extraction. -/
def phasedExtract : String := header phaseRows ++ body " phase=inner"

def expected : List CodePhase :=
  [⟨"inner", .lit 1, 0, 1⟩, ⟨"outer", .mul (.lit 312) (.var "rounds"), 1, 2⟩]

/-- The declared phases of the files' code blocks, as the target reader reads them. -/
def targetPhases (text : String) : Option (List (List CodePhase)) :=
  (ArtifactRead.target text).map fun f ↦ f.codes.map (·.phases)

/-- The file's own `codes:` section: the lines after `codes:` up to the first blank line. -/
def codeSection (text : String) : List String :=
  ((text.splitOn "
").dropWhile (· != "codes:")).drop 1 |>.takeWhile (· != "")

/-- Reader, then printer, gives back exactly the file's `codes:` section. -/
def roundTrips (text : String) : Bool :=
  match ArtifactRead.target text with
  | some f => f.codes.flatMap ArtifactSurface.codeLines == codeSection text
  | none => false

/-- The source reader's `codes:` rows of the same text. -/
def sourcePhases (text : String) : Option (List (List CodePhase)) :=
  let rows := (ArtifactRead.lines text).drop 3 |>.takeWhile (fun row ↦ row.1 != 0)
  (ArtifactRead.readCodeDecls (rows.length + 1) [] rows).map fun r ↦ r.1.map (·.phases)

-- the target reader reads the phase rows, and the printer writes them back
#guard targetPhases phased == some [expected]
#guard roundTrips phased
-- the printed code lines end with exactly the two phase rows
#guard ((ArtifactRead.target phased).map fun f ↦ (f.codes.flatMap ArtifactSurface.codeLines).drop
  5) ==
  some ["    phase inner every 1 checks [0,1)", "    phase outer every 312*rounds checks [1,2)"]
-- the source `codes:` reader accepts the same rows
#guard sourcePhases phased == some [expected]
-- without phase rows: `phases = []`, and the printed text is the old one
#guard targetPhases unphased == some [[]]
#guard roundTrips unphased
#guard ((ArtifactRead.target unphased).map fun f ↦
  (f.codes.flatMap ArtifactSurface.codeLines).length) == some 5
-- fail closed: `phase=` on an extraction is rejected, with or without phase rows on the code
#guard (ArtifactRead.target phasedExtract).isNone
#guard (ArtifactRead.target (header "" ++ body " phase=inner")).isNone
-- malformed phase rows are rejected
#guard (ArtifactRead.target (header "    phase inner every 1 checks [0,1]\n" ++ body "")).isNone
#guard (ArtifactRead.target (header "    phase inner every 1 checks [0)\n" ++ body "")).isNone
#guard (ArtifactRead.target (header "    phase two words every 1 checks [0,1)\n" ++ body "")).isNone
#guard (ArtifactRead.target (header "    phase inner checks [0,1)\n" ++ body "")).isNone

open FormalRV.Compile.Passes.QecSemantics in
#verify_clean codeModel_phases_irrelevant

end FormalRV.Examples.CodePhases
