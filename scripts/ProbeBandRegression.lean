/-  scripts/ProbeBandRegression.lean — REGRESSION + NEGATIVE CONTROL for the BAND ALGEBRA.
    ⚠ "A detector that stops firing is worse than no detector."  §B is the part that matters. -/
import FormalRV.QParamSpec.Parser
import FormalRV.QParamSpec.Core.ProgramSource
open Exercise.Parser

def files : List String :=
  [ "Exercise/programs/DJLegacy.prog", "Exercise/programs/GroverLegacy.prog",
    "Exercise/programs/LookupLegacy.prog", "Exercise/programs/MeasAdderLegacy.prog",
    "Exercise/programs/ShorLegacy.prog",
    "FormalRV/Arithmetic/Adder/transport.prog",
    "FormalRV/Arithmetic/BabbushQROM/babbushqrom.prog",
    "FormalRV/Arithmetic/ControlledModAdd/ctrlmodadd.prog",
    "FormalRV/Arithmetic/Cuccaro/cuccaro.prog",
    "FormalRV/Arithmetic/MeasuredAdder/MeasAdder.prog",
    "FormalRV/Arithmetic/MeasuredSqrtUnlookup/measuredsqrt.prog",
    "FormalRV/Arithmetic/ModAddReg/modaddreg.prog",
    "FormalRV/Arithmetic/ModExp/modexp.prog",
    "FormalRV/Arithmetic/ModMult/modmult.prog",
    "FormalRV/Arithmetic/ModularAdder/gidney_modadd.prog",
    "FormalRV/Arithmetic/ObliviousRunwayAdder/runway.prog",
    "FormalRV/Arithmetic/Phaseup/phaseup.prog",
    "FormalRV/Arithmetic/PowerProductLookup/powerproduct.prog",
    "FormalRV/Arithmetic/RippleCarryAdder/gidney.prog",
    "FormalRV/Arithmetic/UnaryLookup/unarylookup.prog",
    "FormalRV/Arithmetic/Windowed/windowed.prog",
    "FormalRV/Audit/CainXu2026/CainXu2026.prog",
    "FormalRV/Audit/Gidney2025/Gidney2025.prog",
    "FormalRV/Audit/GidneyEkera2021/GE2021.prog",
    "FormalRV/QParamSpec/Corpus/DJ/DJ.prog",
    "FormalRV/QParamSpec/Corpus/Grover/Grover.prog",
    "FormalRV/QParamSpec/Corpus/Lookup/Lookup.prog",
    "FormalRV/QParamSpec/Corpus/Primer/primer.prog",
    "FormalRV/Examples/Shor/Shor.prog",
    "FormalRV/QParamSpec/Corpus/Small/Pauli.prog",
    "FormalRV/QParamSpec/Corpus/Small/PauliSeq.prog",
    "FormalRV/QParamSpec/Corpus/Small/PauliLoop.prog",
    "FormalRV/QParamSpec/Corpus/Small/PauliCond.prog",
    "FormalRV/QParamSpec/Corpus/Small/PauliCall.prog" ]

/-- §B THE NEGATIVE CONTROL — a genuinely dead read.  `c[0]` is read by a `when` and NOTHING,
    in this unit or any callee, ever writes it.  Clause (1b) MUST still refuse this. -/
def deadRead : String :=
"gadget deadReadCtl(q: 1, c: 1):
  when c[0]:
    X q[0]
"

/-- §B2 SECOND CONTROL — an out-of-order write.  Slot 1 written before slot 0. -/
def outOfOrder : String :=
"gadget oooCtl(q: 2, c: 2):
  H q[0]
  measure q[0] -> c[1]
  H q[1]
  measure q[1] -> c[0]
"

def main : IO Unit := do
  IO.println "══ §A REGRESSION — every .prog in the tree ══"
  let mut ok := 0; let mut bad := 0
  for p in files do
    let txt ← FormalRV.ProgramSource.readText p
    match parseChecked txt with
    | .ok f => ok := ok + 1
               IO.println s!"  ACCEPTED  {p}  ({f.gadgets.length}g/{f.specs.length}s)"
    | .error e => bad := bad + 1
                  IO.println s!"  REFUSED   {p}  -- {e}"
  IO.println s!"══ {ok} accepted / {bad} refused of {files.length} ══"
  IO.println ""
  IO.println "══ §B NEGATIVE CONTROLS — these MUST be REFUSED ══"
  for (nm, src) in [("dead read c[0]", deadRead), ("out-of-order write", outOfOrder)] do
    match parseChecked src with
    | .ok _ => IO.println s!"  ⚠⚠ DETECTOR IS BLIND — {nm} was ACCEPTED"
    | .error e => IO.println s!"  ✅ refused ({nm}): {e}"
