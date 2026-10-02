/-
  FormalRV.QParamSpec.ProgramsQ — THE GADGET BLOCKS OF THE `.prog` FILES, AND WHAT THEY MUST AGREE WITH.

  ⚠ THIS MODULE USED TO ALSO CARRY THE PROGRAMS AND FIVE `*_is_the_parsed_file` THEOREMS.  Those
  are GONE, and their disappearance is the point: `FormalRV/QParamSpec/Programs.lean` now DEFINES the five
  programs by `prog_def`, so `Programs.dj` and "the parse of `DJLegacy.prog`" are ONE constant.  An
  equation between them would be `rfl` by identity and would certify nothing.
  ⇒ A theorem that becomes trivial because the two things it related were merged is a theorem to
  DELETE, not to keep as reassurance.

  WHAT IS STILL REAL, and why it is here rather than in `Programs.lean`:
  `prog_def` consumes only a file's `program` section and DISCARDS its `gadget` blocks.  So the
  gadget definitions are NOT automatically sourced from the files — a hole a negative control
  caught (editing `djOracle`'s body inside `DJLegacy.prog` moved nothing).  `prog_env` reads those
  blocks, and §2 checks each against the canonical library entry.

  ⚠ THE GADGET LIBRARIES THEMSELVES CANNOT MOVE INTO THE `.prog` FILES.  `measAdder`'s eleven
  gadgets and `lookup`'s live in `FormalRV/Shor/Program/GidneyPrograms.lean`, which is FROZEN and
  shared with the Shor / GE2021 / Gidney columns; `FormalRV/QParamSpec/Oracles.lean` holds the DJ/Grover ones.
  So for gadgets the honest arrangement is the one below — the file is checked against the library,
  not the other way round — and that asymmetry with the programs is deliberate and recorded.
-/
import FormalRV.QParamSpec.FromProg

import FormalRV.QParamSpec.GadgetLibrary

namespace FormalRV.QParamSpec.ProgramsQ

open FormalRV.Shor.Program.GateLang
open Exercise.Parser (nSeq)

/-! ## §1. THE GADGET BLOCKS, AS PARSED -/

prog_env djGadgets        from "FormalRV/Examples/DJ/DJLegacy.prog"
prog_env groverGadgets    from "FormalRV/Examples/Grover/GroverLegacy.prog"
prog_env measAdderGadgets from "FormalRV/Examples/MeasAdder/MeasAdderLegacy.prog"
prog_env lookupGadgets    from "FormalRV/Examples/Lookup/LookupLegacy.prog"
prog_env shorGadgets      from "FormalRV/Examples/Shor/ShorLegacy.prog"

/-! ## §2. ★★★ EACH FILE'S GADGETS EQUAL THE CANONICAL LIBRARY ENTRY

⚠ `doc` is excluded on purpose — the surface syntax carries no docstring, so a `.prog` can never
supply one and comparing it would make a docstring edit a build break for no reason.
Compared: `name`, `params`, and `body` up to `nSeq` (the `seq`-associativity the round-trip cannot
recover, and nothing else). -/

def gadgetsAgree (env : GadgetEnv) : Bool :=
  env.all fun d =>
    match FormalRV.QParamSpec.GadgetLibrary.fullEnv.find? (fun e => e.name == d.name) with
    | none   => false
    | some e => d.name == e.name && d.params == e.params && nSeq d.body == nSeq e.body

theorem dj_gadgets_are_the_parsed_file        : gadgetsAgree djGadgets        = true := rfl
theorem grover_gadgets_are_the_parsed_file    : gadgetsAgree groverGadgets    = true := rfl
theorem measAdder_gadgets_are_the_parsed_file : gadgetsAgree measAdderGadgets = true := rfl
theorem lookup_gadgets_are_the_parsed_file    : gadgetsAgree lookupGadgets    = true := rfl
theorem shor_gadgets_are_the_parsed_file      : gadgetsAgree shorGadgets      = true := rfl

/-- ⚠ ANTI-VACUITY: the environments are NOT empty, so `List.all` is not passing on nothing.
    These are the files' own `gadget` block counts, and they match what
    `FormalRV/QParamSpec/ParserCheck.lean` reports independently. -/
theorem parsed_gadget_counts :
    (djGadgets.length, groverGadgets.length, measAdderGadgets.length,
     lookupGadgets.length, shorGadgets.length) = (1, 3, 11, 2, 25) := rfl

end FormalRV.QParamSpec.ProgramsQ
