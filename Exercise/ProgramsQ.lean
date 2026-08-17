/-
  Exercise.ProgramsQ — THE GADGET BLOCKS OF THE `.qprog` FILES, AND WHAT THEY MUST AGREE WITH.

  ⚠ THIS MODULE USED TO ALSO CARRY THE PROGRAMS AND FIVE `*_is_the_parsed_file` THEOREMS.  Those
  are GONE, and their disappearance is the point: `Exercise/Programs.lean` now DEFINES the five
  programs by `qprog_def`, so `Programs.dj` and "the parse of `DJ.qprog`" are ONE constant.  An
  equation between them would be `rfl` by identity and would certify nothing.
  ⇒ A theorem that becomes trivial because the two things it related were merged is a theorem to
  DELETE, not to keep as reassurance.

  WHAT IS STILL REAL, and why it is here rather than in `Programs.lean`:
  `qprog_def` consumes only a file's `program` section and DISCARDS its `gadget` blocks.  So the
  gadget definitions are NOT automatically sourced from the files — a hole a negative control
  caught (editing `djOracle`'s body inside `DJ.qprog` moved nothing).  `qprog_env` reads those
  blocks, and §2 checks each against the canonical library entry.

  ⚠ THE GADGET LIBRARIES THEMSELVES CANNOT MOVE INTO THE `.qprog` FILES.  `measAdder`'s eleven
  gadgets and `lookup`'s live in `FormalRV/Shor/Program/GidneyPrograms.lean`, which is FROZEN and
  shared with the Shor / GE2021 / Gidney columns; `Exercise/Oracles.lean` holds the DJ/Grover ones.
  So for gadgets the honest arrangement is the one below — the file is checked against the library,
  not the other way round — and that asymmetry with the programs is deliberate and recorded.
-/
import Exercise.FromQProg
import Exercise.Core.Programs2
import Exercise.Emit

namespace Exercise.ProgramsQ

open FormalRV.Shor.Program.GateLang
open Exercise.Core.Programs2 (nSeq)

/-! ## §1. THE GADGET BLOCKS, AS PARSED -/

qprog_env djGadgets        from "programs/DJ.qprog"
qprog_env groverGadgets    from "programs/Grover.qprog"
qprog_env measAdderGadgets from "programs/MeasAdder.qprog"
qprog_env lookupGadgets    from "programs/Lookup.qprog"
qprog_env shorGadgets      from "programs/Shor.qprog"

/-! ## §2. ★★★ EACH FILE'S GADGETS EQUAL THE CANONICAL LIBRARY ENTRY

⚠ `doc` is excluded on purpose — the surface syntax carries no docstring, so a `.qprog` can never
supply one and comparing it would make a docstring edit a build break for no reason.
Compared: `name`, `params`, and `body` up to `nSeq` (the `seq`-associativity the round-trip cannot
recover, and nothing else). -/

def gadgetsAgree (env : GadgetEnv) : Bool :=
  env.all fun d =>
    match Exercise.Emit.fullEnv.find? (fun e => e.name == d.name) with
    | none   => false
    | some e => d.name == e.name && d.params == e.params && nSeq d.body == nSeq e.body

theorem dj_gadgets_are_the_parsed_file        : gadgetsAgree djGadgets        = true := rfl
theorem grover_gadgets_are_the_parsed_file    : gadgetsAgree groverGadgets    = true := rfl
theorem measAdder_gadgets_are_the_parsed_file : gadgetsAgree measAdderGadgets = true := rfl
theorem lookup_gadgets_are_the_parsed_file    : gadgetsAgree lookupGadgets    = true := rfl
theorem shor_gadgets_are_the_parsed_file      : gadgetsAgree shorGadgets      = true := rfl

/-- ⚠ ANTI-VACUITY: the environments are NOT empty, so `List.all` is not passing on nothing.
    These are the files' own `gadget` block counts, and they match what
    `Exercise/ParserCheck.lean` reports independently. -/
theorem parsed_gadget_counts :
    (djGadgets.length, groverGadgets.length, measAdderGadgets.length,
     lookupGadgets.length, shorGadgets.length) = (1, 3, 11, 2, 25) := rfl

end Exercise.ProgramsQ
