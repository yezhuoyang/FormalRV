/-
  FormalRV.QParamSpec.GadgetLibrary — THE ONE GADGET ENVIRONMENT THE FIVE PROGRAMS RESOLVE AGAINST.

  ⚠⚠ THIS MODULE USED TO BE `FormalRV.QParamSpec.Emit`, AND IT USED TO WRITE THE PROGRAM FILES.  Its `#eval`
  regenerated `Exercise/programs/*.qprog` FROM the Lean terms, which made the Lean term the source
  of truth and the file an artefact of it — the dependency ran BACKWARDS.  `FormalRV/QParamSpec/Programs.lean`
  now DEFINES each program by `prog_def`, i.e. AS the parse of its `.prog` file, so an emitter that
  overwrites those files would silently destroy the source.  The emitter is DELETED, not disabled.

  What survives is the part that was never about emitting: the environment.

  ⚠ THE GADGET LIBRARIES CANNOT MOVE INTO THE `.prog` FILES, and that asymmetry with the programs
  is deliberate.  `measAdder`'s eleven gadgets and `lookup`'s two live in
  `FormalRV/Shor/Program/GidneyPrograms.lean`, which is FROZEN and shared with the Shor / GE2021 /
  Gidney columns; Shor's twenty-five live in `FormalRV/Shor/Program/Gadgets.lean`;
  `FormalRV/QParamSpec/Oracles.lean` holds the DJ/Grover ones.  So programs are SOURCED FROM the files and
  gadgets are CHECKED AGAINST them (`FormalRV/QParamSpec/ProgramsQ.lean` §2).
-/
import FormalRV.QParamSpec.Programs
import FormalRV.Shor.Program.Gadgets

namespace FormalRV.QParamSpec.GadgetLibrary

open FormalRV.Shor.Program.GateLang

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-- The full environment the exercises draw on: our own oracles, the Gidney library, and the
    vanilla-Shor gadgets (`modMulMCP` and its tree).  A call in a `.prog` file whose name is
    missing from the file's own `gadget` blocks is refused by `Exercise.Parser.checkFile`; a
    `gadget` block whose BODY disagrees with the entry here is refused by
    `FormalRV/QParamSpec/ProgramsQ.lean`.  Between them, incompleteness is caught rather than shipped. -/
def fullEnv : GadgetEnv :=
  FormalRV.QParamSpec.Oracles.exerciseGadgets
    ++ FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets
    ++ FormalRV.Shor.Program.Gadgets.shorGadgets

end FormalRV.QParamSpec.GadgetLibrary
