import FormalRV.QParamSpec.Programs
import FormalRV.Shor.Program.Gadgets

/-!
# The gadget environment the programs resolve against

This module defines `fullEnv`, the one gadget environment the five programs resolve against: the
exercise oracles of `FormalRV/QParamSpec/Oracles.lean`, the Gidney library and the vanilla-Shor
gadgets (`modMulMCP` and its tree). It contains no emitter: `FormalRV/QParamSpec/Programs.lean`
defines each program by `prog_def` as the parse of its `.prog` file, so the files, not Lean terms,
are the source.

## Why the gadget libraries stay in Lean

The gadget libraries do not move into the `.prog` files. `measAdder`'s eleven gadgets and `lookup`'s
two live in `FormalRV/Shor/Program/GidneyPrograms.lean`, which is frozen and shared with the Shor,
GE2021 and Gidney columns; Shor's twenty-five live in `FormalRV/Shor/Program/Gadgets.lean`;
`FormalRV/QParamSpec/Oracles.lean` holds the DJ and Grover ones. So programs are sourced from the
files and gadgets are checked against them (`FormalRV/QParamSpec/ProgramsQ.lean` §2).
-/

namespace FormalRV.QParamSpec.GadgetLibrary

open FormalRV.QParam.GateLang

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-- The full environment the exercises draw on: our own oracles, the Gidney library, and the
    vanilla-Shor gadgets (`modMulMCP` and its tree).  A call in a `.prog` file whose name is
    missing from the file's own `gadget` blocks is refused by `QParamSpec.ProgParser.checkFile`; a
    `gadget` block whose body disagrees with the entry here is refused by
    `FormalRV/QParamSpec/ProgramsQ.lean`.  Between them, incompleteness is caught rather than
    shipped. -/
def fullEnv : GadgetEnv :=
  FormalRV.QParamSpec.Oracles.exerciseGadgets
    ++ FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets
    ++ FormalRV.Shor.Program.Gadgets.shorGadgets

end FormalRV.QParamSpec.GadgetLibrary
