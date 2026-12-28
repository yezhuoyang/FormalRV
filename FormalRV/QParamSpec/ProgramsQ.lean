import FormalRV.QParamSpec.FromProg

import FormalRV.QParamSpec.GadgetLibrary

/-!
# Gadget blocks of the exercise `.prog` files

This module checks the gadget blocks of the five exercise `.prog` files, which `prog_def` does not
read, against the canonical gadget library: `dj_gadgets_are_the_parsed_file` and its siblings show
that each file's parsed gadgets agree with the library entries (`gadgetsAgree`), and
`parsed_gadget_counts` pins how many each file declares.
-/

namespace FormalRV.QParamSpec.ProgramsQ

open FormalRV.QParam.GateLang
open FormalRV.QParamSpec.ProgParser (nSeq)

/-! ## §1. The gadget blocks, as parsed -/

prog_env djGadgets        from "FormalRV/Examples/DJ/DJLegacy.prog"
prog_env groverGadgets    from "FormalRV/Examples/Grover/GroverLegacy.prog"
prog_env measAdderGadgets from "FormalRV/Examples/MeasAdder/MeasAdderLegacy.prog"
prog_env lookupGadgets    from "FormalRV/Examples/Lookup/LookupLegacy.prog"
prog_env shorGadgets      from "FormalRV/Examples/Shor/ShorLegacy.prog"

/-! ## §2. Each file's gadgets equal the canonical library entry

`doc` is excluded on purpose — the surface syntax carries no docstring, so a `.prog` can never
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

/-- Anti-vacuity: the environments are not empty, so `List.all` is not passing on nothing.
    These are the files' own `gadget` block counts, and they match what
    `FormalRV/QParamSpec/ParserCheck.lean` reports independently. -/
theorem parsed_gadget_counts :
    (djGadgets.length, groverGadgets.length, measAdderGadgets.length,
     lookupGadgets.length, shorGadgets.length) = (1, 3, 11, 2, 25) := rfl

end FormalRV.QParamSpec.ProgramsQ
