import FormalRV.QParamSys.FromSys

/-!
Read back six compiler-generated examples and three physical system demonstrations. The
round-trip commands compare the executable text, including gadget signatures and bodies;
the bindings below also pin selected parser fields and retained program structure.

These are parser and representation checks. They do not establish quantum correctness,
fault tolerance, or satisfaction of the examples' machine and schedule specifications.
Run this module directly after regenerating its external `.sysprog` inputs: ordinary Lake
incremental dependency tracking does not by itself detect changes to those text files.
-/

namespace FormalRV.Examples.SystemDemos.Proof

open FormalRV.System.SysProg FormalRV.QParamSys FormalRV.QParamSys.Parser

set_option maxRecDepth 1000000

-- Compare the emitted executable lines and the re-parsed instruction, call, and gadget data.
#sys_roundtrip "FormalRV/Examples/Primer/primer.sysprog"
#sys_roundtrip "FormalRV/Examples/DJ/DJ.sysprog"
#sys_roundtrip "FormalRV/Examples/Grover/Grover.sysprog"
#sys_roundtrip "FormalRV/Examples/MeasAdder/MeasAdder.sysprog"
#sys_roundtrip "FormalRV/Examples/DJ/DJLegacy.sysprog"
#sys_roundtrip "FormalRV/Examples/MeasAdder/MeasAdderLegacy.sysprog"
#sys_roundtrip "FormalRV/Examples/SystemDemos/PhysExtraction_d3.sysprog"
#sys_roundtrip "FormalRV/Examples/SystemDemos/ParallelExtraction_d3.sysprog"
#sys_roundtrip "FormalRV/Examples/SystemDemos/ParallelMagic_d3.sysprog"

sys_def primerSys   from "FormalRV/Examples/Primer/primer.sysprog"
sys_def djSys       from "FormalRV/Examples/DJ/DJ.sysprog"
sys_def groverSys   from "FormalRV/Examples/Grover/Grover.sysprog"
sys_def measAddSys  from "FormalRV/Examples/MeasAdder/MeasAdder.sysprog"
sys_def exDjSys     from "FormalRV/Examples/DJ/DJLegacy.sysprog"
sys_def exMeasSys   from "FormalRV/Examples/MeasAdder/MeasAdderLegacy.sysprog"
sys_def physSys    from "FormalRV/Examples/SystemDemos/PhysExtraction_d3.sysprog"
sys_def parSys     from "FormalRV/Examples/SystemDemos/ParallelExtraction_d3.sysprog"
sys_def magSys     from "FormalRV/Examples/SystemDemos/ParallelMagic_d3.sysprog"

-- Preserve the machine values actually stated in the generated headers. Times are nanoseconds.
#guard djSys.header.d == some 3
#guard djSys.header.react == some 10000
#guard djSys.header.factories == some 1
#guard groverSys.header.d == some 3
#guard measAddSys.header.d == some 3
#guard exDjSys.header.d == some 3
#guard djSys.header.holds.length == 8
#guard (djSys.header.holds.find? (fun p => p.1 == "measure")).map Prod.snd == some 550
#guard (djSys.header.holds.find? (fun p => p.1 == "decode_syndrome")).map Prod.snd == some 10000
#guard (djSys.header.holds.find? (fun p => p.1 == "gate1q")).map Prod.snd == some 25

-- Parameter declarations survive even when the source supplies no witness.
-- The parser's zero default is a behavior pin, not permission to certify an unspecified point.
#guard djSys.params == ["theta", "phaseNum", "phaseDen", "n", "a"]
#guard djSys.witness == []
#guard djSys.env "n" == 0
#guard djSys.env "a" == 0
#guard djSys.env "notAParameter" == 0
#guard groverSys.params == ["n", "k", "s", "anc", "rec"]
#guard primerSys.params == ["theta", "phaseNum", "phaseDen"]
#guard primerSys.witness == []

-- Gadget declarations and extraction formals remain explicit.
#guard djSys.gadgets.length == 14
#guard exDjSys.gadgets.length == 3
#guard measAddSys.gadgets.length == 14
#guard primerSys.gadgets.length == 14
#guard (djSys.gadgets.map SysGadget.name).take 2 == ["surfaceRound", "surfaceRoundLogicalAncilla"]
#guard (djSys.gadgets.find? (fun g => g.name == "surfaceRound")).map
         (fun g => g.formals) == some ["dbase", "abase", "cbase"]

-- Calls and loops stay in the syntax rather than being expanded at a witness point.
#guard Parser.countCallsOf djSys.body == 29
#guard Parser.countCallsOf exDjSys.body == 29
#guard Parser.countCallsOf measAddSys.body == 1
#guard Parser.countCallsOf primerSys.body == 0
#guard primerSys.body.hasCall == false
#guard djSys.body.hasCall == true
#guard Parser.countLoopsOf djSys.body > 0
#guard Parser.countLoopsOf exDjSys.body > 0
#guard (djSys.gadgets.filterMap (fun g => g.body.periodOf)).length > 0

-- Fixed syntax-size pins detect changes to the generated representation.
-- `nodes` includes sequence constructors; these are not executed-operation counts.
-- These pins were read from Lean's parsed AST after the current corpus regeneration.
#guard djSys.body.nodes == 1558
#guard exDjSys.body.nodes == 1558
#guard groverSys.body.nodes == 554
#guard primerSys.body.nodes == 1
#guard measAddSys.body.nodes == 1

-- The two DJ files retain equivalent program structure with different gadget libraries.
#guard djSys.body.nodes == exDjSys.body.nodes
#guard djSys.gadgets.length != exDjSys.gadgets.length

end FormalRV.Examples.SystemDemos.Proof
