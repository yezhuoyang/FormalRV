# Reusable arithmetic for the paper audits

Arithmetic gadgets separate the value computed from the cost of computing it. Adders, lookup, modular multiplication and exponentiation feed the algorithm proofs; their counters read the same circuit syntax.

## A small example

For a 3-bit in-place adder, $`|2\rangle|3\rangle|0\rangle\mapsto|2\rangle|5\rangle|0\rangle`$. The last register matters: returning scratch to zero makes the gadget composable. A gate count alone cannot establish that equation.

Start with [adders](Adder/README.md), [lookup](UnaryLookup/README.md), or [windowed arithmetic](Windowed/README.md). Component proofs do not by themselves validate a full paper schedule.

Each gadget subfolder carries a `.prog` program stage (for example `Cuccaro/cuccaro.prog/`) with the QParam circuit and QParamSpec specification of its Lean `Gate` definitions, one `<gadget>.prog`/`<gadget>.spec.prog` pair per gadget, in the syntax of [GRAMMAR.md](../QParamSpec/QParam/GRAMMAR.md). The proofs that bind each specification to its parse live in [Corpus/](Corpus/).

## Source map

These links point to the current source files; theorem hypotheses and proof
status are stated there.

- [Adder.lean](Adder.lean)
- [Correctness.lean](Correctness.lean)
- [GateToUCom.lean](GateToUCom.lean)
- [MCPBridge.lean](MCPBridge.lean)
- [Cuccaro/Cuccaro.lean](Cuccaro/Cuccaro.lean)
- [RippleCarryAdder/RippleCarryAdderDef.lean](RippleCarryAdder/RippleCarryAdderDef.lean)
- [Cuccaro/CuccaroSQIRDirtyFlag/CuccaroModularAddDefinitions.lean](Cuccaro/CuccaroSQIRDirtyFlag/CuccaroModularAddDefinitions.lean)
- [ModularAdder/Gidney/Def.lean](ModularAdder/Gidney/Def.lean)
- [ModMult/ModMultDef.lean](ModMult/ModMultDef.lean)
- [Windowed/WindowedCircuit.lean](Windowed/WindowedCircuit.lean)

<details>
<summary>Additional modules in this directory</summary>

[BitReverseVal](BitReverseVal.lean), [GateShift](GateShift.lean), [MeasuredAdder](MeasuredAdder.lean), [ModExp](ModExp.lean), [ModMult](ModMult.lean), [ModularAdder](ModularAdder.lean), [RippleCarryAdder](RippleCarryAdder.lean).

</details>

Related guides: [Adder](Adder/README.md), [ControlledModAdd](ControlledModAdd/README.md), [Cuccaro](Cuccaro/README.md), [MeasuredAdder](MeasuredAdder/README.md), [ModExp](ModExp/README.md), [ModMult](ModMult/README.md), [ModularAdder](ModularAdder/README.md), [ObliviousRunwayAdder](ObliviousRunwayAdder/README.md), [Phaseup](Phaseup/README.md), [RippleCarryAdder](RippleCarryAdder/README.md), [UnaryLookup](UnaryLookup/README.md), [Windowed](Windowed/README.md).
