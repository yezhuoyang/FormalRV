import FormalRV.Audit.GidneyEkera2021.Resource.Logical.Gadgets.Bindings
import FormalRV.Audit.GidneyEkera2021.Resource.Logical.Gadgets.Leaves
import FormalRV.Audit.GidneyEkera2021.Resource.Logical.Gadgets.Composites
import FormalRV.Audit.GidneyEkera2021.Resource.Logical.Gadgets.Loops
import FormalRV.Audit.GidneyEkera2021.Resource.Logical.Gadgets.Chain
import FormalRV.Audit.GidneyEkera2021.Resource.Logical.Gadgets.Program

/-!
# GE2021's resource column, gadget by gadget

This module is the entry point of the GidneyEkera2021 logical resource proof: a re-export of the six
modules under `Resource/Logical/Gadgets/`, chained in the order the proofs depend on each other.
Every declaration lives in the namespace `FormalRV.Audit.GidneyEkera2021.ResourceProof`, so
importing this module brings every column into scope. Physical scheduling is a separate layer.

## What the lane proves

The lane proves resource columns for `GE2021.prog` on the canonical path, following the template of
`FormalRV/Audit/CainXu2026/Resource/Logical/Summary/ResourceProof.lean`. Every lemma has one of two
shapes:

    specCostOK <parsedReq> geDefs 64 <ctx> <cost>           -- the parsed block holds of a cost
    SpecCost env aenv <the elaborated call> <parsedReq> …   -- and the circuit prices to it

The `∃` inside `SpecCost` is load-bearing: `Circ.cost?` is `none` on any surviving `.call`, so a
`∀`-shaped wrapper would be satisfied by a program that refuses to price; the negative controls
check that refusal on the lane's own subject terms. Nothing is re-derived: `SpecCost.intro` and
`cost_unrollAsc_const` are the whole calculus, and they mention no lane. The lane contributes no
cost walk, no loop rule and no leaf cost.

## Which keys are proved

`specCostOK` constrains five keys (`toffoli t clifford rot meas`); `depth`, `width`, `ops` and
`qubits` read as `True`. The lane does not prove the depth, width, ops or qubit columns of anything:
`depth` would need `specLayeringOK`, and the other three have no checker. A column shows that the
program's `resource` line is what its circuit costs, not that the circuit is the paper's: coset
preparation, for one, costs `2·toffCosetPrep(2048, 38) = 17,096,704` Toffolis at RSA-2048, 0.63 % of
the total of the paper's `estimate_costs.py`, and the paper leaves it out as negligible
(`main.tex:1008`). The blocks do not all declare the same keys: `hadamards` and `holdCtrl` declare
9, `copyWindowTo` 8, `gExpAllMeasure` 6.

## The leaf costs are quoted, not invented

`xCtrlCost 0 = xCtrlCost 1 = hCtrlCost 0 = some { cliff := 1 }` and
`Circ.costN? 0 … (.measure _ _) = some { meas := 1 }` (in `FormalRV/QParam/GateLang.lean`). A body
of `n` `H`s therefore costs `{ cliff := n }`, which is what the shipped `resource` line says.

## Module map

    Bindings     §1-§4    the prog_env / prog_def / qparmspec_def bindings, the contexts,
                          the parse pins and the cost witnesses
    Leaves       §5-§7    hadamards, holdCtrl, copyWindowTo, gExpAllMeasure, welded, with
                          their anti-vacuity witnesses and negative controls
    Composites   §8-§13   the gRunwayAdd deviation and its retraction, readout, gRunwayAdd,
                          powerProduct, maskedPhaseParity
    Loops        §14-§18  mulInPlaceConst, unaryQROMSegCoh, mulFromLowConst,
                          cosetPrepFromZero (retracted in §14j, re-closed in §17), gIdealIQFT
    Chain        §19-§23  ge2021Unlookup → gLaRunwayAt → gLaRwAtLoaded →
                          gMultiplyAddRwLoaded → gModExpIdealLoaded
    Program      §24      ge2021Ideal, the whole-program material

The anti-vacuity witnesses and negative controls stay beside the column each one guards:
`specCostOK` is not conditioned on `requires`, so a column can be simultaneously true and vacuous,
and the only place a reader can check that it is not is next to the statement.

## Rebuilding

Lake does not track the elaborators' external `.prog` reads. After source edits, run
`python3 scripts/build/build_hoare.py` from the repository root to refresh reachable bindings, then
build this resource target normally.
-/
