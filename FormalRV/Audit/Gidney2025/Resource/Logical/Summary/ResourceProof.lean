import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Bindings
import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Leaves
import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Gradient
import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Adders
import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Qft
import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Loop3
import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Tail
import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.OnePrime
import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Approx
import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Program

/-!
# Gidney 2025 `resource` column, gadget by gadget

This module is the entry point of the Gidney 2025 resource lane. It declares nothing itself: it imports the
ten modules under `Resource/Logical/Gadgets/`, so importing it brings the 25 welded resource columns of
`Gidney2025.prog` into scope, every declaration in `FormalRV.Audit.Gidney2025.ResourceProof`. The columns
are the `*_R_count_parsed_holds` theorems of those modules.

## The two judgments

Every theorem has one of two shapes:

  `specCostOK <parsedReq> gDefs 64 <ctx> <cost>`   the parsed block holds of a cost
  `SpecCost env aenv <the elaborated call> <parsedReq> …`   and the circuit prices to it

The existential in `SpecCost` matters: `Circ.cost?` is `none` on any surviving `.call`, so a `∀`-shaped
wrapper would be satisfied by a program that refuses to price; the lane checks this on its own subject
terms. The lane follows the Cain–Xu resource lane.

## The columns

`cxCascade`, `scatterBand`, `mxDescending`, `mzDescending`, `ventCorrectAt` (§6), `gGradientPrep` (§8),
`gidneyCompare` (§10), `gidneyModAddBack` (§12), `gLoop2Step`, `gUnloop2Step` (§14), `gLoop2`, `gUnloop2`
(§16), `gQftMeasure` (§17), `lookupPP` (§20), `gLoop1` (§21), `gLoop3Step` (§22), `gLoop3` (§23),
`gLoop4Step` (§25-§26), `tailAfterPrimes` (§27), `gLoop4` (§28), `gUnloop3Step` (§29), `gUnloop3` (§30),
`gOnePrime` (§31), `gApproxModexp` (§32) and `gidney2025` (§33).

## Keys and tables

`specCostOK` constrains five of the nine keys: `toffoli`, `t`, `clifford`, `rot` and `meas` are checked,
while `depth`, `width`, `ops` and `qubits` read as `True`, so the lane does not prove the depth, width, ops
or qubit columns of any gadget. Gidney's blocks write different numbers of keys (`cxCascade` six,
`scatterBand` nine, `mxDescending`/`mzDescending`/`ventCorrectAt` seven), so the `rcases` chains differ in
length per gadget.

`ctxOf` has no array channel, so a table-reading column proved at a `ctxOf` context would read every table
entry as `0` and test nothing. The table-reading columns therefore carry the tables on `Ctx.arrs`: `gCtxPP`
(§20), `gCtxL3S` (§22) and `gCtxL4S` (§26), the last with two channels, since `Ctx.lookupArr` returns
`fun _ => 0` for a missing one. No cost line reads `Tbar`: each phaseup is one record-parity grid of
`czParity(n)` cells whatever the table, and §26 checks that `Tbar ≡ 0` leaves the column unchanged.

## `gOnePrime` and its witness

`gOnePrime` (§31) restates the second- and third-loop lines (`toffL2`, `cliffL2`, `toffU2`, `cliffU2`,
`toffL3`, `measL3`, `cliffL3`, `toffU3`, `measU3`, `cliffU3`) at an arbitrary `Ctx` and arbitrary argument
`SExpr`s; `pAt_app_value` splits the six-way `if` on `i % 6`. Its circuit half is a six-statement spine at
fuel `f + 57`, the largest of the six statements' floors `25/28/44/43/57/31`, which is `gUnloop3`'s.
`gOnePrime_column_is_satisfiable` is welded at a hand-built point
(`i=0 D=17 cl=16 ell=16 w3=2 W3a=8 W3b=8 w1=2 W1=1 m=2 w4=2 W4=1 f=2`); `D > cl` and `W3a > 2` keep the loop
callees from running zero trips there.

## Section map

- `Bindings` (§1-§4): the program and spec halves, the context, the parse pins, the cost witnesses.
- `Leaves` (§5-§7): the five leaf columns welded, both negative controls, and §7's superseded table of
  blocked columns.
- `Gradient` (§8-§11): `gGradientPrep`; §9, the `gidneyCompare` defect as a theorem; the adder-chain ledger;
  §11's re-measurement of what §7 listed.
- `Adders` (§12-§16): the popcount pair, `gidneyModAddBack`, `gLoop2Step`/`gUnloop2Step`, §15's bounded loop
  rules, `gLoop2`/`gUnloop2`.
- `Qft` (§17-§21): `gQftMeasure`, `lookupPP`, `gLoop1`.
- `Loop3` (§22-§26): `gLoop3Step`, `gLoop3`, the vent ledger and the vent spec ledger.
- `Tail` (§27-§30): `tailAfterPrimes`, `gLoop4`, `gUnloop3Step`, `gUnloop3`.
- `OnePrime` (§31): `gOnePrime`.
- `Approx` (§32): `gPrimes` / `gApproxModexp`.
- `Program` (§33): `gidney2025`, the whole-program column, whose subject is not a `Circ.call`.

The sibling modules `ResourceWitness`, `ResourceWitnessApprox` and `ResourceWitnessApproxSum` hold the
numeric anti-vacuity controls, kept separate because they exceed the per-process memory cap inline, and
`ResourceWitnessAdmissible` holds the admissibility theorem. The anti-vacuity witnesses and negative
controls otherwise stay beside the column each one guards, since `specCostOK` is not conditioned on
`requires`.
-/
