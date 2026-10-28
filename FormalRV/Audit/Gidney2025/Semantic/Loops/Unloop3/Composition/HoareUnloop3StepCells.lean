import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Composition.HoareUnloop3StepCells.Geometry
import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Composition.HoareUnloop3StepCells.CalleeRows
import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Composition.HoareUnloop3StepCells.Step
import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Composition.HoareUnloop3StepCells.AddBack

/-!
# `gUnloop3Step`: parsed assertions and partial composition

The actual subtraction/readout sequence consumes parsed pre/postconditions on
the mixed subtraction output, preserving correlations with old records. Input
table equality, carry cleanliness and fresh records remain explicit premises.
The coherent suffix composes both products, phase loops and releases through
parsed assertions; release inputs follow from the product postconditions.
Incoming parent assertions, branch/phase matching, the whole reverse step and
the final outcome remain open.

The parts, in order: `Geometry` (the row's geometry and its cell pieces), `CalleeRows` (the callee
rows as cells triples, and the first calls composed), `Step` (one step on a basis branch, the
row's parsed writers, and the coherent suffix), `AddBack` (lookup, subtraction, readout, add-back
and the flag corrections composed through parsed rows).
-/
