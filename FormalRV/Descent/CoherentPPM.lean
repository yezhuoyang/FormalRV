import FormalRV.Descent.CoherentPPM.Compiler
import FormalRV.Descent.CoherentPPM.Events
import FormalRV.Descent.CoherentPPM.Validation

/-!
# The parametric `Circ → PPM` compiler for the coherent fragment

`Descent/Parametric.lean` compiles only the reversible fragment of `Circ` (`Circ.toPPMSym` refuses
`H`, `Rz`, `measure`, `cif`, `ctrl`, ...), which is why the shipped PPM listings are of the modular
multiplier without its QPE wrapper. This module compiles `X`, `CX`, `CCX`, `H`, `Rz`,
`ctrl _ (Rz _ _)` (the QFT rung `cphase`), `measure`, `cif`, `embed`, `ite`, `seq` and `forRange`
to a parametric PPM program, structure-preserving: loops stay loops, parameters stay parameters,
and the printed program's size is independent of every parameter.

Every leaf is delegated to a recipe already validated: `X/CX/CCX` to `gateRots`, `H q` to
`hRots q` (three π/4 rotations), `ctrl a (Rz b k)` to `cpRungRots k a b` (three rotations at depth
`k+2`, `denoteSeq_cpRungRots`), and `Rz q k`, which is `diag(1, e^{−iπ/2^k})`, to one `Z[q]`
rotation at depth `k+1` with negative sign; both angle conventions are checked numerically against
`Float` with adjacent-depth negative controls.

A `cif` whose body is a Pauli is a frame update and free; one whose body is a Clifford must run.
`condStmt` makes every statement of a lowered block fire only when the selector slot is set: a
frame becomes a `correct` on the selector, a `correct` a `correctQ` (AND distributes over XOR), a
measurement a `measureSel` that measures `Z` on a `|0⟩` flag when the selector is 0, and `useT` /
`useCCZ` are kept unconditionally, an over-count of magic in the branch not taken and never an
under-count. A `measureSel2` under a `cif` is refused.

The module proves no semantic theorem for the compiled program: the validation is numeric, against
`Circ.toPPMSym`'s elaboration on the reversible fragment; the rotation-level denotations it
delegates to are proved in their own modules. `.call`, `.prim`, `.inv` and a general `.ctrl` are
refused (a program is `Circ.instantiate`d first), and the magic states of depth `e ≥ 4` rotations
(`deepMagicDepths`) are counted but not priced.

The parts, in order: `Compiler` (the leaf recipes, the rotation rule and emitter, the straight-line
run, the parametric resource count), `Events` (the event form, the allocators, the entry point,
the resource census), `Validation` (numeric validation, and the gap it found in `crzCost`).
-/
