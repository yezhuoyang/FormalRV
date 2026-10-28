import FormalRV.Audit.CainXu2026.Semantic.Arithmetic.QCLA.QclaCarry.PRounds
import FormalRV.Audit.CainXu2026.Semantic.Arithmetic.QCLA.QclaCarry.GCRounds
import FormalRV.Audit.CainXu2026.Semantic.Arithmetic.QCLA.QclaCarry.CarryTree
import FormalRV.Audit.CainXu2026.Semantic.Arithmetic.QCLA.QclaCarry.Adders

/-!
# Draper's carry-lookahead tree, in pieces

The parsed gadget `qclaCarry(n, lg, qb, st, qz, qx)` runs `qclaPRounds ; qclaGRounds ;
qclaCRounds ; qclaPRoundsInv` and takes `|p⟩ ⊗ |2·g⟩ ⊗ |0⟩` on the bands `qb`, `qz`, `qx` to
`|p⟩ ⊗ |cWordPG(n,p,g)⟩ ⊗ |0⟩`. Every Cain–Xu QCLA row is a composite over it and
`qclaCarryInv`. The artifact does not state the intermediate tree states; this file lowers each
stage and proves them as four invariants: after `m` P levels every block below `m` holds its
propagate; after `m` G levels every multiple of `2^m` holds its width-`2^m` generate; after the C
levels every multiple of `2^s` holds `cPG`; and the P inverse returns the ancilla to `|0⟩`, since
each level is an involution. `qclaCarry`'s `p·g = 0` clause is not needed: `cFromPG` is written
with `⊕`, matching the `CCX`, so nothing here assumes it. `qclaCarryInv` runs `P ; C⁻¹ ; G⁻¹ ;
P⁻¹`, and the concatenation telescopes.

On top of the two leaves: `qclaCompute = InitG ; InitP ; Carry` and its inverse, `qclaOutOfPlace`
(an addition, `|u + v⟩`, through `CarryAddBridge`'s meeting with `Adder.carry`) and `qclaInPlace`,
Draper's in-place adder in eight stages (`|(u + v) % 2^n⟩` on the operand band). The `qclaCompute`
row needs `qz + 0` separations the block's `requires` does not state, and the same holds for
`qclaCarry`, `qclaCarryInv` and `qclaComputeInv`.

The parts, in order: `PRounds` (the parse, the value chain, the ancilla layout and the P rounds),
`GCRounds` (the G and C rounds), `CarryTree` (the P inverse, the composite and `qclaCarryInv`),
`Adders` (`qclaCompute`, `qclaComputeInv`, `qclaOutOfPlace`, `qclaInPlace`).
-/
