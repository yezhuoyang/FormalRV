import FormalRV.Examples.Lookup.GadgetSpec.SpecFields
import FormalRV.Examples.Lookup.GadgetSpec.ControlsAndObligations
import FormalRV.Examples.Lookup.GadgetSpec.ReleaseControl
import FormalRV.Examples.Lookup.GadgetSpec.CoherentRelease
import FormalRV.Examples.Lookup.GadgetSpec.ChecksAndGate

/-!
# Windowed table lookup (QROM) as a `GadgetSpec`

This module turns the five lines of `SPECS.md` §4 for the lookup program `lookupProg`
(`FormalRV.QParamSpec.Programs.lookup`) into the obligations of a `FormalRV.QParamSpec.GadgetSpec`:
well-formedness `lookup_W`, the coherent load `lookupS` (`|k⟩|y⟩ ↦ |k⟩|y ⊕ T[k]⟩` for a superposed address) with
its record-sliced reading `lookupS_recorded` and the weaker per-address `lookup_S_classical`,
ancilla cleanliness `lookup_A`, the resource count and depth `lookup_R_count` and `lookup_R_depth`,
and non-vacuity `lookup_N`. `lookupSpec` assembles the record from `LookupObligations`; the
obligations are stated here, not discharged. The proofs in the file are the compiled controls on the
cost closed form, the fuel and the truncation traps, and the comparison with the earlier program
`lookupProgOLD`, whose Z-basis release fails the coherent load
(`lookupS_fails_at_the_old_lowering`); the program uses the X-basis measured AND-uncompute

The parts, in order:

- `SpecFields` defines the program and the record's fields, including the ideal load `loadAt`.
- `ControlsAndObligations` holds the compiled controls, names the obligations and assembles
  `lookupSpec`.
- `ReleaseControl` refutes the coherent load on the superseded Z-basis release `lookupProgOLD`.
- `CoherentRelease` proves the parts of the coherent-load argument that hold of the shipped X-basis
  release at the demo point.
- `ChecksAndGate` holds the `#guard` checks, the verifier gate and the list of open items.

release of `unaryQROMCoh`. §11 lists what remains open.

That release is Gidney 2018 (arXiv:1709.06648): X-basis measurement plus a classically controlled
`CZ`, 7 Cliffords per tree node, fuel `lookupFuel d = 6d + 10`. Its outcomes stay on record wires,
so the output is not rank one and `lookupS` is refuted at `(1, demoTbl)`
(`lookupS_holds_is_refuted_at_demoTbl`); the `S` field is `lookupS_recorded`, unproved. Replacing it
by `lookup_S_classical` is what `SPEC_NORM.md` rule 8 forbids.

## Conventions and sharpenings of the prose
Address bit `i` is wire `addrBase + i`; word bit `i` is wire `posBase + posStride·i`; record slot
`c[j]` is wire `ctrl + 1 + j`. Later comments cite the sharpenings by number; 5 is a weakening.
1. `LookupW.hlen`: length exactly `2^d`; `lookupAenv` pads with `0`
   (`short_table_is_indistinguishable`).
2. `LookupW.hword`: entries below `2^W`; the leaf drops higher bits
   (`overwide_word_is_indistinguishable`).
3. `LookupW.hstride`: `1 ≤ posStride` (`stride_zero_collides`).
4. `1 ≤ d`, `1 ≤ W`; both degeneracies are real (`d_zero_is_a_real_degeneracy`,
   `W_zero_is_table_blind`).
5. Ordered bands `addrBase + d ≤ ancBase`, `ancBase + d ≤ posBase`, `posBase + posStride·W ≤ ctrl`,
   `ctrl + 2^d ≤ dim` instead of general disjointness (interleaved or gapped layouts are refused).
6. `cleanInput` (ancillas, `ctrl`, record slots in `|0⟩`) is a hypothesis of `S` and `A`, not of
   `W`.
7. `A` also states that `ctrl` ends in `|1⟩`, not `|0⟩`: `X(ctrl)` is never undone.
8. `lookupCost`: `2^d − 1` Toffoli and measurements (prose: `2^w − w − 1`); the table enters only
   Cliffords.
9. Depth: `toffoliDepth = 2^d − 1` and `maxLayerWidth ≤ 1`, no parallelism.

Residual (a): the `d`-recursion is a `Circ.call` the symbolic cost walk cannot sum over, so `rknown`
carries `d` (`rknown_must_carry_d`) and `lookupSpec` is a family over `(d, tbl)`
(`lookup_R_count_at_every_d`). Residual (b): `loopsLive` is vacuous (`lookup_loopsLive_is_vacuous`):
`Circ.instantiate` unrolls every loop and `loopsRun` accepts a `.call`; the real guards are
`LookupW.hd` and `LookupW.hW`.
-/
