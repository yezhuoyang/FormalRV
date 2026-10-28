import FormalRV.Shor.ProgramAdapters.Semantics.Measured.CircMzFragment.ReleaseCells
import FormalRV.Shor.ProgramAdapters.Semantics.Measured.CircMzFragment.FragmentAndCarrier
import FormalRV.Shor.ProgramAdapters.Semantics.Measured.CircMzFragment.DensityChannel
import FormalRV.Shor.ProgramAdapters.Semantics.Measured.CircMzFragment.ControlsAndDemo

/-!
# The density channel of the measured fragment

`CircTwoRailBridge` §6 carries any *reversible* forward gadget's value to its density channel.  The
G25 step gadgets are not reversible: `gidneyModAddSub`, `gidneyModAddBack`, `conditionalAddPNC`,
`addConstMeasured` and `mzDescending` all contain measurement-based uncomputation, so `slFwd` refuses
them and `Circ.applyNat` does not describe them — it sends `.measure` and `.cif` to the identity
(`GateLang.lean`), erasing exactly the reset that makes the gadget work.

The target semantics is that of `EGate`: the `mz` peephole becomes `EGate.mz`, whose `applyNat` is
a genuine `Function.update … false`.  This module proves that on the fragment `dFrag`, the density
channel of a basis state is that semantics, offset threaded.

## The carrier is `dSem`, not `CircEGateBridge.toEGate`, and not an `EGate`

`toEGate`'s peephole `mzPeep?` fires only when the `cif` body is literally `X q`.  The frozen
`powerProductRelease` (`GidneyPrograms.lean`) — hence `lookupPP`, hence `gLoop3Step` — uses the
paper's `mx_rz` cell, whose body is `CZ … ⨾ X q`.  On that cell `toEGate` returns the identity
while the channel clears the wire, so `toEGate` is not a sound target here.

`EGate` itself is not enough either.  `EGate = base | mz | seq` has no conditional constructor, but
`gLoop4Step` and `gUnloop3Step` each carry a `Circ.cif` whose body moves amplitude.  No fixed
`E : EGate` satisfies `EGate.applyNat E f = if f j then … else f` for every `f`.  §7c therefore
takes the carrier to be a function, `dSem`, which is all `EGate.applyNat` ever was — with one
conditional arm.  The density rail handles a universally quantified body
(`CircMeasuredRailBridge.cif_channel_pureOf`).

## Terms versus action

The two rails' terms differ: `toBaseCom` emits two measurement nodes for `Circ.mz q`, while
`EGate.mz` is one.  This module compares the two rails' action on the `pureOf` column, where both
collapse to the same reset.  ⇒ No `c_equiv`, no `EGate.toCom`.

## The guard, and why each refusal is forced

`dFrag` refuses, and every refusal is attributable:

* `.H` alone — `dSem` sends it to the identity while `toBaseCom` emits a real Hadamard.  `H` is
  admitted only as the head of a recognised X-basis cell (`isMx`, `isMxRz`).
* `.Rz` is accepted, and no `rzFree` guard is needed.  `dSem` erases `Rz` to the identity
  while `toBaseCom` emits a real rotation, which looks like a mismatch — but `Rz` is diagonal, so
  `f_to_vec_Rz_uc_eval` (`Core/PadAction/PadActionGateEntry/PhaseGateEntries.lean`) scales the
  basis vector by a unit-modulus phase, and conjugation on `|f⟩⟨f|` cancels it.  ⇒ on the `pureOf`
  column the erasure is sound.  (It would not be sound on a coherence claim.)
* `.ctrl` other than a controlled phase, `.call`, `.inv`, `.prim` — no basis-state reading.
* a bare `.measure`, and a peephole `mzPeepOf q c` with `c ≠ q`.  The second is the subtler one:
  `mzPeep?` maps any `mzPeepOf q c` to `EGate.mz q`, which is sound on the denote rail (where `cif`
  reads classical slot `c`) but not on the density rail (where `Circ.cif` branches on wire `c`).
  `isMz` therefore recognises only the shipped `Circ.mz q`, in which the measured wire and the
  conditioning wire coincide.
* a `.cif` whose body leaves the fragment.  The `.cif` arm is `dFrag (.cif _ b) = dFrag b`, so a
  conditional whose body moves amplitude is accepted (`dFrag_accepts_cif`, §10).  What is refused
  is a cif whose body is out of the fragment (`dFrag_refuses_cif_with_bad_body`), and §10's
  `dSafe_cif_bounds_the_guard_wire` pins that the guard wire still carries an obligation.

⇒ So the density guard is strictly stronger than `mzFragment` in two independent ways (the
crossed peephole and the bare `H`), and strictly wider in one (the conditional).

## Scope: diagonal only

Every theorem here is `pureOf → pureOf`: it pins the channel's computational-basis diagonal.  That
is enough for the measurement/reset bookkeeping the G25 release column needs.  It does not carry
coherence, and no theorem here may be quoted for interference.

## Parts

`ReleaseCells` holds the recognisers, the phase sub-language, the leaf rule and the channels of the
release cells. `FragmentAndCarrier` holds the fragment, its wire conditions with their decision
procedure and introduction calculus, non-capture and the carrier `dSem`. `DensityChannel` proves the
fragment's density channel and full coherence on the reversible sub-fragment. `ControlsAndDemo`
holds the phase layer inside the fragment, the controls and the composite demonstrations. Each part
ends with the `#verify_clean` checks of its own results.
-/
