import FormalRV.Shor.ProgramAdapters.Semantics.Measured.CircMzFragment.ReleaseCells
import FormalRV.Shor.ProgramAdapters.Semantics.Measured.CircMzFragment.FragmentAndCarrier
import FormalRV.Shor.ProgramAdapters.Semantics.Measured.CircMzFragment.DensityChannel
import FormalRV.Shor.ProgramAdapters.Semantics.Measured.CircMzFragment.ControlsAndDemo

/-!
# The density channel of the measured fragment

`Circ.applyNat` does not describe a gadget with a measurement-based uncomputation, because it sends
`.measure` and `.cif` to the identity. This module gives such gadgets a semantics on bit values,
`dSem`, and proves on the fragment `dFrag`, under the wire conditions `dSafe`, that the density
channel maps the basis state `|f⟩⟨f|` to the basis state `|dSem f⟩⟨dSem f|` (`dFrag_channel_dSem`).

`dSem` is a function on labels and not an `EGate`, because `EGate` has no conditional constructor.

`dFrag` refuses

* `.H`, except at the head of a recognised X-basis release cell (`isMx`, `isMxRz`);
* `.ctrl` of anything but a phase, `.cifPar`, `.call` and `.prim`;
* a bare `.measure`, and `mzPeepOf q c` with `c ≠ q`, whose channel writes the record wire `c` as
  well as clearing `q`;
* a `.cif` whose body is outside the fragment, and the loop `forRangeH`.

`.Rz` is accepted although `dSem` erases it: it multiplies a basis vector by a unit phase, which
cancels in `|f⟩⟨f|`. For the same reason these theorems say nothing about coherence. Only
`dRev_channel_is_conjugation`, on the measurement-free sub-fragment, holds for every density matrix.

## Parts

`ReleaseCells` holds the recognisers, the phase sub-language, the leaf rule and the channels of the
release cells. `FragmentAndCarrier` holds the fragment, its wire conditions with their decision
procedure and introduction calculus, non-capture and the carrier `dSem`. `DensityChannel` proves the
fragment's density channel and full coherence on the reversible sub-fragment. `ControlsAndDemo`
holds the phase layer inside the fragment, the controls and the composite demonstrations. Each part
ends with the `#verify_clean` checks of its own results.
-/
