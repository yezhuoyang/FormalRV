# The `|CCZ⟩` teleportation templates as channels

[QParamPPM](../README.md) · [Conventions](../../../docs/reference/CONVENTIONS.md) · [CCZ selection design](../../../docs/design/CCZ_SELECTION_PASS.md)

`cczCom` is the `|CCZ⟩` template as commands: reset the three sites, prepare `|CCZ⟩`, the three
surgeries and three readouts into records, the frames, the three `CZ` fix-up blocks and the three
doubly controlled frames. On any input clean on its records and resources it is `CCZ` on the data
followed by junk on the ancillas, records and gadget resources (`ccz_channel`, [Capsule](Capsule.lean)),
and the junk is invisible to data observables (`invis_cczJunk`, [Invis](Invis.lean)). The seven
rotations of a Toffoli that P3 groups as `ccz(a, b, c)` have that same ideal, conjugation by `CCZ`
(`ccz_ideal`, [Ideal](Ideal.lean)). The template leaves of the pass chain
([Descent/Passes/CczLeaf](../../Descent/Passes/CczLeaf/)) consume these theorems.

| Folder | Subject | Main modules |
|---|---|---|
| [Auto/](Auto/) | The `\|AutoCCZ>` template (S-ACCX) on nine sites: teleportation through a diagonal phase state, its preparation as emitted gates, its channel (`auto_channel`), its Toffoli form `autoComX` as `autoCom` seen through `H` on the target, and its junk, invisible and local. | [AutoAlgebra](Auto/AutoAlgebra.lean), [AutoCapsule](Auto/AutoCapsule.lean), [AutoCcxCapsule](Auto/AutoCcxCapsule.lean), [AutoInvis](Auto/AutoInvis.lean) |
| [Ccx/](Ccx/) | The Toffoli through one `\|CCZ>` (S-CCX): the Toffoli window is `CCX` up to a global phase, and `ccxCom` is `cczCom` conjugated by `H` on the target (`hrel_ccx`), so `CCX` on the data followed by the same junk (`ccx_channel`). | [CcxIdeal](Ccx/CcxIdeal.lean), [CcxCapsule](Ccx/CcxCapsule.lean), [CcxFacts](Ccx/CcxFacts.lean) |
| [And/](And/) | The AND cell (S-AND, `Ppmc.and_tel`): the Toffoli of a machine without mixed products, through one `\|CCZ>` and three `\|Y+>`, the target read in `X` before it is written.  Its channel is `CCX` after the row the target's readout leaves, then junk (`and_channel`); on a clean target `CCX` then junk (`and_channel_clean`); against data observables the measured reset of the target then `CCX` (`and_observable`). The two fix-ups are abstract blocks with a capsule, which a `CNOT` block has (`cnot_block_channel`); at a placement the template's text allocates to this command and is one observable capsule ([CczLeaf/AndSound](../../Descent/Passes/CczLeaf/AndSound.lean), `rotsSound_and`). | [AndAlgebra](And/AndAlgebra.lean), [AndKraus](And/AndKraus.lean), [AndSteps](And/AndSteps.lean), [AndBody](And/AndBody.lean), [AndCapsule](And/AndCapsule.lean), [AndInvis](And/AndInvis.lean), [AndJunk](And/AndJunk.lean), [AndBlock](And/AndBlock.lean) |

Files here: [Capsule](Capsule.lean) (the template as a channel), [Ideal](Ideal.lean) (the seven
rotations are `CCZ`), [Prep](Prep.lean) (the `|CCZ⟩` preparation `H, H, CCX, H` on clean wires),
[Kraus](Kraus.lean) (one branch as an operator), [BranchSteps](BranchSteps.lean) and
[ControlSteps](ControlSteps.lean) (branch sums under measurements and classically controlled steps),
[Block](Block.lean) and [Block2](Block2.lean) (the `CZ` fix-up as three quarter gadgets, in both
orders), [HConj](HConj.lean) and [HQuarter](HQuarter.lean) (commands related by a Hadamard on one wire),
[Fresh](Fresh.lean) (commands that do not touch a wire), [Unitary](Unitary.lean) (`CCZ` on three
padded `Z`s is unitary), [Junk](Junk.lean) and [Invis](Invis.lean) (the junk keeps other wires' support
and is invisible to data observables), [WireBridge](WireBridge.lean) (little-endian wire operators and
padded gates).

Check: `lake build FormalRV.Descent.Passes.CczLeaf.AccxSound`
