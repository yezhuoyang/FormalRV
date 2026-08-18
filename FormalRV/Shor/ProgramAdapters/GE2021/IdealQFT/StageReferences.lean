/-
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageReferences
  ══════════════════════════════════════════════════════════════════════════════
  ★★★★★★ **TIER 0 — A REFERENCE CHANNEL FOR EVERY STAGE.  ZERO THEOREMS.**

  `GE2021SpecBackbone.StageChannelIs stage … ref` is a SLOT: it takes the reference channel as an
  argument.  `IQFTStageSpec` filled the slot for the coherent read.  This module fills the other six,
  so every leaf of the ledger is statable.

  `QFTSwap.ideal_program_decomposes` (`rfl`):

      cosetStage ⨾ hadamards ⨾ holdCtrlStage( idealModExp ⨾ gIdealIQFT ⨾ gExpAllMeasure ⨾ readout )

  ## ⚠ THE STAGES ARE NOT ALL UNITARY, AND THE REFERENCES MUST NOT PRETEND THEY ARE

  Four stages are reversible; two MEASURE (`gExpAllMeasure` is a sweep of `Circ.mzRecord`, and the
  readout measures the product register).  A reference that were `Com.embedU _` for a measuring stage
  would be unsatisfiable in exactly the way `PinnedSeam` §15 refutes for the read — a measured stage
  lowers through `toBaseCom`'s `.measure` arm to `Com.meas`, never to an `embedU`.  So the measured
  stages get `Com.meas`-shaped references, built the way `GateLangLower.lean:78` builds them.

  ## ⚠ WHAT A "REFERENCE" IS AND IS NOT HERE

  Each definition below is a NAMED TARGET, not a claim.  Naming them is what makes the six open
  leaves statable at all; none of them is discharged, and `PinnedSeam` §18's ledger says so per
  stage.  Compare `PinnedSeam` §1: a slot left as a free parameter is satisfied by `Circ.skip`.

  ⚠ The four reversible stages' references are given by their BASIS ACTION (a `Nat → Nat` on the
  relevant register), because that is the form the arithmetic tier (`CertInstances` §49–§54) already
  proves things in, and because naming a matrix we cannot yet relate to the circuit would repeat the
  `map_qubits` gap `PinnedSeam` §16 records for the read.
-/
import FormalRV.Shor.Program.GateLangLower
import FormalRV.Core.DensitySem

namespace FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageReferences

open FormalRV.Framework
open FormalRV.Shor.Program.GateLang

set_option autoImplicit false

/-! ## §1. THE FOUR REVERSIBLE STAGES — named by their basis action -/

/-- **STAGE 1 — `cosetStage`.**  The runway/coset preparation: branch `j` of the register ends
holding `k + j·N mod 2^bits`.

★ REUSE: this is exactly the closed form `GadgetSpecs.CosetPrepBranchValue` fixes and
`CertInstances.cosetPrep_prepares_the_coset_point` discharges on the value rail — so this reference
is not new, it is the arithmetic tier's own conclusion promoted to a stage target. -/
def cosetAction (bits N k : Nat) (j : Nat) : Nat := (k + j * N) % 2 ^ bits

/-- **STAGE 2 — `hadamards` on the exponent register.**

⚠ There is NO basis action: `Circ.applyNat` sends `.H` to the identity
(`PinnedSeam.hadamardsBody_applyNat_id`), and that blindness is the reason the value rail cannot see
this stage.  The reference is therefore a DENSITY-rail object, built from the same `BaseUCom.H`
leaves `Circ.toBaseCom` emits for `.H` (`GateLangLower.lean:73`).

⚠ **A vacuity caught in draft.**  My first version of this reference was a predicate that reduced to
`c_eval c rho = c_eval c rho` — true for every channel.  It is replaced by a named channel precisely
because a slot filled with a tautology is worse than an empty one: it would have made
`ProgramStageLedger`'s stage-2 leaf look discharged. -/
noncomputable def hadamardLayerRef (dim : Nat) : Nat → Nat → BaseCom dim
  | _,       0     => Com.cskip
  | expWire, n + 1 =>
      Com.useq (hadamardLayerRef dim expWire n) (Com.embedU (BaseUCom.H (expWire + n)))

/-- **STAGE 3 — `holdCtrlStage`.**  A quantum-controlled wrapper: it applies its body under the
control wire, and is the IDENTITY when that wire is clear.

★ REUSE: `Chain.HoldCtrlStageSpec` already fixes this obligation, with the `f ctrlWire = false`
precondition its repair added.  The reference is that spec's, not a new one. -/
def holdCtrlAction (ctrlWire : Nat) (bodyAction : Nat → Nat) (f : Nat → Bool) (x : Nat) : Nat :=
  if f ctrlWire then bodyAction x else x

/-- **STAGE 4 — `idealModExp`.**  The exponent-indexed modular multiplication: with the exponent
register holding `e`, the product register ends holding `g^e · x mod N`.

⚠ This is the stage the whole algorithm is about.  The VALUE rail cannot express it even in
principle: `applyNat` is a basis-state map, while this stage must act correctly on a SUPERPOSITION
of exponents — the off-diagonal blocks `|e⟩⟨e'|` are what carry the period.

⚠★★★★★★ **CORRECTED 2026-08-11.**  An earlier revision continued: *"The repo's density rail is
diagonal-only, so this slot is named but not yet expressible as a channel equation."*  **That is
STALE.**  The PAIR rail expresses precisely this, and has since `CircPairFragment` landed:

    IsPair dim C π := ∃ κ, (∀ f, κ f f = 1)
                      ∧ ∀ f g, c_eval C (outerOf dim f g) = κ f g • outerOf dim (π f) (π g)

with `outerOf dim f g = f_to_vec dim f * (f_to_vec dim g)ᴴ`, i.e. `|f⟩⟨g|`.  The quantifier is
`∀ f g` — **including `f ≠ g`** — so the off-diagonal blocks ARE constrained: the channel is pinned
to send `|e⟩⟨e'|` to `κ e e' • |π e⟩⟨π e'|`.  That is exactly the "permutation + relative phase"
shape a reversible arithmetic stage has, and `κ f f = 1` is its anti-vacuity anchor.

⇒ the slot is EXPRESSIBLE; what is missing is the DISCHARGE, not the language.  The route is the
one `HBandColumn` already uses for stages 1-4: this stage decomposes as
`gExpWindowPrep` (an `H` band) ⨾ `gMultiplicationRwLoaded` (fragment) ⨾ `gExpWindowRead` (channel),
so `CircPairFragment.Hband_then_dFrag` covers the first two and
`HoareDensity.htriple_seq` — which composes across the fragment boundary — chains all three.
⚠ Do not re-derive a new rail for this slot; two sessions have now been spent on that mistake. -/
def modExpAction (N g : Nat) (e x : Nat) : Nat := (x * g ^ e) % N

/-! ## §2. THE TWO MEASURING STAGES — `Com.meas`-shaped, not `embedU` -/

/-- One recorded Z-measurement, in the shape `Circ.toBaseCom` emits for `.measure`
(`GateLangLower.lean:78`). -/
def measRef (dim : Nat) (q : Nat) : BaseCom dim := Com.meas q Com.cskip Com.cskip

/-- **STAGE 6 — `gExpAllMeasure`.**  The whole exponent register is measured and recorded, once,
after the coherent read: `wExp · numMults` wires from `expWire`.

⚠ `Com.meas`-shaped BY CONSTRUCTION.  A `Com.embedU` reference here would be refuted exactly as
`PinnedSeam.iqftStage_syntactic_spec_is_refuted` refutes one for the read. -/
def expAllMeasureRef (dim : Nat) : Nat → Nat → BaseCom dim
  | _,        0     => Com.cskip
  | expWire,  n + 1 => Com.useq (expAllMeasureRef dim expWire n) (measRef dim (expWire + n))

/-- **STAGE 7 — `readoutStage`.**  The accumulation/product register is measured wholesale and
decoded classically (GE2021 main.tex:1019-1021: *"it is more efficient to simply measure the entire
register and perform the decoding classically"*). -/
def readoutRef (dim : Nat) : Nat → Nat → BaseCom dim
  | _,      0     => Com.cskip
  | pBase,  n + 1 => Com.useq (readoutRef dim pBase n) (measRef dim (pBase + n))

/-! ## §3. THE LEDGER OF SLOTS

| # | stage | reference | shape |
|---|---|---|---|
| 1 | `cosetStage` | `cosetAction` | basis action ★ reused from `CertInstances` §54 |
| 2 | `hadamards` | `hadamardLayerRef` | `embedU`-of-`H` chain (value rail is H-blind) |
| 3 | `holdCtrlStage` | `holdCtrlAction` | basis action ★ reused from `Chain.HoldCtrlStageSpec` |
| 4 | `idealModExp` | `modExpAction` | basis action — ⚠ NOT sufficient, see its docstring |
| 5 | `gIdealIQFT` | `IQFTStageSpec.shiftedIQFT` | unitary (named last round) |
| 6 | `gExpAllMeasure` | `expAllMeasureRef` | `Com.meas` chain |
| 7 | `readoutStage` | `readoutRef` | `Com.meas` chain |

⇒ Every slot of `GE2021SpecBackbone.IdealProgramCertified` can now be instantiated.  **None of them
is discharged.**  Two (1, 3) reuse targets the column already proves things about on the value rail;
one (5) is blocked on the `map_qubits` bridge; one (4) is blocked on the density rail being
diagonal-only; three are newly statable. -/

end FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageReferences
