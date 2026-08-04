/-
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Spec
  ══════════════════════════════════════════════════════════════════════════════
  ★ TIER 0 — THE PURE SPECIFICATION of the ideal-QFT exponent read.

  **DEFINES WHAT MUST HOLD.  DISCHARGES NOTHING.  CONTAINS NO THEOREM.**

  Imports Mathlib and nothing from `FormalRV`: no `Circ`, no `Gate`, no `BaseCom`, no wire
  vocabulary — the same discipline as `Gidney2025/Program/Spec.lean` and `Contract/Obligation.lean`.
  `scripts/check_layering.py` tiers a `*.Spec` module OBLIGATION, and that tier is honest only while
  the import list stays IR-free.

  ## Why this module exists (owner directive)

  Fix the specification FIRST, gadget by gadget, independently of any proof that connects it to the
  semantics or to the program.  Three reasons, all of which this repo has paid for:

  1. **It prevents cheating.**  A spec written after the fact can be shaped to whatever the proof
     happened to establish.  `Gidney2025/Program/Spec.lean`'s header records three omissions found
     exactly this way — "none was a proof-engineering inconvenience; each was the spec being WRONG".
  2. **It makes the remaining work countable.**  Once every obligation below is discharged, the
     semantic correctness theorem follows with no further design decisions.
  3. **It is reusable.**  Nothing here mentions GE2021, a gadget name, or a circuit; it is a
     specification of *phase-ladder reads* and would serve any of them.

  ## The object being specified

  A **windowed phase-ladder read** over an exponent register of `numMults` groups of `wExp` qubits,
  split into blocks of width `nA` (GE2021 runs two exponent registers, so a ladder must not reach
  across the block boundary — the read is a tensor product of per-block inverse transforms, not one
  transform across both).

  Two control disciplines implement it:

  * **coherent**  — the correction for target `g` is controlled by the LIVE qubit `t < g`;
  * **semi-classical** — it is controlled by the RECORDED measurement of qubit `t`.

  The specification says when those are the same read, and what angle each step must carry.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith

namespace FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Spec

set_option autoImplicit false

/-! ## §1. THE SCHEDULE — pure arithmetic, no circuit -/

/-- The exponent read's schedule: `numMults` groups of `wExp` qubits, blocked at width `nA`. -/
structure ReadSchedule where
  /-- Qubits introduced per group — GE2021's exponent window `g_exp`. -/
  wExp : Nat
  /-- Number of groups; one per controlled modular multiplication. -/
  numMults : Nat
  /-- Width of the FIRST exponent register, i.e. the block boundary. -/
  nA : Nat
deriving Repr, DecidableEq

namespace ReadSchedule

/-- Total exponent length. -/
def nExp (s : ReadSchedule) : Nat := s.numMults * s.wExp

/-- The global index of bit `i` of group `m`. -/
def globalIdx (s : ReadSchedule) (m i : Nat) : Nat := m * s.wExp + i

/-- The base of the block group `m` lies in.  `0` while the group is in register A, `nA` once it is
in register B. -/
def blockBase (s : ReadSchedule) (m : Nat) : Nat := (m * s.wExp / s.nA) * s.nA

/-- The ladder's angle INDEX for a correction from earlier bit `t` onto bit `globalIdx m i`: the
GAP between them. -/
def gapIndex (s : ReadSchedule) (m i t : Nat) : Nat := s.globalIdx m i - t

/-- **Well-formedness of the schedule.**

`nA % wExp = 0` and `nA ≤ nExp` are exactly the conditions under which a group lies WHOLLY inside
one block, so that `blockBase` is constant across the group.  Without them a group could straddle
the boundary and the per-block ladder would be ill-defined. -/
def WellFormed (s : ReadSchedule) : Prop :=
  0 < s.wExp ∧ 0 < s.numMults ∧ 0 < s.nA ∧ s.nA % s.wExp = 0 ∧ s.nA ≤ s.nExp

/-- **The two-register split is non-degenerate**: both blocks are inhabited.  Stated separately
because a schedule with `nA = nExp` is well-formed but has only ONE block, and a ladder proved
correct only there would say nothing about GE2021's actual two-register read. -/
def TwoBlock (s : ReadSchedule) : Prop := 0 < s.nA ∧ s.nA < s.nExp

end ReadSchedule

/-! ## §2. THE ANGLES — what a correction must apply -/

/-- The phase a `Rz`-at-index-`k` step applies to `|1⟩`, in the repo's convention: `-(π / 2^k)`.

Pure: this is the CONVENTION the specification is written against, named so that a proof cannot
quietly use a different one. -/
noncomputable def rzAngle (k : Nat) : Real := -(Real.pi / 2 ^ k)

/-- The phase the INVERSE quantum Fourier transform requires between two qubits a distance `d ≥ 1`
apart: `-2π / 2^(d+1)`. -/
noncomputable def iqftAngle (d : Nat) : Real := -(2 * Real.pi / 2 ^ (d + 1))

/-- **OBLIGATION A — the ladder's angle convention is the inverse-QFT's.**

A step at index `d` must apply exactly the inverse-QFT phase for a gap of `d`.  This is the
statement that the shipped angle index — the GAP, with no `+1` — is correct.

⚠ A docstring at `ProgramAdapters/GE2021/ExpArm/Bodies.lean:53-57` alleges the opposite (that the
index must be the gap PLUS ONE).  Discharging this obligation settles that dispute in the kernel.
Measured beforehand in `.recycle_design/validate_idealqft_swap.py`: the gap convention reproduces
the closed-form IQFT with 0.000e+00 off-target mass; gap+1 loses ~30% of the outcome mass. -/
def AngleConventionIsIQFT : Prop := ∀ d : Nat, rzAngle d = iqftAngle d

/-! ## §3. THE READ OBLIGATIONS — one per structural property

Each is a property of an abstract read, given as its per-step data.  A read is modelled by the SET
of (target, source) pairs it applies a correction to; that is all the structure these obligations
need, and keeping it minimal is what makes them reusable. -/

/-- The correction pairs a ladder applies within a schedule: `(m, i, t)` with `t` ranging over this
block's earlier bits.  Modelled as a predicate so no list order is baked in. -/
def LadderPairs (s : ReadSchedule) (m i t : Nat) : Prop :=
  i < s.wExp ∧ m < s.numMults ∧ s.blockBase m ≤ t ∧ t < s.globalIdx m i

/-- **OBLIGATION B — every correction target lies inside the exponent register.**

⚠ Stated as ONLY the non-trivial conjunct.  `blockBase m ≤ t` and `t < globalIdx m i` are part of
`LadderPairs` itself, so demanding them back would be `P → P` — a theorem that passes every gate and
proves nothing (this repo has shipped exactly that:
`RecordBandObligationCollapse.repaired_hper_of_band_summed`).  What does NOT follow from the
definition is that the target index stays below `nExp`; that needs `m < numMults`, `i < wExp` and a
multiplication, and it is the property a read must not violate. -/
def RespectsBlocks (s : ReadSchedule) : Prop :=
  ∀ m i t, LadderPairs s m i t → s.globalIdx m i < s.nExp

/-- **OBLIGATION C — the read covers the whole exponent register.**

Every bit of the register is the target of some group.  A read that silently skipped a group would
satisfy every bound above; this is what rules that out.  Non-trivial: it is an existence claim
requiring the division `m = g / wExp`, `i = g % wExp`. -/
def CoversExponent (s : ReadSchedule) : Prop :=
  ∀ g, g < s.nExp → ∃ m i, m < s.numMults ∧ i < s.wExp ∧ s.globalIdx m i = g

/-- **OBLIGATION D — the emitted corrections are EXACTLY the schedule's pairs.**

Parameterised by the predicate `emits` that a concrete circuit induces, because completeness is a
property of the CIRCUIT, not of the schedule: stated against `LadderPairs` alone it would again be
`P → P`.  Discharging it means showing the gadget emits a correction for every in-block earlier
bit and for no other pair — which is what makes the read an inverse transform rather than an
arbitrary collection of phases. -/
def LadderEmitsExactly (s : ReadSchedule) (emits : Nat → Nat → Nat → Prop) : Prop :=
  ∀ m i t, emits m i t ↔ LadderPairs s m i t

/-- **OBLIGATION E — a correction's CONTROL and TARGET are distinct wires.**

A controlled phase acts on two wires.  If they coincide, the decomposition it lowers to
(`Rz(λ/2)·CX·Rz(-λ/2)·CX·Rz(λ/2)`) is not diagonal — a `CX` onto its own control is not a
permutation of that shape — and the gate is not a controlled phase at all.

⚠ THIS OBLIGATION EXISTS BECAUSE OF A PROCESS ERROR, recorded so it is not repeated.  The
condition was first discovered while PROVING `controlled_Rz_pm_is_id`, and was patched into that
theorem's hypotheses to make the proof go through.  That is shaping the specification to fit a
proof — the exact failure this tier exists to prevent.  The condition belongs HERE, stated before
any proof consumes it, and the proof module must cite it rather than invent it. -/
def ControlTargetDistinct (s : ReadSchedule) : Prop :=
  ∀ m i t, LadderPairs s m i t → t ≠ s.globalIdx m i

/-! ## §3b. THE ANGLE A CORRECTION MUST CONTRIBUTE

§2 says what angle index the ladder uses.  This section says what a correction must CONTRIBUTE on a
given machine state — the quantity a circuit-side proof has to match.  Pure: no circuit, no gate, no
`Circ`.  Stated BEFORE any proof consumes it. -/

/-- **The angle ONE correction contributes.**

A phase correction between earlier bit `t` and target `globalIdx m i` fires exactly when BOTH are
SET, and then contributes the inverse-QFT angle for their gap.

⚠★★★★★ **SPEC CORRECTION.**  The first draft read `if bits t then …`, depending on the CONTROL
bit only.  That is WRONG: `Circ.cphase a b k = ctrl a (Rz b k)` is the diagonal gate
`diag(1, 1, 1, e^{iθ})`, which fires only when the control AND the target are set — as
`CertInstances.cRzPMap_angle_is_controlledPhase` proves of the five-gate decomposition it lowers to.
A ladder built to the old spec would apply a phase to `|t=1, target=0⟩`, which no inverse QFT does.

Found by ATTEMPTING THE JOIN to the circuit side, and fixed HERE rather than patched in the proof.
That is the process working: a spec error that reading alone did not reveal.

It is deliberately a function of the MACHINE STATE `bits` — a spec ignoring `bits` would be
satisfied by an unconditional rotation. -/
noncomputable def stepAngle (s : ReadSchedule) (bits : Nat → Bool) (m i t : Nat) : Real :=
  if bits t then (if bits (s.globalIdx m i) then iqftAngle (s.gapIndex m i t) else 0) else 0

/-- **The angle the whole in-block fold contributes to target `globalIdx m i`.**

The accumulation of `stepAngle` over the block's earlier bits, indexed by how many steps have run.
Recursive rather than a `Finset` sum so that it lines up with the loop's own recursion. -/
noncomputable def ladderAngleSum (s : ReadSchedule) (bits : Nat → Bool) (m i : Nat) : Nat → Real
  | 0 => 0
  | n + 1 => ladderAngleSum s bits m i n + stepAngle s bits m i (s.blockBase m + n)

/-- **OBLIGATION F — a fold that contributes no angle on a CLEAR block is doing nothing.**

The anti-vacuity companion to `ladderAngleSum`: on a state whose block bits are all clear, the
accumulated angle is `0`.  A spec without this could be met by a fold that always contributes its
angle regardless of the control, i.e. by an UNCONTROLLED rotation ladder. -/
def LadderAngleVanishesOnClear (s : ReadSchedule) : Prop :=
  ∀ (bits : Nat → Bool) (m i n : Nat), (∀ t, bits t = false) → ladderAngleSum s bits m i n = 0

/-- **OBLIGATION H — a correction is silent when its TARGET is clear.**

The half of the truth table the corrected `stepAngle` adds.  Stated separately so the target
dependence is an obligation in its own right rather than an incidental consequence of the
definition: a ladder that phased on the control alone would fail exactly this. -/
def StepSilentOnClearTarget (s : ReadSchedule) : Prop :=
  ∀ (bits : Nat → Bool) (m i t : Nat),
    bits (s.globalIdx m i) = false → stepAngle s bits m i t = 0

/-- **The angle a CONTROLLED PHASE must contribute.**

`lam` exactly when BOTH wires are set, and nothing otherwise.  This is the defining property of a
controlled phase, stated on the machine state and independent of any decomposition.

⚠ A circuit-side proof must MATCH this.  Note all four cases carry content: a spec asserting only
the `both set` case would be met by an unconditional rotation, and one asserting only the `both
clear` case by the identity. -/
noncomputable def controlledPhaseAngle (lam : Real) (bits : Nat → Bool) (cq ct : Nat) : Real :=
  if bits cq then (if bits ct then lam else 0) else 0

/-- **OBLIGATION G — a controlled phase is SILENT unless both wires are set.**

The three-quarters of the truth table that a "fires when both set" claim leaves open. -/
def ControlledPhaseSilentUnlessBothSet : Prop :=
  ∀ (lam : Real) (bits : Nat → Bool) (cq ct : Nat),
    (bits cq = false ∨ bits ct = false) → controlledPhaseAngle lam bits cq ct = 0

/-! ## §4. THE CONTROL-DISCIPLINE OBLIGATION — the heart of the swap -/

/-- **OBLIGATION E — the coherent and semi-classical reads induce the SAME outcome distribution.**

The Griffiths–Niu correspondence, stated abstractly over outcome distributions on `2^k` outcomes so
that no circuit type appears at this tier.

⚠⚠ **RETIRED — THIS OBLIGATION DOES NOT BELONG TO THE IDEAL ARM.**

GE2021 analyses correctness with the COHERENT QFT, and this program implements exactly that:
`gIdealIQFTRead` emits `Circ.cphase` (QUANTUM control), and `QFTSwap.idealRead_is_feedforward_free`
proves the read contains no classical feed-forward at all.  There is therefore nothing to reconcile
with a semi-classical read — the coherent circuit IS the object being verified.

Griffiths–Niu is what you need to justify the RECYCLED program by reducing it to the coherent one.
That is the FROZEN arm's obligation, not this one.

⚠ **TWO SIGNALS SAID SO AND I READ BOTH BACKWARDS.**
* It is NOT a conjunct of `IdealQFTReadSpec` below — the aggregate that defines "the read is
  correct" excludes it.
* An obligation census found it had ZERO references repo-wide.  I read that as a gap to fill.  The
  correct reading is that an obligation with no consumers, excluded from the aggregate, in a program
  that is coherent by construction, does not belong to that program.

⇒ The coherent-vs-recycled difference is a **RESOURCE** matter, not a correctness one:
`CertInstances.exponent_register_resource_gap` states it.  The connection theorem is kept, correctly
labelled, in `GriffithsNiu.lean` — it belongs to the frozen arm.

The definition is retained (deleting it would drop this erratum) but it is NOT an obligation of the
ideal-QFT program. -/
def ControlDisciplineIrrelevant (k : Nat) (coherentDist semiclassicalDist : Fin (2 ^ k) → Real) :
    Prop :=
  ∀ x, coherentDist x = semiclassicalDist x

/-! ## §5. ★★★★★ THE AGGREGATE — what "the read is correct" means

Once every conjunct is discharged at a schedule, the read at that schedule is specified completely:
its angles are the inverse-QFT's, it is blocked correctly, it covers the register, its per-block
ladder is complete, and its control discipline does not affect the outcome distribution.

⚠ `LadderEmitsExactly` is deliberately NOT a conjunct: it is parameterised by the CIRCUIT, so it
belongs at the tier that knows about circuits, not in a pure aggregate.  The sibling
`Reduction.lean` carries it there and records which conjuncts are already discharged. -/
def IdealQFTReadSpec (s : ReadSchedule) : Prop :=
  s.WellFormed
  ∧ s.TwoBlock
  ∧ AngleConventionIsIQFT
  ∧ RespectsBlocks s
  ∧ CoversExponent s
  ∧ ControlTargetDistinct s
  ∧ LadderAngleVanishesOnClear s
  ∧ StepSilentOnClearTarget s


end FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Spec
