/-
  FormalRV.Contract.Instances.EGateIR
  ───────────────────────────────────
  The MEASURED IR (`FormalRV.Shor.MeasUncompute.EGate`) as an INSTANCE of the
  generic contract vocabulary — the third, after `GateIR` and `CircIR`.

  `EGate` is `base Gate | mz Nat | seq`: the reversible IR plus a measure-and-
  discard.  It is the IR in which every measured gadget the repo has proved
  actually lives (`MeasUncomputeAt.unaryQROMAt_selects_word` / `_frame` /
  `_anc_cleared`, the measured adders, the merged-AND QROM tree), and until now
  it had no instance — so none of those results could be *stated* in the shared
  vocabulary, and every new one became another bespoke theorem.

  ## What this instance closes

  `Contract/README.md` "Known gaps" records: *"No measured-IR (`EGate`) instance
  yet.  The `reset` role and `ResetSafe` exist for it and are vacuous on every
  reversible gadget certified so far — the slot is deliberately present, not
  silently absent."*  `EGate.mz` is the first constructor in the repo for which
  `ResetSafe` has content: a measured wire is NOT reversibly restored, it ends
  at a DECLARED value, which is a different obligation from `ReturnsZero` and is
  the one a measured uncompute can actually discharge.

  ## ★ Why this module is deliberately SMALLER than the IR's full column set

  The `EGate` cost and typing functions are scattered across four namespaces
  (there is no `namespace EGate` anywhere in the repo), and they are NOT equally
  cheap to reach.  Measured transitive import closures, module counts:

    | wanted                              | lives in                         | closure |
    |-------------------------------------|----------------------------------|---------|
    | `EGate`, `applyNat`, `tcount`, `toffoli` | `Shor.MeasUncompute`        |      78 |
    | `EGate.boundedBy` (+ `_mono`)       | `Arithmetic.MeasuredAdder.…Def`  |      79 |
    | `EGate.numCCX`, `gidneyTCount`      | `Shor.GidneyTCount`              |     290 |
    | `EGate.WellTypedAt`                 | `Shor.EGateToUnitaryBridge`      |     291 |

  `FormalRV.Contract`'s own closure is **36 modules**.  Taking all four would
  make it **301** — an 8× blow-up of the obligation layer, which is exactly the
  coupling this layer exists to remove, and it would put a paper-level
  correctness proof (`VerifiedModMulFamilyCorrectness`, `RippleCarryAdder…`)
  underneath every module that merely wants to STATE an obligation.

  So this file takes the first two rows only (`FormalRV.Contract` closure
  36 → 82) and the heavy two are supplied where that closure already exists, in
  `Shor/ProgramAdapters/CircEGateRail.lean`.  The split is recorded in both
  headers rather than left to be discovered.  Fixing it properly means moving
  `numCCX` / `WellTypedAt` next to the IR they describe — a cohesion defect of
  the same family as `TECHNICAL_DEBT.md` §D, not something this module should
  paper over by importing half the Shor tree.

  ## Layering note

  As with `GateIR` (which imports `Arithmetic.Correctness` for `Gate.applyNat`),
  the imports here are IR-SEMANTICS definitions that happen to be filed under
  gadget directories.  `Contract.Obligation` and `Contract.Transfer` still
  import nothing from `FormalRV`, so the OBLIGATION layer stays pure and only
  the INSTANCE layer touches an IR.
-/
import FormalRV.Contract.Transfer
import FormalRV.Contract.Instances.GateIR
import FormalRV.Shor.MeasUncompute
import FormalRV.Arithmetic.MeasuredAdder.MeasuredAdderDef

set_option autoImplicit false

namespace FormalRV.Contract.EGateIR

open FormalRV.Shor.MeasUncompute (EGate)
open FormalRV.Framework (Gate)

universe u

variable {Cfg : Type u}

/-! ## §1. The interpretation

Identical in shape to `GateIR`: the only per-gadget datum is how a call-site
configuration encodes its ENTRY state.  The action is always `EGate.applyNat`,
whose three arms are the reversible action, `Function.update f q false`, and
composition. -/

/-- **The `EGate` interpretation.**  Note the state is `Nat → Bool`, the SAME
state type as `GateIR`'s — a measured wire is set to `false`, not removed — so
the two instances share one observation vocabulary (§2). -/
def interp (inState : Cfg → (Nat → Bool)) : Interp Cfg EGate (Nat → Bool) where
  run := EGate.applyNat
  inState := inState

@[simp] theorem interp_run (inState : Cfg → (Nat → Bool)) :
    (interp inState).run = EGate.applyNat := rfl

@[simp] theorem interp_inState (inState : Cfg → (Nat → Bool)) :
    (interp inState).inState = inState := rfl

/-- The exit state, unfolded to what an `EGate`-level proof actually sees. -/
theorem out_eq (inState : Cfg → (Nat → Bool)) (impl : Cfg → EGate) (c : Cfg) :
    (interp inState).out impl c = EGate.applyNat (impl c) (inState c) := rfl

/-- **The sequencing constructor**, with no interpretation attached — what the
cost column composes over. -/
def seqOp : SeqOp EGate := { seq := EGate.seq }

/-- **The sequential law.**  `EGate.applyNat` on `EGate.seq` is composition of
actions DEFINITIONALLY — measurement changes the action but not its
compositional structure — so the whole of `Contract.Transfer` §4 is available
for the measured IR at zero proof cost, exactly as for `Gate` and `Circ`. -/
def sequential (inState : Cfg → (Nat → Bool)) : Sequential (interp inState) where
  toSeqOp := seqOp
  run_seq _ _ _ := rfl

/-! ## §2. Observations — REUSED from `GateIR`, not re-declared

`EGate`'s state type is literally `GateIR`'s, so its readings are literally
`GateIR`'s.  These are `abbrev`s (hence reducible), so `GateIR.wire_eq_zero_iff`
and `GateIR.wire_eq_wire_iff` fire on `EGateIR.wire` goals with no bridging
lemma.  Declaring a second `wire` would have created two names for one function
and two sets of simp lemmas to keep in step. -/

/-- A single qubit as a `Nat`-valued observation — `GateIR.wire` itself. -/
abbrev wire : Nat → (Nat → Bool) → Nat := GateIR.wire

/-- A multi-wire register read through its decoder — `GateIR.register` itself. -/
abbrev register : ((Nat → Bool) → Nat) → (Nat → Bool) → Nat := GateIR.register

/-! ## §3. Static well-formedness / layout

`EGate` has TWO established static predicates in the repo, serving two different
consumers, and this instance offers the one whose home is cheap to import:

* **`EGate.boundedBy B`** — index bound only.  This is what the FRAME lemmas
  need (`EGate.applyNat_congr_lt`, `EGate_applyNat_ge_of_boundedBy`), i.e. what
  turns into `RestoresBorrowed` at an infinite borrowed set.
* `EGate.WellTypedAt dim` — index bound AND pairwise-distinct wires, needed by
  the DENSITY lowering (`EGateToUnitaryBridge.eGate_toCom_basis`).  It lives in
  a 291-module closure; see the header.  It is supplied in
  `Shor/ProgramAdapters/CircEGateRail.lean`, not here.

`GateIR` offers one predicate because `Gate` has one; offering the right one per
consumer is the point of `LayoutSafe` taking `wt` as a parameter. -/

/-- **`boundedBy B`** — the `LayoutSafe` predicate for `EGate` at a
configuration-dependent width. -/
def boundedBy (B : Cfg → Nat) : Cfg → EGate → Prop :=
  fun c g => FormalRV.Arithmetic.MeasuredAdder.EGate.boundedBy (B c) g

/-! ### Decidability of the layout predicate

`Gate.boundedBy` and `EGate.boundedBy` are `Prop`-valued recursive definitions,
so typeclass resolution cannot see through them and `decide` is unavailable —
`#synth Decidable (EGate.boundedBy 21 e)` fails on the bare definitions.  These
two instances supply exactly the missing structural recursion, and nothing else:
each is the identity on the definition's own arms.

This is what makes a CONCRETE gadget's layout obligation dischargeable by
computation instead of by a hand-written conjunction of index inequalities, and
`CircIR` sets the precedent by shipping three `Decidable` instances for its own
layout column. -/

instance instDecidableGateBoundedBy (B : Nat) :
    (g : Gate) → Decidable (FormalRV.Arithmetic.MeasuredAdder.Gate.boundedBy B g)
  | .I => inferInstanceAs (Decidable True)
  | .X q => inferInstanceAs (Decidable (q < B))
  | .CX a b => inferInstanceAs (Decidable (a < B ∧ b < B))
  | .CCX a b c => inferInstanceAs (Decidable (a < B ∧ b < B ∧ c < B))
  | .seq a b =>
      haveI := instDecidableGateBoundedBy B a
      haveI := instDecidableGateBoundedBy B b
      inferInstanceAs (Decidable
        (FormalRV.Arithmetic.MeasuredAdder.Gate.boundedBy B a ∧
          FormalRV.Arithmetic.MeasuredAdder.Gate.boundedBy B b))

instance instDecidableEGateBoundedBy (B : Nat) :
    (e : EGate) → Decidable (FormalRV.Arithmetic.MeasuredAdder.EGate.boundedBy B e)
  | .base g => instDecidableGateBoundedBy B g
  | .mz q => inferInstanceAs (Decidable (q < B))
  | .seq a b =>
      haveI := instDecidableEGateBoundedBy B a
      haveI := instDecidableEGateBoundedBy B b
      inferInstanceAs (Decidable
        (FormalRV.Arithmetic.MeasuredAdder.EGate.boundedBy B a ∧
          FormalRV.Arithmetic.MeasuredAdder.EGate.boundedBy B b))

/-- Boundedness composes over `EGate.seq` DEFINITIONALLY — the anonymous
constructor closes it, so there is no induction here and none is needed. -/
theorem boundedBy_seq {B : Cfg → Nat} (c : Cfg) (a b : EGate)
    (ha : boundedBy B c a) (hb : boundedBy B c b) :
    boundedBy B c (EGate.seq a b) := ⟨ha, hb⟩

/-- **`LayoutSafe` composes for `EGate`** — the form a pipeline caller wants. -/
theorem layoutSafe_seq {B : Cfg → Nat} {Pre : Cfg → Prop} {i₁ i₂ : Cfg → EGate}
    (h₁ : LayoutSafe (boundedBy B) Pre i₁) (h₂ : LayoutSafe (boundedBy B) Pre i₂) :
    LayoutSafe (boundedBy B) Pre (fun c => EGate.seq (i₁ c) (i₂ c)) :=
  fun c hc => ⟨h₁ c hc, h₂ c hc⟩

/-- **Widening the declared width preserves layout safety** — the repo's own
`EGate.boundedBy_mono`, lifted to the obligation.  A caller that places a gadget
in a larger register does not re-prove its layout. -/
theorem layoutSafe_mono {B B' : Cfg → Nat} (h : ∀ c, B c ≤ B' c)
    {Pre : Cfg → Prop} {impl : Cfg → EGate}
    (hl : LayoutSafe (boundedBy B) Pre impl) : LayoutSafe (boundedBy B') Pre impl :=
  fun c hc =>
    FormalRV.Arithmetic.MeasuredAdder.EGate.boundedBy_mono (h c) (impl c) (hl c hc)

/-! ## §4. Cost models

`EGate` has FOUR established counters in the repo.  Two are reachable from this
module's imports and are supplied here; the other two need `Shor.GidneyTCount`
(a 290-module closure) and are supplied in the rail module.  None is invented:
inventing a cost function for a paper's circuit is precisely the failure mode
the audit rules forbid. -/

/-- **T-count** under the textbook 7-T Toffoli decomposition; `EGate.mz` is free.
`FormalRV.Shor.MeasUncompute.EGate.tcount`, unchanged. -/
def tcountModel : CostModel EGate Nat := { name := "egate-tcount", eval := EGate.tcount }

/-- **Toffoli count**, as the repo defines it: `EGate.tcount / 7`.

★ Shipped WITHOUT an `Additive` theorem, deliberately.  Integer division is not
additive by `rfl`, and the only route to additivity is
`GidneyTCount.EGate.toffoli_eq_numCCX` (`toffoli = numCCX`, a literal AND-count
which IS additive by `rfl`).  That lemma's home has a 290-module closure, so
`toffoliAdditive` is proved in `Shor/ProgramAdapters/CircEGateRail.lean`
instead.  A `CostModel` without `Additive` is still fully usable for
`CostBound` and `ExactCost` — only COMPOSITION needs additivity, which is
exactly why `Additive` is a separate obligation rather than a field. -/
def toffoliModel : CostModel EGate Nat := { name := "egate-toffoli", eval := EGate.toffoli }

/-- T-count is additive over `EGate.seq`, by `rfl`.

As in `GateIR`, this is stated over `seqOp` and NOT over `Sequential`: measured
resource additivity is a fact about the counter and the constructor, and needs
no interpretation, no `Cfg` and no state space to state. -/
theorem tcountAdditive : Additive seqOp tcountModel := ⟨fun _ _ => rfl⟩

/-- **Cost bounds compose for `EGate`.**  Fully instantiated so a caller writes
one application; `natAddMono` is reused from `GateIR` rather than restated. -/
theorem costBound_seq {model : CostModel EGate Nat}
    (add : Additive seqOp model) {Pre : Cfg → Prop}
    {i₁ i₂ : Cfg → EGate} {b₁ b₂ : Nat}
    (h₁ : CostBound model Pre i₁ b₁) (h₂ : CostBound model Pre i₂ b₂) :
    CostBound model Pre (fun c => EGate.seq (i₁ c) (i₂ c)) (b₁ + b₂) :=
  CostBound.seq (Sq := seqOp) add (fun h h' => GateIR.natAddMono h h') h₁ h₂

/-- Exact costs compose too — what a resource CLAIM needs, as opposed to what a
resource CONSUMER needs. -/
theorem exactCost_seq {model : CostModel EGate Nat}
    (add : Additive seqOp model) {Pre : Cfg → Prop}
    {i₁ i₂ : Cfg → EGate} {p₁ p₂ : Nat}
    (h₁ : ExactCost model Pre i₁ p₁) (h₂ : ExactCost model Pre i₂ p₂) :
    ExactCost model Pre (fun c => EGate.seq (i₁ c) (i₂ c)) (p₁ + p₂) :=
  ExactCost.seq (Sq := seqOp) add h₁ h₂

/-! ## §5. `SpaceBound` — the slot is ABSENT, and that is recorded, not hidden

`SpaceBound` needs `width : Cfg → C → Nat`, a FUNCTION, not a predicate.  There
is no `EGate.wires`, no `EGate.wireBound` and no `EGate.width` anywhere in
`FormalRV/` — grepped by definition line, not by docstring.  `boundedBy` is a
Prop and cannot serve: it certifies a width the caller SUPPLIES, it does not
compute the width the circuit NEEDS.

So this instance has no `SpaceBound` column.  Writing one would mean inventing a
width function for a measured circuit and then reporting space numbers derived
from it, which is the exact shape of an unfounded resource claim.  The honest
statement is that the slot is empty — as `Contract/README.md` already records
for `SpaceBound` generally. -/

/-! ## §6. The `reset` role is finally non-vacuous

`EGate.mz q` ends wire `q` at the declared value `0`.  It is NOT `ReturnsZero`
in the sense a reversible gadget means it — nothing is restored, the information
is destroyed — and that distinction is the whole reason `ResetSafe` is a
separate obligation.  This is the first constructor in the repo that discharges
it with content. -/

/-- **`EGate.mz` is `ResetSafe` at its measured wire**, unconditionally, at
every configuration and every entry state.  The `clean` and `borrowed` roles are
empty because a measured wire is in neither: it is not returned to `0` by
restoration, and it is not returned to its entry value at all. -/
theorem mz_resetSafe (q : Nat) (inState : Cfg → (Nat → Bool)) :
    ResetSafe (interp inState) (fun _ => True)
      { clean := fun _ _ => False
        borrowed := fun _ _ => False
        reset := fun _ o v => o = wire q ∧ v = 0 }
      (fun _ => EGate.mz q) := by
  rintro c _ o v ⟨rfl, rfl⟩
  show (if EGate.applyNat (EGate.mz q) (inState c) q then 1 else 0) = 0
  show (if Function.update (inState c) q false q then 1 else 0) = 0
  rw [Function.update_self]
  simp

/-- **…and it is NOT `ReturnsZero` for free.**  The contrast, machine-checked:
the SAME wire under the `clean` role would have to come back `0` after ANY
gadget, and `EGate.base (Gate.X q)` refutes that — so the two roles are
genuinely different obligations and `mz_resetSafe` is not a repackaging of a
cleanliness fact this IR gets for nothing. -/
theorem reset_is_not_returnsZero :
    ¬ ReturnsZero (interp (Cfg := Unit) (fun _ => fun _ => false)) (fun _ => True)
        { clean := fun _ o => o = wire 0
          borrowed := fun _ _ => False
          reset := fun _ _ _ => False }
        (fun _ => EGate.base (FormalRV.Framework.Gate.X 0)) := by
  intro h
  have := h () trivial (wire 0) rfl
  exact absurd this (by decide)

end FormalRV.Contract.EGateIR
