/-
  FormalRV.Arithmetic.ControlledModAdd.Contracts
  ──────────────────────────────────────────────
  THE separately-provable certificates for a controlled modular adder
  (REFACTOR_PLAN_SPEC_DRIVEN.md §B2 / §B2.1).

  Every predicate below is `Prop`-valued, independently importable, and states
  ONE obligation.  Nothing here bundles them: the point of the pilot is that a
  different agent can discharge `FunctionalCorrect` and `CostBound` without
  either one blocking or re-proving the other.

    FunctionalCorrect  — the target register decodes to `Spec.eval`.
    ReturnsZero        — clean ancilla wires/registers come back to 0.   ┐
    RestoresBorrowed   — caller-owned wires come back to their input.    ├ B2.1
    ResetSafe          — measured/reset wires are discardable.           ┘
    AncillaRestored    — the conjunction of the three, for convenience only.
    LayoutSafe         — well-typedness at the declared width + the static
                         layout arithmetic.  (Space/typing, NOT semantics.)
    CostBound/ExactCost— a cost-model-parameterised relation (B2.2).  Pure
                         counting: never mentions `applyNat`, `Spec.eval`, or
                         any correctness statement.
    QubitBound         — the space profile, as a layout fact only.
    Refines            — high-level implementation ↝ low-level implementation.

  **What this module imports.**  `Spec` (pure) plus the *gate IR and its two
  interpretations*: `Gate.applyNat` (Boolean-state action) and
  `Gate.WellTyped` (typing).  Both live in `FormalRV.Arithmetic.Correctness` /
  `FormalRV.Arithmetic.GateToUCom` — that is the IR-and-semantics layer, not a
  gadget-correctness layer.  See `README.md` for the honest statement of what
  "imports no correctness module" can and cannot mean in this repo today.

  Part of the Phase-1B micro-contract pilot.
-/
import FormalRV.Arithmetic.ControlledModAdd.Spec
import FormalRV.Arithmetic.Correctness

namespace FormalRV.Arithmetic.ControlledModAdd

open FormalRV.BQAlgo
open FormalRV.Framework (Gate update)

/-! ## §1. Implementation data

An implementation is a *layout* (how the mathematical registers are laid out on
wires) plus a *gate constructor*.  These fields mirror
`VerifiedShor.ControlledModAdd.ControlledModAddLayout` /
`ControlledModAddImpl` exactly, so the compatibility file
(`Compatibility/ControlledModAddImpl.lean`) is a field-wise copy and the legacy
object is reconstructed, not re-approximated. -/

/-- **`Layout`** — the Level-1 register layout of a controlled modular adder.
Fields are functions of `bits`, so different adders may scale differently. -/
structure Layout where
  /-- Total wire count as a function of the data width `bits`. -/
  ancillaWidth : Nat → Nat
  /-- Position of the comparison-flag wire. -/
  flagPos : Nat → Nat
  /-- Position of the top-carry wire. -/
  topCarryPos : Nat → Nat
  /-- Exclusive upper bound of the in-block workspace. -/
  workspaceUpperBound : Nat → Nat
  /-- Input encoder: `bits`, accumulator value ↦ Boolean wire state. -/
  inputEncode : (bits acc : Nat) → Nat → Bool
  /-- Target-register decoder. -/
  targetDecode : (bits : Nat) → (Nat → Bool) → Nat
  /-- Read/workspace-register decoder. -/
  readDecode : (bits : Nat) → (Nat → Bool) → Nat
  /-- "The caller's control wire is outside the in-block workspace." -/
  controlAllowed : Nat → Nat → Prop

/-- **`Impl`** — a layout together with the gate constructor
`bits, N, c, controlIdx ↦ Gate`. -/
structure Impl where
  /-- The register layout this implementation uses. -/
  layout : Layout
  /-- The controlled modular add-constant gate. -/
  gate : (bits N c controlIdx : Nat) → Gate

/-- The input wire state at a call site: the encoded accumulator `x`, with the
caller's control bit written at `controlIdx`. -/
def Impl.inState (I : Impl) (s : Spec) (x controlIdx : Nat) (control : Bool) :
    Nat → Bool :=
  update (I.layout.inputEncode s.bits x) controlIdx control

/-- The output wire state at a call site. -/
def Impl.run (I : Impl) (s : Spec) (x controlIdx : Nat) (control : Bool) :
    Nat → Bool :=
  Gate.applyNat (I.gate s.bits s.modulus s.addend controlIdx)
    (I.inState s x controlIdx control)

/-- **`CallSite`** — the side conditions shared by every *semantic*
certificate.  Factored out once so the certificates are stated identically and
a consumer discharges the hypotheses once, not per certificate. -/
structure CallSite (I : Impl) (s : Spec) (x controlIdx : Nat) : Prop where
  /-- The spec's sizing conditions hold. -/
  valid : s.Valid
  /-- The live datum is reduced mod `N`. -/
  domain : s.Domain x
  /-- The control wire is outside the in-block workspace. -/
  controlAllowed : I.layout.controlAllowed s.bits controlIdx
  /-- The control wire is not the flag wire. -/
  controlNeFlag : controlIdx ≠ I.layout.flagPos s.bits
  /-- The control wire is inside the declared width. -/
  controlLtWidth : controlIdx < I.layout.ancillaWidth s.bits

/-! ## §2. The functional certificate -/

/-- **`FunctionalCorrect s I`** — the implementation's target register decodes
to the specified value `Spec.eval`.

This is the ONLY certificate that mentions `Spec.eval`.  It says nothing about
ancillas, nothing about typing, nothing about cost. -/
def FunctionalCorrect (s : Spec) (I : Impl) : Prop :=
  ∀ (x controlIdx : Nat) (control : Bool), CallSite I s x controlIdx →
    I.layout.targetDecode s.bits (I.run s x controlIdx control) = s.eval control x

/-! ## §3. The three workspace certificates (B2.1)

`AncillaClean` is not one notion.  A clean ancilla returning to `|0⟩`, a
borrowed wire being restored, and a measured wire being discardable are three
different obligations with three different proof burdens and three different
downstream consumers.  They are kept separate here and only *collected* by
`AncillaRestored`. -/

/-- **`ReturnsZero`** — every wire in `roles.cleanWires` comes back `false`,
and every decoder in `roles.cleanRegisters` reads `0`. -/
def ReturnsZero (s : Spec) (I : Impl) (roles : WorkspaceRoles) : Prop :=
  ∀ (x controlIdx : Nat) (control : Bool), CallSite I s x controlIdx →
    (∀ q ∈ roles.cleanWires s.bits controlIdx,
        I.run s x controlIdx control q = false) ∧
    (∀ d ∈ roles.cleanRegisters s.bits controlIdx,
        d (I.run s x controlIdx control) = 0)

/-- **`RestoresBorrowed`** — every wire in `roles.borrowedWires` comes back to
the value it had on entry.  Note this is stated against `Impl.inState`, not
against `false`: a borrowed wire may be dirty. -/
def RestoresBorrowed (s : Spec) (I : Impl) (roles : WorkspaceRoles) : Prop :=
  ∀ (x controlIdx : Nat) (control : Bool), CallSite I s x controlIdx →
    ∀ q ∈ roles.borrowedWires s.bits controlIdx,
      I.run s x controlIdx control q = I.inState s x controlIdx control q

/-- **`ResetSafe`** — every wire in `roles.resetWires` ends in a known state
(here: `false`), so it may be discarded or recycled without entangling the
live registers.  For a purely reversible gadget this role is empty; it becomes
load-bearing for the measured twin. -/
def ResetSafe (s : Spec) (I : Impl) (roles : WorkspaceRoles) : Prop :=
  ∀ (x controlIdx : Nat) (control : Bool), CallSite I s x controlIdx →
    ∀ q ∈ roles.resetWires s.bits controlIdx,
      I.run s x controlIdx control q = false

/-- **`AncillaRestored`** — the *collection* of the three workspace
certificates.  A convenience only: consumers that need just one should require
just that one (see the consumer table in §B2). -/
def AncillaRestored (s : Spec) (I : Impl) (roles : WorkspaceRoles) : Prop :=
  ReturnsZero s I roles ∧ RestoresBorrowed s I roles ∧ ResetSafe s I roles

theorem AncillaRestored.returnsZero {s I roles}
    (h : AncillaRestored s I roles) : ReturnsZero s I roles := h.1

theorem AncillaRestored.restoresBorrowed {s I roles}
    (h : AncillaRestored s I roles) : RestoresBorrowed s I roles := h.2.1

theorem AncillaRestored.resetSafe {s I roles}
    (h : AncillaRestored s I roles) : ResetSafe s I roles := h.2.2

/-- A gadget with no measured/reset workspace satisfies `ResetSafe`
vacuously. -/
theorem resetSafe_of_no_reset_wires (s : Spec) (I : Impl)
    (roles : WorkspaceRoles)
    (h : ∀ bits controlIdx, roles.resetWires bits controlIdx = ∅) :
    ResetSafe s I roles := by
  intro x controlIdx control _ q hq
  rw [h] at hq
  exact absurd hq (Finset.notMem_empty q)

/-! ## §4. The layout certificate

`LayoutSafe` is the *static* certificate: well-typedness at the declared width
plus the arithmetic relations between the declared positions.  It never
mentions `Gate.applyNat`, `Spec.eval`, or any workspace role's *value* — only
where things live. -/

/-- **`LayoutSafe s I`** — the gate is well-typed at the declared width for
every admissible control index, and the declared positions really are inside
the declared width. -/
def LayoutSafe (s : Spec) (I : Impl) : Prop :=
  (∀ controlIdx, I.layout.controlAllowed s.bits controlIdx →
      controlIdx ≠ I.layout.flagPos s.bits →
      controlIdx < I.layout.ancillaWidth s.bits →
      Gate.WellTyped (I.layout.ancillaWidth s.bits)
        (I.gate s.bits s.modulus s.addend controlIdx)) ∧
    I.layout.flagPos s.bits < I.layout.ancillaWidth s.bits ∧
    I.layout.topCarryPos s.bits < I.layout.ancillaWidth s.bits ∧
    I.layout.workspaceUpperBound s.bits ≤ I.layout.ancillaWidth s.bits

theorem LayoutSafe.wellTyped {s I} (h : LayoutSafe s I) (controlIdx : Nat)
    (h1 : I.layout.controlAllowed s.bits controlIdx)
    (h2 : controlIdx ≠ I.layout.flagPos s.bits)
    (h3 : controlIdx < I.layout.ancillaWidth s.bits) :
    Gate.WellTyped (I.layout.ancillaWidth s.bits)
      (I.gate s.bits s.modulus s.addend controlIdx) := h.1 controlIdx h1 h2 h3

/-- `LayoutSafe` discharges the typing obligation at any `CallSite`. -/
theorem LayoutSafe.wellTyped_of_callSite {s I x controlIdx}
    (h : LayoutSafe s I) (hc : CallSite I s x controlIdx) :
    Gate.WellTyped (I.layout.ancillaWidth s.bits)
      (I.gate s.bits s.modulus s.addend controlIdx) :=
  h.wellTyped controlIdx hc.controlAllowed hc.controlNeFlag hc.controlLtWidth

/-! ## §5. The cost certificates (B2.2)

Cost is a *separate cost-model-parameterised relation*, never a field of the
correctness bundle.  There are many valid cost theorems per implementation
(T-count, gate count, depth, measured resource, …) and a semantic change must
not recompile any of them. -/

/-- **`CostModel`** — a scalar counter on the gate IR. -/
structure CostModel where
  /-- Human-readable name (`"tcount"`, `"gcount"`, `"depth"`, …). -/
  name : String
  /-- The counter. -/
  eval : Gate → Nat

/-- The T-count model. -/
def tcountModel : CostModel := { name := "tcount", eval := Gate.tcount }

/-- The total-gate-count model. -/
def gcountModel : CostModel := { name := "gcount", eval := Gate.gcount }

/-- The sequential-depth model. -/
def depthModel : CostModel := { name := "depth", eval := Gate.depth }

/-- **`CostBound model s I profile`** — under `model`, every instance of the
implementation at spec `s` costs at most `profile`.  Quantified over the
control index because a legitimate implementation's cost must not depend on
where the caller put the control wire. -/
def CostBound (model : CostModel) (s : Spec) (I : Impl) (profile : Nat) : Prop :=
  ∀ controlIdx, model.eval (I.gate s.bits s.modulus s.addend controlIdx) ≤ profile

/-- **`ExactCost`** — the same, with equality. -/
def ExactCost (model : CostModel) (s : Spec) (I : Impl) (profile : Nat) : Prop :=
  ∀ controlIdx, model.eval (I.gate s.bits s.modulus s.addend controlIdx) = profile

theorem CostBound.of_exact {model s I profile}
    (h : ExactCost model s I profile) : CostBound model s I profile :=
  fun controlIdx => le_of_eq (h controlIdx)

theorem CostBound.mono {model s I p q} (h : CostBound model s I p) (hpq : p ≤ q) :
    CostBound model s I q := fun controlIdx => le_trans (h controlIdx) hpq

/-- **`QubitBound s I q`** — the space profile.  Deliberately a *layout* fact
(`ancillaWidth ≤ q`) with no typing and no semantics attached, so a space
estimate does not drag in `Gate.WellTyped`. -/
def QubitBound (s : Spec) (I : Impl) (qubits : Nat) : Prop :=
  I.layout.ancillaWidth s.bits ≤ qubits

/-! ## §6. Refinement -/

/-- **`Refines high low`** — `low` implements `high`: same register layout, and
the same Boolean-state action on every input.  (Cost is deliberately NOT
preserved — that is the whole point of refining to a cheaper circuit.) -/
def Refines (high low : Impl) : Prop :=
  high.layout = low.layout ∧
    ∀ (bits N c controlIdx : Nat) (f : Nat → Bool),
      Gate.applyNat (low.gate bits N c controlIdx) f
        = Gate.applyNat (high.gate bits N c controlIdx) f

theorem Refines.refl (I : Impl) : Refines I I := ⟨rfl, fun _ _ _ _ _ => rfl⟩

theorem Refines.trans {a b c : Impl} (hab : Refines a b) (hbc : Refines b c) :
    Refines a c :=
  ⟨hab.1.trans hbc.1, fun bits N cst controlIdx f =>
    (hbc.2 bits N cst controlIdx f).trans (hab.2 bits N cst controlIdx f)⟩

/-- A `CallSite` for the high-level implementation transports to the
refinement (the layouts are equal). -/
theorem Refines.callSite {high low : Impl} {s x controlIdx}
    (h : Refines high low) (hc : CallSite low s x controlIdx) :
    CallSite high s x controlIdx where
  valid := hc.valid
  domain := hc.domain
  controlAllowed := by rw [h.1]; exact hc.controlAllowed
  controlNeFlag := by rw [h.1]; exact hc.controlNeFlag
  controlLtWidth := by rw [h.1]; exact hc.controlLtWidth

theorem Refines.run_eq {high low : Impl} {s x controlIdx control}
    (h : Refines high low) :
    low.run s x controlIdx control = high.run s x controlIdx control := by
  simp only [Impl.run, Impl.inState, h.1, h.2]

/-- **Transfer: functional correctness descends along a refinement.**  The
payoff of separating certificates: a lowering step re-uses the high-level
functional proof instead of redoing it. -/
theorem Refines.functionalCorrect {high low : Impl} {s : Spec}
    (h : Refines high low) (hf : FunctionalCorrect s high) :
    FunctionalCorrect s low := by
  intro x controlIdx control hc
  rw [h.run_eq, ← h.1]
  exact hf x controlIdx control (h.callSite hc)

/-- **Transfer: clean-ancilla restoration descends along a refinement.** -/
theorem Refines.returnsZero {high low : Impl} {s roles}
    (h : Refines high low) (hz : ReturnsZero s high roles) :
    ReturnsZero s low roles := by
  intro x controlIdx control hc
  rw [h.run_eq]
  exact hz x controlIdx control (h.callSite hc)

/-- **Transfer: borrowed-wire restoration descends along a refinement.** -/
theorem Refines.restoresBorrowed {high low : Impl} {s roles}
    (h : Refines high low) (hb : RestoresBorrowed s high roles) :
    RestoresBorrowed s low roles := by
  intro x controlIdx control hc q hq
  have := hb x controlIdx control (h.callSite hc) q hq
  rw [h.run_eq]
  simpa only [Impl.inState, h.1] using this

/-- **Transfer: reset-safety descends along a refinement.** -/
theorem Refines.resetSafe {high low : Impl} {s roles}
    (h : Refines high low) (hr : ResetSafe s high roles) :
    ResetSafe s low roles := by
  intro x controlIdx control hc
  rw [h.run_eq]
  exact hr x controlIdx control (h.callSite hc)

/-- **Transfer: the whole workspace bundle descends along a refinement.** -/
theorem Refines.ancillaRestored {high low : Impl} {s roles}
    (h : Refines high low) (ha : AncillaRestored s high roles) :
    AncillaRestored s low roles :=
  ⟨h.returnsZero ha.1, h.restoresBorrowed ha.2.1, h.resetSafe ha.2.2⟩

/-- **`QubitBound` descends along a refinement** (the layouts are equal), but
`CostBound` does NOT — deliberately.  Recorded as a theorem so the asymmetry
is machine-checked rather than a comment. -/
theorem Refines.qubitBound {high low : Impl} {s q}
    (h : Refines high low) (hq : QubitBound s high q) : QubitBound s low q := by
  simpa only [QubitBound, h.1] using hq

/-! ## §7. The optional aggregate

`CertifiedGadget` merely *collects* certificates that already exist.  It is a
convenience, not the API: downstream consumers should require the minimum they
need (see §B2's consumer table). -/

/-- **`CertifiedGadget`** — the optional aggregate of the four certificates. -/
structure CertifiedGadget (s : Spec) (I : Impl) (roles : WorkspaceRoles)
    (model : CostModel) (bound : Nat) : Prop where
  /-- The target register computes `Spec.eval`. -/
  functional : FunctionalCorrect s I
  /-- The workspace is restored (all three roles). -/
  clean : AncillaRestored s I roles
  /-- The gate is well-typed at the declared width. -/
  layout : LayoutSafe s I
  /-- The gate fits the cost profile. -/
  cost : CostBound model s I bound

end FormalRV.Arithmetic.ControlledModAdd
