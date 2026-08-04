/-
  FormalRV.Arithmetic.ModAddReg.Contracts
  ────────────────────────────────────────
  THE separately-provable certificates for a register-register modular adder.

  ## This file INSTANTIATES; it does not re-declare

  `FormalRV/Contract/Obligation.lean` already carries the whole vocabulary —
  `Interp`, `FunctionalCorrect`, the three workspace obligations, `LayoutSafe`,
  `SpaceBound`, `CostModel C P`, `CostBound`/`ExactCost`, `Refines`/`SameAction`,
  `CertifiedGadget` — IR-agnostic and proof-free, and
  `FormalRV/Contract/Instances/EGateIR.lean` already instantiates it for the measured IR
  (`interp`, `boundedBy`, `tcountModel`, `seqOp`, `costBound_seq`, `mz_resetSafe`).

  So this module supplies ONLY what is specific to this gadget: the call-site configuration, the
  precondition, and the layout data.  Every obligation below is a `Contract.…` applied to those —
  never a new predicate — which is what makes `Contract.Transfer`'s refinement-transfer,
  cross-IR transport and sequential-composition lemmas apply to this gadget for free.

  ⚠ An earlier draft of this file declared its own `WorkspaceRoles` and `CostModel`.  That would
  have been the fifth cost abstraction in the repo and would have cut this gadget off from every
  `Transfer` lemma.  Recorded because the mistake is easy to repeat: the pilot
  (`ControlledModAdd/Contracts.lean`) predates `Contract/` and does declare its own, so copying the
  pilot literally reproduces the duplication it was generalised away from.

  ## What this file imports, and why that is the boundary

  `Spec` (pure) + `Contract` (proof-free obligations) + `EGateIR` (the IR instance).  It does NOT
  import `GidneyModAddReg` — the implementation — so the obligations are stateable before any
  implementation exists, and an implementation module imports this rather than the reverse.
-/
import FormalRV.Arithmetic.ModAddReg.Spec
import FormalRV.Contract.Instances.EGateIR

namespace FormalRV.Arithmetic.ModAddReg

open FormalRV.Contract
open FormalRV.Shor.MeasUncompute (EGate)

/-! ## §1. The call-site configuration

`Contract`'s obligations are indexed by an arbitrary `Cfg`.  For this gadget a call site is the
spec together with the two runtime operands: the accumulator `x` already in the target register and
the addend `b` the read register will be loaded with. -/

/-- **`Config`** — one call site: the spec, the register addend, the accumulator. -/
structure Config where
  /-- The gadget's mathematical parameters. -/
  spec : Spec
  /-- The register addend `b` (what the lookup writes, in biased form). -/
  addend : Nat
  /-- The accumulator `x` already in the target register. -/
  acc : Nat
  deriving Repr, DecidableEq

/-- **`Config.Pre`** — the precondition every semantic certificate is stated under, factored out
once so a consumer discharges it once rather than per certificate. -/
def Config.Pre (c : Config) : Prop :=
  c.spec.Valid ∧ c.spec.Domain c.acc ∧ c.spec.Addend c.addend

/-- **`Config.eval`** — the specified output value at this call site. -/
def Config.eval (c : Config) : Nat := c.spec.eval c.acc c.addend

/-- The biased word the read register must carry — `Spec.biased`, at this call site. -/
def Config.biased (c : Config) : Nat := c.spec.biased c.addend

/-! ## §2. Implementation data

A `Layout` says WHERE things are and HOW WIDE the block is; an `Impl` adds the gate constructor.
Both are deliberately thin: everything else is `Contract`'s. -/

/-- **`Layout`** — the register layout, as the three functions the obligations need: the entry
state a configuration denotes, the target-register decoder, and the declared width. -/
structure Layout where
  /-- The entry state: the encoded accumulator with the biased addend in the read register. -/
  inState : Config → (Nat → Bool)
  /-- The target-register decoder. -/
  targetDecode : Config → (Nat → Bool) → Nat
  /-- The declared block width. -/
  width : Config → Nat

/-- **`Impl`** — a layout together with the gate constructor. -/
structure Impl where
  /-- The register layout. -/
  layout : Layout
  /-- The measured modular-adder gate at a call site. -/
  gate : Config → EGate

/-- The interpretation this gadget's obligations are stated in: the measured IR acting on Boolean
wire states, with the layout supplying the entry state.  `EGateIR.interp`, applied. -/
def Impl.interp (I : Impl) : Interp Config EGate (Nat → Bool) :=
  EGateIR.interp I.layout.inState

/-- The exit state, unfolded to what an `EGate`-level proof sees. -/
theorem Impl.out_eq (I : Impl) (c : Config) :
    I.interp.out I.gate c = EGate.applyNat (I.gate c) (I.layout.inState c) := rfl

/-! ## §3. The certificates

Each is ONE obligation, independently importable and independently provable — and each is a
`Contract.…` applied, so `Contract.Transfer` applies to it unchanged. -/

/-- **`FunctionalCorrect`** — the target register decodes to `Spec.eval`.  The ONLY certificate
that mentions what the gadget computes: nothing about workspace, typing or cost. -/
def FunctionalCorrect (I : Impl) : Prop :=
  Contract.FunctionalCorrect I.interp Config.Pre I.layout.targetDecode Config.eval I.gate

/-- **`ReturnsZero`** — every clean reading comes back `0`. -/
def ReturnsZero (I : Impl) (roles : WorkspaceRoles Config (Nat → Bool)) : Prop :=
  Contract.ReturnsZero I.interp Config.Pre roles I.gate

/-- **`RestoresBorrowed`** — every borrowed reading comes back to its ENTRY value.  At an infinite
borrowed set this is the FRAME condition, which is why it is not fused with `ReturnsZero`. -/
def RestoresBorrowed (I : Impl) (roles : WorkspaceRoles Config (Nat → Bool)) : Prop :=
  Contract.RestoresBorrowed I.interp Config.Pre roles I.gate

/-- **`ResetSafe`** — every measured/reset reading ends at its DECLARED value.  Vacuous for a
reversible gadget; load-bearing here, because this gadget measures (B2.3). -/
def ResetSafe (I : Impl) (roles : WorkspaceRoles Config (Nat → Bool)) : Prop :=
  Contract.ResetSafe I.interp Config.Pre roles I.gate

/-- **`AncillaRestored`** — the *collection* of the three.  A convenience, never the API. -/
def AncillaRestored (I : Impl) (roles : WorkspaceRoles Config (Nat → Bool)) : Prop :=
  Contract.AncillaRestored I.interp Config.Pre roles I.gate

/-! ### The layout obligation is stated at a WEAKER precondition — and that is the point

Typing does not need the spec to be valid, the accumulator to be reduced, or the addend to be
reduced.  Stating `LayoutSafe` at the full `Config.Pre` would make a purely STATIC fact depend on
semantic hypotheses, and a lowering consumer would then have to produce a domain proof to learn a
wire bound.

★ PARITY WITH THE PILOT: `ControlledModAdd/Generic.lean` draws exactly this distinction
(`LayoutSite`, "the pilot's typing obligation genuinely does not need the spec to be valid").  An
earlier draft of this module used `Config.Pre` for all five obligations and merely REMARKED in
`Layout.lean` that only `1 ≤ bits` was used — a comment where the pilot has a definition. -/

/-- The WEAKER precondition the layout certificate actually needs: a non-degenerate width, and
nothing else.  No `Spec.Valid`, no `Domain`, no `Addend`. -/
def Config.LayoutPre (c : Config) : Prop := 1 ≤ c.spec.bits

/-- The full precondition implies the layout one, so a consumer holding `Pre` still gets typing. -/
theorem Config.LayoutPre.of_pre {c : Config} (h : c.Pre) : c.LayoutPre := h.1.1

/-- **`LayoutSafe`** — the emitted `EGate`'s indices are inside the declared width.  Static: never
mentions `applyNat`, `targetDecode` or `eval`, and stated at `LayoutPre`. -/
def LayoutSafe (I : Impl) : Prop :=
  Contract.LayoutSafe (EGateIR.boundedBy I.layout.width) Config.LayoutPre I.gate

/-! ### Cost is SPEC-INDEXED, and that is forced

`Contract.CostBound` quantifies over every admissible configuration with ONE budget.  That is right
for a fixed-size gadget and WRONG here: this adder's cost is `2·(bits+1)` Toffoli, so a single
budget over all widths is either false or vacuous.  The obligations below therefore restrict the
precondition to one spec — which is exactly what the pilot does by taking `s : Spec` as an explicit
argument of `CostBound`.

⚠ Discovered by trying to state the certificate and finding no true instance: the un-indexed form
admits only `budget = ⊤`, i.e. no claim at all.  Recorded because it is a property of the
vocabulary, not of this gadget — any width-parametric gadget hits it. -/

/-- The precondition restricted to ONE spec: what a width-dependent resource claim is stated at. -/
def Config.PreAt (s : Spec) (c : Config) : Prop := c.Pre ∧ c.spec = s

/-- **`CostBound s model budget`** — at spec `s`, a cost-model-parameterised relation.  Never a
field of the correctness bundle (B2.2). -/
def CostBound (I : Impl) (s : Spec) (model : CostModel EGate Nat) (budget : Nat) : Prop :=
  Contract.CostBound model (Config.PreAt s) I.gate budget

/-- **`ExactCost`** — the same, with equality: what a resource CLAIM needs. -/
def ExactCost (I : Impl) (s : Spec) (model : CostModel EGate Nat) (profile : Nat) : Prop :=
  Contract.ExactCost model (Config.PreAt s) I.gate profile

theorem CostBound.of_exact {I s model p} (h : ExactCost I s model p) : CostBound I s model p :=
  fun c hc => le_of_eq (h c hc)

/-- **`SpaceBound`** — the space profile, as a layout fact with no typing and no semantics. -/
def SpaceBound (I : Impl) (q : Nat) : Prop :=
  Contract.SpaceBound (fun c _ => I.layout.width c) Config.Pre I.gate q

/-! ## §4. The optional aggregate

`Certified` merely COLLECTS certificates that already exist.  A consumer needing only cost must be
able to require only cost, or the separation bought above is handed straight back. -/

/-- **`Certified`** — the optional aggregate at one implementation. -/
structure Certified (I : Impl) (s : Spec) (roles : WorkspaceRoles Config (Nat → Bool))
    (model : CostModel EGate Nat) (budget : Nat) : Prop where
  /-- The target decodes to `Spec.eval`. -/
  functional : FunctionalCorrect I
  /-- The workspace is restored, in all three roles. -/
  clean : AncillaRestored I roles
  /-- The emitted term is inside its declared width. -/
  layout : LayoutSafe I
  /-- The emitted term fits the cost budget, at spec `s`. -/
  cost : CostBound I s model budget

theorem Certified.returnsZero {I s roles model budget} (h : Certified I s roles model budget) :
    ReturnsZero I roles := h.clean.1

theorem Certified.resetSafe {I s roles model budget} (h : Certified I s roles model budget) :
    ResetSafe I roles := h.clean.2.2

end FormalRV.Arithmetic.ModAddReg
