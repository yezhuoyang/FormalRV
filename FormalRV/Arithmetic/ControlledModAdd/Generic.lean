/-
  FormalRV.Arithmetic.ControlledModAdd.Generic
  ────────────────────────────────────────────
  The Phase-1B pilot's seven certificates ARE the generic ones — proved, not
  asserted.

  `ControlledModAdd/Contracts.lean` established the micro-contract vocabulary,
  but stated every predicate over its own `Spec`/`Impl`/`CallSite`, its own
  `CostModel`, and the `Gate` IR.  `FormalRV/Contract/` restates that
  vocabulary with the gadget, the IR, the state space, the call site and the
  cost profile all as parameters, so a second paper's gadget — in a second IR,
  with a vector cost — uses the same relations instead of a fourth copy.

  This module closes the loop.  For each certificate it exhibits the
  instantiation and proves the two statements **equivalent**:

      ControlledModAdd.FunctionalCorrect s I
        ↔ Contract.FunctionalCorrect (GateIR.interp …) (site precondition) …

  ## Why an equivalence and not a redefinition

  Redefining `ControlledModAdd.FunctionalCorrect := Contract.FunctionalCorrect …`
  would break every proof in `Cuccaro/Functional.lean`, `Ancilla.lean` and
  `Cost.lean`: those `intro x controlIdx control hc`, and the generic form
  binds ONE configuration, not three.  An equivalence costs nothing, touches no
  existing proof, and is a strictly stronger claim than a definitional
  alias — it says the two formulations agree, rather than making them agree by
  fiat.  `#verify_clean` gates every one of them.

  ## What the equivalence buys, concretely

  Every lemma in `Contract.Transfer` now applies to the pilot's already-proven
  certificates: refinement transfer, cross-IR transport (a program-language
  term whose action matches the Cuccaro gate inherits its correctness), and
  sequential composition of certified stages.  None of that had to be proved
  for `ControlledModAdd` specifically, and none of it will have to be proved
  again for the next gadget.

  ## Three deliberate mismatches, stated rather than papered over

  1. **Layout uses a WEAKER precondition than semantics.**  The pilot's
     `LayoutSafe` needs neither `Spec.Valid` nor `Spec.Domain` — typing does not
     depend on the modulus being sized correctly.  The instantiation therefore
     uses `LayoutSite`, not the full `CallSite`, and the equivalence is proved
     at that weaker precondition.  Using `CallSite` would have produced a
     strictly weaker generic statement and hidden the fact.
  2. **`Refines` transfers one way.**  The pilot's `Refines` demands equal
     layouts AND equal action on ALL wire states; the generic one demands equal
     action at admissible configurations.  The pilot's is strictly stronger, so
     only the forward implication holds, and only it is claimed.
  3. **Wire roles become observations.**  The pilot carries `Finset Nat` wire
     sets beside a list of register decoders; generically both are readings
     `(Nat → Bool) → Nat`.  The translation is `GateIR.wire`, and the
     equivalences below are exactly the proof that nothing is lost by it.
-/
import FormalRV.Arithmetic.ControlledModAdd.Contracts
import FormalRV.Contract.Instances.GateIR

namespace FormalRV.Arithmetic.ControlledModAdd.Generic

open FormalRV.Framework (Gate)
open FormalRV.Arithmetic.ControlledModAdd

/-! ## §1. The instantiation

The generic vocabulary quantifies over a single "call-site configuration".  For
a controlled modular adder that configuration is the triple the pilot's
certificates quantify over: the live datum, the caller's control wire, and the
control bit. -/

/-- **`Site`** — one invocation of a controlled modular adder.  This is the
pilot's `Cfg`. -/
structure Site where
  /-- The live accumulator value. -/
  x : Nat
  /-- Where the caller put its control wire. -/
  controlIdx : Nat
  /-- The value of the control bit. -/
  control : Bool

variable (s : Spec) (I : Impl)

/-- The entry state a site denotes: the encoded accumulator with the caller's
control bit written at its wire. -/
def inState : Site → (Nat → Bool) :=
  fun c => I.inState s c.x c.controlIdx c.control

/-- The `Gate`-IR interpretation this gadget's certificates live in. -/
def interp : FormalRV.Contract.Interp Site Gate (Nat → Bool) :=
  FormalRV.Contract.GateIR.interp (inState s I)

/-- The implementation, as a function of the site. -/
def impl : Site → Gate :=
  fun c => I.gate s.bits s.modulus s.addend c.controlIdx

/-- The full semantic precondition — the pilot's `CallSite`. -/
def Pre : Site → Prop := fun c => CallSite I s c.x c.controlIdx

/-- The **weaker** precondition the layout certificate actually needs: no
`Spec.Valid`, no `Spec.Domain`.  See mismatch (1) in the header. -/
def LayoutSite : Site → Prop := fun c =>
  I.layout.controlAllowed s.bits c.controlIdx ∧
    c.controlIdx ≠ I.layout.flagPos s.bits ∧
    c.controlIdx < I.layout.ancillaWidth s.bits

/-- Where the answer is. -/
def decode : Site → (Nat → Bool) → Nat := fun _ st => I.layout.targetDecode s.bits st

/-- What the answer must be. -/
def eval : Site → Nat := fun c => s.eval c.control c.x

/-- The static well-formedness predicate: well-typed at the declared width. -/
def wt : Site → Gate → Prop :=
  FormalRV.Contract.GateIR.wellTyped (fun _ => I.layout.ancillaWidth s.bits)

/-- The pilot's `WorkspaceRoles`, translated to generic observations: each wire
becomes the reading `GateIR.wire`, each register keeps its decoder. -/
noncomputable def roles (R : WorkspaceRoles) :
    FormalRV.Contract.WorkspaceRoles Site (Nat → Bool) :=
  FormalRV.Contract.WorkspaceRoles.ofLists
    (fun c => (R.cleanWires s.bits c.controlIdx).toList.map FormalRV.Contract.GateIR.wire ++
      R.cleanRegisters s.bits c.controlIdx)
    (fun c => (R.borrowedWires s.bits c.controlIdx).toList.map FormalRV.Contract.GateIR.wire)
    (fun c => (R.resetWires s.bits c.controlIdx).toList.map
      (fun q => (FormalRV.Contract.GateIR.wire q, 0)))

/-- The exit state of the generic interpretation is the pilot's `Impl.run`. -/
theorem out_eq (c : Site) :
    (interp s I).out (impl s I) c = I.run s c.x c.controlIdx c.control := rfl

/-! ## §2. The equivalences -/

/-- **Functional correctness.** -/
theorem functionalCorrect_iff :
    FunctionalCorrect s I ↔
      FormalRV.Contract.FunctionalCorrect (interp s I) (Pre s I) (decode s I)
        (eval s) (impl s I) :=
  ⟨fun h c hc => h c.x c.controlIdx c.control hc,
   fun h x controlIdx control hc => h ⟨x, controlIdx, control⟩ hc⟩

/-- **Clean-ancilla restoration.**  The `Finset`-of-wires plus list-of-decoders
presentation and the single list-of-observations presentation carry the same
content — which is what makes the translation lossless rather than convenient. -/
theorem returnsZero_iff (R : WorkspaceRoles) :
    ReturnsZero s I R ↔
      FormalRV.Contract.ReturnsZero (interp s I) (Pre s I) (roles s R) (impl s I) := by
  constructor
  · intro h c hc o ho
    rcases List.mem_append.mp ho with hw | hr
    · rcases List.mem_map.mp hw with ⟨q, hq, rfl⟩
      exact (FormalRV.Contract.GateIR.wire_eq_zero_iff q _).mpr
        ((h c.x c.controlIdx c.control hc).1 q (Finset.mem_toList.mp hq))
    · exact (h c.x c.controlIdx c.control hc).2 o hr
  · intro h x controlIdx control hc
    refine ⟨fun q hq => ?_, fun d hd => ?_⟩
    · have := h ⟨x, controlIdx, control⟩ hc (FormalRV.Contract.GateIR.wire q)
        (List.mem_append.mpr (Or.inl (List.mem_map.mpr
          ⟨q, Finset.mem_toList.mpr hq, rfl⟩)))
      exact (FormalRV.Contract.GateIR.wire_eq_zero_iff q _).mp this
    · exact h ⟨x, controlIdx, control⟩ hc d (List.mem_append.mpr (Or.inr hd))

/-- **Borrowed-wire restoration.** -/
theorem restoresBorrowed_iff (R : WorkspaceRoles) :
    RestoresBorrowed s I R ↔
      FormalRV.Contract.RestoresBorrowed (interp s I) (Pre s I) (roles s R) (impl s I) := by
  constructor
  · intro h c hc o ho
    rcases List.mem_map.mp ho with ⟨q, hq, rfl⟩
    exact (FormalRV.Contract.GateIR.wire_eq_wire_iff q _ _).mpr
      (h c.x c.controlIdx c.control hc q (Finset.mem_toList.mp hq))
  · intro h x controlIdx control hc q hq
    have := h ⟨x, controlIdx, control⟩ hc (FormalRV.Contract.GateIR.wire q)
      (List.mem_map.mpr ⟨q, Finset.mem_toList.mpr hq, rfl⟩)
    exact (FormalRV.Contract.GateIR.wire_eq_wire_iff q _ _).mp this

/-- **Reset safety.** -/
theorem resetSafe_iff (R : WorkspaceRoles) :
    ResetSafe s I R ↔
      FormalRV.Contract.ResetSafe (interp s I) (Pre s I) (roles s R) (impl s I) := by
  constructor
  · intro h c hc o v hp
    rcases List.mem_map.mp hp with ⟨q, hq, hqv⟩
    obtain ⟨rfl, rfl⟩ : o = FormalRV.Contract.GateIR.wire q ∧ v = 0 :=
      ⟨(Prod.mk.injEq _ _ _ _ ▸ hqv).1.symm, (Prod.mk.injEq _ _ _ _ ▸ hqv).2.symm⟩
    exact (FormalRV.Contract.GateIR.wire_eq_zero_iff q _).mpr
      (h c.x c.controlIdx c.control hc q (Finset.mem_toList.mp hq))
  · intro h x controlIdx control hc q hq
    have := h ⟨x, controlIdx, control⟩ hc (FormalRV.Contract.GateIR.wire q) 0
      (List.mem_map.mpr ⟨q, Finset.mem_toList.mpr hq, rfl⟩)
    exact (FormalRV.Contract.GateIR.wire_eq_zero_iff q _).mp this

/-- **The workspace bundle.** -/
theorem ancillaRestored_iff (R : WorkspaceRoles) :
    AncillaRestored s I R ↔
      FormalRV.Contract.AncillaRestored (interp s I) (Pre s I) (roles s R) (impl s I) := by
  constructor
  · exact fun h => ⟨(returnsZero_iff s I R).mp h.1,
      (restoresBorrowed_iff s I R).mp h.2.1, (resetSafe_iff s I R).mp h.2.2⟩
  · exact fun h => ⟨(returnsZero_iff s I R).mpr h.1,
      (restoresBorrowed_iff s I R).mpr h.2.1, (resetSafe_iff s I R).mpr h.2.2⟩

/-- **Layout.**  At the WEAKER `LayoutSite` precondition — the pilot's typing
obligation genuinely does not need the spec to be valid.  The remaining three
conjuncts of the pilot's `LayoutSafe` are static position facts, not
per-invocation obligations, so they stay outside the generic relation. -/
theorem layoutSafe_iff :
    LayoutSafe s I ↔
      (FormalRV.Contract.LayoutSafe (wt s I) (LayoutSite s I) (impl s I) ∧
        I.layout.flagPos s.bits < I.layout.ancillaWidth s.bits ∧
        I.layout.topCarryPos s.bits < I.layout.ancillaWidth s.bits ∧
        I.layout.workspaceUpperBound s.bits ≤ I.layout.ancillaWidth s.bits) :=
  ⟨fun h => ⟨fun c hc => h.1 c.controlIdx hc.1 hc.2.1 hc.2.2, h.2⟩,
   fun h => ⟨fun controlIdx h1 h2 h3 => h.1 ⟨0, controlIdx, false⟩ ⟨h1, h2, h3⟩, h.2⟩⟩

/-! ### Cost

The pilot's `CostModel` is `{name, eval : Gate → Nat}`; the generic one is
`CostModel Gate Nat` — the same record at the same instantiation.  `GateIR`
supplies the three standard models once for every `Gate`-level gadget. -/

/-- The generic model corresponding to a pilot model. -/
def costModel (m : CostModel) : FormalRV.Contract.CostModel Gate Nat :=
  { name := m.name, eval := m.eval }

theorem costBound_iff (m : CostModel) (profile : Nat) :
    CostBound m s I profile ↔
      FormalRV.Contract.CostBound (costModel m) (fun _ => True) (impl s I) profile :=
  ⟨fun h c _ => h c.controlIdx, fun h controlIdx => h ⟨0, controlIdx, false⟩ trivial⟩

theorem exactCost_iff (m : CostModel) (profile : Nat) :
    ExactCost m s I profile ↔
      FormalRV.Contract.ExactCost (costModel m) (fun _ => True) (impl s I) profile :=
  ⟨fun h c _ => h c.controlIdx, fun h controlIdx => h ⟨0, controlIdx, false⟩ trivial⟩

/-- The pilot's three concrete models are `GateIR`'s three concrete models. -/
theorem costModel_tcount : costModel tcountModel = FormalRV.Contract.GateIR.tcountModel := rfl
theorem costModel_gcount : costModel gcountModel = FormalRV.Contract.GateIR.gcountModel := rfl
theorem costModel_depth : costModel depthModel = FormalRV.Contract.GateIR.depthModel := rfl

/-- **Refinement — forward only.**  The pilot's relation is strictly stronger
(equal layouts, equal action on ALL states); see mismatch (2) in the header. -/
theorem refines_of_pilot {high low : Impl} (h : Refines high low) :
    FormalRV.Contract.Refines (interp s high) (Pre s high) (impl s high) (impl s low) := by
  intro c _
  funext f
  exact h.2 s.bits s.modulus s.addend c.controlIdx f

/-! ## §3. The payoff: `Contract.Transfer` now applies to the pilot

Two representative consequences, proved by applying a GENERIC lemma to a
CONTROLLED-MOD-ADD certificate.  Neither statement is re-derived from the
gadget's internals; both come from `Contract/Transfer.lean`. -/

/-- A stronger call-site condition still admits the functional certificate —
generic `mono_pre`, applied to the pilot. -/
theorem functionalCorrect_mono (h : FunctionalCorrect s I) (P' : Site → Prop)
    (hp : ∀ c, P' c → Pre s I c) :
    FormalRV.Contract.FunctionalCorrect (interp s I) P' (decode s I) (eval s) (impl s I) :=
  ((functionalCorrect_iff s I).mp h).mono_pre hp

/-- **Cross-IR transport, available to the pilot for free.**  Any circuit — in
any IR, under any interpretation with the same entry state — whose action
matches the certified Cuccaro gate inherits its functional certificate.  This
is the lemma a future weld against a program-language term or a lowered
`BaseCom` needs, and it is not proved here: it is `Contract.Transfer`'s, used. -/
theorem functionalCorrect_transport {C : Type} (ψ : FormalRV.Contract.Interp Site C (Nat → Bool))
    (j : Site → C) (hin : ∀ c, ψ.inState c = inState s I c)
    (hact : ∀ c, Pre s I c → ψ.run (j c) = (interp s I).run (impl s I c))
    (h : FunctionalCorrect s I) :
    FormalRV.Contract.FunctionalCorrect ψ (Pre s I) (decode s I) (eval s) j :=
  FormalRV.Contract.SameAction.functionalCorrect
    (φ₁ := interp s I) (φ₂ := ψ) (i₁ := impl s I) (i₂ := j)
    hact hin ((functionalCorrect_iff s I).mp h)

end FormalRV.Arithmetic.ControlledModAdd.Generic

-- Axiom-cleanliness gates: the instantiation introduces no new axioms.
#verify_clean FormalRV.Arithmetic.ControlledModAdd.Generic.functionalCorrect_iff
#verify_clean FormalRV.Arithmetic.ControlledModAdd.Generic.returnsZero_iff
#verify_clean FormalRV.Arithmetic.ControlledModAdd.Generic.restoresBorrowed_iff
#verify_clean FormalRV.Arithmetic.ControlledModAdd.Generic.resetSafe_iff
#verify_clean FormalRV.Arithmetic.ControlledModAdd.Generic.ancillaRestored_iff
#verify_clean FormalRV.Arithmetic.ControlledModAdd.Generic.layoutSafe_iff
#verify_clean FormalRV.Arithmetic.ControlledModAdd.Generic.costBound_iff
#verify_clean FormalRV.Arithmetic.ControlledModAdd.Generic.exactCost_iff
#verify_clean FormalRV.Arithmetic.ControlledModAdd.Generic.refines_of_pilot
#verify_clean FormalRV.Arithmetic.ControlledModAdd.Generic.functionalCorrect_transport
