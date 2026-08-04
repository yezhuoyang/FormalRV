/-
  FormalRV.Contract.Transfer
  ──────────────────────────
  The lemmas ABOUT the obligations — kept out of `Contract.Obligation` so that a
  module may import an obligation without importing one line of proof.

  Three families, each of which is the reason the vocabulary is worth sharing:

  1. **Transport along agreement** (§2).  A weld, a compiler-correctness
     theorem or a refinement produces `SameAction`; every semantic obligation
     rides it, in either direction and ACROSS IRs.  This is the contract-level
     form of the "pointwise agreement lifts the headline" workhorse that
     `REFACTOR_PLAN_SPEC_DRIVEN.md` B1.9 asks for at the `f`-seam: prove the
     action once, and the functional and workspace certificates follow without
     re-deriving anything.

  2. **Sequential composition** (§4).  A pipeline of certified stages is
     certified.  Stated over the `Sequential` law rather than over one IR's
     `seq` constructor, so it serves `Gate.seq`, `Circ.seq` and `Com.useq`
     alike.

  3. **Precondition weakening** (§1).  A consumer whose call site satisfies a
     STRONGER condition may still use the certificate.  Trivial, and needed
     constantly, so it is proved once rather than re-`intro`d everywhere.

  What deliberately does NOT transfer, recorded as machine-checked absence
  rather than as prose: `CostBound`, `LayoutSafe` and `SpaceBound` do not
  descend along a refinement — they are properties of the emitted TERM, not of
  its action, and refining to a cheaper or differently-shaped circuit is the
  entire point.  See §3.
-/
import FormalRV.Contract.Obligation

namespace FormalRV.Contract

universe u u₂ v w x

variable {Cfg : Type u} {C C₁ C₂ C₃ : Type v} {S : Type w} {V : Type x}

/-! ## §1. Precondition weakening

Every obligation is antitone in its precondition: strengthening the call-site
condition weakens the obligation, so a certificate proved under a weak
precondition is usable at any stronger one. -/

theorem FunctionalCorrect.mono_pre {φ : Interp Cfg C S} {Pre Pre' : Cfg → Prop}
    {decode : Cfg → S → V} {eval : Cfg → V} {impl : Cfg → C}
    (h : FunctionalCorrect φ Pre decode eval impl) (hp : ∀ c, Pre' c → Pre c) :
    FunctionalCorrect φ Pre' decode eval impl :=
  fun c hc => h c (hp c hc)

theorem ReturnsZero.mono_pre {φ : Interp Cfg C S} {Pre Pre' : Cfg → Prop}
    {roles : WorkspaceRoles Cfg S} {impl : Cfg → C}
    (h : ReturnsZero φ Pre roles impl) (hp : ∀ c, Pre' c → Pre c) :
    ReturnsZero φ Pre' roles impl :=
  fun c hc => h c (hp c hc)

theorem RestoresBorrowed.mono_pre {φ : Interp Cfg C S} {Pre Pre' : Cfg → Prop}
    {roles : WorkspaceRoles Cfg S} {impl : Cfg → C}
    (h : RestoresBorrowed φ Pre roles impl) (hp : ∀ c, Pre' c → Pre c) :
    RestoresBorrowed φ Pre' roles impl :=
  fun c hc => h c (hp c hc)

theorem ResetSafe.mono_pre {φ : Interp Cfg C S} {Pre Pre' : Cfg → Prop}
    {roles : WorkspaceRoles Cfg S} {impl : Cfg → C}
    (h : ResetSafe φ Pre roles impl) (hp : ∀ c, Pre' c → Pre c) :
    ResetSafe φ Pre' roles impl :=
  fun c hc => h c (hp c hc)

theorem AncillaRestored.mono_pre {φ : Interp Cfg C S} {Pre Pre' : Cfg → Prop}
    {roles : WorkspaceRoles Cfg S} {impl : Cfg → C}
    (h : AncillaRestored φ Pre roles impl) (hp : ∀ c, Pre' c → Pre c) :
    AncillaRestored φ Pre' roles impl :=
  ⟨h.1.mono_pre hp, h.2.1.mono_pre hp, h.2.2.mono_pre hp⟩

theorem LayoutSafe.mono_pre {wt : Cfg → C → Prop} {Pre Pre' : Cfg → Prop}
    {impl : Cfg → C} (h : LayoutSafe wt Pre impl) (hp : ∀ c, Pre' c → Pre c) :
    LayoutSafe wt Pre' impl :=
  fun c hc => h c (hp c hc)

theorem CostBound.mono_pre {P : Type x} [LE P] {model : CostModel C P}
    {Pre Pre' : Cfg → Prop} {impl : Cfg → C} {b : P}
    (h : CostBound model Pre impl b) (hp : ∀ c, Pre' c → Pre c) :
    CostBound model Pre' impl b :=
  fun c hc => h c (hp c hc)

/-- **`ExactCost` weakens along the precondition** — the one obligation that was missing a
`mono_pre`, while three live certificates needed it.

`CircEGateRail.lean` ships `segProg_exactCost_tcount` / `_numCCX` / `_gidney`, each stated at
`Pre := fun _ => True` because that is what `by decide` on a concrete circuit gives, and there was
no way to move any of them to a real call-site precondition.  Every sibling obligation had this
lemma; `ExactCost` did not. -/
theorem ExactCost.mono_pre {P : Type x} {model : CostModel C P}
    {Pre Pre' : Cfg → Prop} {impl : Cfg → C} {p : P}
    (h : ExactCost model Pre impl p) (hp : ∀ c, Pre' c → Pre c) :
    ExactCost model Pre' impl p :=
  fun c hc => h c (hp c hc)

theorem PreservesInvariant.mono_pre {φ : Interp Cfg C S} {Pre Pre' : Cfg → Prop}
    {inv : Cfg → S → Prop} {impl : Cfg → C}
    (h : PreservesInvariant φ Pre inv impl) (hp : ∀ c, Pre' c → Pre c) :
    PreservesInvariant φ Pre' inv impl :=
  fun c hc => h c (hp c hc)

/-- **Invariant WEAKENING.**  A gadget certified at a strong invariant is
certified at every weaker one.

This is the companion `mono_pre` above is not: `mono_pre` moves the
PRECONDITION, this moves the INVARIANT, and a consumer that holds a certificate
stated at an opaque gadget-local predicate (`Adder.ancClean`, `kCleanAt`) needs
exactly this to spend it against the invariant its own composite declares.
Without it, `PreservesInvariant` certificates cannot be combined at all unless
every gadget happens to have been stated at the same `inv`. -/
theorem PreservesInvariant.imp {φ : Interp Cfg C S} {Pre : Cfg → Prop}
    {inv inv' : Cfg → S → Prop} {impl : Cfg → C}
    (h : PreservesInvariant φ Pre inv impl)
    (hi : ∀ c s, Pre c → inv c s → inv' c s) :
    PreservesInvariant φ Pre inv' impl :=
  fun c hc => hi c _ hc (h c hc)

/-! ## §1b. CONFIGURATION REINDEXING

The third structural dimension, and the one the layer was missing.  §1 moves the
PRECONDITION and §2 moves the INTERPRETATION; neither moves a certificate
between two different *configuration types*.

Every real seam does exactly that.  A gadget is certified once at its own
natural parameter record — GE2021's QROM reader at `SegCfg`, an adder at its
width, a modular addition at its `Spec` — and is then consumed at a caller's
configuration `Cfg₂` together with a function `r : Cfg₂ → Cfg` saying which
gadget instance each call site invokes.  Before this section every such consumer
re-`intro`d the certificate and re-applied it by hand, which is why GE2021 grew
four `*_of_lowersToReader` transports and Gidney2025 grew five `*_of_weld` ones
that differ only in this bookkeeping.

Each rule below is `fun h c hc => h (r c) hc` — reindexing is definitionally
free, because `(φ.comap r).out (impl ∘ r) c` and `φ.out impl (r c)` are the same
term.  `comap_out` records that, and is the only reason the rest are one-liners.

The cost and layout rules are here too, and they need no `Interp` at all: a
resource fact about the emitted term survives any reindexing, which is the same
asymmetry §3 records for refinement. -/

section Reindex

variable {Cfg₂ : Type u₂}

/-- **The defeq that makes reindexing free.**  Re-indexing the interpretation and
the implementation together does not move the exit state. -/
theorem Interp.comap_out (φ : Interp Cfg C S) (r : Cfg₂ → Cfg) (impl : Cfg → C)
    (c : Cfg₂) : (φ.comap r).out (fun c => impl (r c)) c = φ.out impl (r c) :=
  rfl

/-- **An interpretation IS a reindexing of another** when it shares the action
and its entry state factors through `r`.

This is the bridge every concrete use needs.  A gadget's own certificate is
stated at `Interp` with `inState` the gadget's natural entry state; the caller's
interpretation has a different `inState` that merely *agrees* with it pointwise
after reindexing.  One `Interp` equality then carries all nine obligation
families at once, instead of nine separate entry-state side conditions. -/
theorem Interp.eq_comap {φ : Interp Cfg C S} {ψ : Interp Cfg₂ C S} (r : Cfg₂ → Cfg)
    (hrun : ∀ x s, ψ.run x s = φ.run x s)
    (hin : ∀ c, ψ.inState c = φ.inState (r c)) :
    ψ = φ.comap r := by
  obtain ⟨run, inState⟩ := ψ
  have hr : run = φ.run := funext fun x => funext fun s => hrun x s
  subst hr
  exact congrArg _ (funext hin)

theorem FunctionalCorrect.comap {φ : Interp Cfg C S} {Pre : Cfg → Prop}
    {decode : Cfg → S → V} {eval : Cfg → V} {impl : Cfg → C}
    (h : FunctionalCorrect φ Pre decode eval impl) (r : Cfg₂ → Cfg) :
    FunctionalCorrect (φ.comap r) (fun c => Pre (r c)) (fun c => decode (r c))
      (fun c => eval (r c)) (fun c => impl (r c)) :=
  fun c hc => h (r c) hc

theorem ReturnsZero.comap {φ : Interp Cfg C S} {Pre : Cfg → Prop}
    {roles : WorkspaceRoles Cfg S} {impl : Cfg → C}
    (h : ReturnsZero φ Pre roles impl) (r : Cfg₂ → Cfg) :
    ReturnsZero (φ.comap r) (fun c => Pre (r c)) (roles.comap r)
      (fun c => impl (r c)) :=
  fun c hc => h (r c) hc

theorem RestoresBorrowed.comap {φ : Interp Cfg C S} {Pre : Cfg → Prop}
    {roles : WorkspaceRoles Cfg S} {impl : Cfg → C}
    (h : RestoresBorrowed φ Pre roles impl) (r : Cfg₂ → Cfg) :
    RestoresBorrowed (φ.comap r) (fun c => Pre (r c)) (roles.comap r)
      (fun c => impl (r c)) :=
  fun c hc => h (r c) hc

theorem ResetSafe.comap {φ : Interp Cfg C S} {Pre : Cfg → Prop}
    {roles : WorkspaceRoles Cfg S} {impl : Cfg → C}
    (h : ResetSafe φ Pre roles impl) (r : Cfg₂ → Cfg) :
    ResetSafe (φ.comap r) (fun c => Pre (r c)) (roles.comap r)
      (fun c => impl (r c)) :=
  fun c hc => h (r c) hc

theorem AncillaRestored.comap {φ : Interp Cfg C S} {Pre : Cfg → Prop}
    {roles : WorkspaceRoles Cfg S} {impl : Cfg → C}
    (h : AncillaRestored φ Pre roles impl) (r : Cfg₂ → Cfg) :
    AncillaRestored (φ.comap r) (fun c => Pre (r c)) (roles.comap r)
      (fun c => impl (r c)) :=
  ⟨h.1.comap r, h.2.1.comap r, h.2.2.comap r⟩

theorem PreservesInvariant.comap {φ : Interp Cfg C S} {Pre : Cfg → Prop}
    {inv : Cfg → S → Prop} {impl : Cfg → C}
    (h : PreservesInvariant φ Pre inv impl) (r : Cfg₂ → Cfg) :
    PreservesInvariant (φ.comap r) (fun c => Pre (r c)) (fun c => inv (r c))
      (fun c => impl (r c)) :=
  fun c hc => h (r c) hc

/-- Layout reindexes — and unlike a refinement (§3) it does so unconditionally,
because reindexing does not change the emitted term. -/
theorem LayoutSafe.comap {wt : Cfg → C → Prop} {Pre : Cfg → Prop} {impl : Cfg → C}
    (h : LayoutSafe wt Pre impl) (r : Cfg₂ → Cfg) :
    LayoutSafe (fun c => wt (r c)) (fun c => Pre (r c)) (fun c => impl (r c)) :=
  fun c hc => h (r c) hc

theorem SpaceBound.comap {width : Cfg → C → Nat} {Pre : Cfg → Prop} {impl : Cfg → C}
    {q : Nat} (h : SpaceBound width Pre impl q) (r : Cfg₂ → Cfg) :
    SpaceBound (fun c => width (r c)) (fun c => Pre (r c)) (fun c => impl (r c)) q :=
  fun c hc => h (r c) hc

theorem CostBound.comap {P : Type x} [LE P] {model : CostModel C P}
    {Pre : Cfg → Prop} {impl : Cfg → C} {budget : P}
    (h : CostBound model Pre impl budget) (r : Cfg₂ → Cfg) :
    CostBound model (fun c => Pre (r c)) (fun c => impl (r c)) budget :=
  fun c hc => h (r c) hc

theorem ExactCost.comap {P : Type x} {model : CostModel C P}
    {Pre : Cfg → Prop} {impl : Cfg → C} {p : P}
    (h : ExactCost model Pre impl p) (r : Cfg₂ → Cfg) :
    ExactCost model (fun c => Pre (r c)) (fun c => impl (r c)) p :=
  fun c hc => h (r c) hc

end Reindex

/-- `ReturnsZero` is the special case of `PreservesInvariant` whose invariant is
"every clean reading is 0" — so the two notions are one, and a gadget stating
its workspace obligation either way is speaking the same vocabulary. -/
theorem returnsZero_iff_preservesInvariant {φ : Interp Cfg C S} {Pre : Cfg → Prop}
    {roles : WorkspaceRoles Cfg S} {impl : Cfg → C} :
    ReturnsZero φ Pre roles impl ↔
      PreservesInvariant φ Pre (fun c s => ∀ o, roles.clean c o → o s = 0) impl :=
  Iff.rfl

/-! ### Projections of the aggregate

`CertifiedGadget` COLLECTS; it does not create.  These four make that
machine-checked: everything the aggregate offers is a field that already
existed on its own. -/

theorem AncillaRestored.returnsZero {φ : Interp Cfg C S} {Pre roles impl}
    (h : AncillaRestored φ Pre roles impl) : ReturnsZero φ Pre roles impl := h.1

theorem AncillaRestored.restoresBorrowed {φ : Interp Cfg C S} {Pre roles impl}
    (h : AncillaRestored φ Pre roles impl) : RestoresBorrowed φ Pre roles impl := h.2.1

theorem AncillaRestored.resetSafe {φ : Interp Cfg C S} {Pre roles impl}
    (h : AncillaRestored φ Pre roles impl) : ResetSafe φ Pre roles impl := h.2.2

/-- A gadget with no declared reset workspace satisfies `ResetSafe` vacuously —
the honest reading of an empty role, proved rather than assumed. -/
theorem resetSafe_of_no_reset {φ : Interp Cfg C S} {Pre : Cfg → Prop}
    {roles : WorkspaceRoles Cfg S} {impl : Cfg → C}
    (h : ∀ c o v, ¬ roles.reset c o v) : ResetSafe φ Pre roles impl :=
  fun c _ o v hv => absurd hv (h c o v)

/-- **The frame condition is `RestoresBorrowed`.**  Given a gadget that leaves
every reading outside its declared footprint untouched, the borrowed-restoration
certificate at the "outside the footprint" role holds — no separate frame
vocabulary is needed.  `inFootprint` is the gadget's own declared footprint
predicate. -/
theorem restoresBorrowed_of_frame {φ : Interp Cfg C S} {Pre : Cfg → Prop}
    {impl : Cfg → C} {inFootprint : Cfg → (S → Nat) → Prop}
    (hframe : ∀ c, Pre c → ∀ o, ¬ inFootprint c o →
      o (φ.out impl c) = o (φ.inState c)) :
    RestoresBorrowed φ Pre
      { clean := fun _ _ => False
        borrowed := fun c o => ¬ inFootprint c o
        reset := fun _ _ _ => False } impl :=
  fun c hc o ho => hframe c hc o ho

/-! ## §2. Transport along agreement

`SameAction φ₁ φ₂ Pre i₁ i₂` says the two implementations — possibly in
DIFFERENT IRs — act identically.  Everything semantic rides it. -/

namespace SameAction

variable {φ₁ : Interp Cfg C₁ S} {φ₂ : Interp Cfg C₂ S} {φ₃ : Interp Cfg C₃ S}
variable {Pre : Cfg → Prop} {i₁ : Cfg → C₁} {i₂ : Cfg → C₂} {i₃ : Cfg → C₃}

theorem symm (h : SameAction φ₁ φ₂ Pre i₁ i₂) : SameAction φ₂ φ₁ Pre i₂ i₁ :=
  fun c hc => (h c hc).symm

theorem trans (h₁₂ : SameAction φ₁ φ₂ Pre i₁ i₂) (h₂₃ : SameAction φ₂ φ₃ Pre i₂ i₃) :
    SameAction φ₁ φ₃ Pre i₁ i₃ :=
  fun c hc => (h₂₃ c hc).trans (h₁₂ c hc)

/-- The exit states agree.  Needs the two interpretations to denote the same
ENTRY state — the one thing agreement of the actions cannot supply. -/
theorem out_eq (h : SameAction φ₁ φ₂ Pre i₁ i₂)
    (hin : ∀ c, φ₂.inState c = φ₁.inState c) {c : Cfg} (hc : Pre c) :
    φ₂.out i₂ c = φ₁.out i₁ c := by
  unfold Interp.out
  rw [h c hc, hin c]

/-- **Functional correctness transports across IRs.**  This is the lemma that
makes a weld cheap: prove the actions agree once, and the source's correctness
certificate is the target's. -/
theorem functionalCorrect (h : SameAction φ₁ φ₂ Pre i₁ i₂)
    (hin : ∀ c, φ₂.inState c = φ₁.inState c) {decode : Cfg → S → V} {eval : Cfg → V}
    (hf : FunctionalCorrect φ₁ Pre decode eval i₁) :
    FunctionalCorrect φ₂ Pre decode eval i₂ := by
  intro c hc
  rw [h.out_eq hin hc]
  exact hf c hc

theorem returnsZero (h : SameAction φ₁ φ₂ Pre i₁ i₂)
    (hin : ∀ c, φ₂.inState c = φ₁.inState c) {roles : WorkspaceRoles Cfg S}
    (hz : ReturnsZero φ₁ Pre roles i₁) : ReturnsZero φ₂ Pre roles i₂ := by
  intro c hc o ho
  rw [h.out_eq hin hc]
  exact hz c hc o ho

theorem restoresBorrowed (h : SameAction φ₁ φ₂ Pre i₁ i₂)
    (hin : ∀ c, φ₂.inState c = φ₁.inState c) {roles : WorkspaceRoles Cfg S}
    (hb : RestoresBorrowed φ₁ Pre roles i₁) : RestoresBorrowed φ₂ Pre roles i₂ := by
  intro c hc o ho
  rw [h.out_eq hin hc, hin c]
  exact hb c hc o ho

theorem resetSafe (h : SameAction φ₁ φ₂ Pre i₁ i₂)
    (hin : ∀ c, φ₂.inState c = φ₁.inState c) {roles : WorkspaceRoles Cfg S}
    (hr : ResetSafe φ₁ Pre roles i₁) : ResetSafe φ₂ Pre roles i₂ := by
  intro c hc o v hv
  rw [h.out_eq hin hc]
  exact hr c hc o v hv

theorem preservesInvariant (h : SameAction φ₁ φ₂ Pre i₁ i₂)
    (hin : ∀ c, φ₂.inState c = φ₁.inState c) {inv : Cfg → S → Prop}
    (hi : PreservesInvariant φ₁ Pre inv i₁) : PreservesInvariant φ₂ Pre inv i₂ := by
  intro c hc
  rw [h.out_eq hin hc]
  exact hi c hc

theorem ancillaRestored (h : SameAction φ₁ φ₂ Pre i₁ i₂)
    (hin : ∀ c, φ₂.inState c = φ₁.inState c) {roles : WorkspaceRoles Cfg S}
    (ha : AncillaRestored φ₁ Pre roles i₁) : AncillaRestored φ₂ Pre roles i₂ :=
  ⟨h.returnsZero hin ha.1, h.restoresBorrowed hin ha.2.1, h.resetSafe hin ha.2.2⟩

end SameAction

/-! ### §2b. Transport along agreement MODULO A STATE PROJECTION

`SameAction` equates two `run` functions, so it needs both interpretations to
share one state type.  The repo's real cross-IR seams do not: the program
language's `denote` carries `(qubits, classical bits)` while the measured IR
`EGate` carries qubits alone, and `EGate.mz` DISCARDS the bit it measures, so no
faithful classical component exists to compare against.  `SimulatesVia π` is the
honest relation there — the coarse IR reproduces the fine one on the projection
`π` and makes no claim off it.

Every semantic obligation still rides it, landing at the decoder / observation /
invariant composed with `π`, and the roles come along via `WorkspaceRoles.pull`.
`SameAction` is recovered at `π = id` (`sameAction_iff_simulatesVia_id`), so
this generalises the §2 rail rather than duplicating it.

★ SCOPE, by construction: only obligations that FACTOR THROUGH `π` transport.
An obligation about the part of the fine state `π` forgets — a measured outcome
in the classical register, a feed-forward decision — is outside the image of
`WorkspaceRoles.pull` and cannot be stated here, let alone proved.  That is the
honest reach of a projection rail, and it is enforced by the types. -/

namespace SimulatesVia

variable {S₁ : Type w} {S₂ : Type w} {π : S₁ → S₂}
variable {φ₁ : Interp Cfg C₁ S₁} {φ₂ : Interp Cfg C₂ S₂}
variable {Pre : Cfg → Prop} {i₁ : Cfg → C₁} {i₂ : Cfg → C₂}

/-- The coarse exit state is the projection of the fine one.  As in §2, the
entry states must correspond — agreement of the actions cannot supply it. -/
theorem out_eq (h : SimulatesVia π φ₁ φ₂ Pre i₁ i₂)
    (hin : ∀ c, π (φ₁.inState c) = φ₂.inState c) {c : Cfg} (hc : Pre c) :
    π (φ₁.out i₁ c) = φ₂.out i₂ c := by
  unfold Interp.out
  rw [h c hc, hin c]

/-- **Functional correctness transports along a projection**, landing at the
decoder composed with `π`: the answer is read off the projected state, which is
where the coarse IR's certificate put it. -/
theorem functionalCorrect (h : SimulatesVia π φ₁ φ₂ Pre i₁ i₂)
    (hin : ∀ c, π (φ₁.inState c) = φ₂.inState c)
    {decode : Cfg → S₂ → V} {eval : Cfg → V}
    (hf : FunctionalCorrect φ₂ Pre decode eval i₂) :
    FunctionalCorrect φ₁ Pre (fun c s => decode c (π s)) eval i₁ := by
  intro c hc
  show decode c (π (φ₁.out i₁ c)) = eval c
  rw [h.out_eq hin hc]
  exact hf c hc

theorem returnsZero (h : SimulatesVia π φ₁ φ₂ Pre i₁ i₂)
    (hin : ∀ c, π (φ₁.inState c) = φ₂.inState c) {roles : WorkspaceRoles Cfg S₂}
    (hz : ReturnsZero φ₂ Pre roles i₂) :
    ReturnsZero φ₁ Pre (WorkspaceRoles.pull π roles) i₁ := by
  rintro c hc o ⟨o₂, ho₂, rfl⟩
  show o₂ (π (φ₁.out i₁ c)) = 0
  rw [h.out_eq hin hc]
  exact hz c hc o₂ ho₂

theorem restoresBorrowed (h : SimulatesVia π φ₁ φ₂ Pre i₁ i₂)
    (hin : ∀ c, π (φ₁.inState c) = φ₂.inState c) {roles : WorkspaceRoles Cfg S₂}
    (hb : RestoresBorrowed φ₂ Pre roles i₂) :
    RestoresBorrowed φ₁ Pre (WorkspaceRoles.pull π roles) i₁ := by
  rintro c hc o ⟨o₂, ho₂, rfl⟩
  show o₂ (π (φ₁.out i₁ c)) = o₂ (π (φ₁.inState c))
  rw [h.out_eq hin hc, hin c]
  exact hb c hc o₂ ho₂

/-- **`ResetSafe` transports** — the obligation a MEASURED gadget actually has.
A measured ancilla is not reversibly restored; it ends at a declared value.
This is the transport that a reversible-only rail could not carry. -/
theorem resetSafe (h : SimulatesVia π φ₁ φ₂ Pre i₁ i₂)
    (hin : ∀ c, π (φ₁.inState c) = φ₂.inState c) {roles : WorkspaceRoles Cfg S₂}
    (hr : ResetSafe φ₂ Pre roles i₂) :
    ResetSafe φ₁ Pre (WorkspaceRoles.pull π roles) i₁ := by
  rintro c hc o v ⟨o₂, ho₂, rfl⟩
  show o₂ (π (φ₁.out i₁ c)) = v
  rw [h.out_eq hin hc]
  exact hr c hc o₂ v ho₂

theorem preservesInvariant (h : SimulatesVia π φ₁ φ₂ Pre i₁ i₂)
    (hin : ∀ c, π (φ₁.inState c) = φ₂.inState c) {inv : Cfg → S₂ → Prop}
    (hi : PreservesInvariant φ₂ Pre inv i₂) :
    PreservesInvariant φ₁ Pre (fun c s => inv c (π s)) i₁ := by
  intro c hc
  show inv c (π (φ₁.out i₁ c))
  rw [h.out_eq hin hc]
  exact hi c hc

theorem ancillaRestored (h : SimulatesVia π φ₁ φ₂ Pre i₁ i₂)
    (hin : ∀ c, π (φ₁.inState c) = φ₂.inState c) {roles : WorkspaceRoles Cfg S₂}
    (ha : AncillaRestored φ₂ Pre roles i₂) :
    AncillaRestored φ₁ Pre (WorkspaceRoles.pull π roles) i₁ :=
  ⟨h.returnsZero hin ha.1, h.restoresBorrowed hin ha.2.1, h.resetSafe hin ha.2.2⟩

end SimulatesVia

/-- **`SameAction` IS `SimulatesVia id`.**  Machine-checked, so §2b is a strict
generalisation of §2 and not a parallel vocabulary that merely looks alike —
the same objection this layer's README raises against adding any second notion. -/
theorem sameAction_iff_simulatesVia_id {S : Type w} {φ₁ : Interp Cfg C₁ S}
    {φ₂ : Interp Cfg C₂ S} {Pre : Cfg → Prop} {i₁ : Cfg → C₁} {i₂ : Cfg → C₂} :
    SameAction φ₁ φ₂ Pre i₁ i₂ ↔ SimulatesVia id φ₁ φ₂ Pre i₁ i₂ :=
  ⟨fun h c hc s => by rw [h c hc]; rfl,
   fun h c hc => funext (fun s => (h c hc s).symm)⟩

/-! ### The same-IR special case -/

namespace Refines

variable {φ : Interp Cfg C S} {Pre : Cfg → Prop} {high low mid : Cfg → C}

theorem refl (impl : Cfg → C) : Refines φ Pre impl impl := fun _ _ => rfl

theorem trans (h₁ : Refines φ Pre high mid) (h₂ : Refines φ Pre mid low) :
    Refines φ Pre high low :=
  SameAction.trans h₁ h₂

theorem out_eq (h : Refines φ Pre high low) {c : Cfg} (hc : Pre c) :
    φ.out low c = φ.out high c :=
  SameAction.out_eq h (fun _ => rfl) hc

/-- **Functional correctness descends along a refinement** — the payoff of
separating certificates: a lowering step reuses the high-level functional proof
instead of redoing it. -/
theorem functionalCorrect {decode : Cfg → S → V} {eval : Cfg → V}
    (h : Refines φ Pre high low) (hf : FunctionalCorrect φ Pre decode eval high) :
    FunctionalCorrect φ Pre decode eval low :=
  SameAction.functionalCorrect h (fun _ => rfl) hf

theorem returnsZero {roles : WorkspaceRoles Cfg S} (h : Refines φ Pre high low)
    (hz : ReturnsZero φ Pre roles high) : ReturnsZero φ Pre roles low :=
  SameAction.returnsZero h (fun _ => rfl) hz

theorem restoresBorrowed {roles : WorkspaceRoles Cfg S} (h : Refines φ Pre high low)
    (hb : RestoresBorrowed φ Pre roles high) : RestoresBorrowed φ Pre roles low :=
  SameAction.restoresBorrowed h (fun _ => rfl) hb

theorem resetSafe {roles : WorkspaceRoles Cfg S} (h : Refines φ Pre high low)
    (hr : ResetSafe φ Pre roles high) : ResetSafe φ Pre roles low :=
  SameAction.resetSafe h (fun _ => rfl) hr

theorem ancillaRestored {roles : WorkspaceRoles Cfg S} (h : Refines φ Pre high low)
    (ha : AncillaRestored φ Pre roles high) : AncillaRestored φ Pre roles low :=
  SameAction.ancillaRestored h (fun _ => rfl) ha

end Refines

/-! ## §3. What does NOT descend — the asymmetry, machine-checked

`CostBound`, `LayoutSafe` and `SpaceBound` are properties of the emitted term,
not of its action, so a refinement carries none of them.  Rather than say so in
a comment, the following two facts pin the asymmetry:

* refinement is reflexive on any implementation (§2), so if cost DID descend
  along `Refines`, then any two same-action implementations would have equal
  cost — which is exactly the statement that no optimisation exists;
* the counterexample below exhibits two implementations that refine each other
  and have different cost under a real model, so no such transfer lemma can be
  written. -/

/-- Two implementations of the identity action whose cost differs under the
counting model.  Concrete witness that `CostBound` cannot descend along
`Refines`, and hence that cost must stay a separate relation (B2.2). -/
theorem cost_does_not_descend_along_refines :
    ∃ (φ : Interp Unit Nat Nat) (model : CostModel Nat Nat) (high low : Unit → Nat),
      Refines φ (fun _ => True) high low ∧
        model.eval (high ()) ≠ model.eval (low ()) := by
  refine ⟨⟨fun _ s => s, fun _ => 0⟩, ⟨"gcount", id⟩, fun _ => 1, fun _ => 0, ?_, ?_⟩
  · intro _ _; rfl
  · decide

/-! ## §4. Sequential composition

A pipeline of certified stages is certified.  Stated over the `Sequential` law,
so one proof serves every IR that has a sequencing constructor. -/

namespace Sequential

variable {φ : Interp Cfg C S} (Sq : Sequential φ)

/-- The exit state of a two-stage pipeline: run stage 1 from the entry state,
then stage 2 from there. -/
theorem out_seq (i₁ i₂ : Cfg → C) (c : Cfg) :
    φ.out (fun c => Sq.seq (i₁ c) (i₂ c)) c = φ.run (i₂ c) (φ.out i₁ c) := by
  simp only [Interp.out, Sq.run_seq]

/-- **Composition via an explicit intermediate state.**  The general form: if
stage 1 lands on `mid` and stage 2 takes `mid` to the specified value, the
composite is functionally correct.  No assumption is made about `mid` being any
particular gadget's entry state. -/
theorem functionalCorrect_seq {Pre : Cfg → Prop} {mid : Cfg → S}
    {decode : Cfg → S → V} {eval : Cfg → V} {i₁ i₂ : Cfg → C}
    (h₁ : ∀ c, Pre c → φ.out i₁ c = mid c)
    (h₂ : ∀ c, Pre c → decode c (φ.run (i₂ c) (mid c)) = eval c) :
    FunctionalCorrect φ Pre decode eval (fun c => Sq.seq (i₁ c) (i₂ c)) := by
  intro c hc
  rw [Sq.out_seq, h₁ c hc]
  exact h₂ c hc

/-- **Composition of two independently certified stages.**  The form a caller
actually has: stage 2 was certified in its OWN interpretation `ψ` (same IR,
same action, its own declared entry state), and stage 1's exit state is
precisely that declared entry state.  This is the composition rule the
program-level theorems in `REFACTOR_PLAN_SPEC_DRIVEN.md` B1.6 need — neither
stage's proof mentions the other. -/
theorem functionalCorrect_seq_of_stages {ψ : Interp Cfg C S} {Pre : Cfg → Prop}
    {decode : Cfg → S → V} {eval : Cfg → V} {i₁ i₂ : Cfg → C}
    (hrun : ψ.run = φ.run)
    (hlink : ∀ c, Pre c → φ.out i₁ c = ψ.inState c)
    (h₂ : FunctionalCorrect ψ Pre decode eval i₂) :
    FunctionalCorrect φ Pre decode eval (fun c => Sq.seq (i₁ c) (i₂ c)) := by
  refine Sq.functionalCorrect_seq (mid := fun c => ψ.inState c) hlink ?_
  intro c hc
  have := h₂ c hc
  rwa [Interp.out, hrun] at this

/-- The workspace obligations compose the same way: if stage 1 lands on the
state stage 2 was certified from, stage 2's cleanliness is the composite's. -/
theorem returnsZero_seq_of_stages {ψ : Interp Cfg C S} {Pre : Cfg → Prop}
    {roles : WorkspaceRoles Cfg S} {i₁ i₂ : Cfg → C}
    (hrun : ψ.run = φ.run)
    (hlink : ∀ c, Pre c → φ.out i₁ c = ψ.inState c)
    (h₂ : ReturnsZero ψ Pre roles i₂) :
    ReturnsZero φ Pre roles (fun c => Sq.seq (i₁ c) (i₂ c)) := by
  intro c hc o ho
  rw [Sq.out_seq, hlink c hc]
  have := h₂ c hc o ho
  rwa [Interp.out, hrun] at this

/-- **`ResetSafe` composes exactly as `ReturnsZero` does.**  Sound for the same
reason and only for that reason: a reset reading's obligation is a property of
the EXIT state alone (it must equal a declared value `v`), so stage 1
contributes nothing beyond landing on stage 2's declared entry state.  Stage 1
needs no `ResetSafe` certificate of its own — and must not be given one, since
its reset wires are re-dirtied by stage 2.

⚠ Do NOT copy this shape to `RestoresBorrowed`: see the next theorem. -/
theorem resetSafe_seq_of_stages {ψ : Interp Cfg C S} {Pre : Cfg → Prop}
    {roles : WorkspaceRoles Cfg S} {i₁ i₂ : Cfg → C}
    (hrun : ψ.run = φ.run)
    (hlink : ∀ c, Pre c → φ.out i₁ c = ψ.inState c)
    (h₂ : ResetSafe ψ Pre roles i₂) :
    ResetSafe φ Pre roles (fun c => Sq.seq (i₁ c) (i₂ c)) := by
  intro c hc o v hov
  rw [Sq.out_seq, hlink c hc]
  have := h₂ c hc o v hov
  rwa [Interp.out, hrun] at this

/-- **`RestoresBorrowed` composes — but it needs BOTH stages.**

This is deliberately *not* the shape of the two theorems above, and the
difference is not stylistic.  `ReturnsZero` and `ResetSafe` compare the exit
reading to a CONSTANT, so stage 1 is irrelevant once it has landed on stage 2's
entry state.  `RestoresBorrowed` compares it to `o (φ.inState c)` — the
composite's OWN entry state — and `hlink` pins `ψ.inState c = φ.out i₁ c`,
which is precisely the state the obligation must be carried *away* from.  A
one-sided version would therefore certify the wrong equation.

The proof is the four-step chain
`o (out) = o (ψ.out i₂ c) = o (ψ.inState c) = o (φ.out i₁ c) = o (φ.inState c)`,
using stage 2's certificate for the second step and stage 1's for the last. -/
theorem restoresBorrowed_seq_of_stages {ψ : Interp Cfg C S} {Pre : Cfg → Prop}
    {roles : WorkspaceRoles Cfg S} {i₁ i₂ : Cfg → C}
    (hrun : ψ.run = φ.run)
    (hlink : ∀ c, Pre c → φ.out i₁ c = ψ.inState c)
    (h₁ : RestoresBorrowed φ Pre roles i₁)
    (h₂ : RestoresBorrowed ψ Pre roles i₂) :
    RestoresBorrowed φ Pre roles (fun c => Sq.seq (i₁ c) (i₂ c)) := by
  intro c hc o ho
  rw [Sq.out_seq, hlink c hc]
  have hstage2 : o (ψ.run (i₂ c) (ψ.inState c)) = o (ψ.inState c) := by
    have := h₂ c hc o ho
    rwa [Interp.out] at this
  rw [← hrun, hstage2, ← hlink c hc]
  exact h₁ c hc o ho

/-- The aggregate composes from the three parts, at the same link. -/
theorem ancillaRestored_seq_of_stages {ψ : Interp Cfg C S} {Pre : Cfg → Prop}
    {roles : WorkspaceRoles Cfg S} {i₁ i₂ : Cfg → C}
    (hrun : ψ.run = φ.run)
    (hlink : ∀ c, Pre c → φ.out i₁ c = ψ.inState c)
    (h₁ : RestoresBorrowed φ Pre roles i₁)
    (h₂ : AncillaRestored ψ Pre roles i₂) :
    AncillaRestored φ Pre roles (fun c => Sq.seq (i₁ c) (i₂ c)) :=
  ⟨Sq.returnsZero_seq_of_stages hrun hlink h₂.1,
   Sq.restoresBorrowed_seq_of_stages hrun hlink h₁ h₂.2.1,
   Sq.resetSafe_seq_of_stages hrun hlink h₂.2.2⟩

/-- **A workspace invariant survives a pipeline.**  Stage 1 must establish it,
and stage 2 must preserve it FROM ANY state satisfying it — which is exactly
the shape a re-usable gadget's own restoration theorem has.  This is the rule
that makes "call the gadget twice" legal without re-proving anything. -/
theorem preservesInvariant_seq {Pre : Cfg → Prop} {inv : Cfg → S → Prop}
    {i₁ i₂ : Cfg → C}
    (h₁ : ∀ c, Pre c → inv c (φ.out i₁ c))
    (h₂ : ∀ c s, Pre c → inv c s → inv c (φ.run (i₂ c) s)) :
    PreservesInvariant φ Pre inv (fun c => Sq.seq (i₁ c) (i₂ c)) := by
  intro c hc
  rw [Sq.out_seq]
  exact h₂ c _ hc (h₁ c hc)

end Sequential

/-! ## §4b. LOOP / FOLD COMPOSITION

§4 is BINARY.  A binary law does not compose a loop, and every real program in
this repo is a `forRange` — over windows, over bits, over primes.  Until this
section each paper carried its own copy of the same three-line `List.foldl`
induction, once per column: GE2021 has one for the value column
(`Fold/Functional.mulAddFold_accumulates`) and another for the workspace column
(`Fold/Workspace.mulAddFold_preserves`), and Gidney2025 needs the same shape
again.  This repo's own audit records the gap as "no ancilla LOOP rule anywhere
= the real blocker".

Two rules, because a loop crosses in exactly two ways:

* **an INVARIANT** — something true before each iteration and true after it;
* **an ACCUMULATION** — a reading that each iteration *moves* by a per-index
  amount, so what crosses the loop is a SUM.

★ THE ACCUMULATION RULE CARRIES THE INVARIANT, and that is not decoration.  The
∀-state accumulation rule (`inv = fun _ => True`) is TRUE and, on any body whose
value theorem needs a precondition, instantiable only at `word ≡ 0` — GE2021
found this adversarially, not from the type checker: at the all-`false` state a
lookup's control is low, the read writes nothing, and the ∀-state hypothesis
then asserts `X = X + word k`.  `accumulates_foldRun_trivial` records the
degenerate form as the `inv = True` instance so that the trap is on the record
rather than in a comment.

The accumulator is `Nat` rather than an arbitrary `AddCommMonoid` deliberately:
both audited papers accumulate wire-decodes, and admitting an algebra typeclass
here would put `Mathlib.Algebra` underneath every module that merely wants to
STATE a loop obligation.  `Contract/Obligation.lean`'s import surface is
`Mathlib.Order.Basic` and nothing else, and it stays that way. -/

section Loop

variable {S' : Type w}

@[simp] theorem foldRun_nil (step : Nat → S' → S') (s : S') :
    foldRun step [] s = s := rfl

theorem foldRun_cons (step : Nat → S' → S') (k : Nat) (ks : List Nat) (s : S') :
    foldRun step (k :: ks) s = foldRun step ks (step k s) := rfl

/-- **★★★ AN INVARIANT CROSSES A LOOP — with the step hypothesis restricted to
the indices actually visited.**

The `k ∈ ks` guard is not decoration.  A loop body's precondition routinely
DEPENDS ON THE INDEX — "this window's wires avoid that band", "this stage's
source register is below that base" — and holds for the trip range and for no
other `k`.  Demanding preservation at every `k : Nat` would then be unprovable,
and a caller would fall back to a hand-rolled induction, which is exactly what
`Audit/Gidney2025/.../CleanBodyWellTyped.lean` did.

★ `S'` is any type, not just a state space.  Gidney2025's consumer folds over
`Gate` — the accumulated TERM — with `Avoids p` as the invariant, so this rule
crosses a syntactic fold as readily as a semantic one. -/
theorem invariant_foldRun_mem {step : Nat → S' → S'} {inv : S' → Prop} :
    ∀ (ks : List Nat), (∀ k, k ∈ ks → ∀ t, inv t → inv (step k t)) →
      ∀ (s : S'), inv s → inv (foldRun step ks s) := by
  intro ks
  induction ks with
  | nil => exact fun _ s hs => hs
  | cons k ks ih =>
      intro hpres s hs
      exact ih (fun k' hk' t ht => hpres k' (by simp [hk']) t ht)
        (step k s) (hpres k (by simp) s hs)

/-- **★★★ AN INVARIANT CROSSES A LOOP.**  If every iteration re-establishes
`inv`, then so does the whole fold, over any index list.  The unguarded form,
for the common case where the body's step is index-uniform. -/
theorem invariant_foldRun {step : Nat → S' → S'} {inv : S' → Prop}
    (hpres : ∀ k t, inv t → inv (step k t)) :
    ∀ (ks : List Nat) (s : S'), inv s → inv (foldRun step ks s) :=
  fun ks => invariant_foldRun_mem ks (fun k _ t ht => hpres k t ht)

/-- **★★★ AN ACCUMULATION CROSSES A LOOP.**  If, at every state satisfying the
invariant, iteration `k` moves the reading `d` up by `word k`, then the whole
fold moves it up by `Σ_{k ∈ ks} word k`.

This is the rule both papers were re-deriving.  It knows nothing about circuits,
registers, tables or layouts — only that each iteration adds something. -/
theorem accumulates_foldRun {step : Nat → S' → S'} {inv : S' → Prop}
    {d : S' → Nat} {word : Nat → Nat}
    (hpres : ∀ k t, inv t → inv (step k t))
    (hstep : ∀ k t, inv t → d (step k t) = d t + word k) :
    ∀ (ks : List Nat) (s : S'), inv s →
      d (foldRun step ks s) = d s + ((ks.map word).sum) := by
  intro ks
  induction ks with
  | nil => intro s _; simp
  | cons k ks ih =>
      intro s hs
      rw [foldRun_cons, ih (step k s) (hpres k s hs), hstep k s hs,
        List.map_cons, List.sum_cons]
      omega

/-- **★★ THE BOUNDED ACCUMULATION RULE** — `hpres`/`hstep` required only at the indices the fold
visits.

⚠ `invariant_foldRun_mem` (`:714`) already exists for the invariant column; this is the missing twin for
the accumulation column, and the asymmetry was load-bearing.  A per-iteration step whose proof rests on a
LAYOUT bound holds for the indices a loop actually visits and fails beyond them — so with the ∀-`k` rule
above it cannot be fed to the fold at all, even though the fold never reaches the failing index.

★ Concretely, in GE2021: the loaded window geometry frames the sub-tree control wire at every window
EXCEPT `k = 71`, where the control coincides with that window's high power-product base.  `numWin = 2`, so
the fold never goes near it — but `accumulates_foldRun`'s ∀-`k` hypothesis is unsatisfiable regardless. -/
theorem accumulates_foldRun_mem {step : Nat → S' → S'} {inv : S' → Prop}
    {d : S' → Nat} {word : Nat → Nat} :
    ∀ (ks : List Nat),
      (∀ k, k ∈ ks → ∀ t, inv t → inv (step k t)) →
      (∀ k, k ∈ ks → ∀ t, inv t → d (step k t) = d t + word k) →
      ∀ (s : S'), inv s → d (foldRun step ks s) = d s + ((ks.map word).sum) := by
  intro ks
  induction ks with
  | nil => intro _ _ s _; simp
  | cons k ks ih =>
      intro hpres hstep s hs
      rw [foldRun_cons,
        ih (fun j hj => hpres j (List.mem_cons_of_mem k hj))
           (fun j hj => hstep j (List.mem_cons_of_mem k hj))
           (step k s) (hpres k (List.mem_cons_self ..) s hs),
        hstep k (List.mem_cons_self ..) s hs, List.map_cons, List.sum_cons]
      omega

/-- **★ The ∀-state accumulation rule is the `inv = True` instance** — so it is
not a second theorem, it is the degenerate one.  See the warning above: this is
the form that forces `word ≡ 0` on any body with a real precondition. -/
theorem accumulates_foldRun_trivial {step : Nat → S' → S'}
    {d : S' → Nat} {word : Nat → Nat}
    (hstep : ∀ k t, d (step k t) = d t + word k) :
    ∀ (ks : List Nat) (s : S'), d (foldRun step ks s) = d s + ((ks.map word).sum) :=
  fun ks s => accumulates_foldRun (inv := fun _ => True) (fun _ _ _ => trivial)
    (fun k t _ => hstep k t) ks s trivial

end Loop

/-! ## §5. Cost algebra

Cost bounds compose additively when the model is additive over sequencing.
Monotonicity of `+` is taken as an explicit hypothesis rather than a typeclass
so the lemma is stable across Mathlib's ordered-algebra reorganisations and
usable for resource VECTORS whose order is componentwise. -/

theorem CostBound.of_exact {P : Type x} [Preorder P] {model : CostModel C P}
    {Pre : Cfg → Prop} {impl : Cfg → C} {p : P}
    (h : ExactCost model Pre impl p) : CostBound model Pre impl p :=
  fun c hc => le_of_eq (h c hc)

theorem CostBound.mono {P : Type x} [Preorder P] {model : CostModel C P}
    {Pre : Cfg → Prop} {impl : Cfg → C} {p q : P}
    (h : CostBound model Pre impl p) (hpq : p ≤ q) : CostBound model Pre impl q :=
  fun c hc => le_trans (h c hc) hpq

/-- **Cost bounds add over sequencing.**  `hmono` is the order's compatibility
with `+`; for `P = Nat` it is `Nat.add_le_add`, for a resource vector it is the
componentwise version.

★ Stated over `SeqOp`, so NO `Interp` — hence no `Cfg`-indexed state space and no
`inState` — is needed to compose a resource claim.  `Cfg` still appears, but only
as the index of the precondition and the implementations, never as the domain of
an interpretation. -/
theorem CostBound.seq {P : Type x} [Add P] [LE P]
    {Sq : SeqOp C} {model : CostModel C P} (add : Additive Sq model)
    (hmono : ∀ {a b d e : P}, a ≤ b → d ≤ e → a + d ≤ b + e)
    {Pre : Cfg → Prop} {i₁ i₂ : Cfg → C} {b₁ b₂ : P}
    (h₁ : CostBound model Pre i₁ b₁) (h₂ : CostBound model Pre i₂ b₂) :
    CostBound model Pre (fun c => Sq.seq (i₁ c) (i₂ c)) (b₁ + b₂) := by
  intro c hc
  show model.eval (Sq.seq (i₁ c) (i₂ c)) ≤ b₁ + b₂
  rw [add.eval_seq]
  exact hmono (h₁ c hc) (h₂ c hc)

/-- Exact costs add over sequencing — no order needed, and no interpretation. -/
theorem ExactCost.seq {P : Type x} [Add P]
    {Sq : SeqOp C} {model : CostModel C P} (add : Additive Sq model)
    {Pre : Cfg → Prop} {i₁ i₂ : Cfg → C} {p₁ p₂ : P}
    (h₁ : ExactCost model Pre i₁ p₁) (h₂ : ExactCost model Pre i₂ p₂) :
    ExactCost model Pre (fun c => Sq.seq (i₁ c) (i₂ c)) (p₁ + p₂) := by
  intro c hc
  show model.eval (Sq.seq (i₁ c) (i₂ c)) = p₁ + p₂
  rw [add.eval_seq, h₁ c hc, h₂ c hc]

/-! ## §6. Assembling and destructing the aggregate -/

/-- The aggregate is exactly the conjunction of its parts — it adds no content.
Stated so the claim "`CertifiedGadget` is a convenience, not the API" is
machine-checked. -/
theorem certifiedGadget_iff {P : Type x} [LE P] {φ : Interp Cfg C S}
    {Pre : Cfg → Prop} {decode : Cfg → S → V} {eval : Cfg → V}
    {roles : WorkspaceRoles Cfg S} {wt : Cfg → C → Prop} {model : CostModel C P}
    {budget : P} {impl : Cfg → C} :
    CertifiedGadget φ Pre decode eval roles wt model budget impl ↔
      (FunctionalCorrect φ Pre decode eval impl ∧ AncillaRestored φ Pre roles impl ∧
        LayoutSafe wt Pre impl ∧ CostBound model Pre impl budget) :=
  ⟨fun h => ⟨h.functional, h.clean, h.layout, h.cost⟩,
   fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

/-! ## §7. COMPILER CERTIFICATES — the composition laws

`Obligation` §9 states the four compiler obligations; this section proves the
laws that make them worth sharing.  Each one mirrors something a concrete
descent (`FormalRV/Descent/`) proved by hand, generalised away from that
descent's IRs:

| proved by hand                        | here                              |
|---------------------------------------|-----------------------------------|
| `S_Seq` (the `[S-Seq]` rule)          | `CompilesTo.seq`                  |
| `soundAt` (18 rule applications)      | `CompilerRules.sound`             |
| `toPPM?_eq` (`rots?` then `lowerFlat`)| `CompilesTo.comp`                 |
| `toPPM?_magicT`                       | `Anchored.comp` + `no_erasure`    |
| `prod_dist_le` (telescoping)          | `ApproxCompiles.trans` / `.seq`   |
| `toPPMSym_elab`                       | `ParametricSquare.compilesSoundly`|

Two negative results are proved rather than asserted, in the same spirit as
`cost_does_not_descend_along_refines` above: `compilesSoundly_not_compilesTo`
(the biconditional form of compiler soundness is FALSE) and
`erasing_compiler_is_not_anchored` (the anchor is the obligation an erasing
compiler cannot fake). -/

section Compiler

variable {Ctx : Type u} {Src Tgt Ref Par : Type v}

/-! ### §7a. Precondition weakening — as for every obligation above. -/

theorem CompilesTo.mono_pre {Pre Pre' : Src → Prop} {f : Src → Option Tgt}
    {g : Src → Option Ref} {φ : Ref → Tgt}
    (h : CompilesTo Pre f g φ) (hp : ∀ s, Pre' s → Pre s) : CompilesTo Pre' f g φ :=
  fun s hs => h s (hp s hs)

theorem CompilesSoundly.mono_pre {Pre Pre' : Src → Prop} {f : Src → Option Tgt}
    {g : Src → Option Ref} {φ : Ref → Tgt}
    (h : CompilesSoundly Pre f g φ) (hp : ∀ s, Pre' s → Pre s) :
    CompilesSoundly Pre' f g φ :=
  fun s t hs => h s t (hp s hs)

theorem Anchored.mono_pre {P : Type x} {srcCost : CostModel Src (Option P)}
    {tgtCost : CostModel Tgt P} {Pre Pre' : Src → Prop} {f : Src → Option Tgt}
    (h : Anchored srcCost tgtCost Pre f) (hp : ∀ s, Pre' s → Pre s) :
    Anchored srcCost tgtCost Pre' f :=
  fun s t hs => h s t (hp s hs)

theorem AnchoredBy.mono_pre {P : Type x} [LE P] {srcCost : CostModel Src (Option P)}
    {tgtCost : CostModel Tgt P} {Pre Pre' : Src → Prop} {f : Src → Option Tgt}
    (h : AnchoredBy srcCost tgtCost Pre f) (hp : ∀ s, Pre' s → Pre s) :
    AnchoredBy srcCost tgtCost Pre' f :=
  fun s t hs => h s t (hp s hs)

theorem ApproxCompiles.mono_pre {T : Type v} {P : Type x} [Preorder P] {dev : T → T → P}
    {f g : Src → T} {Pre Pre' : Src → Prop} {eps : Src → P}
    (h : ApproxCompiles dev f g Pre eps) (hp : ∀ s, Pre' s → Pre s) :
    ApproxCompiles dev f g Pre' eps :=
  fun s hs => h s (hp s hs)

theorem ParametricSquare.mono_pre {Pre Pre' : Src → Prop} {fp : Src → Option Par}
    {elaborate : Par → Tgt} {fg : Src → Option Tgt}
    (h : ParametricSquare Pre fp elaborate fg) (hp : ∀ s, Pre' s → Pre s) :
    ParametricSquare Pre' fp elaborate fg :=
  fun s p hs => h s p (hp s hs)

/-! ### §7b. `CompilesTo` versus `CompilesSoundly`

The equational form implies the one-directional form, and the converse is
FALSE.  Which is the right primitive therefore depends on whether the two routes
share a domain of definition, and the answer is recorded as a theorem, not as a
style guide. -/

theorem CompilesTo.compilesSoundly {Pre : Src → Prop} {f : Src → Option Tgt}
    {g : Src → Option Ref} {φ : Ref → Tgt} (h : CompilesTo Pre f g φ) :
    CompilesSoundly Pre f g φ := by
  intro s t hs ht
  rw [h s hs] at ht
  cases hg : g s with
  | none => rw [hg] at ht; exact absurd ht (by simp)
  | some r =>
      rw [hg] at ht
      simp only [Option.map_some, Option.some.injEq] at ht
      exact ⟨r, rfl, ht.symm⟩

/-- **The biconditional form of compiler soundness is FALSE**, so the
one-directional obligation is not a weakening for convenience.

The witness is the shape found in the real descent: an EMPTY loop whose body
does not compile.  The ground route's fold never runs the body and returns
`some []`; the parametric compiler refuses and returns `none`.  Every
`CompilesSoundly` obligation is discharged vacuously, and `CompilesTo` is
outright false. -/
theorem compilesSoundly_not_compilesTo :
    ∃ (Pre : Unit → Prop) (f : Unit → Option Nat) (g : Unit → Option Nat) (φ : Nat → Nat),
      CompilesSoundly Pre f g φ ∧ ¬ CompilesTo Pre f g φ := by
  refine ⟨fun _ => True, fun _ => none, fun _ => some 0, id, ?_, ?_⟩
  · intro s t _ ht; exact absurd ht (by simp)
  · intro h; exact absurd (h () trivial) (by simp)

/-! ### §7c. The rule-by-rule shape

`Generated` is a fact about the SOURCE LANGUAGE — the five introduction rules
below are its whole interface, and they mention no compiler.  `CompilerRules`
is the per-compiler half.  `CompilerRules.sound` is the ASSEMBLY step, proved
once here instead of once per compiler. -/

namespace Generated

variable {G : SrcGrammar Ctx Src} {ctx : Ctx} {s a b : Src}

theorem leaf (h : G.leaf s) : Generated G ctx s := fun _ hQ => hQ.1 ctx s h

theorem seq (h₁ : Generated G ctx a) (h₂ : Generated G ctx b) :
    Generated G ctx (G.seqOp.seq a b) :=
  fun Q hQ => hQ.2.1 ctx a b (h₁ Q hQ) (h₂ Q hQ)

theorem wrap (w : G.Wrap) (h : Generated G (G.move w ctx) b) :
    Generated G ctx (G.wrapSrc w b) :=
  fun Q hQ => hQ.2.2.1 w ctx b (h Q hQ)

theorem branch (br : G.Br) (h₁ : Generated G ctx a) (h₂ : Generated G ctx b) :
    Generated G ctx (G.branch br a b) :=
  fun Q hQ => hQ.2.2.2.1 br ctx a b (h₁ Q hQ) (h₂ Q hQ)

theorem loop (l : G.Loop) (h : ∀ k : Nat, Generated G (G.enter l k ctx) b) :
    Generated G ctx (G.loop l b) :=
  fun Q hQ => hQ.2.2.2.2 l ctx b (fun k => h k Q hQ)

end Generated

/-- **★ THE ASSEMBLY STEP.**  A compiler that discharges the five rule
obligations satisfies its local obligation at every generated source program.

This is what "one rule application per constructor" becomes once the shape is a
type: the constructor walk lives in `Generated` (compiler-independent, proved
once per IR), and a compiler contributes exactly five proofs however many
constructors the IR has. -/
theorem CompilerRules.sound {G : SrcGrammar Ctx Src} {Ob : Ctx → Src → Prop}
    (R : CompilerRules G Ob) {ctx : Ctx} {s : Src} (h : Generated G ctx s) : Ob ctx s :=
  h Ob ⟨R.R_leaf, R.R_seq, R.R_wrap, R.R_branch, R.R_loop⟩

/-- `CompilerRules` is exactly closure under the grammar — it adds no content,
in the same sense `certifiedGadget_iff` records for the gadget aggregate. -/
theorem compilerRules_iff_closed {G : SrcGrammar Ctx Src} {Ob : Ctx → Src → Prop} :
    CompilerRules G Ob ↔ Closed G Ob :=
  ⟨fun R => ⟨R.R_leaf, R.R_seq, R.R_wrap, R.R_branch, R.R_loop⟩,
   fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩

/-- **`[C-Seq]`, abstractly.**  A compiler that is a sequencing homomorphism,
against a reference route that is also one, and a dictionary `φ` that is a
sequencing morphism, satisfies the composite obligation as soon as it satisfies
the two local ones.

`SeqOp` appears on all THREE sides (source, reference, target) and no `Interp`
appears anywhere: the rule is about the constructors. -/
theorem CompilesTo.seq {SqS : SeqOp Src} {SqT : SeqOp Tgt} {SqR : SeqOp Ref}
    {f : Src → Option Tgt} {g : Src → Option Ref} {φ : Ref → Tgt}
    (hf : CompilesSeq SqS SqT f) (hg : CompilesSeq SqS SqR g)
    (hφ : ∀ r r', φ (SqR.seq r r') = SqT.seq (φ r) (φ r'))
    {a b : Src} (ha : f a = (g a).map φ) (hb : f b = (g b).map φ) :
    f (SqS.seq a b) = (g (SqS.seq a b)).map φ := by
  rw [hf a b, hg a b, ha, hb]
  cases g a with
  | none => simp
  | some r =>
      cases g b with
      | none => simp
      | some r' => simp [hφ]

/-! ### §7d. Two compiler stages compose

The descent's `toPPM?` is `rots?` followed by `lowerFlat`; the general shape is
that a two-stage pipeline's reference route is the two reference routes
threaded through the first stage's dictionary.  `hpre` is the one thing the
composition cannot supply: that stage 1's output lands inside stage 2's
fragment. -/

theorem CompilesTo.comp {A B D R₁ R₂ : Type v}
    {Pre₁ : A → Prop} {Pre₂ : B → Prop}
    {f₁ : A → Option B} {g₁ : A → Option R₁} {φ₁ : R₁ → B}
    {f₂ : B → Option D} {g₂ : B → Option R₂} {φ₂ : R₂ → D}
    (h₁ : CompilesTo Pre₁ f₁ g₁ φ₁) (h₂ : CompilesTo Pre₂ f₂ g₂ φ₂)
    (hpre : ∀ a r, Pre₁ a → g₁ a = some r → Pre₂ (φ₁ r)) :
    CompilesTo Pre₁ (fun a => (f₁ a).bind f₂)
      (fun a => (g₁ a).bind (fun r => g₂ (φ₁ r))) φ₂ := by
  intro a ha
  show (f₁ a).bind f₂ = ((g₁ a).bind (fun r => g₂ (φ₁ r))).map φ₂
  rw [h₁ a ha]
  cases hg : g₁ a with
  | none => simp
  | some r => simpa using h₂ (φ₁ r) (hpre a r ha hg)

/-! ### §7e. The resource anchor

`Anchored` chains along a pipeline, and — the point of the obligation — cannot
be satisfied by a compiler that throws the program away. -/

theorem Anchored.anchoredBy {P : Type x} [Preorder P] {srcCost : CostModel Src (Option P)}
    {tgtCost : CostModel Tgt P} {Pre : Src → Prop} {f : Src → Option Tgt}
    (h : Anchored srcCost tgtCost Pre f) : AnchoredBy srcCost tgtCost Pre f :=
  fun s t hs ht => ⟨tgtCost.eval t, h s t hs ht, le_refl _⟩

/-- **Anchors chain.**  Source predicts the middle stage's count, the middle
stage predicts the target's; therefore the source predicts the target's.  The
middle model appears totally on the left of stage 2 (`asPartial`), which is what
`CostModel.asPartial` exists for. -/
theorem Anchored.comp {P : Type x} {A B D : Type v}
    {srcCost : CostModel A (Option P)} {midCost : CostModel B P} {tgtCost : CostModel D P}
    {Pre₁ : A → Prop} {Pre₂ : B → Prop} {f₁ : A → Option B} {f₂ : B → Option D}
    (h₁ : Anchored srcCost midCost Pre₁ f₁)
    (h₂ : Anchored midCost.asPartial tgtCost Pre₂ f₂)
    (hpre : ∀ a b, Pre₁ a → f₁ a = some b → Pre₂ b) :
    Anchored srcCost tgtCost Pre₁ (fun a => (f₁ a).bind f₂) := by
  intro a t ha hf0
  have hf : (f₁ a).bind f₂ = some t := hf0
  show srcCost.eval a = some (tgtCost.eval t)
  cases hb : f₁ a with
  | none =>
      rw [show (f₁ a).bind f₂ = none by rw [hb]; rfl] at hf
      exact absurd hf (by simp)
  | some b =>
      have hf' : f₂ b = some t := by rw [show (f₁ a).bind f₂ = f₂ b by rw [hb]; rfl] at hf; exact hf
      exact (h₁ a b ha hb).trans (h₂ b t (hpre a b ha hb) hf')

/-- **The anchor pins the target's count to the source's prediction** — there is
no slack for a compiler to lose work in. -/
theorem Anchored.no_erasure {P : Type x} {srcCost : CostModel Src (Option P)}
    {tgtCost : CostModel Tgt P} {Pre : Src → Prop} {f : Src → Option Tgt}
    (h : Anchored srcCost tgtCost Pre f) {s : Src} {t : Tgt} {p : P}
    (hs : Pre s) (hf : f s = some t) (hp : srcCost.eval s = some p) :
    tgtCost.eval t = p := by
  have := (h s t hs hf).symm.trans hp
  exact (Option.some.inj this)

/-- **★ THE ERASING COMPILER IS EXCLUDED, machine-checked.**  A compiler that
emits the same empty artifact for every source satisfies every structural law
and every count-composition law; it fails `Anchored` on the very first source
whose predicted cost is nonzero, because the right-hand side of the anchor is
computed from the SOURCE.

This is the fact `toPPM?_magicT` buys at the concrete level, stated here as a
property of the vocabulary rather than of one descent. -/
theorem erasing_compiler_is_not_anchored :
    ∃ (srcCost : CostModel Nat (Option Nat)) (tgtCost : CostModel Nat Nat)
      (f : Nat → Option Nat),
      (∀ s, f s = some 0) ∧ ¬ Anchored srcCost tgtCost (fun _ => True) f := by
  refine ⟨⟨"tcount", fun n => some n⟩, ⟨"magicT", id⟩, fun _ => some 0, fun _ => rfl, ?_⟩
  intro h
  exact absurd (h 1 0 trivial rfl) (by simp)

/-! ### §7f. Approximate compilation

The deviation is abstract, so the triangle inequality and the monotonicity of
`+` are EXPLICIT hypotheses: neither is provable for an arbitrary `dev`, and a
typeclass would hide which of them a given instance actually supplies. -/

theorem ApproxCompiles.mono_eps {T : Type v} {P : Type x} [Preorder P] {dev : T → T → P}
    {f g : Src → T} {Pre : Src → Prop} {e e' : Src → P}
    (h : ApproxCompiles dev f g Pre e) (he : ∀ s, Pre s → e s ≤ e' s) :
    ApproxCompiles dev f g Pre e' :=
  fun s hs => le_trans (h s hs) (he s hs)

/-- **Approximate stages compose, and the budgets ADD.**  The triangle
inequality is a parameter because it is a property of the chosen deviation, not
of this vocabulary. -/
theorem ApproxCompiles.trans {T : Type v} {P : Type x} [Preorder P] [Add P]
    {dev : T → T → P} {f g k : Src → T} {Pre : Src → Prop} {e₁ e₂ : Src → P}
    (htri : ∀ x y z, dev x z ≤ dev x y + dev y z)
    (hmono : ∀ {x y z w : P}, x ≤ y → z ≤ w → x + z ≤ y + w)
    (h₁ : ApproxCompiles dev f g Pre e₁) (h₂ : ApproxCompiles dev g k Pre e₂) :
    ApproxCompiles dev f k Pre (fun s => e₁ s + e₂ s) :=
  fun s hs => le_trans (htri _ _ _) (hmono (h₁ s hs) (h₂ s hs))

/-- **The telescoping rule, at one sequencing node.**  Replacing the parts of a
composite costs at most the sum of the replacements — the abstract content of
`Descent.Approx.prod_dist_le`, with the operator norm replaced by the
sub-additivity hypothesis `hsub` that a norm supplies.

Stated pointwise at one node rather than over a whole product, because that is
the form that is true for an arbitrary `dev`: iterating it is the caller's
induction, and `ApproxCompiles.trans` is available for the other direction. -/
theorem ApproxCompiles.seq {T : Type v} {P : Type x} [Preorder P] [Add P]
    {dev : T → T → P} {SqS : SeqOp Src} {SqT : SeqOp T}
    {f g : Src → T} {Pre : Src → Prop} {e : Src → P}
    (hsub : ∀ x x' y y', dev (SqT.seq x y) (SqT.seq x' y') ≤ dev x x' + dev y y')
    (hmono : ∀ {x y z w : P}, x ≤ y → z ≤ w → x + z ≤ y + w)
    (hf : ∀ x y, f (SqS.seq x y) = SqT.seq (f x) (f y))
    (hg : ∀ x y, g (SqS.seq x y) = SqT.seq (g x) (g y))
    (h : ApproxCompiles dev f g Pre e) {a b : Src} (hpa : Pre a) (hpb : Pre b) :
    dev (f (SqS.seq a b)) (g (SqS.seq a b)) ≤ e a + e b := by
  rw [hf, hg]
  exact le_trans (hsub _ _ _ _) (hmono (h a hpa) (h b hpb))

/-! ### §7g. The parametric route inherits the ground route's certificates

This is the payoff of `ParametricSquare`: the parametric compiler is proved
correct with NO new semantics, by composing the square with whatever the ground
route already carries. -/

/-- **★ Soundness is inherited.**  The parametric route, elaborated, is sound
against the ground route's own reference — one-directionally, which is exactly
the strength the square provides. -/
theorem ParametricSquare.compilesSoundly {Pre : Src → Prop} {fp : Src → Option Par}
    {elaborate : Par → Tgt} {fg : Src → Option Tgt} {g : Src → Option Ref} {φ : Ref → Tgt}
    (hsq : ParametricSquare Pre fp elaborate fg) (hgr : CompilesTo Pre fg g φ) :
    CompilesSoundly Pre (fun s => (fp s).map elaborate) g φ := by
  intro s t hs ht0
  have ht : (fp s).map elaborate = some t := ht0
  show ∃ r, g s = some r ∧ t = φ r
  cases hp : fp s with
  | none => rw [show (fp s).map elaborate = none by rw [hp]; rfl] at ht; exact absurd ht (by simp)
  | some p =>
      have ht' : t = elaborate p := by
        rw [show (fp s).map elaborate = some (elaborate p) by rw [hp]; rfl] at ht
        exact (Option.some.inj ht).symm
      have h2 := hgr s hs
      rw [hsq s p hs hp] at h2
      cases hgs : g s with
      | none => rw [hgs] at h2; exact absurd h2 (by simp)
      | some r =>
          rw [hgs] at h2
          simp only [Option.map_some, Option.some.injEq] at h2
          exact ⟨r, rfl, ht'.trans h2⟩

/-- **★ The resource anchor is inherited too** — so a parametric compiler needs
no resource proof of its own. -/
theorem ParametricSquare.anchored {P : Type x} {srcCost : CostModel Src (Option P)}
    {tgtCost : CostModel Tgt P} {Pre : Src → Prop} {fp : Src → Option Par}
    {elaborate : Par → Tgt} {fg : Src → Option Tgt}
    (hsq : ParametricSquare Pre fp elaborate fg)
    (ha : Anchored srcCost tgtCost Pre fg) :
    Anchored srcCost tgtCost Pre (fun s => (fp s).map elaborate) := by
  intro s t hs ht0
  have ht : (fp s).map elaborate = some t := ht0
  show srcCost.eval s = some (tgtCost.eval t)
  cases hp : fp s with
  | none => rw [show (fp s).map elaborate = none by rw [hp]; rfl] at ht; exact absurd ht (by simp)
  | some p =>
      have ht' : t = elaborate p := by
        rw [show (fp s).map elaborate = some (elaborate p) by rw [hp]; rfl] at ht
        exact (Option.some.inj ht).symm
      subst ht'
      exact ha s _ hs (hsq s p hs hp)

/-- The compiler aggregate is exactly the conjunction of its parts, as
`certifiedGadget_iff` is for the gadget aggregate. -/
theorem certifiedCompiler_iff {P : Type x} {Pre : Src → Prop} {f : Src → Option Tgt}
    {g : Src → Option Ref} {φ : Ref → Tgt} {srcCost : CostModel Src (Option P)}
    {tgtCost : CostModel Tgt P} :
    CertifiedCompiler Pre f g φ srcCost tgtCost ↔
      (CompilesTo Pre f g φ ∧ Anchored srcCost tgtCost Pre f) :=
  ⟨fun h => ⟨h.sound, h.anchor⟩, fun h => ⟨h.1, h.2⟩⟩

end Compiler

end FormalRV.Contract
