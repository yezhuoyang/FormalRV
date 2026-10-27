/-
  FormalRV.Contract.Instances.GateIR
  ──────────────────────────────────
  The reversible-classical IR (`FormalRV.Framework.Gate`) as an INSTANCE of the
  generic contract vocabulary.

  `Contract.Obligation` is deliberately IR-agnostic, so it names no gate, no
  wire and no cost.  This module supplies, once for the whole repo, the data
  that every `Gate`-level gadget certificate needs:

    * the interpretation      — `Gate.applyNat` acting on `Nat → Bool`;
    * the sequential law      — `Gate.seq`, with `run_seq` by `rfl`;
    * the three cost models   — T-count, gate count, depth, each proved
                                ADDITIVE over `Gate.seq`;
    * the static predicate    — `Gate.WellTyped dim`;
    * the wire observation    — a single qubit as a `Nat`-valued reading, with
                                the bridge back to its Boolean form.

  Every `Gate`-level gadget in the repo — Cuccaro's controlled modular adder,
  Gidney's adder, the unary lookup, the windowed multiplier — can now be
  certified through ONE vocabulary instead of restating it.

  ## Layering note

  This module imports `FormalRV.Arithmetic.Correctness` for `Gate.applyNat` and
  `Gate.WellTyped`.  Those are IR-SEMANTICS definitions that happen to be filed
  under `Arithmetic/` (recorded in `TECHNICAL_DEBT.md` §D as a cohesion defect —
  "generic `Gate` lemmas inside specialized files"); they are not gadget
  correctness.  `Contract.Obligation` and `Contract.Transfer` import nothing
  from `FormalRV` at all, so the OBLIGATION layer stays pure and only the
  INSTANCE layer touches an IR — which is the intended shape.
-/
import FormalRV.Contract.Transfer
import FormalRV.Arithmetic.Correctness

namespace FormalRV.Contract.GateIR

open FormalRV.Framework (Gate)
open FormalRV.Arithmetic

universe u

variable {Cfg : Type u}

/-! ## §1. The interpretation

A `Gate`-level certificate is parameterised only by how a call-site
configuration encodes its ENTRY state; the action is always `Gate.applyNat`. -/

/-- **The `Gate` interpretation.**  `inState` is the only per-gadget datum: the
encoding of the configuration's arguments (and the caller's borrowed wires)
onto the Boolean wire state. -/
def interp (inState : Cfg → (Nat → Bool)) : Interp Cfg Gate (Nat → Bool) where
  run := Gate.applyNat
  inState := inState

@[simp] theorem interp_run (inState : Cfg → (Nat → Bool)) :
    (interp inState).run = Gate.applyNat := rfl

@[simp] theorem interp_inState (inState : Cfg → (Nat → Bool)) :
    (interp inState).inState = inState := rfl

/-- The exit state, unfolded to what a `Gate`-level proof actually sees. -/
theorem out_eq (inState : Cfg → (Nat → Bool)) (impl : Cfg → Gate) (c : Cfg) :
    (interp inState).out impl c = Gate.applyNat (impl c) (inState c) := rfl

/-- **The sequencing constructor**, with no interpretation attached — what the
cost column composes over. -/
def seqOp : SeqOp Gate := { seq := Gate.seq }

/-- **The sequential law.**  `Gate.applyNat` on `Gate.seq` is composition of
actions definitionally, so the whole of `Contract.Transfer` §4 — pipeline
functional correctness, pipeline cleanliness, additive cost — is available for
`Gate` at zero proof cost. -/
def sequential (inState : Cfg → (Nat → Bool)) : Sequential (interp inState) where
  toSeqOp := seqOp
  run_seq _ _ _ := rfl

/-! ## §2. Observations

The generic workspace roles read `Nat` off the state, which covers registers
(a decoder) and single wires (0/1) uniformly.  `wire` is the embedding of the
single-wire case, with the bridge lemmas that turn a `Nat`-valued obligation
back into the Boolean statement a gadget proof produces. -/

/-- A single qubit, read as a `Nat`-valued observation. -/
def wire (q : Nat) : (Nat → Bool) → Nat := fun s => if s q then 1 else 0

@[simp] theorem wire_eq_zero_iff (q : Nat) (s : Nat → Bool) :
    wire q s = 0 ↔ s q = false := by
  unfold wire; cases h : s q <;> simp

@[simp] theorem wire_eq_wire_iff (q : Nat) (s t : Nat → Bool) :
    wire q s = wire q t ↔ s q = t q := by
  unfold wire; cases h : s q <;> cases h' : t q <;> simp

/-- A multi-wire register, read through its decoder.  Present so that role
lists mix wires and registers without a coercion. -/
def register (d : (Nat → Bool) → Nat) : (Nat → Bool) → Nat := d

/-! ## §3. Static well-formedness -/

/-- **`wellTyped dim`** — the `LayoutSafe` predicate for `Gate`, at a
configuration-dependent width.  A gadget whose width is a function of its
parameters supplies `dim`; a fixed-width one supplies a constant. -/
def wellTyped (dim : Cfg → Nat) : Cfg → Gate → Prop :=
  fun c g => Gate.WellTyped (dim c) g

/-! ## §4. Cost models

Three concrete models on one IR — the point of `CostModel` carrying a `name`.
Each is proved additive over `Gate.seq`, which is what lets a composite
gadget's cost be assembled from its parts rather than recounted. -/

/-- T-count under the textbook 7-T Toffoli decomposition. -/
def tcountModel : CostModel Gate Nat := { name := "tcount", eval := Gate.tcount }

/-- Total primitive-gate count. -/
def gcountModel : CostModel Gate Nat := { name := "gcount", eval := Gate.gcount }

/-- Sequential depth. -/
def depthModel : CostModel Gate Nat := { name := "depth", eval := Gate.depth }

-- These three took an `inState : Cfg → (Nat → Bool)` that their proofs
-- (`⟨fun _ _ => rfl⟩`) never used: `Additive` was stated over `Sequential φ`, so
-- naming a cost fact required fixing an interpretation.  With `Additive` over
-- `SeqOp` the parameter is gone, and with it the reason a resource claim about
-- `Gate` had to mention a state space at all.
theorem tcountAdditive : Additive seqOp tcountModel := ⟨fun _ _ => rfl⟩

theorem gcountAdditive : Additive seqOp gcountModel := ⟨fun _ _ => rfl⟩

theorem depthAdditive : Additive seqOp depthModel := ⟨fun _ _ => rfl⟩

/-- Monotonicity of `+` on `Nat`, in the exact shape `CostBound.seq` wants.
Supplied here so a `Gate`-level caller never re-derives it. -/
theorem natAddMono {a b d e : Nat} (h₁ : a ≤ b) (h₂ : d ≤ e) : a + d ≤ b + e :=
  Nat.add_le_add h₁ h₂

/-- **Cost bounds compose for `Gate`.**  Fully instantiated so a caller writes
one application, not five. -/
theorem costBound_seq {model : CostModel Gate Nat}
    (add : Additive seqOp model) {Pre : Cfg → Prop}
    {i₁ i₂ : Cfg → Gate} {b₁ b₂ : Nat}
    (h₁ : CostBound model Pre i₁ b₁) (h₂ : CostBound model Pre i₂ b₂) :
    CostBound model Pre (fun c => Gate.seq (i₁ c) (i₂ c)) (b₁ + b₂) :=
  CostBound.seq (Sq := seqOp) add (fun h h' => natAddMono h h') h₁ h₂

end FormalRV.Contract.GateIR
