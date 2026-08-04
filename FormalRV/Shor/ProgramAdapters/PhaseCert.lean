/-
  FormalRV.Shor.ProgramAdapters.PhaseCert
  ══════════════════════════════════════════════════════════════════════════════
  ★★★★★★ **THE UNIVERSAL GADGET CERTIFICATE, GENERALISED FROM ±1 SIGNS TO ARBITRARY PHASES.**

  `SignedGadgetCert.GadgetCert` makes spec-driven proving STRUCTURAL: `Pre` and `Rel` are FIELDS, so
  reading a certificate tells you what was proved without reading a proof, and `comp` takes the
  interface condition `A.Matches B` as a required ARGUMENT rather than a convention.  That design is
  adopted here wholesale; only one thing changes.

  ## ⚠★★★★★ WHY A GENERALISATION WAS NEEDED — a shape error, caught before any proof

  `GadgetCert.map : SMap` carries `sg : (Nat → Bool) → Bool`, and `SignedBasisAction`
  (`SignedBasisAction.lean:72-74`) reads it as

      uc_eval u * f_to_vec dim f = sgn (σ f) • f_to_vec dim (π f),   sgn false = 1, sgn true = -1

  so a `GadgetCert` can only certify gadgets whose basis action is a permutation with a **±1** sign.

  A QFT ladder step is `Circ.cphase a b k = ctrl a (Rz b k)`, which applies `exp(-i·π/2^k)`.  That is
  `±1` only for `k = 0`; at `k = 1` it is `-i` and at `k ≥ 2` it is not even a fourth root of unity.

  ⇒ **The ideal-QFT exponent read cannot be given a `GadgetCert` at all.**  Not "is hard to" — the
  record has no field that can hold its phase.  This is precisely the class of error the structural
  discipline exists to expose: the certificate's SHAPE is wrong for the gadget, and that is visible
  from the record definition, before a single proof is attempted.  A convention ("write the spec
  first") could not have caught it, because the spec would have been written in prose.

  ## What changes, and what does not

  * `Bool` sign ↦ `ℝ` ANGLE, composing by ADDITION where signs composed by `xor` (`sgn_xor` becomes
    `Complex.exp` of a sum).  This is the only change to the algebra.
  * `phase` becomes a RELATION `Phase : (Nat → Bool) → ℝ → Prop` rather than the fixed
    `map.sg f = false`.  A gadget must now SAY what phase it contributes, not merely promise none —
    which is the whole content of a Fourier ladder.
  * `Pre`, `Rel`, `Matches`, `comp`-takes-`h` are unchanged, deliberately.

  Nothing is orphaned: `PhaseCert.ofGadgetCert` embeds every existing certificate, and
  `ofGadgetCert_map_pm` proves the translation is faithful on the permutation, so the two stacks
  present their specifications the same way and there remains ONE entry point.
-/
import FormalRV.Shor.ProgramAdapters.SignedGadgetCert
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

namespace FormalRV.Shor.ProgramAdapters.SignedBasis

open FormalRV.Framework
open FormalRV.BQAlgo

set_option autoImplicit false

/-! ## §1. PHASED MAPS -/

/-- A phased basis map: the permutation `pm`, together with the ANGLE `ph` the gadget contributes on
each input state.  The physical phase is `Complex.exp (ph f * Complex.I)`. -/
structure PMap where
  /-- The angle contributed on this input state. -/
  ph : (Nat → Bool) → Real
  /-- The basis permutation. -/
  pm : (Nat → Bool) → (Nat → Bool)

/-- Composition, `a` first.  Angles ADD, the second read at the state the first produced — the
generalisation of `SMap.comp`'s `xor`. -/
def PMap.comp (a b : PMap) : PMap :=
  ⟨fun f => a.ph f + b.ph (a.pm f), fun f => b.pm (a.pm f)⟩

/-- The identity phased map: no angle, no motion. -/
def PMap.id : PMap := ⟨fun _ => 0, fun f => f⟩

@[simp] theorem PMap.comp_id_left (m : PMap) : PMap.id.comp m = m := by
  cases m; simp [PMap.comp, PMap.id]

@[simp] theorem PMap.comp_id_right (m : PMap) : m.comp PMap.id = m := by
  cases m; simp [PMap.comp, PMap.id]

/-- **★ Composition of phased maps is ASSOCIATIVE** — the property that makes a ladder's angle
independent of how its steps are bracketed. -/
theorem PMap.comp_assoc (a b c : PMap) : (a.comp b).comp c = a.comp (b.comp c) := by
  simp [PMap.comp, add_assoc]

/-! ## §2. ★★★★★★ THE CERTIFICATE -/

/-- **THE UNIVERSAL PHASED GADGET CERTIFICATE.**

A gadget may enter a phase-carrying chain only by producing one of these.  `Pre`, `Rel` and `Phase`
are FIELDS: reading the certificate tells you which states are accepted, what is guaranteed about
the output, and what phase is contributed — without reading any proof. -/
structure PhaseCert where
  /-- The gadget's phased map. -/
  map : PMap
  /-- ★ THE PRECONDITION — the states this gadget is claimed to handle. -/
  Pre : (Nat → Bool) → Prop
  /-- ★ THE VALUE GUARANTEE — a relation, so a gadget may under-specify. -/
  Rel : (Nat → Bool) → (Nat → Bool) → Prop
  /-- ★ THE PHASE GUARANTEE — what angle is contributed, as a relation on `(state, angle)`.
  A relation rather than an equation so a gadget may constrain the phase only where it must. -/
  Phase : (Nat → Bool) → Real → Prop
  /-- The value proof. -/
  value : ∀ f, Pre f → Rel f (map.pm f)
  /-- The phase proof: the contributed angle satisfies the stated guarantee. -/
  phase : ∀ f, Pre f → Phase f (map.ph f)

/-- **The interface condition — one gadget's guarantee must establish the next one's
precondition.**  `comp` cannot be formed without it. -/
def PhaseCert.Matches (A B : PhaseCert) : Prop :=
  ∀ f g, A.Pre f → A.Rel f g → B.Pre g

/-- Sequential composition.  `h : A.Matches B` is a required ARGUMENT, so the pre/post match is
discharged in the open rather than assumed by reusing one encoding on both sides. -/
def PhaseCert.comp (A B : PhaseCert) (h : A.Matches B) : PhaseCert where
  map := A.map.comp B.map
  Pre := A.Pre
  Rel := fun f k => ∃ g, A.Rel f g ∧ B.Rel g k
  Phase := fun f θ => ∃ α β, A.Phase f α ∧ B.Phase (A.map.pm f) β ∧ θ = α + β
  value := fun f hf =>
    ⟨A.map.pm f, A.value f hf, B.value _ (h f _ hf (A.value f hf))⟩
  phase := fun f hf =>
    ⟨A.map.ph f, B.map.ph (A.map.pm f), A.phase f hf,
     B.phase _ (h f _ hf (A.value f hf)), rfl⟩

@[simp] theorem PhaseCert.comp_map (A B : PhaseCert) (h : A.Matches B) :
    (A.comp B h).map = A.map.comp B.map := rfl

@[simp] theorem PhaseCert.comp_pre (A B : PhaseCert) (h : A.Matches B) :
    (A.comp B h).Pre = A.Pre := rfl

/-- The identity certificate: accepts everything, changes nothing, contributes no angle. -/
def PhaseCert.id : PhaseCert where
  map := PMap.id
  Pre := fun _ => True
  Rel := fun f g => g = f
  Phase := fun _ θ => θ = 0
  value := fun _ _ => rfl
  phase := fun _ _ => rfl

/-! ## §3. RETROFIT — every `GadgetCert` is a `PhaseCert`, so nothing is orphaned -/

/-- A ±1 sign as an angle: `false ↦ 0`, `true ↦ π`. -/
noncomputable def signAngle (b : Bool) : Real := if b then Real.pi else 0

/-- **Every existing `GadgetCert` presents as a `PhaseCert`.**

The permutation is carried across unchanged; the sign becomes an angle in `{0, π}`; and the phase
guarantee becomes "the contributed angle is `0`", which is exactly what `GadgetCert.phase`
(`map.sg f = false`) says. -/
noncomputable def PhaseCert.ofGadgetCert (C : GadgetCert) : PhaseCert where
  map := ⟨fun f => signAngle (C.map.sg f), C.map.pm⟩
  Pre := C.Pre
  Rel := C.Rel
  Phase := fun _ θ => θ = 0
  value := C.value
  phase := fun f hf => by simp [signAngle, C.phase f hf]

/-- ★ **The retrofit is FAITHFUL on the permutation** — the certificate's map is the gadget's map,
so a `PhaseCert` obtained this way is about the same object and not a lookalike. -/
theorem ofGadgetCert_map_pm (C : GadgetCert) :
    (PhaseCert.ofGadgetCert C).map.pm = C.map.pm := rfl

/-- ...and faithful on the specification fields too. -/
theorem ofGadgetCert_pre_rel (C : GadgetCert) :
    (PhaseCert.ofGadgetCert C).Pre = C.Pre ∧ (PhaseCert.ofGadgetCert C).Rel = C.Rel :=
  ⟨rfl, rfl⟩

/-- ★ **The interface condition transports** — matching is a statement about `Pre`/`Rel` only, and
those are carried across unchanged, so a chain that composed before still composes. -/
theorem ofGadgetCert_matches (A B : GadgetCert) (h : A.Matches B) :
    (PhaseCert.ofGadgetCert A).Matches (PhaseCert.ofGadgetCert B) := h

/-! ## §4. ⚠ THE GATE GENUINELY BLOCKS — negative controls

A composition gate that never refuses is decoration.  §4 mirrors `SignedGadgetCert`'s controls:
one certificate that CANNOT compose with itself, and one real pair that CAN. -/

/-- A certificate demanding wire 0 CLEAR and guaranteeing it SET, contributing a quarter turn —
a phase no `GadgetCert` can express, which is the point. -/
noncomputable def quarterFlipCert : PhaseCert where
  map := ⟨fun _ => Real.pi / 4, fun f => Function.update f 0 true⟩
  Pre := fun f => f 0 = false
  Rel := fun _ g => g 0 = true
  Phase := fun _ θ => θ = Real.pi / 4
  value := fun _ _ => by simp
  phase := fun _ _ => rfl

/-- Its inverse-facing partner: demands wire 0 SET, guarantees it CLEAR. -/
noncomputable def quarterUnflipCert : PhaseCert where
  map := ⟨fun _ => -(Real.pi / 4), fun f => Function.update f 0 false⟩
  Pre := fun f => f 0 = true
  Rel := fun _ g => g 0 = false
  Phase := fun _ θ => θ = -(Real.pi / 4)
  value := fun _ _ => by simp
  phase := fun _ _ => rfl

/-- ⚠ **THE GATE BLOCKS A BAD CHAIN.**  `quarterFlipCert` guarantees wire 0 is SET but demands it
CLEAR, so it cannot follow itself — `comp` is unformable here, and that is enforced by the type. -/
theorem quarterFlipCert_does_not_match_itself : ¬ quarterFlipCert.Matches quarterFlipCert := by
  intro h
  have := h (fun _ => false) (fun _ => true) rfl rfl
  simp [quarterFlipCert] at this

/-- ...and it is NOT vacuously shut: a genuine pair does compose. -/
theorem quarterFlip_then_unflip_matches : quarterFlipCert.Matches quarterUnflipCert := by
  intro f g _ hrel
  exact hrel

/-- ⚠ **The phase guarantee is not trivial** — `quarterFlipCert` contributes π/4, which is neither
`0` nor `π`, so it lies outside `GadgetCert`'s expressible range entirely.  This is the theorem that
justifies the generalisation existing. -/
theorem quarterFlipCert_phase_is_not_a_sign :
    quarterFlipCert.map.ph (fun _ => false) ≠ 0
    ∧ quarterFlipCert.map.ph (fun _ => false) ≠ Real.pi := by
  constructor
  · show Real.pi / 4 ≠ 0
    have := Real.pi_pos; intro hc; linarith
  · show Real.pi / 4 ≠ Real.pi
    have := Real.pi_pos; intro hc; linarith

/-- ★ **Angles ACCUMULATE across a composition** — the phase of a chain is the sum of its steps'.
The generalisation of `sgn_xor`, and what makes a Fourier ladder's total phase computable from its
per-step certificates. -/
theorem comp_phase_adds (A B : PhaseCert) (h : A.Matches B) (f : Nat → Bool) :
    (A.comp B h).map.ph f = A.map.ph f + B.map.ph (A.map.pm f) := rfl

/-- The worked instance: flip-then-unflip contributes ZERO net angle, by cancellation. -/
theorem quarterFlip_unflip_comp_phase (f : Nat → Bool) :
    (quarterFlipCert.comp quarterUnflipCert quarterFlip_then_unflip_matches).map.ph f = 0 := by
  show Real.pi / 4 + -(Real.pi / 4) = 0
  ring


/-! ## §5. ★★★★★ CHAINS — folding a welded sequence into ONE certificate

A skeleton is only useful if the stages actually compose.  §5 supplies the primitive: a list of
certificates together with a proof that consecutive ones weld, folded into a single certificate for
the whole run.  Everything here is paper-agnostic and gadget-agnostic. -/

/-- ★ **Welding is transitive through a composite.**  If `a` welds to `b` and `b` to `c`, then the
COMPOSITE `a ⨾ b` welds to `c`.

This is the lemma that makes chains longer than two possible at all: without it, folding a chain
left-to-right would strand the weld obligation for the tail. -/
theorem comp_matches (a b c : PhaseCert) (hab : a.Matches b) (hbc : b.Matches c) :
    (a.comp b hab).Matches c := by
  rintro f k hf ⟨g, hag, hbk⟩
  exact hbc g k (hab f g hf hag) hbk

/-- The welds of a chain: every consecutive pair matches. -/
def ChainWelds : List PhaseCert → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a.Matches b ∧ ChainWelds (b :: rest)

/-- **Fold a welded chain into one certificate.**

The weld proofs are CONSUMED here — that is the point of the discipline: a chain cannot be folded
unless every interface obligation has been discharged, and the folded certificate then carries the
whole run's `Pre`, `Rel` and `Phase` as fields. -/
def foldChain : (cs : List PhaseCert) → ChainWelds cs → PhaseCert
  | [], _ => PhaseCert.id
  | [c], _ => c
  | a :: b :: rest, h =>
      foldChain (a.comp b h.1 :: rest)
        (match rest, h with
         | [], _ => trivial
         | _ :: _, ⟨hab, hbr⟩ => ⟨comp_matches a b _ hab hbr.1, hbr.2⟩)
  termination_by cs => cs.length

theorem foldChain_nil (h : ChainWelds []) : foldChain [] h = PhaseCert.id := by
  simp [foldChain]

theorem foldChain_single (c : PhaseCert) (h : ChainWelds [c]) : foldChain [c] h = c := by
  simp [foldChain]

/-- ★ **The folded chain's precondition is the FIRST stage's** — so a run is entered exactly where
its first gadget says, and a chain cannot quietly widen its own domain. -/
theorem foldChain_pre_two (a b : PhaseCert) (h : ChainWelds [a, b]) :
    (foldChain [a, b] h).Pre = a.Pre := by
  simp [foldChain]

/-- ★ **The folded chain's angle is the SUM of its stages'** — at two stages, explicitly.  This is
what makes a ladder's total phase computable from per-step certificates. -/
theorem foldChain_phase_two (a b : PhaseCert) (h : ChainWelds [a, b]) (f : Nat → Bool) :
    (foldChain [a, b] h).map.ph f = a.map.ph f + b.map.ph (a.map.pm f) := by
  simp [foldChain, PhaseCert.comp, PMap.comp]

/-! ### ⚠ The chain gate blocks too -/

/-- A three-stage chain of `quarterFlipCert`s does NOT weld — the same refusal as the two-stage
case, now inside the list machinery, so `foldChain` cannot be applied to it. -/
theorem quarterFlip_chain_does_not_weld :
    ¬ ChainWelds [quarterFlipCert, quarterFlipCert, quarterFlipCert] := by
  rintro ⟨h, -⟩
  exact quarterFlipCert_does_not_match_itself h

/-- ...but the genuine two-stage chain does, and folds. -/
theorem quarterFlip_unflip_chain_welds : ChainWelds [quarterFlipCert, quarterUnflipCert] :=
  ⟨quarterFlip_then_unflip_matches, trivial⟩

/-- ...and the folded run contributes ZERO net angle, computed through the chain machinery rather
than by hand. -/
theorem quarterFlip_unflip_chain_phase (f : Nat → Bool) :
    (foldChain [quarterFlipCert, quarterUnflipCert] quarterFlip_unflip_chain_welds).map.ph f = 0 := by
  rw [foldChain_phase_two]
  show Real.pi / 4 + -(Real.pi / 4) = 0
  ring

/-! ## §6. THE ACTION — what it MEANS for a circuit to have a phased map

The phase-general analogue of `SignedBasisAction` (`SignedBasisAction.lean:72-74`).  Without this a
`PhaseCert` would be a specification with nothing attached to it; with it, a certificate is a claim
about an actual unitary. -/

/-- The unit-modulus scalar an angle denotes. -/
noncomputable def phaseOf (θ : Real) : Complex := Complex.exp (θ * Complex.I)

/-- **A circuit ACTS BY a phased map**: on every basis state it produces one basis state, scaled by
the map's angle. -/
def PhasedBasisAction {dim : Nat} (u : BaseUCom dim) (m : PMap) : Prop :=
  ∀ f : Nat → Bool, uc_eval u * f_to_vec dim f = phaseOf (m.ph f) • f_to_vec dim (m.pm f)

/-- ★ **Every SIGNED action is a PHASED action** — so the existing `SignedBasisAction` stack feeds
this one directly and nothing has to be re-established. -/
theorem phasedBasisAction_of_signed {dim : Nat} (u : BaseUCom dim) (m : SMap)
    (h : SignedBasisAction u m.sg m.pm) :
    PhasedBasisAction u ⟨fun f => signAngle (m.sg f), m.pm⟩ := by
  intro f
  rw [h f]
  have : phaseOf (signAngle (m.sg f)) = sgn (m.sg f) := by
    cases hb : m.sg f
    · simp [phaseOf, signAngle, sgn, hb]
    · simp [phaseOf, signAngle, sgn, hb, Complex.exp_pi_mul_I]
  rw [this]

/-! ### ★★★★★★ THE COMPOSITION LAW — phased actions compose, and angles ADD

The analogue of `signed_seq` (`SignedBasisAction.lean:130`), with `xor` replaced by `+` and
`sgn_xor` by `Complex.exp_add`.  This is what makes a chain of certificates mean anything about a
sequence of gates. -/

/-- Angles add under composition: `exp(i(a+b)) = exp(ia)·exp(ib)`.  The generalisation of
`sgn_xor`. -/
theorem phaseOf_add (a b : Real) : phaseOf (a + b) = phaseOf a * phaseOf b := by
  unfold phaseOf
  rw [show ((a + b : Real) : Complex) * Complex.I
        = (a : Complex) * Complex.I + (b : Complex) * Complex.I by push_cast; ring]
  exact Complex.exp_add _ _

/-- ★★★★★★ **PHASED ACTIONS COMPOSE.**  Running `u₁` then `u₂` acts by `m₁.comp m₂`: the
permutations compose and the ANGLES ADD, the second read at the state the first produced. -/
theorem phasedBasisAction_seq {dim : Nat} {u₁ u₂ : BaseUCom dim} {m₁ m₂ : PMap}
    (h₁ : PhasedBasisAction u₁ m₁) (h₂ : PhasedBasisAction u₂ m₂) :
    PhasedBasisAction (UCom.seq u₁ u₂) (m₁.comp m₂) := by
  intro f
  show uc_eval u₂ * uc_eval u₁ * f_to_vec dim f = _
  rw [Matrix.mul_assoc, h₁ f, Matrix.mul_smul, h₂ (m₁.pm f), smul_smul]
  show _ = phaseOf (m₁.ph f + m₂.ph (m₁.pm f)) • _
  rw [phaseOf_add]
  rfl

/-- `SKIP` acts by the identity phased map.  Needs `0 < dim` because `uc_eval SKIP = 1` does. -/
theorem phasedBasisAction_skip {dim : Nat} (hd : 0 < dim) :
    PhasedBasisAction (BaseUCom.SKIP : BaseUCom dim) PMap.id := by
  intro f
  rw [uc_eval_SKIP_eq_one hd, Matrix.one_mul]
  show _ = phaseOf 0 • _
  simp [phaseOf, PMap.id]

/-! ### ★★★★★★ TRANSPORT TO A SUPERPOSITION — the rung the chain was missing

⚠ THIS LEMMA WAS ABSENT AND ITS ABSENCE WAS A HOLE IN THE SPECIFICATION CHAIN.  Every earlier
result is a statement about ONE basis state.  A Born probability is computed from a SUPERPOSITION,
so without this rung the chain could be fully discharged and still say nothing about any outcome
distribution — discharging every stage spec would not have reached the end.

The repo has the ±1 version (`SignedBasisAction.signed_superposition`, `:143`); this is its
phase-valued analogue, and the proof is the same four rewrites. -/

/-- ★★★★★★ **A PHASED UNITARY TRANSPORTS A SUPERPOSITION**, each branch picking up its own angle.

This is what turns a per-basis-state action into a statement about an actual quantum state, and
hence what any Born-level conclusion must go through. -/
theorem phased_superposition {dim : Nat} {ι : Type} {u : BaseUCom dim} {m : PMap}
    (h : PhasedBasisAction u m) (S : Finset ι) (x : ι → (Nat → Bool)) (α : ι → Complex) :
    uc_eval u * (∑ i ∈ S, α i • f_to_vec dim (x i))
      = ∑ i ∈ S, (phaseOf (m.ph (x i)) * α i) • f_to_vec dim (m.pm (x i)) := by
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Matrix.mul_smul, h (x i), smul_smul, mul_comm]

/-- ★ **A PHASE-TRIVIAL unitary transports a superposition with amplitudes INTACT.**

The analogue of `signed_superposition_of_phaseClean`: when the accumulated angle vanishes on every
branch actually present, no RELATIVE phase is introduced.

⚠ Bounded to `S` on purpose.  A `∀ f, m.ph f = 0` version would be false of every gadget containing
a genuine rotation, and is not what an algorithm needs — only triviality ON THE SUPPORT it
reaches. -/
theorem phased_superposition_of_phaseTrivial {dim : Nat} {ι : Type} {u : BaseUCom dim} {m : PMap}
    (h : PhasedBasisAction u m) (S : Finset ι) (x : ι → (Nat → Bool)) (α : ι → Complex)
    (hclean : ∀ i ∈ S, m.ph (x i) = 0) :
    uc_eval u * (∑ i ∈ S, α i • f_to_vec dim (x i))
      = ∑ i ∈ S, α i • f_to_vec dim (m.pm (x i)) := by
  rw [phased_superposition h S x α]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [hclean i hi]
  simp [phaseOf]

/-! ## §7. Verifier gates -/

#verify_clean PMap.comp_id_left
#verify_clean PMap.comp_id_right
#verify_clean PMap.comp_assoc
#verify_clean PhaseCert.comp_map
#verify_clean PhaseCert.comp_pre
#verify_clean ofGadgetCert_map_pm
#verify_clean ofGadgetCert_pre_rel
#verify_clean ofGadgetCert_matches
#verify_clean quarterFlipCert_does_not_match_itself
#verify_clean quarterFlip_then_unflip_matches
#verify_clean quarterFlipCert_phase_is_not_a_sign
#verify_clean comp_phase_adds
#verify_clean quarterFlip_unflip_comp_phase
#verify_clean comp_matches
#verify_clean foldChain_nil
#verify_clean foldChain_single
#verify_clean foldChain_pre_two
#verify_clean foldChain_phase_two
#verify_clean quarterFlip_chain_does_not_weld
#verify_clean quarterFlip_unflip_chain_welds
#verify_clean quarterFlip_unflip_chain_phase
#verify_clean phasedBasisAction_of_signed
#verify_clean phaseOf_add
#verify_clean phasedBasisAction_seq
#verify_clean phasedBasisAction_skip
#verify_clean phased_superposition
#verify_clean phased_superposition_of_phaseTrivial

end FormalRV.Shor.ProgramAdapters.SignedBasis
