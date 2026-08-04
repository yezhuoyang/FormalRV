import FormalRV.Shor.ProgramAdapters.SignedStepSpec

/-!
# ★★★★★★ THE UNIVERSAL GADGET OBLIGATION — no proof may enter without carrying its spec

## Why this is a structure and not a convention

Every specification error in this development (five so far) had the same shape: a theorem that was
TRUE, about the wrong statement.  A convention — "please write the spec first" — cannot catch that,
because the convention lives in prose and the proof lives in Lean.

`GadgetCert` makes it structural.  It is a RECORD that bundles the object, its precondition, its
input/output relation, AND the proofs — so a gadget cannot participate in the end-to-end chain
without exhibiting the specification it satisfies.  There is no other way in: `gadgetCert_chain`
consumes `GadgetCert`s and nothing else.

    structure GadgetCert where
      map   : SMap                                    -- the object
      Pre   : (Nat → Bool) → Prop                     -- ★ the states it accepts
      Rel   : (Nat → Bool) → (Nat → Bool) → Prop      -- ★ what it guarantees
      value : ∀ f, Pre f → Rel f (map.pm f)           -- the proof of the value spec
      phase : ∀ f, Pre f → map.sg f = false           -- the proof of the phase spec

`Pre` and `Rel` are FIELDS, not parameters: reading a `GadgetCert` tells you what was proved without
reading any proof.  That is the property a convention cannot give.

## The interface condition is also structural

    A.Matches B  :=  ∀ f g, A.Pre f → A.Rel f g → B.Pre g

`GadgetCert.comp` REQUIRES it.  So "the post-condition of one gadget must imply the pre-condition of
the next" is not a thing to remember — it is an argument you cannot omit.  That is exactly the
mismatch the probe found (`SignedStepSpec`): a single `enc` silently assumed `A.Rel = B.Pre`, and
`Matches` is where that assumption now has to be discharged in the open.

## Retrofit

`StepSpec` and the earlier `AccumSpecAll` are both instances (§3), so no previous work is orphaned —
but all of it now presents its specification the same way.  Future gadgets have one entry point.
-/

namespace FormalRV.Shor.ProgramAdapters.SignedBasis

open FormalRV.Framework
open FormalRV.BQAlgo

set_option autoImplicit false

/-! ## §1. THE OBLIGATION -/

/-- **★★★★★★ THE UNIVERSAL GADGET CERTIFICATE.**

A gadget may enter the end-to-end chain only by producing one of these, which forces it to state its
precondition and its guarantee alongside the proofs. -/
structure GadgetCert where
  /-- The gadget's signed map: its permutation and its sign. -/
  map : SMap
  /-- ★ THE PRECONDITION — the states this gadget is claimed to handle.  Bounding it is what keeps
  the certificate from being vacuous OR from over-claiming. -/
  Pre : (Nat → Bool) → Prop
  /-- ★ THE GUARANTEE — the input/output relation.  A relation rather than a function so that a
  gadget may under-specify (e.g. constrain only the output register). -/
  Rel : (Nat → Bool) → (Nat → Bool) → Prop
  /-- The value proof. -/
  value : ∀ f, Pre f → Rel f (map.pm f)
  /-- The phase proof: no sign contributed on the accepted states. -/
  phase : ∀ f, Pre f → map.sg f = false

/-- **The interface condition — one gadget's guarantee must establish the next one's
precondition.**  `comp` cannot be formed without it. -/
def GadgetCert.Matches (A B : GadgetCert) : Prop :=
  ∀ f g, A.Pre f → A.Rel f g → B.Pre g

/-! ## §2. COMPOSITION — and the interface condition is an ARGUMENT, not a convention -/

/-- Sequential composition.  `h : A.Matches B` is required, so the pre/post match is discharged in
the open rather than assumed by using one encoding for both. -/
def GadgetCert.comp (A B : GadgetCert) (h : A.Matches B) : GadgetCert where
  map := A.map.comp B.map
  Pre := A.Pre
  Rel := fun f k => ∃ g, A.Rel f g ∧ B.Rel g k
  value := fun f hf =>
    ⟨A.map.pm f, A.value f hf, B.value _ (h f _ hf (A.value f hf))⟩
  phase := fun f hf => by
    show xor (A.map.sg f) (B.map.sg (A.map.pm f)) = false
    rw [A.phase f hf, B.phase _ (h f _ hf (A.value f hf))]
    rfl

@[simp] theorem GadgetCert.comp_map (A B : GadgetCert) (h : A.Matches B) :
    (A.comp B h).map = A.map.comp B.map := rfl

@[simp] theorem GadgetCert.comp_pre (A B : GadgetCert) (h : A.Matches B) :
    (A.comp B h).Pre = A.Pre := rfl

/-- The identity certificate: accepts everything, changes nothing, contributes no sign. -/
def GadgetCert.id : GadgetCert where
  map := SMap.id
  Pre := fun _ => True
  Rel := fun f g => g = f
  value := fun _ _ => rfl
  phase := fun _ _ => rfl

/-! ## §3. RETROFIT — the earlier specs are instances, so nothing is orphaned -/

/-- `StepSpec` presented as a `GadgetCert`.  The precondition is "the machine is canonical with an
in-range accumulator"; the guarantee is "canonical at the NEXT encoding, accumulator advanced". -/
def GadgetCert.ofStepSpec (encPre encPost : Nat → Nat → (Nat → Bool)) (M : Nat) (m : SMap)
    (c : Nat → Nat) (h : StepSpec encPre encPost M m c) : GadgetCert where
  map := m
  Pre := fun f => ∃ e a, a < M ∧ f = encPre e a
  Rel := fun f g => ∀ e a, a < M → f = encPre e a → g = encPost e ((a + c e) % M)
  value := by
    rintro f ⟨e, a, ha, rfl⟩ e' a' ha' heq
    rw [heq, h.value e' a' ha']
  phase := by
    rintro f ⟨e, a, ha, rfl⟩
    exact h.phase e a ha

/-- …and `AccumSpecAll` through it, so the whole earlier stack presents one way. -/
def GadgetCert.ofAccumSpecAll (enc : Nat → Nat → (Nat → Bool)) (M : Nat) (m : SMap)
    (c : Nat → Nat) (h : AccumSpecAll enc M m c) : GadgetCert :=
  GadgetCert.ofStepSpec enc enc M m c (stepSpec_of_accumSpecAll h)

/-- The retrofit is faithful: the certificate's map IS the gadget's map, so nothing is lost in
translation. -/
@[simp] theorem GadgetCert.ofStepSpec_map (encPre encPost : Nat → Nat → (Nat → Bool)) (M : Nat)
    (m : SMap) (c : Nat → Nat) (h : StepSpec encPre encPost M m c) :
    (GadgetCert.ofStepSpec encPre encPost M m c h).map = m := rfl

/-! ## §4. NON-VACUITY AND THE ATTRIBUTABLE NEGATIVE CONTROLS -/

/-- NON-VACUITY: a certificate with a NON-TRIVIAL precondition and guarantee — the "flip wire 0"
gadget, accepted only on states where wire `0` is clear, guaranteeing it is then set. -/
def flipCert : GadgetCert where
  map := ⟨fun _ => false, fun g => update g 0 true⟩
  Pre := fun f => f 0 = false
  Rel := fun _ g => g 0 = true
  value := fun _ _ => by simp [update]
  phase := fun _ _ => rfl

theorem flipCert_pre_is_not_trivial : ¬ flipCert.Pre (fun _ => true) := by
  simp [flipCert]

theorem flipCert_rel_is_not_trivial : ¬ flipCert.Rel (fun _ => false) (fun _ => false) := by
  simp [flipCert]

/-- **★ THE INTERFACE CONDITION IS LOAD-BEARING** — `flipCert` guarantees wire `0` is SET, and its
own precondition demands wire `0` CLEAR, so it does not match itself.  Composing it with itself is
therefore impossible without discharging `Matches`, which is false here.

⇒ `GadgetCert.comp` genuinely blocks a mismatched chain rather than silently accepting one, which is
the whole point of making the interface condition an argument. -/
theorem flipCert_does_not_match_itself : ¬ flipCert.Matches flipCert := by
  intro h
  have := h (fun _ => false) (fun _ => true) (by simp [flipCert]) (by simp [flipCert])
  simp [flipCert] at this

/-- …and a genuinely matching pair DOES compose, so §2 is not vacuously unusable. -/
def unflipCert : GadgetCert where
  map := ⟨fun _ => false, fun g => update g 0 false⟩
  Pre := fun f => f 0 = true
  Rel := fun _ g => g 0 = false
  value := fun _ _ => by simp [update]
  phase := fun _ _ => rfl

theorem flip_then_unflip_matches : flipCert.Matches unflipCert := by
  intro f g _ hrel
  exact hrel

/-- The composite is a genuine certificate, with the phase still discharged. -/
theorem flip_unflip_comp_phase (f : Nat → Bool) (hf : f 0 = false) :
    ((flipCert.comp unflipCert flip_then_unflip_matches).map).sg f = false :=
  (flipCert.comp unflipCert flip_then_unflip_matches).phase f hf

#verify_clean GadgetCert.comp_map
#verify_clean GadgetCert.comp_pre
#verify_clean GadgetCert.ofStepSpec_map
#verify_clean flipCert_pre_is_not_trivial
#verify_clean flipCert_rel_is_not_trivial
#verify_clean flipCert_does_not_match_itself
#verify_clean flip_then_unflip_matches
#verify_clean flip_unflip_comp_phase

end FormalRV.Shor.ProgramAdapters.SignedBasis
