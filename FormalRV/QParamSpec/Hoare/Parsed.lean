import FormalRV.QParamSpec.Hoare
import FormalRV.QParamSpec.Triple.SpecTripleConseq

/-!
# Parsed assertions as Hoare predicates

The local assertion predicates below reuse `postHolds`; the prepared-state adapter reuses
`Assertion.toVec`. They deliberately have different names. No universal contract is inferred
from a prepared-input row. Binder instantiation and numeric admissibility occur outside the
state transformer, at the same context for both sides.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.Hoare

open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open Matrix

/-- Quantum assertion on the current state; missing assertions are rejected. -/
noncomputable def AssertionHolds (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (a : Option Assertion) : Predicate dim := postHolds de fuel c dim a a

/-- The quantum assumes/ensures contract at one already instantiated context. -/
noncomputable def BlockAt (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx)
    (dim : Nat) (C : BaseCom dim) : Prop :=
  Triple (AssertionHolds de fuel c dim b.assumes) C
    (AssertionHolds de fuel c dim b.ensures)

/-- Each bound assignment must satisfy its own numeric precondition before its triple applies. -/
noncomputable def Block (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx)
    (dim : Nat) (C : BaseCom dim) : Prop :=
  underBinders de fuel b.binders c (fun cc ↦
    SProp'.holds de fuel cc b.requires → BlockAt b de fuel cc dim C)

/-- Explicit preparation, including the zero initialization of unnamed wires. -/
noncomputable def PreparedState (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (a : Assertion) : DensityMat dim :=
  Assertion.toVec de fuel c dim a * (Assertion.toVec de fuel c dim a)ᴴ

/-- The exact prepared-input domain of a row stated by `specTriple`. This is not a local
assertion. -/
noncomputable def PreparedInput (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (a : Option Assertion) : Predicate dim :=
  fun ρ ↦ ∃ pre, a = some pre ∧ ρ = PreparedState de fuel c dim pre

/-- A row stated by `specTriple`, as a Hoare triple whose input restriction is explicit. -/
noncomputable def PreparedAt (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx)
    (dim : Nat) (C : BaseCom dim) : Prop :=
  Triple (PreparedInput de fuel c dim b.assumes) C
    (postHolds de fuel c dim b.assumes b.ensures)

theorem preparedAt_iff_runPost (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx)
    (dim : Nat) (C : BaseCom dim) (hpre : b.assumes.isSome = true) :
    PreparedAt b de fuel c dim C ↔ runPost de fuel c dim b.assumes b.ensures C := by
  cases ha : b.assumes with
  | none => simp [ha] at hpre
  | some pre =>
      constructor
      · intro h
        have hp := h (PreparedState de fuel c dim pre) ⟨pre, ha, rfl⟩
        cases he : b.ensures with
        | none => simp [postHolds, he] at hp
        | some _ => simpa [postHolds, runPost, ha, he, PreparedState] using hp
      · intro h ρ hp
        obtain ⟨pre', hpre', rfl⟩ := hp
        have heq : pre' = pre := Option.some.inj (hpre'.symm.trans ha)
        subst pre'
        cases he : b.ensures with
        | none => simp [runPost, he] at h
        | some _ => simpa [postHolds, runPost, ha, he, PreparedState] using h

/-- Existing prepared rows enter the new calculus without being strengthened silently. -/
theorem preparedAt_of_specTriple (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx)
    (dim : Nat) (C : BaseCom dim) (hpre : b.assumes.isSome = true)
    (h : specTriple b de fuel c dim C) :
    underBinders de fuel b.binders c (fun cc ↦ PreparedAt b de fuel cc dim C) :=
  underBinders_mp1 de fuel b.binders c _ _
    (fun cc hh ↦ (preparedAt_iff_runPost b de fuel cc dim C hpre).mpr hh) h

/-- Apply each prepared row only after its own instantiated `requires` has been
established. In particular, numeric binders are not moved outside their guards. -/
theorem specTriple_of_guarded_prepared (b : SpecBlock) (de : DefEnv) (fuel : Nat)
    (c : Ctx) (dim : Nat) (C : BaseCom dim) (hpre : b.assumes.isSome = true)
    (hreq : b.pre de fuel c)
    (hrows : underBinders de fuel b.binders c (fun cc ↦
      SProp'.holds de fuel cc b.requires → PreparedAt b de fuel cc dim C)) :
    specTriple b de fuel c dim C :=
  underBinders_mp2 de fuel b.binders c _ _ _
    (fun cc hr hs ↦ (preparedAt_iff_runPost b de fuel cc dim C hpre).mp (hs hr)) hreq hrows

/-- A local contract applies to prepared inputs only after the preparation is proved admissible. -/
theorem preparedAt_of_blockAt (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx)
    (dim : Nat) (C : BaseCom dim)
    (hinit : ∀ pre, b.assumes = some pre →
      AssertionHolds de fuel c dim b.assumes (PreparedState de fuel c dim pre))
    (h : BlockAt b de fuel c dim C) : PreparedAt b de fuel c dim C := by
  rintro ρ ⟨pre, ha, rfl⟩
  have hp := h _ (hinit pre ha)
  cases he : b.ensures with
  | none => simp [AssertionHolds, postHolds, he] at hp
  | some _ => simpa [AssertionHolds, postHolds, ha, he] using hp

end FormalRV.QParamSpec.Hoare
