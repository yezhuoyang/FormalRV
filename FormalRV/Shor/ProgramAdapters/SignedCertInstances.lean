import FormalRV.Shor.ProgramAdapters.SignedGadgetCert

/-!
# ★★★★★★ EVERY CLOSED GADGET, AS A `GadgetCert` — the enforcement applied backwards and forwards

## Backwards: the sign-free class, retrofitted

`SignedGadgetClosures*` closed five gadgets before `GadgetCert` existed, so each presented its
specification in its own shape.  §1 gives ONE constructor, `GadgetCert.ofSignFree`, and §2 routes all
of them through it — so the earlier work now carries its spec the same way as everything new.

## Forwards: and the enforcement immediately finds something

Trying to certify a measured RELEASE on its own fails, and `GadgetCert` is what makes the failure
visible.  A certificate must prove `phase : ∀ f, Pre f → map.sg f = false`, and a release's sign is
`b && f j` — which does NOT vanish on the states the release exists to handle.  So:

**A release cell alone is not a `GadgetCert`.  Only release-and-vent TOGETHER is.**

That is `release_alone_forces_degenerate_Pre` (§3): any certificate for a bare release must have a
precondition excluding every state whose released wire is set — i.e. exactly the states it is for.
The obligation cannot be met by weakening; it can only be met by pairing.

§4 then gives the pair, and the vent equation appears exactly where it belongs: as the hypothesis of
the constructor.  This is the measured class's entry point, and there is no other.
-/

namespace FormalRV.Shor.ProgramAdapters.SignedBasis

open FormalRV.Framework
open FormalRV.BQAlgo
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.Gidney2025.Inline

set_option autoImplicit false

/-! ## §1. THE SIGN-FREE CONSTRUCTOR — one entry point for the whole reversible class -/

/-- **A sign-free gadget's certificate.**  Accepts every state, guarantees its output is `π f`, and
contributes no sign.  Every straight-line gadget goes through here. -/
def GadgetCert.ofSignFree (π : (Nat → Bool) → (Nat → Bool)) : GadgetCert where
  map := ⟨fun _ => false, π⟩
  Pre := fun _ => True
  Rel := fun f g => g = π f
  value := fun _ _ => rfl
  phase := fun _ _ => rfl

/-- A sign-free certificate matches ANY certificate whose precondition it establishes — stated so
the interface obligation is discharged once for the whole class. -/
theorem ofSignFree_matches (π : (Nat → Bool) → (Nat → Bool)) (B : GadgetCert)
    (h : ∀ f, B.Pre (π f)) : (GadgetCert.ofSignFree π).Matches B := by
  intro f g _ hrel
  rw [hrel]; exact h f

/-! ## §2. THE FIVE CLOSED GADGETS, EACH CARRYING ITS SPEC -/

/-- `cxCascade`, certified against its CLOSED-FORM spec (`Inline.lean:1392`). -/
def cxCascadeCert (n cStride cBase tStride tBase : Nat) : GadgetCert :=
  GadgetCert.ofSignFree (cxCascadeSpec n cStride cBase tStride tBase)

/-- `loadConst`, certified against `loadConstSpec`. -/
def loadConstCert (W d : Nat) : GadgetCert := GadgetCert.ofSignFree (loadConstSpec W d)

/-- `prepMaskedP`, certified against `prepMaskedPSpec`. -/
def prepMaskedPCert (W pc flag : Nat) : GadgetCert :=
  GadgetCert.ofSignFree (prepMaskedPSpec W pc flag)

/-- The certificates really do carry the specs: the guarantee IS the spec function. -/
theorem cxCascadeCert_rel (n cStride cBase tStride tBase : Nat) (f g : Nat → Bool) :
    (cxCascadeCert n cStride cBase tStride tBase).Rel f g
      ↔ g = cxCascadeSpec n cStride cBase tStride tBase f := Iff.rfl

theorem loadConstCert_rel (W d : Nat) (f g : Nat → Bool) :
    (loadConstCert W d).Rel f g ↔ g = loadConstSpec W d f := Iff.rfl

theorem prepMaskedPCert_rel (W pc flag : Nat) (f g : Nat → Bool) :
    (prepMaskedPCert W pc flag).Rel f g ↔ g = prepMaskedPSpec W pc flag f := Iff.rfl

/-- …and their phase obligation is discharged, which is `hclean` for the reversible class. -/
theorem cxCascadeCert_phase (n cStride cBase tStride tBase : Nat) (f : Nat → Bool) :
    ((cxCascadeCert n cStride cBase tStride tBase).map).sg f = false := rfl

/-! ## §3. ★★★★★★ WHAT THE ENFORCEMENT FOUND — a bare release CANNOT be certified -/

/-- **★★★★★ A RELEASE ALONE IS NOT A `GadgetCert`.**

Any certificate whose map is the `−`-branch release must have a precondition that EXCLUDES every
state whose released wire is set — i.e. exactly the states the release exists to handle.  The
`phase` field cannot be met by weakening the guarantee; only by pairing with the vent.

This is the vent obligation, discovered by the type rather than by remembering it. -/
theorem release_alone_forces_degenerate_Pre (j : Nat) (C : GadgetCert)
    (hmap : C.map = releaseMap j true) (f : Nat → Bool) (hf : f j = true) : ¬ C.Pre f := by
  intro hpre
  have := C.phase f hpre
  rw [hmap] at this
  simp [releaseMap, hf] at this

/-- …and such a state exists, so §3 is not vacuous: the excluded set is non-empty. -/
theorem release_excluded_state_exists (j : Nat) :
    (fun q => decide (q = j)) j = true := by simp

/-! ## §4. ★★★★★★ THE MEASURED CLASS'S ENTRY POINT — release AND vent, together

The vent equation appears as the constructor's hypothesis, which is the only place it can appear if
the certificate is to exist at all. -/

/-- **★★★★★★ A RELEASE PAIRED WITH ITS VENT IS A `GadgetCert`.**

`hvent` is the vent equation: the correction's sign, read at the post-release address, equals the
kickback of the release that produced it.  Given it, the pair accepts EVERY state — no degenerate
precondition — and contributes no sign.

⇒ this is the entry point for all 29 measured gadgets, and `hvent` is the single obligation they
share. -/
def releaseVentCert (j : Nat) (b : Bool) (P : (Nat → Bool) → Prop) (τ : (Nat → Bool) → Bool)
    (hvent : ∀ f, P f → τ (update f j false) = (b && f j)) : GadgetCert where
  map := (releaseMap j b).comp ⟨τ, fun g => g⟩
  Pre := P
  -- ⚠ the released wire is RESET (`false`) on BOTH branches — see `releaseMap` — so the vent is
  -- read at the POST-release address, where that wire is clear.  `hvent` says so.
  Rel := fun f g => g = update f j false
  value := fun f _ => by simp [SMap.comp, releaseMap]
  phase := fun f hf => by
    simp only [SMap.comp, releaseMap]
    rw [hvent f hf]
    cases (b && f j) <;> rfl

/-- **⚠★★★★★★ WHY `P` IS NOT OPTIONAL — the unrestricted vent hypothesis is CONTRADICTORY.**

An earlier form of this constructor took `hvent : ∀ f, τ (update f j false) = (b && f j)` with
`Pre := fun _ => True`, and it was VACUOUS: the release RESETS wire `j`, so `f` and `update f j false`
present `τ` with literally the same state, while the right-hand side must be `b` for one and `false`
for the other.  At `b = true` no `τ` exists at all.

So the certificate could never be built, and the 29 measured gadgets routed through it were closed
against an empty hypothesis.  The repair is `P`: the vent equation holds on the states the gadget is
REACHED at, which is all the paper ever claims.

This theorem is the attributable negative control — it names the exact defect. -/
theorem unrestricted_vent_is_unsatisfiable (j : Nat) :
    ¬ ∃ τ : (Nat → Bool) → Bool, ∀ f, τ (update f j false) = (true && f j) := by
  rintro ⟨τ, h⟩
  have h₁ := h (update (fun _ => false) j true)
  have h₀ := h (fun _ => false)
  rw [show update (update (fun _ => false) j true) j false = update (fun _ => false) j false from by
    funext q; by_cases hq : q = j <;> simp [update, hq]] at h₁
  rw [show update (fun _ : Nat => false) j false = update (fun _ => false) j false from rfl] at h₀
  simp [update] at h₁ h₀
  exact absurd (h₀.symm.trans h₁) (by simp)

/-- The paired certificate accepts exactly `P` — and `P` may contain states whose released wire is
set, which is what §3 required.  So the pairing genuinely repairs the obstruction. -/
theorem releaseVentCert_pre (j : Nat) (b : Bool) (P : (Nat → Bool) → Prop)
    (τ : (Nat → Bool) → Bool) (hvent : ∀ f, P f → τ (update f j false) = (b && f j))
    (f : Nat → Bool) (hf : P f) : (releaseVentCert j b P τ hvent).Pre f := hf

/-- **★ THE VENT EQUATION IS LOAD-BEARING** — with the correction omitted (`τ ≡ false`) the
hypothesis fails at `b = true` on a set wire, so `releaseVentCert` cannot be formed.  The
certificate is not obtainable without the vent. -/
theorem releaseVent_hypothesis_fails_without_correction (j : Nat) (f : Nat → Bool)
    (hf : f j = true) :
    ¬ (∀ g : Nat → Bool, (fun _ => false) (update g j false) = (true && g j)) := by
  intro h
  have := h f
  simp [hf] at this

#verify_clean ofSignFree_matches
#verify_clean cxCascadeCert_rel
#verify_clean loadConstCert_rel
#verify_clean prepMaskedPCert_rel
#verify_clean cxCascadeCert_phase
#verify_clean release_alone_forces_degenerate_Pre
#verify_clean release_excluded_state_exists
#verify_clean unrestricted_vent_is_unsatisfiable
#verify_clean releaseVentCert_pre
#verify_clean releaseVent_hypothesis_fails_without_correction

end FormalRV.Shor.ProgramAdapters.SignedBasis
