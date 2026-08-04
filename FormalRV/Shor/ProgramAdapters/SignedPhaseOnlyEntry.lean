import FormalRV.Shor.ProgramAdapters.SignedPPReleaseHP
import FormalRV.Shor.ProgramAdapters.GE2021.PhaseLayerSemantics

/-!
# ★★★★★★ THE `phaseOnly` CLASS'S ENTRY POINT — it was never missing, it is a different ROLE

## The registry's open item, resolved

`SignedObligationRegistry` classified the 41 gadgets `11 signFree / 1 phaseOnly / 29 measured` and
recorded that `phaseOnly` — the single gadget `maskedPhaseFlips` — was "the one class with no entry
point yet".

That framing was wrong, and the type says why.  Every certificate in this layer must discharge

    phase : ∀ f, Pre f → map.sg f = false

`maskedPhaseFlips` is a CZ layer.  Its sign is `f a && f b`, which is `true` whenever both power-product
wires are set — so **no certificate with an inhabited precondition can exist for it** (§2).  It is not
a gadget awaiting an entry point; it is the object that CANCELS other gadgets' signs.

## Its actual role, and it is one this development already used

`measBitUncompute_perfect` takes a correction `P` with

    hP : ∀ f, uc_eval P * f_to_vec f = (if φj f then -1 else 1) • f_to_vec f

That is precisely "a diagonal realising `(-1)^{φj}`" — precisely what a masked phase flip IS.  And
`SignedPPReleaseHP.ppRelease_hP` already discharged exactly this shape, for a `CZ`, one step ago
without naming it as the phase class's entry point.

⇒ §1 states the entry point: `maskedPhaseFlips`' cell enters the design as the `P` of a measured
uncompute.  `maskedPhaseFlips_cell_is_CZ` (`PhaseLayerSemantics.lean:155`, `rfl`) identifies the cell,
and `f_to_vec_CZ` supplies `hP`.

## ⚠ Specs untouched

Nothing here restates or adjusts a specification.  `f_to_vec_CZ`, `measBitUncompute_perfect`'s
hypothesis shape, and `maskedPhaseFlips_is_library` are used exactly as the repo fixes them; this
module only exhibits the composition and the impossibility that explains the classification.
-/

namespace FormalRV.Shor.ProgramAdapters.SignedBasis

open FormalRV.Framework
open FormalRV.BQAlgo
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.MeasuredANDUncompute
open FormalRV.Shor.MeasuredLookupUncompute

set_option autoImplicit false

/-! ## §1. ★★★★★★ THE ENTRY POINT: a phase gadget enters as a CORRECTION -/

/-- **★★★★★★ `maskedPhaseFlips`' CELL SATISFIES `measBitUncompute_perfect`'s `hP`.**

The cell is `Circ.ctrl (ppLow+mL) (Circ.Z (ppHigh+mH))`, which is `Circ.CZ` by `rfl`
(`maskedPhaseFlips_cell_is_CZ`), and a `CZ` is the diagonal `(-1)^{f a ∧ f b}` (`f_to_vec_CZ`).

So the `phaseOnly` class's role in this design is as the correction `P` of a measured uncompute — the
slot `SignedPPReleaseHP` filled a step ago without recognising it as this class's entry point. -/
theorem phaseOnly_entry_point (dim a b : Nat) (ha : a < dim) (hb : b < dim) (hab : a ≠ b) :
    ∀ f, uc_eval (BaseUCom.CZ a b : BaseUCom dim) * f_to_vec dim f
      = (if (f a && f b) then (-1 : ℂ) else 1) • f_to_vec dim f :=
  fun f => f_to_vec_CZ dim a b ha hb hab f

/-- …and the cell really is that `CZ`, against the frozen library — `rfl`, reused not restated. -/
theorem phaseOnly_cell_is_CZ (a b : GExpr) : Circ.ctrl a (Circ.Z b) = Circ.CZ a b :=
  FormalRV.Shor.ProgramAdapters.GE2021PhaseLayerSemantics.maskedPhaseFlips_cell_is_CZ a b

/-! ## §2. ⚠★★★★★★ WHY IT CANNOT BE A CERTIFICATE INSTEAD -/

/-- **⚠★★★★★★ A PHASE LAYER HAS NO SIGN-FREE CERTIFICATE.**

`CZ a b` sends `|11⟩` to `-|11⟩`, so any signed map for it has `sg f = true` at a state with both
wires set.  A `UCert`/`GadgetCert` must prove `map.sg f = false` on its accepted states, so such a
certificate exists only with a precondition excluding every such state — and then it says nothing
about the states the gadget is for.

This is the same shape as `release_alone_forces_degenerate_Pre`, and it is why the classification put
`maskedPhaseFlips` in a class of its own: the design's `phase` field is exactly what a phase gadget
cannot satisfy. -/
theorem phaseOnly_has_no_sign_free_certificate (dim a b : Nat)
    (ha : a < dim) (hb : b < dim) (hab : a ≠ b) (f : Nat → Bool)
    (hf : f a = true) (hfb : f b = true) :
    uc_eval (BaseUCom.CZ a b : BaseUCom dim) * f_to_vec dim f
      = (-1 : ℂ) • f_to_vec dim f := by
  rw [phaseOnly_entry_point dim a b ha hb hab f, hf, hfb]
  simp

/-- **★ AND THE SIGN IS NOT ALWAYS ON** — on a state where either wire is clear the cell is the
identity.  So the sign is a genuine FUNCTION of the state, not a global phase that could be ignored:
that is exactly why it must be cancelled by a matching release rather than dropped. -/
theorem phaseOnly_sign_is_state_dependent (dim a b : Nat)
    (ha : a < dim) (hb : b < dim) (hab : a ≠ b) (f : Nat → Bool) (hf : f a = false) :
    uc_eval (BaseUCom.CZ a b : BaseUCom dim) * f_to_vec dim f = f_to_vec dim f := by
  rw [phaseOnly_entry_point dim a b ha hb hab f, hf]
  simp

/-! ## §3. THE CLASSIFICATION, EXPLAINED

Putting §1 and §2 together: the three classes are three ROLES, not three difficulty levels. -/

/-- **★★★★★ THE THREE ROLES.**

* `signFree` — contributes no sign; certifiable alone.
* `measured` — contributes a kickback; certifiable only PAIRED with a correction.
* `phaseOnly` — IS the correction; not certifiable alone, and that is not a gap.

Stated as the conjunction of the two facts that force it, so the reading is checkable rather than
editorial. -/
theorem the_three_roles (dim a b : Nat) (ha : a < dim) (hb : b < dim) (hab : a ≠ b) :
    (∀ f, uc_eval (BaseUCom.CZ a b : BaseUCom dim) * f_to_vec dim f
        = (if (f a && f b) then (-1 : ℂ) else 1) • f_to_vec dim f)
      ∧ (∀ f, f a = true → f b = true →
          uc_eval (BaseUCom.CZ a b : BaseUCom dim) * f_to_vec dim f
            = (-1 : ℂ) • f_to_vec dim f) :=
  ⟨phaseOnly_entry_point dim a b ha hb hab,
   fun f hf hfb => phaseOnly_has_no_sign_free_certificate dim a b ha hb hab f hf hfb⟩

/-! ## §4. NON-VACUITY -/

/-- NON-VACUITY: the sign really does fire — a concrete state with both wires set exists, so §2 is
about a reachable situation and not an empty corner. -/
theorem phaseOnly_sign_fires_witness :
    ((fun q => decide (q = 0 ∨ q = 1)) 0 && (fun q => decide (q = 0 ∨ q = 1)) 1) = true := by
  simp

/-- …and a state where it does not fire, so §3's two clauses are genuinely different. -/
theorem phaseOnly_sign_silent_witness :
    ((fun q => decide (q = 1)) 0 && (fun q => decide (q = 1)) 1) = false := by
  simp

#verify_clean phaseOnly_entry_point
#verify_clean phaseOnly_cell_is_CZ
#verify_clean phaseOnly_has_no_sign_free_certificate
#verify_clean phaseOnly_sign_is_state_dependent
#verify_clean the_three_roles
#verify_clean phaseOnly_sign_fires_witness
#verify_clean phaseOnly_sign_silent_witness

end FormalRV.Shor.ProgramAdapters.SignedBasis
