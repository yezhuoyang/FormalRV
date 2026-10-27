import FormalRV.QParamSpec.QParam.QParamMeaning
import FormalRV.QParamSpecPPM.Semantics.CleanLowering

/-!
# THE `none`-ARM TRANSPORT — a Σ-row moves from the `.prog` circuit to the `.qppm` circuit

★★★★ **WHAT THIS FILE PROVES.**  `specTriple`'s `| none =>` arm is `satisfiesKetStab`: the
output state equals the `ensures` ket's density AFTER FORGETTING the wires the ket never names
(`forgetRest` over `restWires`).  So a `.qppm` circuit `Cp` that is the `.prog` circuit `Cs`
UP TO A JUNK MAP `J` (`c_eval Cp ρin = J (c_eval Cs ρin)` — the shape every `LowersUpToJunkOn`
delivers) satisfies the SAME block as soon as `J` is invisible after forgetting the unnamed wires:

    forgetRest rs (J σ) = forgetRest rs σ      (`rs := restWires dim (Ket.wires … post)`)

That is exactly what `QParamPPM/JunkForget` proves of the H-loop's junk (`forgetRest_hLoopJunk`):
the magic-state ancillas and the records — the wires the junk touches — are wires the `ensures`
does not name, so the forgetting map erases the junk.  ★ THE PROGRAM PROOF IS THE `.prog` PROOF
(handoff §0): the `.qppm` row cites the `.prog` row (`hCs`) and adds nothing about the state.

⚠ **THE JUNK EQUATION IS ASKED AT ONE STATE, NOT ALL.**  `hJ` is stated at
`σ := c_eval Cs ρin`, because `forgetRest_hLoopJunk` needs `σ` CLEAN on the private wires — a
fact the row has (the `assumes` ket pins every unnamed wire to `|0⟩`, and `Cs` is fresh off the
band) but an arbitrary `σ` lacks.  A `∀ σ` version would be a false generalisation
(`QuarterRotPin.mzInto_not_identity_on_dirty`).

⚠ `hbind : b.binders = []` — every block this rail serves (`nparH` in both `primer` and `DJ`)
opens with no `∀` prefix; a binder-carrying block would need the `underBinders_mp1` route of
`Rail.specTriple_of_conjugation`, and is not needed yet.

Verify: `lake build FormalRV.QParamSpecPPM.KetStabTransport`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpecPPM.KetStabTransport

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open Matrix

/-! ## §1 `satisfiesKetStab` ONLY LOOKS THROUGH `forgetRest` -/

/-- ★★★ **TWO STATES THAT AGREE AFTER FORGETTING THE UNNAMED WIRES SATISFY THE SAME KET.**
`satisfiesKetStab` is an equation whose left side is `forgetRest rs ρ`; replacing `ρ` by any `ρ'`
with the same image is a rewrite. -/
theorem satisfiesKetStab_of_forgetRest_eq (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (kt : Ket) (ρ ρ' : DensityMat dim)
    (h : satisfiesKetStab de fuel c dim kt ρ)
    (heq : forgetRest dim (restWires dim (Ket.wires de fuel c kt)) ρ'
         = forgetRest dim (restWires dim (Ket.wires de fuel c kt)) ρ) :
    satisfiesKetStab de fuel c dim kt ρ' := by
  -- ⚠ `satisfiesKetStab` opens with a `let rs := …`; `unfold` leaves it as a `have`, which `rw`
  --   cannot see through.  `show`/`have … := h` zeta-reduce it (as `satisfiesKetStab_eq_full` does).
  have h' : forgetRest dim (restWires dim (Ket.wires de fuel c kt)) ρ
      = forgetRest dim (restWires dim (Ket.wires de fuel c kt))
          (Ket.toVec de fuel c dim kt * (Ket.toVec de fuel c dim kt)ᴴ) := h
  show forgetRest dim (restWires dim (Ket.wires de fuel c kt)) ρ'
      = forgetRest dim (restWires dim (Ket.wires de fuel c kt))
          (Ket.toVec de fuel c dim kt * (Ket.toVec de fuel c dim kt)ᴴ)
  rw [heq]
  exact h'

/-! ## §2 THE TRANSPORT -/

/-- ★★★★★ **A JUNK-LOWERING OF A PROVED `.prog` CIRCUIT SATISFIES THE SAME Σ-BLOCK.**

* `hCs`   — the `.prog` row (e.g. `BasisRail.specTriple_of_hband`);
* `hlow`  — the compiled circuit is the source circuit up to `J`, AT THE BLOCK'S INPUT (what a
            `LowersUpToJunkOn W Cp Cs J` gives once `ρin` is shown `CleanOn W`);
* `hJ`    — `J` is erased by forgetting the wires the `ensures` does not name, AT THAT OUTPUT.

Nothing about the target state is re-proved: the `ensures` ket is never unfolded here. -/
theorem specTriple_of_junk_forgotten
    (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (Cp Cs : BaseCom dim) (J : DensityMat dim → DensityMat dim)
    (hbind : b.binders = [])
    (pre post : Ket)
    (hA : b.assumes = some { ket := pre })
    (hE : b.ensures = some { ket := post })
    (hpost : Assertion.asWriter { ket := post } = none)
    (hCs : specTriple b de fuel c dim Cs)
    (hlow : c_eval Cp (Ket.toVec de fuel c dim pre * (Ket.toVec de fuel c dim pre)ᴴ)
          = J (c_eval Cs (Ket.toVec de fuel c dim pre * (Ket.toVec de fuel c dim pre)ᴴ)))
    (hJ : forgetRest dim (restWires dim (Ket.wires de fuel c post))
            (J (c_eval Cs (Ket.toVec de fuel c dim pre * (Ket.toVec de fuel c dim pre)ᴴ)))
        = forgetRest dim (restWires dim (Ket.wires de fuel c post))
            (c_eval Cs (Ket.toVec de fuel c dim pre * (Ket.toVec de fuel c dim pre)ᴴ))) :
    specTriple b de fuel c dim Cp := by
  unfold specTriple at hCs ⊢
  rw [hbind, hA, hE] at hCs ⊢
  simp only [underBinders, hpost, Assertion.toVec] at hCs ⊢
  rw [hlow]
  exact satisfiesKetStab_of_forgetRest_eq de fuel c dim post _ _ hCs hJ

/-- ★ The `J = id` corner: an EXACT lowering transports with no junk hypothesis at all.  Kept so a
row whose compiled circuit is literally the source circuit does not have to name a junk map. -/
theorem specTriple_of_c_eval_eq
    (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (Cp Cs : BaseCom dim)
    (hbind : b.binders = [])
    (pre post : Ket)
    (hA : b.assumes = some { ket := pre })
    (hE : b.ensures = some { ket := post })
    (hpost : Assertion.asWriter { ket := post } = none)
    (hCs : specTriple b de fuel c dim Cs)
    (hlow : c_eval Cp (Ket.toVec de fuel c dim pre * (Ket.toVec de fuel c dim pre)ᴴ)
          = c_eval Cs (Ket.toVec de fuel c dim pre * (Ket.toVec de fuel c dim pre)ᴴ)) :
    specTriple b de fuel c dim Cp :=
  specTriple_of_junk_forgotten b de fuel c dim Cp Cs id hbind pre post hA hE hpost hCs hlow rfl

end FormalRV.QParamSpecPPM.KetStabTransport
