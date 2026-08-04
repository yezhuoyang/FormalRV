/-
  FormalRV.Arithmetic.ControlledModAdd.Cuccaro.Ancilla
  ────────────────────────────────────────────────────
  CERTIFICATE 4 of 4 — the three workspace certificates (B2.1) for the
  SQIR/Cuccaro controlled modular adder:

    `ReturnsZero`      — flag, top carry, and the read register come back to 0
                         (legacy conjuncts 5, 4, 3);
    `RestoresBorrowed` — the caller's control wire comes back to its input
                         value (legacy conjunct 6);
    `ResetSafe`        — vacuous: this gadget has no measured/reset workspace.

  **Nothing new is proved.**  All content comes from
  `FormalRV.BQAlgo.cuccaroControlledModAddConst_correct`
  (`ModularAdder/Cuccaro/Correctness.lean:57`) via `Cuccaro/Bundle.lean`.

  **This module imports NO resource module and does not import
  `Cuccaro/Functional.lean`** — the two semantic certificates are siblings, not
  a chain.
-/
import FormalRV.Arithmetic.ControlledModAdd.Cuccaro.Bundle

namespace FormalRV.Arithmetic.ControlledModAdd.Cuccaro

open FormalRV.BQAlgo

/-- **CERTIFICATE — `ReturnsZero`.**  The flag wire (`1`), the top-carry wire
(`2 + 2·bits`) and the read register all come back to zero. -/
theorem cuccaro_returnsZero (s : Spec) :
    ReturnsZero s cuccaroImpl cuccaroRoles := by
  intro x controlIdx control hc
  obtain ⟨-, -, hread, htop, hflag, -⟩ := cuccaro_bundle_at hc
  constructor
  · intro q hq
    -- `cleanWires bits controlIdx = {1, 2 + 2*bits}`
    have hq' : q = 1 ∨ q = 2 + 2 * s.bits := by
      simpa [cuccaroRoles] using hq
    rcases hq' with rfl | rfl
    · exact hflag
    · exact htop
  · intro d hd
    have hd' : d = cuccaro_read_val s.bits 2 := by
      simpa [cuccaroRoles] using hd
    subst hd'
    exact hread

/-- **CERTIFICATE — `RestoresBorrowed`.**  The caller's control wire is
returned to the value it carried on entry.

Note the certificate is stated against `Impl.inState`, i.e. "restored", not
"zeroed": the control bit may legitimately be `true`.  That is precisely why
this is `RestoresBorrowed` and not `ReturnsZero` — the legacy bundle's sixth
conjunct was a *borrowed-wire* obligation hiding inside a bundle named
`clean`. -/
theorem cuccaro_restoresBorrowed (s : Spec) :
    RestoresBorrowed s cuccaroImpl cuccaroRoles := by
  intro x controlIdx control hc q hq
  have hq' : q = controlIdx := by simpa [cuccaroRoles] using hq
  subst hq'
  obtain ⟨-, -, -, -, -, hctrl⟩ := cuccaro_bundle_at hc
  rw [hctrl]
  simp [Impl.inState]

/-- **CERTIFICATE — `ResetSafe`.**  Vacuously true: `cuccaroRoles.resetWires`
is empty, because the SQIR/Cuccaro controlled modular adder is fully
reversible — it contains no measurement and no reset.

This is an honest vacuity, not a hidden gap: the obligation is empty *because
the implementation has no wires in that role*, and the role slot stays in the
contract so the measured twin (Gidney-AND / measured adder) can populate it
without any contract change. -/
theorem cuccaro_resetSafe (s : Spec) : ResetSafe s cuccaroImpl cuccaroRoles :=
  resetSafe_of_no_reset_wires s cuccaroImpl cuccaroRoles (fun _ _ => rfl)

/-- **The collected workspace bundle** — a convenience, assembled from the
three independently-proved certificates above. -/
theorem cuccaro_ancillaRestored (s : Spec) :
    AncillaRestored s cuccaroImpl cuccaroRoles :=
  ⟨cuccaro_returnsZero s, cuccaro_restoresBorrowed s, cuccaro_resetSafe s⟩

end FormalRV.Arithmetic.ControlledModAdd.Cuccaro
