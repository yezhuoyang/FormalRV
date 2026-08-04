/-
  FormalRV.Arithmetic.ModAddReg.Gidney.Ancilla
  ─────────────────────────────────────────────
  THE THREE WORKSPACE CERTIFICATES, separately (B2.1).

  This is the module where the refactor's central claim is visible.  The keystone theorem
  `gidneyModAddRegMeasured_correct` bundles SIX conclusions; three of them are workspace facts of
  two DIFFERENT KINDS, and the bundle cannot say which is which:

    conjunct 2  target's top bit  ┐
    conjunct 5  read register     ├ reversibly restored to |0⟩   ⟶  `ReturnsZero`
    conjunct 6  carries           ┘
    conjunct 3  the fixup FLAG      MEASURED, not uncomputed     ⟶  `ResetSafe`

  Putting the flag in `ReturnsZero` would be an OVERCLAIM: the wire is measure-reset, so what holds
  is "it ends at its declared value", not "it was reversibly returned".  `EGateIR`'s
  `reset_is_not_returnsZero` records that these are genuinely different obligations.  Separating
  them is the whole point of B2.1, and the separation is only expressible once the bundle is split.

  ## What this module does NOT import

  No cost module, no `Functional`/`Layout` sibling.
-/
import FormalRV.Arithmetic.ModAddReg.Gidney.Def

namespace FormalRV.Arithmetic.ModAddReg.Gidney

open FormalRV.Arithmetic.ModularAdder.GidneyModAddReg (gidneyModAddRegMeasured_correct)

/-- **CLEAN WORKSPACE** — the read register, the carries and the target's top bit all come back
`0`.  Three of the keystone's conjuncts, collected under one role. -/
theorem gidney_returnsZero : ReturnsZero gidneyImpl gidneyRoles := by
  intro c hpre o ho
  have key := gidneyModAddRegMeasured_correct c.spec.bits c.spec.modulus c.addend c.acc
    (Pre.bits hpre) (Pre.modulus_pos hpre) (Pre.modulus_le hpre)
    (Pre.acc_lt hpre) (Pre.addend_lt hpre)
  rw [clean_mem_iff] at ho
  simp only [cleanReadings, List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at ho
  rcases ho with rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · simpa using key.2.1
  · simpa using key.2.2.2.2.1 i hi
  · simpa using key.2.2.2.2.2 i hi

/-- **RESET-SAFE WORKSPACE** — the measured fixup flag ends at its declared value `0`.

⚠ This is deliberately NOT `ReturnsZero`.  The wire is disposed of by `EGate.mz`, so the honest
obligation is the weaker one, and stating it separately is what stops a consumer from assuming a
reversible uncompute that did not happen. -/
theorem gidney_resetSafe : ResetSafe gidneyImpl gidneyRoles := by
  intro c hpre o v hov
  have key := gidneyModAddRegMeasured_correct c.spec.bits c.spec.modulus c.addend c.acc
    (Pre.bits hpre) (Pre.modulus_pos hpre) (Pre.modulus_le hpre)
    (Pre.acc_lt hpre) (Pre.addend_lt hpre)
  rw [reset_mem_iff] at hov
  simp only [resetReadings, List.mem_singleton, Prod.mk.injEq] at hov
  obtain ⟨rfl, rfl⟩ := hov
  simpa using key.2.2.1

/-- **BORROWED WORKSPACE** — vacuous: this gadget owns its whole block and borrows nothing.

Stated rather than omitted.  An empty role is a claim about the gadget (it needs no caller-owned
scratch), and a consumer composing it is entitled to see that claim discharged. -/
theorem gidney_restoresBorrowed : RestoresBorrowed gidneyImpl gidneyRoles := by
  intro c _ o ho
  exact absurd ho (borrowed_empty c o)

/-- The three, collected.  A convenience only — a consumer needing one should require that one. -/
theorem gidney_ancillaRestored : AncillaRestored gidneyImpl gidneyRoles :=
  ⟨gidney_returnsZero, gidney_restoresBorrowed, gidney_resetSafe⟩

end FormalRV.Arithmetic.ModAddReg.Gidney
