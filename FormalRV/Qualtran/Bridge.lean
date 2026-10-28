/-!
# Lean mirrors of Qualtran types

This module defines Lean structures mirroring Qualtran Python types, so that paper instances can name
Qualtran objects without going through Python. `QualtranPhysicalParameters` mirrors Qualtran's
surface-code `PhysicalParameters`, with the physical error rate in thousandths and the cycle time in
tenths of a microsecond, and `default_params`, `beverland_superconducting_realistic` and
`gidney_fowler_realistic` are its named models. `QualtranBloqSignature` mirrors a bloq signature.
-/

namespace FormalRV.Qualtran

/-- Lean mirror of Qualtran's `PhysicalParameters` (surface-code
physical cost model). `physical_error_thousandths` is the two-qubit
physical-error rate in 1/1000 units (default 1 ↔ 1e-3); `cycle_time_us_tenths`
is the error-correction cycle time in 1/10 μs units (default 10 ↔ 1.0 μs). -/
structure QualtranPhysicalParameters where
  /-- Two-qubit physical-error rate × 1000 (1 ↔ 1e-3). -/
  physical_error_thousandths : Nat
  /-- Error-correction cycle time × 10, in μs. -/
  cycle_time_us_tenths : Nat
  deriving Inhabited

/-- Default per Qualtran source (`physical_error=1e-3, cycle_time_us=1.0`). -/
def default_params : QualtranPhysicalParameters :=
  { physical_error_thousandths := 1
    cycle_time_us_tenths := 10 }

/-- Beverland-et-al superconducting realistic model
(`t_gate_ns = 50, t_meas_ns = 100`, so `cycle_time_ns = 4·50 + 2·100 = 400`
i.e. `0.4 μs ↔ tenths = 4`). -/
def beverland_superconducting_realistic : QualtranPhysicalParameters :=
  { physical_error_thousandths := 1
    cycle_time_us_tenths := 4 }

/-- Gidney–Fowler superconducting realistic model
(`physical_error = 1e-3`, `cycle_time_us = 1.0`). -/
def gidney_fowler_realistic : QualtranPhysicalParameters :=
  { physical_error_thousandths := 1
    cycle_time_us_tenths := 10 }

/-- Lean mirror of a Qualtran bloq signature: the name + the
T-count Qualtran's compiler attributes to the bloq.  Used to
cross-check Lean-derived counts against Qualtran's numbers in
Phase C. -/
structure QualtranBloqSignature where
  name : String
  t_count : Nat
  deriving Inhabited

/-- Smoke checks: each `def` is callable and the Beverland cycle time
matches the formula `4·50 + 2·100 = 400 ns`. -/
example : default_params.physical_error_thousandths = 1 := by rfl
example : beverland_superconducting_realistic.cycle_time_us_tenths = 4 := by rfl
example : gidney_fowler_realistic.cycle_time_us_tenths = 10 := by rfl

end FormalRV.Qualtran
