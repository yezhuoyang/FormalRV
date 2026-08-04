/-
  FormalRV.Shor.ProgramAdapters.GE2021.Seam.SeamEnvPin
  ═════════════════════════════════════════════════════
  ⚠★★★★★ **A LEAK IN THIS SESSION'S OWN SEAM MODULES, FOUND AND CLOSED.**

  `Seam/FrozenChannelSeam.ge2021FrozenChannel` takes the variable environment `env` as a FREE
  parameter, and `Seam/FrozenChannelSeam` / `Seam/SeamDisagreement` state their seam theorems at band
  `[500, 506)` for EVERY `env`.  Those two facts do not sit together.

  `GExpr.eval env aenv (.var s) = ((env.find? …).map (·.2)).getD 0` (`GateLang.lean:56-57`) — an
  UNBOUND variable silently evaluates to `0`.  So at `env := []` every wire expression in the frozen
  program collapses to `0`: the "frozen program's channel" is a degenerate circuit acting on one
  wire, while the band constants `500` and `6` are still the ones `RecordBandSeam.ge2021_record_band_values`
  read off `fullEnvG`.  §1 proves the constants are env-specific, so the mismatch is real and not
  hypothetical.

  ⇒ `ge2021FrozenChannel`'s `∀ env` is sound as a TOTALITY statement (`ge2021_program_lowers` really
  does hold at every `env`), but the SEAM theorems built on it are only meaningful at the shipped
  environment.  §2 pins it; §3–§4 restate the two deliverables at the pinned channel.

  ⚠ SECOND LEAK, recorded not closed.  `dim` is also free, and `Circ.toBaseCom` emits
  `BaseUCom.X (off + q.eval env aenv)` with no `< dim` check (`GateLangLower.lean:64-151`), so
  `ge2021_program_lowers` is TOTALITY, not well-typedness.  `fullEnvG` binds `ctrl = 900`
  (`GE2021Paper.lean:1247`), so any `dim ≤ 900` names wires that do not exist — and `hfit : 500 + 6 ≤ dim`
  admits `dim = 506`.  §5 proves `506 < 900`, i.e. the seam's own fit condition is too weak to make
  the channel well-typed.  Closing that needs `ComOK`, which nothing supplies for this program.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` each deliverable.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.Seam.SeamDisagreement
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021SeamEnvPin

open FormalRV.Framework
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.GE2021RecordBandSeam (progBandDist RecordBandGoodMass)
open FormalRV.Shor.ProgramAdapters.GE2021SeamDisagreement (disagreementMass)
open FormalRV.Shor.ProgramAdapters.GE2021FrozenChannelSeam (ge2021FrozenChannel)

set_option autoImplicit false

noncomputable section

open scoped ComplexOrder

/-! ## §1. ⚠ THE BAND CONSTANTS ARE ENVIRONMENT-SPECIFIC -/

/-- ⚠★★★★★ **`recBase` IS `500` AT THE SHIPPED ENV AND `0` AT THE EMPTY ONE.**

`GExpr.eval`'s `.getD 0` means an unbound variable is silently `0`.  So a seam stated at band
`[500, 506)` for EVERY `env` is naming the shipped environment's constant while quantifying over
environments where it is a different number.

⇒ The `∀ env` in `ge2021FrozenChannel` must not be carried into a band-specific statement. -/
theorem record_band_base_is_env_specific :
    (GExpr.var "recBase").eval FormalRV.Shor.Program.GE2021Paper.fullEnvG [] = 500
    ∧ (GExpr.var "recBase").eval [] [] = 0 := ⟨rfl, rfl⟩

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021SeamEnvPin.record_band_base_is_env_specific

/-- …and likewise the band WIDTH: `6` at `fullEnvG`, `0` at the empty environment. -/
theorem record_band_width_is_env_specific :
    (GExpr.var "nExp").eval FormalRV.Shor.Program.GE2021Paper.fullEnvG [] = 6
    ∧ (GExpr.var "nExp").eval [] [] = 0 := ⟨rfl, rfl⟩

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021SeamEnvPin.record_band_width_is_env_specific

/-! ## §2. THE PINNED CHANNEL -/

/-- **The frozen program's channel AT THE SHIPPED ENVIRONMENT.**

The only environment at which the band constants `500` / `6` are the frozen program's own. -/
def ge2021FrozenChannelShipped (dim off : Nat) : BaseCom dim :=
  ge2021FrozenChannel dim FormalRV.Shor.Program.GidneyPrograms.arrs
    FormalRV.Shor.Program.GE2021Paper.fullEnvG off

/-- The pinned channel IS the general one at `fullEnvG` — so nothing is redefined. -/
theorem ge2021FrozenChannelShipped_eq (dim off : Nat) :
    ge2021FrozenChannelShipped dim off
      = ge2021FrozenChannel dim FormalRV.Shor.Program.GidneyPrograms.arrs
          FormalRV.Shor.Program.GE2021Paper.fullEnvG off := rfl

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021SeamEnvPin.ge2021FrozenChannelShipped_eq

/-! ## §3. THE SEAM, AT THE PINNED CHANNEL -/

/-- **★★★★★ THE SEAM AT THE SHIPPED ENVIRONMENT — one scalar, right band, right env.**

`SeamDisagreement.ge2021_recordBandGoodMass_of_disagreement_le` with `env` pinned, so the band
`[500, 506)` is the one `fullEnvG` actually binds. -/
theorem shipped_recordBandGoodMass_of_disagreement_le
    (dim off : Nat) (hfit : 500 + 6 ≤ dim) (rho : DensityMat dim) (hrho : rho.PosSemidef)
    (Good : Finset (Fin (2 ^ 6))) (Q : Fin (2 ^ 6) → ℝ) (r δ : ℝ)
    (hQ : r ≤ ∑ x ∈ Good, Q x)
    (hdis : disagreementMass (progBandDist (ge2021FrozenChannelShipped dim off) 500 6 hfit rho)
      Q Good ≤ δ) :
    RecordBandGoodMass (ge2021FrozenChannelShipped dim off) 500 6 hfit rho Good (r - δ) :=
  FormalRV.Shor.ProgramAdapters.GE2021SeamDisagreement.ge2021_recordBandGoodMass_of_disagreement_le
    dim FormalRV.Shor.Program.GidneyPrograms.arrs FormalRV.Shor.Program.GE2021Paper.fullEnvG off
    hfit rho hrho Good Q r δ hQ hdis

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021SeamEnvPin.shipped_recordBandGoodMass_of_disagreement_le

/-! ## §4. ⚠ CONTROLS — both leaks, exhibited -/

/-- ⚠★★★★★ **LEAK 1, EXHIBITED: the unpinned seam quantifies over environments where the band
    constants are wrong.**

At `env := []` the record base is `0`, not `500` — the seam would be reading wires `[500, 506)` of a
circuit whose every wire expression collapsed to `0`.

⚠ ATTRIBUTABLE: stated about the same `recBase`/`nExp` lookups the band constants come from. -/
theorem the_unpinned_env_admits_a_wrong_band :
    (GExpr.var "recBase").eval ([] : VarEnv) [] ≠ 500
    ∧ (GExpr.var "nExp").eval ([] : VarEnv) [] ≠ 6 := by
  rw [record_band_base_is_env_specific.2, record_band_width_is_env_specific.2]
  exact ⟨by norm_num, by norm_num⟩

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021SeamEnvPin.the_unpinned_env_admits_a_wrong_band

/-! ## §5. ⚠ LEAK 2 — `hfit` IS TOO WEAK FOR WELL-TYPEDNESS (recorded, not closed) -/

/-- ⚠★★★★★ **THE SEAM'S FIT CONDITION DOES NOT MAKE THE CHANNEL WELL-TYPED.**

`hfit : 500 + 6 ≤ dim` admits `dim = 506`.  But `fullEnvG` binds `ctrl = 900`
(`GE2021Paper.lean:1247`), and `Circ.toBaseCom` emits gates at `off + q.eval env aenv` with no
`< dim` check, so at `dim = 506` the channel addresses wire `900`, which does not exist.

⇒ `ge2021_program_lowers` is TOTALITY, not well-typedness, and the band marginal's `∑ P ≤ 1` remains
undischarged — consistent with `BaseComPositivity.positivity_does_not_give_normalization`.  Closing
it needs `ComOK`, which nothing in the repo supplies for this program.

Stated as a theorem so the gap is in the kernel rather than in a docstring. -/
theorem hfit_does_not_bound_the_widest_wire :
    (500 + 6 : Nat) < (GExpr.var "ctrl").eval FormalRV.Shor.Program.GE2021Paper.fullEnvG [] := by
  show (506 : Nat) < 900
  norm_num

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021SeamEnvPin.hfit_does_not_bound_the_widest_wire

end

end FormalRV.Shor.ProgramAdapters.GE2021SeamEnvPin
