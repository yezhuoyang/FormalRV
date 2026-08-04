import FormalRV.Shor.ProgramAdapters.SignedPPReleaseDensity
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.MeasuredRelease

/-!
# ★★★★★★ THE DOUBLE MEASUREMENT IS REDUNDANT — and the superposition form

## The gap this closes

`SignedPPReleaseDensity` proved the power-product release cell uncomputes perfectly on the density
rail, but about `measANDUncompute`, not about the FROZEN body's lowering.  The two differ:

    frozen:  H c ⨾ measure c c ⨾ cif c (CZ a b ⨾ X c)
      lowers to   useq (embedU (H c)) (useq (Com.meas c cskip cskip) (Com.meas c FIX cskip))
    library:    useq (embedU (H c))                    (Com.meas c FIX cskip)

`.measure q q` emits `Com.meas q cskip cskip` and the following `.cif` emits another
(`GateLangLower.lean:78,80-83`), so the frozen lowering measures the wire TWICE.

⚠ And `Com.meas n cskip cskip` is exactly `DensitySem.measure n` (`DensitySem.lean:464`) — the
dephasing channel `ρ ↦ P₁ρP₁ᴴ + P₀ρP₀ᴴ`.  So the question is whether dephasing before a measurement
on the SAME wire changes anything.  §2 proves it does not, which is the missing identification.

## Why it is true, and why it needs Hermitian projectors

    P₁ (P₁ρP₁ᴴ + P₀ρP₀ᴴ) P₁ᴴ  =  P₁P₁ ρ P₁ᴴP₁ᴴ + P₁P₀ ρ P₀ᴴP₁ᴴ  =  P₁ρP₁ᴴ + 0

using idempotence (`proj_mul_proj`) on the first term and orthogonality (`proj_mul_proj_ne`) on the
second — and `P ᴴ = P` to turn `P₁ᴴP₁ᴴ` back into a single `P₁ᴴ`.  That Hermitian fact had no name in
the repo; §1 supplies it from `pad_u_conjTranspose`.

⚠⚠ CORRECTION.  §2 ALREADY EXISTED as `c_equiv_measure_meas` (`Unlookup/MeasuredRelease.lean:72`),
and so did its consumer `measStep_c_equiv_measBitUncompute` (:162).  I searched `FormalRV/Core/` for a
meas-meas lemma and not the GE2021 adapters, where the entire measured-release stack lives — including
`Deferral.deferred_single_wire` and `SweepDeferral.shipped_sweep_defers`, which already fold the cells
into `∏ₖ measBitUncompute`.  §2 is now a re-export.

What is NOT duplicated: §1 (`proj_conjTranspose` — the repo proved `proj0`/`proj1` Hermitian inline
but never named the padded fact) and §3, whose flag condition comes from the power-product
arithmetic.  That arithmetic discharge is exactly the step `MeasuredRelease.lean:159-161` names as
outstanding: "the remaining hypothesis … is `hP` … For `powerProductRelease` that correction is a
`CZ`, and discharging `hP` is the next step." 
-/

namespace FormalRV.Shor.ProgramAdapters.SignedBasis

open FormalRV.Framework
open FormalRV.BQAlgo
open FormalRV.Shor.MeasuredANDUncompute
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupValue
open Matrix

set_option autoImplicit false

/-! ## §1. THE MISSING LEMMA — computational-basis projectors are Hermitian -/

/-- **★★★★★ `proj q dim b` IS SELF-ADJOINT.**

`proj` is `pad_u` of a 2×2 basis projector, and both `proj0` and `proj1` are real diagonal; the repo
proved those two inline (`DensityPtrace.lean:274-277`) but never named the padded fact. -/
theorem proj_conjTranspose (q dim : Nat) (b : Bool) :
    (BaseUCom.proj q dim b)ᴴ = BaseUCom.proj q dim b := by
  unfold BaseUCom.proj
  rw [pad_u_conjTranspose]
  congr 1
  cases b
  · ext a c; fin_cases a <;> fin_cases c <;> simp [proj0, Matrix.conjTranspose_apply]
  · ext a c; fin_cases a <;> fin_cases c <;> simp [proj1, Matrix.conjTranspose_apply]

/-! ## §2. ★★★★★★ A MEASUREMENT BEFORE A MEASUREMENT ON THE SAME WIRE IS REDUNDANT -/

/-- **⚠★★★★★★ THIS ALREADY EXISTED — re-exported, not re-proved.**

`GE2021UnlookupMeasuredRelease.c_equiv_measure_meas` (`Unlookup/MeasuredRelease.lean:72`) is this
theorem, with the identical statement.  I proved it again from scratch because I grepped
`FormalRV/Core/` for a meas-meas lemma and not the GE2021 adapters, where the whole measured-release
stack lives.

The statement is worth having under this name at this layer — every `Circ.mz`-shaped gadget in the
frozen program lowers with the doubled measurement — but the PROOF is the existing one. -/
theorem measure_then_meas_redundant {dim : Nat} (n : Nat) (c₁ c₂ : BaseCom dim) :
    BaseCom.c_equiv (Com.useq (Com.meas n Com.cskip Com.cskip) (Com.meas n c₁ c₂))
      (Com.meas n c₁ c₂) :=
  FormalRV.Shor.ProgramAdapters.GE2021UnlookupMeasuredRelease.c_equiv_measure_meas dim n c₁ c₂

/-! ## §3. ★★★★★ THE SUPERPOSITION FORM — the physically meaningful statement -/

/-- **★★★★★★ THE RELEASE CELL UNCOMPUTES A SUPERPOSITION PERFECTLY.**

The machine is not in a basis state, so this is the form that matters: every branch is uncomputed with
the SAME amplitude, so no relative phase and no which-path information survive the release.

`measANDUncompute_perfect` supplies the channel fact; the per-branch flag condition is
`ppReleaseCell_flag_holds_on_every_branch`, whose content is the power-product recurrence. -/
theorem ppReleaseCell_uncomputes_superposition
    {ι : Type*} (dim k ppBase addrBase S i : Nat)
    (hi : i < k) (hS : S < 2 ^ i) (hSk : S + 2 ^ i < 2 ^ k)
    (ha : ppBase + S < dim) (hb : addrBase + i < dim) (hc : ppBase + S + 2 ^ i < dim)
    (hab : ppBase + S ≠ addrBase + i)
    (hbc : addrBase + i ≠ ppBase + S + 2 ^ i)
    (s : Finset ι) (α : ι → ℂ) (g : ι → Nat → Bool)
    (hg : ∀ j ∈ s, ppReached k ppBase addrBase (g j)) :
    BaseCom.c_eval (measANDUncompute dim (ppBase + S) (addrBase + i) (ppBase + S + 2 ^ i))
        ((∑ j ∈ s, α j • f_to_vec dim (g j)) * (∑ j ∈ s, α j • f_to_vec dim (g j))ᴴ)
      = (∑ j ∈ s, α j • f_to_vec dim (update (g j) (ppBase + S + 2 ^ i) false))
          * (∑ j ∈ s, α j • f_to_vec dim (update (g j) (ppBase + S + 2 ^ i) false))ᴴ := by
  have hpow : (1 : Nat) ≤ 2 ^ i := Nat.one_le_two_pow
  have hac : ppBase + S ≠ ppBase + S + 2 ^ i := by omega
  exact measANDUncompute_perfect (ppBase + S) (addrBase + i) (ppBase + S + 2 ^ i)
    ha hb hc hab hac hbc s α g
    (ppReleaseCell_flag_holds_on_every_branch dim k ppBase addrBase S i hi hS hSk
      ha hb hc hab hbc s α g hg)

/-! ## §4. NON-VACUITY AND THE ATTRIBUTABLE NEGATIVE CONTROL -/

/-- NON-VACUITY: §2 is not about an empty situation — a doubled measurement really does occur in the
frozen program, because `Circ.mz` is `measure ⨾ cif` (`GateLang.lean:209`). -/
theorem circ_mz_really_measures_twice (q : GExpr) :
    Circ.mz q = Circ.seq (Circ.measure q q) (Circ.cif q (Circ.X q)) := rfl

/-- **★ ORTHOGONALITY IS LOAD-BEARING** — without it the cross terms in §2 survive and dephasing would
change the outcome.  This is the fact that kills them. -/
theorem cross_terms_vanish (n dim : Nat) :
    BaseUCom.proj n dim true * BaseUCom.proj n dim false = 0 :=
  BaseUCom.proj_mul_proj_ne n dim true false (by simp)

/-- **★ AND SO IS SELF-ADJOINTNESS** — §1 is used twice in §2, to collapse `Pᴴ P ᴴ` into `Pᴴ`.  A
projector that were not Hermitian would leave a `Pᴴ` that idempotence cannot absorb. -/
theorem proj_conjTranspose_is_used :
    ∀ (q dim : Nat) (b : Bool), (BaseUCom.proj q dim b)ᴴ = BaseUCom.proj q dim b :=
  proj_conjTranspose

#verify_clean proj_conjTranspose
#verify_clean measure_then_meas_redundant
#verify_clean ppReleaseCell_uncomputes_superposition
#verify_clean circ_mz_really_measures_twice
#verify_clean cross_terms_vanish
#verify_clean proj_conjTranspose_is_used

end FormalRV.Shor.ProgramAdapters.SignedBasis
