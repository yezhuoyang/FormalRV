/-
  FormalRV.Shor.ProgramAdapters.BaseComPositivity
  ════════════════════════════════════════════════
  ★★★★★ **`c_eval` PRESERVES POSITIVE SEMIDEFINITENESS — unconditionally, at every `BaseCom`.**

  ## The gap this closes, and why it was load-bearing

  `BandMarginal` §6 proves the offset-band Born marginal is non-negative *for a `PosSemidef` ρ*
  (`partialMeasDensityAt_nonneg`).  Every approximate-seam theorem the GE2021 chain routes through
  demands exactly that side condition on the PROGRAM's distribution:

  * `RecordBandSeamApprox.goodMass_ge_of_bandAgreesOffBad` — `hPnn : ∀ x, 0 ≤ P x`
  * `RecordBandSeamApprox.recordBandGoodMass_of_bandAgreesOffBad` — `hPnn` on `progBandDist`

  and `progBandDist c lo k hfit rho = partialMeasDensityAt … (c_eval c rho)`.  So `hPnn` is
  precisely "`c_eval c rho` is `PosSemidef`", and **no theorem of that shape existed**.  Measured
  before writing this module, not assumed: the only positivity facts under `FormalRV/` were
  `BaseComFold.psd_kraus_two` (pure matrix algebra, one Kraus pair) and
  `BaseComFold.psd_preserved_foldl` (a fold that ASSUMES the per-cell statement as a premise).
  `git log -S` finds no deleted version either.  The premise `psd_preserved_foldl` takes was never
  discharged for a `BaseCom`.

  ⇒ Without §1 the seam's `hPnn` can only ever be assumed, and an assumed non-negativity is where a
  "distribution" that is not one hides.

  ## Why it is UNCONDITIONAL, and why that is the interesting half

  `Com` has four constructors and `c_eval` is `ρ ↦ UρU†` / branch-sum-of-projections.  Both shapes
  are `K ρ K†`, which is `PosSemidef` for **any** `K` whatsoever — unitarity is never used.  So
  positivity needs no well-typedness hypothesis, no `q < dim`, and no completeness relation.

  ⚠ Its twin does NOT.  §3 exhibits one program and one `PosSemidef` ρ for which positivity holds
  and **trace preservation fails**: an out-of-range `app1` has `uc_eval = 0` (`pad_u_ill_typed`), so
  the channel annihilates the state.  That is why this module proves the positivity half only, and
  why `∑ P ≤ 1` remains a separate obligation requiring well-typedness — stated as a theorem here
  rather than as a docstring caveat.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` each deliverable.
-/
import FormalRV.Shor.ProgramAdapters.BaseComFold
import FormalRV.Shor.ProgramAdapters.BandMarginal
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.BaseComPositivity

open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Shor.ProgramAdapters.BandMarginal (partialMeasDensityAt partialMeasDensityAt_nonneg)

set_option autoImplicit false

noncomputable section

open scoped ComplexOrder

/-! ## §1. ★★★★★ THE STRUCTURAL INDUCTION

`BaseComFold.psd_kraus_two` already contains the one-branch conjugation fact, but only as a `have`
INSIDE its proof, so no consumer can reach it.  §1.1 names it; §1.2 is the induction. -/

/-- **Conjugation preserves positive semidefiniteness** — for an ARBITRARY `K`, not just a unitary.

    `Matrix.PosSemidef.conjTranspose_mul_mul_same` gives `(Bᴴ * ρ * B).PosSemidef`; take `B := Kᴴ`.

    ⚠ This is the helper trapped inside `BaseComFold.psd_kraus_two`'s proof (`:210-212`), lifted to
    a named lemma so §1.2 and any future channel argument can use it. -/
theorem psd_conj {n : Nat} (K ρ : Matrix (Fin n) (Fin n) ℂ) (h : ρ.PosSemidef) :
    (K * ρ * K.conjTranspose).PosSemidef := by
  simpa [Matrix.conjTranspose_conjTranspose] using h.conjTranspose_mul_mul_same K.conjTranspose

#verify_clean FormalRV.Shor.ProgramAdapters.BaseComPositivity.psd_conj

/-- **★★★★★ EVERY `BaseCom` IS A POSITIVITY-PRESERVING MAP.**

For every program `c` and every positive-semidefinite `ρ`, `c_eval c ρ` is positive semidefinite.

No hypothesis on `c`: no well-typedness, no `q < dim`, no gate-set restriction.  The four cases are
* `cskip` — the identity;
* `embedU u` — `uc_eval u · ρ · (uc_eval u)†`, one conjugation (§1.1);
* `useq` — the composite of two positivity-preserving maps;
* `meas n c₁ c₂` — a SUM of two conjugated-then-recursed branches, closed under `PosSemidef.add`.

⇒ This is the fact the approximate GE2021 seam's `hPnn` needs, and it is available at every lowered
program at once. -/
theorem c_eval_posSemidef {dim : Nat} (c : BaseCom dim) :
    ∀ ρ : DensityMat dim, ρ.PosSemidef → (c_eval c ρ).PosSemidef := by
  induction c with
  | cskip => intro ρ h; exact h
  | useq c₁ c₂ ih₁ ih₂ =>
      intro ρ h
      show (c_eval c₂ (c_eval c₁ ρ)).PosSemidef
      exact ih₂ _ (ih₁ ρ h)
  | embedU u =>
      intro ρ h
      show (uc_eval u * ρ * (uc_eval u).conjTranspose).PosSemidef
      exact psd_conj _ ρ h
  | meas n c₁ c₂ ih₁ ih₂ =>
      intro ρ h
      -- `c_eval_meas` is the definitional unfolding; using it keeps `proj` out of this
      -- namespace and avoids forcing `whnf` through the whole channel.
      rw [FormalRV.Framework.BaseCom.c_eval_meas]
      exact Matrix.PosSemidef.add (ih₁ _ (psd_conj _ ρ h)) (ih₂ _ (psd_conj _ ρ h))

#verify_clean FormalRV.Shor.ProgramAdapters.BaseComPositivity.c_eval_posSemidef

/-! ## §2. ★★★★★ THE CONSEQUENCE THE SEAM CONSUMES

`partialMeasDensityAt_nonneg` needed a `PosSemidef` matrix and had no way to obtain one from a
program.  §1 supplies it, so the band marginal of ANY lowered program on ANY physical input is a
non-negative function of the band value — at every device width, every band offset, every band
width. -/

/-- **★★★★★ THE BAND MARGINAL OF A LOWERED PROGRAM IS NON-NEGATIVE.**

The composition `c_eval` ∘ `partialMeasDensityAt` that `progBandDist` is definitionally equal to.
⇒ This is `hPnn` for `RecordBandSeamApprox`, at every program and every band. -/
theorem partialMeasDensityAt_c_eval_nonneg {D : Nat} (lo k : Nat) (hfit : lo + k ≤ D)
    (x : Fin (2 ^ k)) (c : BaseCom D) (ρ : DensityMat D) (h : ρ.PosSemidef) :
    0 ≤ partialMeasDensityAt D lo k hfit x (c_eval c ρ) :=
  partialMeasDensityAt_nonneg D lo k hfit x (c_eval c ρ) (c_eval_posSemidef c ρ h)

#verify_clean
  FormalRV.Shor.ProgramAdapters.BaseComPositivity.partialMeasDensityAt_c_eval_nonneg

/-- …and bounded above by the output's total mass, so the band read of a lowered program is a
    genuine SUB-DISTRIBUTION on `[lo, lo+k)`. -/
theorem partialMeasDensityAt_c_eval_le_trace {D : Nat} (lo k : Nat) (hfit : lo + k ≤ D)
    (x : Fin (2 ^ k)) (c : BaseCom D) (ρ : DensityMat D) (h : ρ.PosSemidef) :
    partialMeasDensityAt D lo k hfit x (c_eval c ρ) ≤ (Matrix.trace (c_eval c ρ)).re :=
  FormalRV.Shor.ProgramAdapters.BandMarginal.partialMeasDensityAt_le_trace D lo k hfit x
    (c_eval c ρ) (c_eval_posSemidef c ρ h)

#verify_clean
  FormalRV.Shor.ProgramAdapters.BaseComPositivity.partialMeasDensityAt_c_eval_le_trace

/-! ## §3. ⚠ CONTROLS — attributable, in the same increment

Two controls, each aimed at a specific way §1 could be over-read.  Neither restates its input. -/

/-- ⚠★★★★★ **CONTROL 1 — POSITIVITY IS NOT NORMALIZATION, and the gap is EXHIBITED.**

One program, one `PosSemidef` input, both halves evaluated:
* the output IS positive semidefinite (§1 applies — no hypothesis needed), yet
* its trace is `0` while the input's is `2`.

The witness is an out-of-range application: at `dim = 1` the index `1` is not a wire, so
`pad_u_ill_typed` makes `uc_eval` the ZERO matrix and the channel annihilates the state.

⇒ `∑ P ≤ 1` — the other Born side condition the Ekerå–Håstad routes demand — does **not** follow
from §1 and needs a WELL-TYPEDNESS hypothesis that §1 deliberately does not assume.  Stated as a
theorem so nobody quotes §1 as "the frozen program's band read is a probability distribution".

⚠ ATTRIBUTABLE: the same `c` and the same `ρ` appear in all three conjuncts, so this is a fact about
`c_eval`'s trace behaviour and not a generic remark about unnormalised matrices. -/
theorem positivity_does_not_give_normalization :
    ((1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ).PosSemidef)
    ∧ (c_eval (Com.embedU (UCom.app1 (BaseUnitary.R 0 0 0) 1) : BaseCom 1)
        (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ)).PosSemidef
    ∧ Matrix.trace (c_eval (Com.embedU (UCom.app1 (BaseUnitary.R 0 0 0) 1) : BaseCom 1)
        (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ)) = 0
    ∧ Matrix.trace (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) = 2 := by
  have hone : (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ).PosSemidef := Matrix.PosSemidef.one
  -- the out-of-range application denotes the ZERO matrix
  have hz : uc_eval (UCom.app1 (BaseUnitary.R 0 0 0) 1 : BaseUCom 1) = 0 := by
    show ueval_r 1 1 (BaseUnitary.R 0 0 0) = 0
    show pad_u 1 1 (rotation 0 0 0) = 0
    exact pad_u_ill_typed _ (le_refl 1)
  have hchan : (c_eval (Com.embedU (UCom.app1 (BaseUnitary.R 0 0 0) 1) : BaseCom 1)
      (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ)) = 0 := by
    show uc_eval (UCom.app1 (BaseUnitary.R 0 0 0) 1 : BaseUCom 1) * _
          * (uc_eval (UCom.app1 (BaseUnitary.R 0 0 0) 1 : BaseUCom 1)).conjTranspose = 0
    rw [hz]
    simp
  refine ⟨hone, ?_, ?_, ?_⟩
  · rw [hchan]; exact Matrix.PosSemidef.zero
  · rw [hchan, Matrix.trace_zero]
  · simp [Matrix.trace_one]

#verify_clean
  FormalRV.Shor.ProgramAdapters.BaseComPositivity.positivity_does_not_give_normalization

/-- ⚠★★★★ **CONTROL 2 — THE INPUT HYPOTHESIS IS LOAD-BEARING.**

Drop `ρ.PosSemidef` and §1 is false: the identity program carries `-1` to `-1`, which is not
positive semidefinite.  So `c_eval_posSemidef`'s hypothesis is not one the statement shape hands out
for free, and §2's `hPnn` genuinely depends on the input being a physical state.

⚠ ATTRIBUTABLE: the conclusion is stated about `c_eval` applied to the witness, not about the
witness matrix alone. -/
theorem input_positivity_is_load_bearing :
    ∃ (c : BaseCom 1) (ρ : DensityMat 1), ¬ ρ.PosSemidef ∧ ¬ (c_eval c ρ).PosSemidef := by
  refine ⟨Com.cskip, (-1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ), ?_, ?_⟩ <;>
  · intro h
    have h2 : (0 : ℂ) ≤ (-1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) ⟨0, by norm_num⟩
        ⟨0, by norm_num⟩ := h.diag_nonneg
    have h3 : (0 : ℝ) ≤ ((-1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) ⟨0, by norm_num⟩
        ⟨0, by norm_num⟩).re := by simpa using (Complex.le_def.mp h2).1
    rw [show ((-1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) ⟨0, by norm_num⟩ ⟨0, by norm_num⟩)
        = (-1 : ℂ) from by simp [Matrix.one_apply_eq]] at h3
    norm_num at h3

#verify_clean
  FormalRV.Shor.ProgramAdapters.BaseComPositivity.input_positivity_is_load_bearing

end

end FormalRV.Shor.ProgramAdapters.BaseComPositivity
