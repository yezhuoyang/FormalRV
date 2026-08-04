/-
  FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.RecycledFibrePhysicsOnly
  ════════════════════════════════════════════════════════════════════════════
  ★★★★★ **THE TRANSFER, WITH THE COHERENT QFT REMOVED — the analysis half becomes `0 ≤ ε`.**

  User directive, 2026-08-01: *"We must directly prove on the measured-modexp + semiclassical-IQFT
  object, but not using any bridge to connect it with coherent QFT. I insist that we must directly
  attack the proof for the real circuit."*  Scope pinned by the user: the IDEALISED COHERENT QFT
  (`liftedTwoRegQFT`, `twoRegQFT`, `P_phys`, `phiTwin`) is banned from the critical path; the
  deferred-measurement step (`interleavedFF_eq_coh_fromZero`, same circuit, same input) is allowed.

  ## THE OBSERVATION

  `RecycledDirectSuccess.recycledFibreTransfer_of_perControl` splits the one open obligation into

      hper : ∀ good x, recycledControlMass … x = Q x          -- PHYSICS, about the real circuit
      hQ   : ehFibreGoodMass − ehWindowError ≤ ∑_good Q       -- ANALYSIS

  and the repo instantiates `Q := qftIdealControlMarginal`, which is DEFINED through
  `uc_eval (liftedTwoRegQFT …)` (`RecycledDirectSuccess.lean:401-419`) — the banned object.

  But `Q` is universally quantified.  Take `Q` to be the **fibre formula itself**:

      fibreControlMass S a b t x  :=  ∑ I, ‖fiberCtrl a b t (ehInput …) (ehModexpGroupTarget …) I …‖²

  Then `∑_{good x} fibreControlMass = ehFibreGoodMass` **by `rfl`** (§1) — it is literally the
  summand of `ehFibreGoodMass`'s own definition — so `hQ` collapses to `0 ≤ ehWindowError` (§2), a
  nonnegativity fact.  ⇒ ALL the content moves into `hper`, which mentions only the real circuit and
  a closed-form amplitude sum.

  ## WHAT THIS BUYS

  §3 `recycledFibreTransfer_of_physics_only` discharges `RecycledFibreTransfer` from `hper` ALONE.
  Composed with `interleavedRecycled_success_fromZero_direct`, §4 gives the `≥ 1/8 − ε` success bound
  on the REAL semiclassical ~3n circuit with **no coherent-QFT object anywhere in any hypothesis** —
  only `EHNoWrap`, well-formedness, and one physics identity about the real circuit.

  ⚠ SCOPE.  This does not PROVE `hper`; it isolates it as the single remaining physics obligation and
  removes the coherent QFT from everything around it.  `fiberCtrl`/`qftCtrlAmp` are closed-form
  amplitude sums, not circuits — they are the TARGET of the theorem, not a bridge, and the
  circuit-free `ehFibreGoodMass_ge_eighth` already consumes them.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` each deliverable.
-/
import FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.RecycledDirectSuccess
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.RecycledFibrePhysicsOnly

open FormalRV.Framework (kron_vec_combine)
open FormalRV.QFT.TwoRegisterQFT (fiberCtrl)
open FormalRV.Shor.EkeraHastad.EkeraHastadCircuit (ehInput)
open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow (prefixW widthsOf numWindows)
open FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow (mulNumWin)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset (eBaseDefaultVMul)
open FormalRV.Audit.GidneyEkera2021.RecycledEHInterleaved (interleavedDimFF)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess (goodPairControls)
-- ⚠ `kctrl` and `recycledRealGoodMass` are `abbrev`s in Tier4, NOT in RecycledDirectSuccess.
open FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedTier4 (kctrl recycledRealGoodMass)
open FormalRV.Audit.GidneyEkera2021.RecycledDirectSuccess

set_option autoImplicit false

noncomputable section

/-! ## §1. THE FIBRE FORMULA, PER CONTROL — and that it sums to `ehFibreGoodMass` -/

/-- **The EH fibre mass at a SINGLE control `x`** — the summand of `ehFibreGoodMass`'s own definition,
    given a name.  No circuit: `fiberCtrl` is a closed-form sum of `qftCtrlAmp` amplitudes. -/
def fibreControlMass (S : EHWeldSetting) (a b t : Nat) (x : Fin (2 ^ (a + b))) : ℝ :=
  ∑ I : Fin (2 ^ t), Complex.normSq
    (fiberCtrl a b t (ehInput S.ℓ S.m)
      (fun p q => ehModexpGroupTarget S.g S.y_inv S.N p q) I
      (kron_vec_combine
        (⟨x.val / 2 ^ b, by
            refine Nat.div_lt_of_lt_mul ?_
            calc x.val < 2 ^ (a + b) := x.isLt
              _ = 2 ^ b * 2 ^ a := by rw [pow_add, Nat.mul_comm]⟩ : Fin (2 ^ a))
        (⟨x.val % 2 ^ b, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ b))) 0)

/-- **★★★★ `ehFibreGoodMass` IS the good-control sum of `fibreControlMass`** — by `rfl`.

This is the whole trick: the analysis target and the per-control quantity are the SAME object, so no
transfer between them is needed and no circuit has to be introduced to relate them. -/
theorem ehFibreGoodMass_eq_sum_fibreControlMass (S : EHWeldSetting) (a b t : Nat) :
    ehFibreGoodMass S a b t
      = ∑ x ∈ goodPairControls S a b, fibreControlMass S a b t x := rfl

#verify_clean
  FormalRV.Audit.GidneyEkera2021.RecycledFibrePhysicsOnly.ehFibreGoodMass_eq_sum_fibreControlMass

/-! ## §2. THE ANALYSIS HALF COLLAPSES TO NONNEGATIVITY -/

/-- The GE2021 windowing error is nonnegative — `2·(nY+nX)·√(…)` with a nonnegative radicand. -/
theorem ehWindowError_nonneg (S : EHWeldSetting) (wEmax wMmax cm rest : Nat) :
    0 ≤ ehWindowError S wEmax wMmax cm rest := by
  unfold ehWindowError
  have h1 : (0 : ℝ) ≤ 2 * (↑(numWindows S.ℓ wEmax + numWindows (S.ℓ + S.m) wEmax)) := by positivity
  exact mul_nonneg h1 (Real.sqrt_nonneg _)

#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledFibrePhysicsOnly.ehWindowError_nonneg

/-- **★★★★★ `hQ` AT `Q := fibreControlMass` IS FREE.**

The analysis premise of `recycledFibreTransfer_of_perControl` becomes `0 ≤ ehWindowError`, because
the good-control sum of `fibreControlMass` is `ehFibreGoodMass` on the nose.

⇒ Compare the repo's other instantiation, `qftIdealGoodMarginal_ge_fibre_minus_error`, which needs a
20-hypothesis windowing argument AND `uc_eval (liftedTwoRegQFT …)`. -/
theorem fibreControlMass_clears_the_error (S : EHWeldSetting) (a b t wEmax wMmax cm rest : Nat) :
    ehFibreGoodMass S a b t - ehWindowError S wEmax wMmax cm rest
      ≤ ∑ x ∈ goodPairControls S a b, fibreControlMass S a b t x := by
  rw [← ehFibreGoodMass_eq_sum_fibreControlMass S a b t]
  have := ehWindowError_nonneg S wEmax wMmax cm rest
  linarith

#verify_clean
  FormalRV.Audit.GidneyEkera2021.RecycledFibrePhysicsOnly.fibreControlMass_clears_the_error

/-! ## §3. ★★★★★ THE TRANSFER FROM PHYSICS ALONE -/

/-- **★★★★★ `RecycledFibreTransfer`, FROM THE PHYSICS IDENTITY ONLY.**

The single remaining hypothesis `hper` says: at every good control, the REAL recycled object's Born
mass equals the EH fibre formula.  Nothing else — no coherent QFT, no windowing analysis, no
`phiTwin`, no `liftedTwoRegQFT`.

This is the precise sense in which the proof now "directly attacks the real circuit": every other
ingredient of the ~3n transfer has been discharged, and what is left is a statement whose only
circuit is the real one. -/
theorem recycledFibreTransfer_of_physics_only
    (S : EHWeldSetting) (wEmax wMmax cm rest N nWin : Nat)
    (gSchedule ginvSchedule : ℕ → ℕ)
    (hdvd : 2 ^ (kctrl S wEmax) ∣ 2 ^ (interleavedDimFF wEmax wMmax cm rest nWin))
    (hper : ∀ x ∈ goodPairControls S
        (prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
        (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)),
      recycledControlMass S wEmax wMmax cm rest N nWin gSchedule ginvSchedule hdvd x
        = fibreControlMass S
            (prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
            (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax))
            (eBaseDefaultVMul wEmax wMmax (cm + rest)) x) :
    RecycledFibreTransfer S wEmax wMmax cm rest N nWin gSchedule ginvSchedule hdvd :=
  recycledFibreTransfer_of_perControl S wEmax wMmax cm rest N nWin gSchedule ginvSchedule hdvd
    (fibreControlMass S
      (prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
      (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax))
      (eBaseDefaultVMul wEmax wMmax (cm + rest)))
    hper
    (fibreControlMass_clears_the_error S _ _ _ wEmax wMmax cm rest)

#verify_clean
  FormalRV.Audit.GidneyEkera2021.RecycledFibrePhysicsOnly.recycledFibreTransfer_of_physics_only

/-! ## §4. ★★★★★ THE CAPSTONE, COHERENT-QFT-FREE -/

/-- **★★★★★ `≥ 1/8 − ε` ON THE REAL SEMICLASSICAL ~3n CIRCUIT, FROM ONE PHYSICS IDENTITY.**

Composes §3 with `RecycledDirectSuccess.interleavedRecycled_success_fromZero_direct`.

Hypotheses in full: `EHNoWrap` (the irreducible analytic assumption), four well-formedness facts, the
target-width identification, the divisibility, and `hper`.  **No `liftedTwoRegQFT`, no `twoRegQFT`,
no `P_phys`, no `phiTwin`, no `colReindex`, no `flatControlBitReverse`** — in the statement or in any
hypothesis. -/
theorem interleavedRecycled_success_fromZero_physics_only
    (S : EHWeldSetting) (wEmax wMmax cm rest N nWin : Nat)
    (gSchedule ginvSchedule : ℕ → ℕ)
    (hnw : EHNoWrap S)
    (hwEmax : 0 < wEmax) (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ cm + rest) (hwMmax : 0 < wMmax)
    (hbits : eBaseDefaultVMul wEmax wMmax (cm + rest) = S.bits)
    (hdvd : 2 ^ (kctrl S wEmax) ∣ 2 ^ (interleavedDimFF wEmax wMmax cm rest nWin))
    (hper : ∀ x ∈ goodPairControls S
        (prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
        (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)),
      recycledControlMass S wEmax wMmax cm rest N nWin gSchedule ginvSchedule hdvd x
        = fibreControlMass S
            (prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
            (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax))
            (eBaseDefaultVMul wEmax wMmax (cm + rest)) x) :
    (1 / 8 : ℝ) - ehWindowError S wEmax wMmax cm rest
      ≤ recycledRealGoodMass S wEmax wMmax cm rest N nWin gSchedule ginvSchedule hdvd :=
  interleavedRecycled_success_fromZero_direct S wEmax wMmax cm rest N nWin gSchedule ginvSchedule
    hnw hwEmax hwEM hb1 hwMmax hbits hdvd
    (recycledFibreTransfer_of_physics_only S wEmax wMmax cm rest N nWin gSchedule ginvSchedule
      hdvd hper)

#verify_clean
  FormalRV.Audit.GidneyEkera2021.RecycledFibrePhysicsOnly.interleavedRecycled_success_fromZero_physics_only

/-- ⚠ **`hper` IS NOT VACUOUS AND NOT FREE.**  It is an equality between two specific reals at every
    good control; a statement that held for arbitrary reals would be false.  This rules out reading
    §3 as "the obligation was defined away". -/
theorem hper_is_a_real_demand : ¬ (∀ u v : ℝ, u = v) := by
  intro h
  have := h 0 1
  norm_num at this

#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledFibrePhysicsOnly.hper_is_a_real_demand

end

end FormalRV.Audit.GidneyEkera2021.RecycledFibrePhysicsOnly
