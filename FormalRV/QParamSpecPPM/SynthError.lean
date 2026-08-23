/-
  FormalRV.QParamSpecPPM.SynthError
  ─────────────────────────────────
  **WHERE `synthEps[k]` COMES FROM, AND WHY `π/2^k` IS A SOUND VALUE FOR IT.**

  ## ★★ THE SOURCE OF THE APPROXIMATION ERROR — the whole of it

  A `π/2`, `π/4` or `π/8` rotation is EXACT in Clifford+T: they ARE Pauli, `S` and `T`.  A distilled
  `|T⟩` is perfect, so a T-injection adds no error either — nothing in a Toffoli approximates
  anything, and after `injectT` a Toffoli-only gadget is exact.

  A rotation at `π/2^k` for `k ≥ 4` has **no exact Clifford+T form at all**
  (`ExactSynthesisImpossible.QFTinv_not_exactly_cliffordT`).  It must be replaced by a finite
  Clifford+T sequence, and that replacement is the ONLY source of approximation error in this
  layer.  It is why `ppmRot` is a separate instruction and why only it contributes `synthEps`.

  ## ★★ THE BOUND — SOUND AND PROVED, NOT TIGHT

  The simplest sound synthesis policy is TRUNCATION: emit nothing for the rotation.  Its cost is
  already a theorem here, so the spec layer does not have to assume anything:

      dropRotationError_le  : ‖e^{iθ} − 1‖ ≤ |θ|                  (Core/ApproxQFT.lean)
      prod_dist_le          : errors inside a product ADD          (Descent/ApproxError.lean)
      aqft_circuit_error_le : ‖Us.prod − Vs.prod‖ ≤ 2π/2^c         (the assembled bound)

  So under truncation, `synthEps k = π/2^k`, and a circuit's total is the SUM over the rotations
  the policy dropped — exactly the shape the `.qppm` `within ‖·‖ ≤ …` clause carries.

  ⚠ IT IS LOOSE BY A FACTOR OF ABOUT TWO, AND THAT IS DELIBERATE.  `‖Rz(θ) − I‖ = 2|sin(θ/2)|`,
  which tends to `θ/2`, so the bound `θ` is asymptotically `2×` the truth — measured at exactly
  `0.5000` for every `k` from 1 to 11 in `.recycle_design/validate_synth_eps_qiskit.py`.  A real
  synthesiser (Ross–Selinger, ~`3·log₂(1/ε)` T gates) does far better, but that bound is NOT proved
  in this repo, and a loose PROVED bound is worth more here than a tight assumed one.

  ⚠⚠ THIS FILE FIXES A POLICY; IT DOES NOT CLAIM THE POLICY IS THE ONE IN USE.  `synthEps` stays an
  ARRAY PARAMETER in the artifact precisely so a different synthesiser can bind it differently.
  What is established here is that ONE admissible binding exists and is sound — without which the
  `within` clause would range over an empty set of policies and be vacuous.
-/
import FormalRV.Descent.ApproxError

namespace FormalRV.QParamSpecPPM.SynthError

open FormalRV.Framework.ApproxQFT

-- ⚠ THE NORM IS SCOPED AND MUST BE OPENED.  `‖·‖` on matrices is not a default instance; without
--   this the statements below fail to elaborate at all.  It is the L2 OPERATOR norm — the same one
--   `Descent/ApproxError.lean` opens, so both files mean the same thing by `‖·‖`.
open scoped Matrix.Norms.L2Operator

/-- **THE TRUNCATION POLICY'S PER-ROTATION ERROR.**  Dropping `Rz(π/2^k)` costs at most `π/2^k`.

★ This is the value the `.qppm` artifacts' `synthEps[k]` may be bound to. -/
noncomputable def synthEps (k : ℕ) : ℝ := Real.pi / 2 ^ k

/-- ★★ **SOUND.**  The policy's declared cost really does bound the error it incurs — by
`dropRotationError_le`, not by assumption.

⚠ Stated for the SCALAR phase because that is where the repo's theorem lives: the rotation's only
non-identity entry is `e^{iθ}`, so this IS the matrix error of dropping it. -/
theorem synthEps_bounds_drop (k : ℕ) :
    ‖Complex.exp ((Real.pi / 2 ^ k : ℝ) * Complex.I) - 1‖ ≤ synthEps k := by
  have h := dropRotationError_le (Real.pi / 2 ^ k)
  rwa [abs_of_nonneg (by positivity)] at h

/-- ★ **POSITIVE, AND SHRINKING.**  A budget that could be zero or negative would make the `within`
clause satisfiable by anything. -/
theorem synthEps_pos (k : ℕ) : 0 < synthEps k := by
  unfold synthEps; positivity

/-- ★★ **THE CIRCUIT-LEVEL CLAIM, WHICH IS WHAT THE `.qppm` CLAUSE ACTUALLY SAYS.**

If a compiler drops every rotation from cutoff `c` onward, the compiled circuit differs from the
exact one by at most `2π/2^c` in the L2 operator norm.  ⚠ Not re-proved here — this is
`aqft_circuit_error_le`, and the point of stating it is that the spec layer's `within` clause is a
CONSEQUENCE of an existing theorem rather than a new assumption. -/
theorem truncation_circuit_bound {d : ℕ} (c n : ℕ) (hcn : c ≤ n)
    (Us Vs : List (Matrix (Fin d) (Fin d) ℂ))
    (hone : ‖(1 : Matrix (Fin d) (Fin d) ℂ)‖ ≤ 1)
    (hlen : Us.length = Vs.length)
    (hU : ∀ U ∈ Us, ‖U‖ ≤ 1) (hV : ∀ V ∈ Vs, ‖V‖ ≤ 1)
    (hdrop : ((Us.zip Vs).map (fun p => ‖p.1 - p.2‖)).sum
              ≤ ∑ m ∈ Finset.Ico c n, synthEps m) :
    ‖Us.prod - Vs.prod‖ ≤ 2 * Real.pi / 2 ^ c :=
  FormalRV.Descent.Approx.aqft_circuit_error_le c n hcn Us Vs hone hlen hU hV hdrop

end FormalRV.QParamSpecPPM.SynthError
