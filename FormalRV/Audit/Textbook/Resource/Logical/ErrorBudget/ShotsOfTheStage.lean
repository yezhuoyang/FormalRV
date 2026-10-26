import FormalRV.Audit.Textbook.Resource.Logical.ErrorBudget.Shots
import FormalRV.Audit.Textbook.Semantic.Compilation.IdealRun

/-!
# The number of shots of the compiled stage, without logical error

`Shots.lean` is arithmetic on the row and takes the row's inequality as a hypothesis.  Here that
hypothesis is discharged for the logical-measurement stage `Textbook.qppm` on a machine without
logical errors, by `Semantic/Compilation/IdealRun.lean`:

* `exponent_le_4096`: the row's guard `2^m ≤ 2·N²` and a modulus below `2^2048` give at most 4096
  exponent qubits, so the approximation error is at most `rowApproxError 4096 ≤ 2.44·10⁻⁴`;
* `expected_shots_of_the_stage`: at every parameter point of the row with `N < 2^2048`, where
  `j` is the order of `a`, one run of the stage's own channel succeeds with probability more than
  `1.1069·10⁻³`, and independent runs need at most `904` shots in expectation.

The runs are independent repetitions of one channel on the prepared input, so every run fails
with the same probability `1 − pr`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.Vanilla.ErrorBudget

open FormalRV.Shor.Program.GateLang FormalRV.QParam FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open FormalRV.Descent.Passes.CliffordT (ctPolicy)
open FormalRV.QParamSpec.CorpusShor FormalRV.QParamSpec.CorpusShorRow
open FormalRV.QParamSpec.CorpusShorRow.ReqDecode
open FormalRV.Audit.Vanilla.Compilation (vaRow vaRow_defs vaArtifact row_facts ideal_run_success)

/-- A modulus below `2^k` with `2^m ≤ 2·N²` has at most `2·k` exponent qubits. -/
theorem exponent_le_double {N m k : ℕ} (hN : N < 2 ^ k) (hm : 2 ^ m ≤ 2 * N ^ 2) : m ≤ 2 * k := by
  have h2 : N ^ 2 < 2 ^ (k * 2) :=
    lt_of_lt_of_eq (Nat.pow_lt_pow_left hN two_ne_zero) (pow_mul 2 k 2).symm
  have h3 : 2 ^ m < 2 ^ (k * 2 + 1) :=
    calc 2 ^ m ≤ 2 * N ^ 2 := hm
      _ < 2 * 2 ^ (k * 2) := (Nat.mul_lt_mul_left (by norm_num : 0 < 2)).mpr h2
      _ = 2 ^ (k * 2 + 1) := (pow_succ' 2 (k * 2)).symm
  have h4 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h3
  omega

/-- A modulus below `2^2048` with `2^m ≤ 2·N²` has at most 4096 exponent qubits. -/
theorem exponent_le_4096 {N m : ℕ} (hN : N < 2 ^ 2048) (hm : 2 ^ m ≤ 2 * N ^ 2) : m ≤ 4096 :=
  exponent_le_double hN hm

/-- ★★★★★ **The number of shots of the compiled stage, without logical error.**  At every
parameter point of the row with a modulus below `2^2048`, where `j` is the order of `a`, whenever
the stage's footprint fits the machine: on every valid input meeting the `assumes`, the stage's
own channel finds the order with probability `pr` more than `1.1069·10⁻³`, and independent runs
all fail `k` times with probability `(1 − pr)^k`, whose sum, the expected number of shots, is at
most `904`. -/
theorem expected_shots_of_the_stage
    (Fs dim m bits N aa ainv rec : Nat) (c : Ctx)
    (hv : ∀ name, name ≠ "dim" →
      c.lookupVar name = (((GExpr.var name).eval (shorEnv m bits N aa ainv rec) [] : Nat) : ℂ))
    (hd : c.lookupVar "dim" = (dim : ℂ))
    (hrecord : ∃ width, vaRow.qWidth = some width ∧
      c.recBase = toN (SExpr.evalF vaRow_defs Fs c width))
    (hFb : bits + 2 ≤ Fs) (hFm : 2 * m + 7 ≤ Fs)
    (hN2048 : N < 2 ^ 2048)
    (j : Nat) (hj : j < N)
    (hreq : SProp'.holds vaRow_defs Fs (c.withVar "r" ((j : Nat) : ℂ)) vaRow.requires)
    (hg : SProp'.holds vaRow_defs Fs (c.withVar "r" ((j : Nat) : ℂ)) vaRow.requires.guard)
    (Bmax Rmax ab mb ma : Nat)
    (hD : rec + m + m ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < dim) :
    ∀ f F' sites r, groundFit (ctPolicy []) vaArtifact.gadgets f F' [] ab mb ma
      (shorEnv m bits N aa ainv rec) vaArtifact.prog = some (sites, r) → sites ≤ Bmax → r ≤ Rmax →
    ∃ actual : BaseCom dim,
      groundDenote (ctPolicy []) vaArtifact.gadgets f F' [] dim ab mb ma
        (shorEnv m bits N aa ainv rec) vaArtifact.prog = some actual ∧
      ∀ ρ : DensityMat dim, ValidState ρ →
        StateAssertionHolds vaRow_defs Fs (c.withVar "r" ((j : Nat) : ℂ)) dim vaRow.assumes ρ →
        FormalRV.QParamSpecPPM.Junk.CleanOn dim (pool ma mb (mb + r)) ρ →
        ∃ pr : ℝ,
          pr = (eventProb vaRow_defs Fs (c.withVar "r" ((j : Nat) : ℂ)) dim (c_eval actual ρ)
            shPred).re ∧
          (11069 : ℝ) / 10000000 < pr ∧
          Summable (fun k : ℕ => ∏ _i ∈ Finset.range k, (1 - pr)) ∧
          ∑' k : ℕ, ∏ _i ∈ Finset.range k, (1 - pr) ≤ 904 := by
  intro f F' sites r hfit hsites hrec'
  obtain ⟨-, -, -, -, ⟨ha0, haN⟩, ⟨-, hm2⟩, -, -, -⟩ :=
    row_facts Fs dim m bits N aa ainv rec c hv hd hrecord j hj hreq hg
  have hN0 : 0 < N := lt_trans ha0 haN
  have hE : rowApproxError m ≤ 244 / 1000000 :=
    (rowApproxError_mono (exponent_le_4096 hN2048 hm2)).trans rowApproxError_rsa2048_le
  obtain ⟨actual, hden, hrun⟩ := ideal_run_success Fs dim m bits N aa ainv rec c hv hd hrecord hFb
    hFm j hj hreq hg Bmax Rmax ab mb ma hD hA hR hM f F' sites r hfit hsites hrec'
  refine ⟨actual, hden, fun ρ hvρ ha hcl ↦ ?_⟩
  obtain ⟨hlow, hle1⟩ := hrun ρ hvρ ha hcl
  refine ⟨_, rfl, ?_, ?_⟩
  · have h := success_ge_of_row N hN0 hN2048 _ (rowApproxError m) 0
      (by simpa only [sub_zero] using hlow) hE
    simpa only [sub_zero] using h
  · exact expected_shots_le_of_row N hN0 hN2048 (rowApproxError m) hE _
      (fun _ ↦ sub_nonneg.mpr hle1)
      (fun _ ↦ by simpa only [sub_zero, sub_sub_cancel] using hlow)

#verify_clean exponent_le_4096
#verify_clean expected_shots_of_the_stage

end FormalRV.Audit.Vanilla.ErrorBudget
