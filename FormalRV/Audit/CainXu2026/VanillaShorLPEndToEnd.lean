/-
  Audit · cain-xu-2026 · ★ VANILLA SHOR ON THE LP STACK — ONE END-TO-END RESOURCE NUMBER
  ──────────────────────────────────────────────────────────────────────────────────────
  `System/Compose/VanillaShorD25.lean` §5 records that vanilla Shor's seam count "is NOT a
  number in this development", and states every figure conditionally on it.  The blocker was
  the exact inverse QFT's deep rotations.  `QEC/Parametric/IQFTSeamsClosed` closes them:

      2 · seams (exactIQFTRots m) = m · (2m² + 3m + 7).

  This module carries that through the syscall contract (`QEC/Syscall/PPMContract`) onto
  Cain–Xu's LP machine and reports the resulting numbers, using the NAIVE provider
  (`lowRateSequential`, parallelism 1) whose obligations are discharged.  Nothing here waits
  for the paper's unpublished basis or its unconstructed parallel gadget: §1 explains why
  neither is needed.

  ## ★★ THE HEADLINE, AND IT IS A NEGATIVE ONE

  For an RSA-2048-scale exponent register (`k = 4096`, ladder width `m = 4097`) the QPE
  scaffolding of the VERIFIED vanilla-Shor program costs

      68,795,013,126 seams   →   963,130,183,764 surgery cycles at τ_s = 14
                             →   11,147 days at the paper's 1 ms cycle

  **before a single modular multiplication is performed.**  That exceeds the paper's own
  runtime estimate for its complete RSA circuit (1×10⁴ days, balanced architecture).

  This is not a defect in Cain–Xu's arithmetic.  It is a gap in the SHAPE of their cost
  model, and §4 states it precisely: `τ_Toff` prices a circuit per TOFFOLI, on the stated
  anticipation that adders and lookups dominate.  The exact QFT ladder contributes
  `Θ(k³)` surgery seams and NO Toffolis, so it is invisible to that model — for their own
  selected circuits the anticipation holds, but the model as stated is for "any
  Clifford+Toffoli circuit", and for vanilla Shor it fails by four orders of magnitude.

  ONE INPUT REMAINS SYMBOLIC — the oracle's own rotation census (§3), i.e. the modular
  exponentiation's Toffoli/T count.  That is the honest boundary: the QPE scaffolding is now
  closed, the arithmetic is not, and it is reported as a symbol rather than invented.
-/
import FormalRV.QEC.Parametric.IQFTSeamsClosed
import FormalRV.QEC.Syscall.PPMContract
import FormalRV.Audit.CainXu2026.LPNeutralAtomLedger

namespace FormalRV.Audit.CainXu2026.VanillaLP

open FormalRV.QEC.Parametric.IQFTSeamsClosed
open FormalRV.QEC.Parametric.OracleSeams
open FormalRV.QEC.Syscall
open FormalRV.QEC.Kernel
open FormalRV.Descent.ExactQFTInPPM
open FormalRV.Descent.AngleDepth
open FormalRV.PauliRotation

/-! ## §1. Why neither unpublished object blocks the pipeline.

* **The LP logical basis is not published.**  `PPMContract.serve_ancilla_basis_free` bounds
  every PPM's ancilla by `ancillaFor (j · maxWeight) d` for EVERY basis respecting
  `maxWeight`.  Cain–Xu cite `maxWeight ≤ 200` for `lp₂₀^{3,7}`; that single number is all
  the resource layer consumes.
* **The parallel-PPM construction is not given.**  We therefore use `lowRateSequential`
  (parallelism 1), whose obligations ARE discharged (`lowRateSequential_ok`) and which
  refuses every batch (`lowRateSequential_refuses_batches`), so no figure below can silently
  borrow the paper's projected speedup. -/

/-- The published bound on single-qubit logical weight in the `lp₂₀^{3,7}` memory. -/
def lp20MaxWeight : Nat := 200

/-- A basis with that maximum.  Its per-logical weights are ABSTRACT — this is the point:
the figures below hold for whichever basis the paper's upcoming work publishes. -/
def lp20Basis (w : Nat → Nat) (hw : ∀ i, w i ≤ lp20MaxWeight) : LogicalBasis :=
  { k := 1224, maxWeight := lp20MaxWeight, weightOf := w, weight_le := hw }

/-- **★ THE BASIS-FREE ANCILLA CEILING**, instantiated.  A single-logical PPM on the memory
code costs at most `ancillaFor 200 20 = 2·200 + 20 = 420` ancilla qubits under the naive
provider, whatever the basis. -/
theorem lp20_single_ppm_ancilla_ceiling
    (w : Nat → Nat) (hw : ∀ i, w i ≤ lp20MaxWeight) (i : Nat) (res : Reservation)
    (h : serve lowRateSequential (lp20Basis w hw) ⟨[i], 20, 1000⟩ = some res) :
    res.ancillaQubits ≤ 420 := by
  have hb := serve_ancilla_basis_free lowRateSequential lowRateSequential_ok
    (lp20Basis w hw) ⟨[i], 20, 1000⟩ res h
  simpa [lp20Basis, lp20MaxWeight, lowRateSequential] using hb

/-- The paper's own figure for the same gadget is 542 qubits (Ext. Data Table 3, counted as
qubits + X-checks).  The naive provider's 420 is the same ORDER, which is the calibration
that keeps §3's numbers meaningful — and it is below the paper's, so the naive provider is
optimistic on space and the time figures below are, if anything, understated. -/
theorem naive_ancilla_vs_paper : (420 : Nat) < 542 := by omega

/-! ## §2. ★ THE QPE SCAFFOLDING'S SEAM COUNT, AT SCALE.

`IQFTSeamsClosed.two_seams_exactIQFT` at the ladder widths of interest.  Everything is
carried doubled, so no division is taken anywhere. -/

/-- Ladder width for a `k`-bit exponent register: the frame runs the IQFT on `k+1` wires. -/
def ladderWidth (k : Nat) : Nat := k + 1

/-- **RSA-2048 scale.**  `k = 4096`, `m = 4097`. -/
theorem rsa2048_two_seams :
    2 * seams (exactIQFTRots (ladderWidth 4096)) = 137_590_026_252 := by
  rw [two_seams_exactIQFT]; rfl

/-- Hence the seam count itself. -/
theorem rsa2048_seams : seams (exactIQFTRots (ladderWidth 4096)) = 68_795_013_126 := by
  have h := rsa2048_two_seams
  omega

/-- A 256-bit register (ECC scale), for contrast: the cubic is already visible. -/
theorem ecc256_two_seams :
    2 * seams (exactIQFTRots (ladderWidth 512)) = 270_804_492 := by
  rw [two_seams_exactIQFT]; rfl

/-- **THE GROWTH IS CUBIC.**  Doubling the register multiplies the scaffolding by ≈ 8. -/
theorem scaffolding_is_cubic :
    2 * seams (exactIQFTRots 1024) = 2_150_636_544
    ∧ 2 * seams (exactIQFTRots 2048) = 17_192_466_432 := by
  refine ⟨?_, ?_⟩ <;> rw [two_seams_exactIQFT]

/-! ## §3. ★ THE END-TO-END LEDGER, THROUGH THE SYSCALL CONTRACT.

`lowRateSequential` at the balanced architecture's processor distance `d = 20` charges
`τ_s = ⌈2·20/3⌉ = 14` cycles per seam, which is exactly Cain–Xu's own `τ_s ≈ 2d/3`. -/

/-- Surgery cycles for `s` seams under the naive provider at distance 20. -/
def cyclesAt20 (s : Nat) : Nat := s * lowRateSequential.cyclesFor 20

theorem cyclesAt20_is_14x (s : Nat) : cyclesAt20 s = s * 14 := rfl

/-- **★★ THE SCAFFOLDING'S CYCLE COUNT AT RSA-2048 SCALE.** -/
theorem rsa2048_scaffolding_cycles :
    cyclesAt20 (seams (exactIQFTRots (ladderWidth 4096))) = 963_130_183_764 := by
  rw [cyclesAt20_is_14x, rsa2048_seams]

/-- **★★ AND ITS WALLCLOCK, AT THE PAPER'S OWN 1 ms CYCLE: 11,147 DAYS.**
(`963,130,183,764` ms ÷ `86,400,000` ms/day, floored.) -/
theorem rsa2048_scaffolding_days :
    963_130_183_764 / 86_400_000 = 11_147 := by norm_num

/-- **★★★ THE COMPARISON THAT MAKES IT A FINDING.**  The paper's balanced architecture
estimates `1×10⁴` days for the COMPLETE RSA-2048 circuit.  Vanilla Shor's QPE scaffolding
alone, on the same machine and the same `τ_s`, exceeds it — before any modular arithmetic. -/
theorem scaffolding_exceeds_paper_total_runtime :
    (10_000 : Nat) < 963_130_183_764 / 86_400_000 := by norm_num

/-! ### §3.1 The residual, named.

By `IQFTSeamsClosed.two_vanilla_ladder_seams`, the whole program's seam count is
(H layer) + (ORACLE) + (the closed cubic).  The H layer is `6k`; the oracle is the modular
exponentiation's own census and is NOT invented here. -/

/-- **THE HONEST TOTAL.**  For any oracle rotation list, the vanilla-Shor ladder's seam count
is the H-layer census plus the oracle census plus the now-closed cubic.  The first and third
are numbers; the second is a symbol. -/
theorem vanilla_total_seams (hl orc : List Rot) (m : Nat) :
    2 * seams ((hl.map ofRot) ++ (orc.map ofRot ++ exactIQFTRots m))
      = 2 * (2 * quarterCount hl + 3 * eighthCount hl)
        + 2 * (2 * quarterCount orc + 3 * eighthCount orc)
        + m * (2 * m * m + 3 * m + 7) :=
  two_vanilla_ladder_seams hl orc m

/-! ## §4. ★★ THE SYSTEM-LEVEL GAP THIS EXPOSES.

Cain–Xu's time model is `τ_Toff`, an amortised cost PER TOFFOLI, justified by:

  "For Shor's algorithm we therefore estimate τ_Toff based on the ripple-carry adder and
   unary lookup table, which we anticipate dominate the Toffoli counts in the circuits we
   consider."                                                        (main.tex:211)

The anticipation is about TOFFOLI counts, and it is correct about them.  The model's
weakness is that it has **no term at all** for logical work that is not a Toffoli.  The
exact QFT ladder is exactly such work: `Θ(k³)` surgery seams arising from `Z`-rotations, with
zero Toffolis.  A per-Toffoli model prices it at zero.

For the paper's own selected circuits (Gidney 2019/2025) this is harmless, because those use
a semiclassical QFT whose ladder is `O(k)` measurement-conditioned rotations.  But the model
is stated for "any Clifford + Toffoli circuit" (main.tex:200, :567), and §3 shows a circuit
in that class for which it is wrong by four orders of magnitude.

**The repair is a second term**, not a bigger constant: a cost model for this architecture
needs `τ_Toff · (#Toffoli) + τ_s · (#non-Toffoli seams)`, and only the first summand exists
today. -/

/-- **THE GAP, AS AN INEQUALITY.**  A per-Toffoli model assigns the exact IQFT zero cost;
the surgery layer charges it `68,795,013,126` seams.  Any bound of the form
`totalSeams ≤ c · toffoliCount` is refuted at `toffoliCount = 0`. -/
theorem per_toffoli_model_misses_the_qft (c : Nat) :
    ¬ (seams (exactIQFTRots (ladderWidth 4096)) ≤ c * 0) := by
  rw [rsa2048_seams]
  omega

/-! ## §5. ★ ADMISSION — the workload against a machine.

The scaffolding's demand, checked on every axis by `PPMContract.admit`, including the two
`Device` fields `ResourceKernel.kernOK` never reads. -/

/-- The scaffolding as a workload: its cycles, the naive provider's peak ancilla for a
single-logical PPM on the memory code (420), the memory block's check count presented to the
decoder each round (`|S_X| + |S_Z| = 3150` for `lp₂₀^{3,7}`), and no magic states (the QFT
ladder consumes none — which is precisely §4's point). -/
def scaffoldingWorkload : Workload :=
  { cycles := 963_130_183_764
    peakAncilla := 420
    peakChecksPerRound := 3150
    magicStates := 0 }

/-- **★ IT IS SPACE- AND BANDWIDTH-ADMISSIBLE, AND STILL HOPELESS ON TIME.**  Admission with
a realistic deadline (the paper's 1×10⁴ days = 8.64×10¹¹ ms) REFUSES it — and refuses it on
the deadline axis alone, with space and decoder bandwidth both inside budget.  That is the
verdict a space-only invariant cannot produce. -/
theorem scaffolding_admission :
    admit ge2021Board scaffoldingWorkload 1 864_000_000_000 = false
    ∧ scaffoldingWorkload.peakAncilla ≤ ge2021Board.maxCells
    ∧ scaffoldingWorkload.peakChecksPerRound ≤ ge2021Board.decoderChecksPerRound := by
  refine ⟨by decide, by decide, by decide⟩

/-- ...and with the deadline relaxed past the true runtime it IS admitted, so the refusal
above is attributable to the deadline and not to a mis-stated capacity. -/
theorem scaffolding_admitted_with_true_deadline :
    admit ge2021Board scaffoldingWorkload 1 963_130_183_764 = true := by decide

/-! ## §6. THE GATE. -/

#verify_clean lp20_single_ppm_ancilla_ceiling
#verify_clean naive_ancilla_vs_paper
#verify_clean rsa2048_two_seams
#verify_clean rsa2048_seams
#verify_clean ecc256_two_seams
#verify_clean scaffolding_is_cubic
#verify_clean cyclesAt20_is_14x
#verify_clean rsa2048_scaffolding_cycles
#verify_clean rsa2048_scaffolding_days
#verify_clean scaffolding_exceeds_paper_total_runtime
#verify_clean vanilla_total_seams
#verify_clean per_toffoli_model_misses_the_qft
#verify_clean scaffolding_admission
#verify_clean scaffolding_admitted_with_true_deadline

end FormalRV.Audit.CainXu2026.VanillaLP
