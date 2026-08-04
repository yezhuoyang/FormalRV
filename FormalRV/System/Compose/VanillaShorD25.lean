/-
  FormalRV.System.Compose.VanillaShorD25
  ──────────────────────────────────────
  **VANILLA SHOR, COMPILED TO SURFACE CODE AT d = 25, UNDER GIDNEY–EKERÅ 2021's MACHINE.**

  The pipeline rehearsal: the SAME system parameters GE2021 reports (1 µs code cycle, 10 µs
  reaction, 8 h budget, 20 M physical qubits), applied to the vanilla Shor program this repo
  actually has (`exactShorPPMFrame`, FixedBridgeProof.lean:266) rather than to GE2021's own circuit.

  Every number below is either
    * DERIVED, by theorem, from the compiled object and `d = 25`; or
    * NAMED as an assumption (the machine parameters, the `PhysSpec`/`RoutingSpec` contracts); or
    * explicitly reported as NOT AVAILABLE, with the reason.

  ⚠ THE ONE NUMBER THAT IS NOT AVAILABLE is the seam count `M` of vanilla Shor itself.  §5 says
  exactly why, and everything else is stated as an exact function of `M`.  Reporting a fabricated
  `M` would make every figure below look complete and be wrong.
-/
import FormalRV.System.Compose.GE2021Timing
import FormalRV.QEC.Parametric.ShorSeams
import FormalRV.Verifier.ProofGate

namespace FormalRV.System.VanillaShorD25

open FormalRV.QEC.Parametric
open FormalRV.QEC.Parametric.ShorSeams
open FormalRV.System.GE2021Timing
open FormalRV.System

/-! ## §1. The machine: GE2021's parameters, at d = 25. -/

/-- **GE2021's MACHINE AT d = 25.**  Identical to `ge2021` except the code distance, with the
distance-dependent fields recomputed rather than copied: `tileQubits = 2(d+1)²` and
`syndromeBitsPerPatchRound = d² − 1`. -/
def ge2021_d25 : MachineSpec :=
  { name := "GE2021 parameters at d = 25"
    cycleUs := RSA2048.cycleUs                    -- 1 µs
    reactionUs := RSA2048.reactionUs              -- 10 µs
    d := 25
    tileQubits := 2 * 26 * 26                     -- 2(d+1)² = 1352
    syndromeBitsPerPatchRound := 25 * 25 - 1      -- d² − 1 = 624
    physicalBudget := RSA2048.physicalBudget      -- 20 000 000
    budgetUs := 28_800_000_000 }                  -- 8 hours

/-- The d = 25 machine satisfies the contract — so nothing below is vacuous. -/
theorem ge2021_d25_ok : MachineSpecOK ge2021_d25 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- Same cycle time and reaction budget as the paper. -/
theorem d25_uses_paper_timing :
    ge2021_d25.cycleUs = ge2021.cycleUs
      ∧ ge2021_d25.reactionUs = ge2021.reactionUs
      ∧ ge2021_d25.budgetUs = ge2021.budgetUs
      ∧ ge2021_d25.physicalBudget = ge2021.physicalBudget := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/-! ## §2. ★ THE d = 25 CONSTANTS, DERIVED. -/

/-- **1352 physical qubits per logical patch** at d = 25 — `2(d+1)²`. -/
theorem d25_tile_qubits : ge2021_d25.tileQubits = 1352 := by decide

theorem d25_tile_is_two_d_plus_one_sq :
    ge2021_d25.tileQubits = 2 * (ge2021_d25.d + 1) * (ge2021_d25.d + 1) := by decide

/-- **624 hard syndrome bits per patch per round** at d = 25 — `d² − 1`. -/
theorem d25_syndrome_per_patch : ge2021_d25.syndromeBitsPerPatchRound = 624 := by decide

theorem d25_syndrome_is_d_sq_minus_one :
    ge2021_d25.syndromeBitsPerPatchRound = ge2021_d25.d * ge2021_d25.d - 1 := by decide

/-- **28.8 billion rounds** available in 8 hours at a 1 µs cycle. -/
theorem d25_round_budget : roundBudget ge2021_d25 = 28_800_000_000 := by decide

/-- **★ THE SEAM CEILING AT d = 25: 1 152 000 000 lattice surgeries.**  Each seam costs `d = 25`
rounds, so the 8-hour budget admits `28.8e9 / 25` of them.  Larger than the paper's d = 27 ceiling
(1 066 666 666), as it must be. -/
theorem d25_seam_budget : seamBudget ge2021_d25 = 1_152_000_000 := by decide

theorem d25_ceiling_exceeds_d27 : seamBudget ge2021 < seamBudget ge2021_d25 := by decide

/-! ## §3. ★ THE VERIFIED RESOURCE LAW FOR VANILLA SHOR AT d = 25.

The subject of every theorem here is `exactShorPPMFrame` — the proven vanilla Shor PPM program —
compiled by `compileFlat`.  Nothing is evaluated; all of it holds at every parameter. -/

/-- The compiled vanilla Shor program at d = 25. -/
noncomputable abbrev shorD25 (S : RoutingSpec) (mb k bits N a ainv anc : Nat) : List LSPhase :=
  compileFlat S 25 mb (FormalRV.Descent.FixedBridgeProof.exactShorPPMFrame k bits N a ainv anc)

/-- **★★ ROUNDS = 25 × SEAMS.**  For the proven vanilla Shor program, compiled to explicit lattice
surgery at distance 25. -/
theorem shorD25_rounds (S : RoutingSpec) (mb k bits N a ainv anc : Nat) :
    emittedRounds (shorD25 S mb k bits N a ainv anc)
      = 25 * progMergesP
          (FormalRV.Descent.FixedBridgeProof.exactShorPPMFrame k bits N a ainv anc) :=
  shor_compiled_rounds S 25 mb k bits N a ainv anc

/-- **★★ WALLCLOCK = 25 × SEAMS µs.**  At GE2021's 1 µs cycle the round count IS the runtime in
microseconds, so vanilla Shor's runtime at d = 25 is exactly `25 · M` µs. -/
theorem shorD25_wallclock (S : RoutingSpec) (mb k bits N a ainv anc : Nat) :
    wallclockUs ge2021_d25 (shorD25 S mb k bits N a ainv anc)
      = 25 * progMergesP
          (FormalRV.Descent.FixedBridgeProof.exactShorPPMFrame k bits N a ainv anc) := by
  show emittedRounds (shorD25 S mb k bits N a ainv anc) * 1 = _
  rw [shorD25_rounds]
  omega

/-- **★★ THE FEASIBILITY VERDICT.**  Vanilla Shor at d = 25 fits GE2021's 8-hour budget exactly
when its seam count is at most 1 152 000 000. -/
theorem shorD25_fits_iff_seams_le (S : RoutingSpec) (mb k bits N a ainv anc : Nat) :
    wallclockUs ge2021_d25 (shorD25 S mb k bits N a ainv anc) ≤ ge2021_d25.budgetUs
      ↔ 25 * progMergesP
            (FormalRV.Descent.FixedBridgeProof.exactShorPPMFrame k bits N a ainv anc)
          ≤ 28_800_000_000 := by
  rw [shorD25_wallclock]
  exact Iff.rfl

/-- **★★ EVERY SEAM IS CLOSED**, on the vanilla Shor program at d = 25. -/
theorem shorD25_balanced (S : RoutingSpec) (mb k bits N a ainv anc : Nat) :
    emittedMergeCount (shorD25 S mb k bits N a ainv anc)
      = emittedSplitCount (shorD25 S mb k bits N a ainv anc) :=
  shor_compiled_balanced S 25 mb k bits N a ainv anc

/-- **★★ THE COMPILED SURGERY OPENS EXACTLY THE SEAMS SHOR NAMES** — attribution at d = 25, which
is what makes the count above a count OF VANILLA SHOR. -/
theorem shorD25_attribution (S : RoutingSpec) (mb k bits N a ainv anc : Nat) :
    emittedMerges (shorD25 S mb k bits N a ainv anc)
      = intendedMergesProg mb
          (FormalRV.Descent.FixedBridgeProof.exactShorPPMFrame k bits N a ainv anc) :=
  shor_compiled_attribution S 25 mb k bits N a ainv anc

/-! ## §4. Board-level figures at d = 25, as a function of the patch count. -/

/-- Physical qubits in the computation zone: `patches × 1352`. -/
theorem d25_compute_qubits (patches : Nat) :
    computeQubits ge2021_d25 patches = patches * 1352 := by
  show patches * ge2021_d25.tileQubits = _
  rw [d25_tile_qubits]

/-- Syndrome bandwidth into the decoder: `patches × 624` bits every µs. -/
theorem d25_syndrome_bandwidth (patches : Nat) :
    syndromeBitsPerUs ge2021_d25 patches = patches * 624 := by
  show (patches * ge2021_d25.syndromeBitsPerPatchRound) / ge2021_d25.cycleUs = _
  rw [d25_syndrome_per_patch]
  show patches * 624 / 1 = patches * 624
  omega

/-- At GE2021's 6200-patch layout, d = 25 needs **8 382 400** compute qubits (vs 9 721 600 at
d = 27) and **3 868 800 bits/µs ≈ 3.9 Tbit/s** of syndrome bandwidth. -/
theorem d25_at_6200_patches :
    computeQubits ge2021_d25 6200 = 8_382_400
      ∧ syndromeBitsPerUs ge2021_d25 6200 = 3_868_800
      ∧ computeQubits ge2021_d25 6200 ≤ ge2021_d25.physicalBudget := by
  refine ⟨by decide, by decide, by decide⟩

/-! ## §5. ⚠ THE ONE NUMBER THAT IS NOT AVAILABLE.

Everything above is exact given `M = progMergesP (exactShorPPMFrame …)`.  `M` itself is NOT a
number in this development, for a reason that is a property of the program:

* It cannot be EVALUATED.  `exactShorPPMFrame` is `noncomputable` (FixedBridgeProof.lean:266) and
  its lowering `lowerFlatN` overflows the Lean interpreter even at the smallest parameters
  (k=1, bits=2, N=3, famWidth = 149) — measured, not assumed.
* It has no CLOSED FORM yet.  `ShorSeams.lowerFlatN_merges` reduces it to
  `(rs.map rotMergesN).sum` over the ladder, and `OracleSeams.oracle_seams_closed` closes the
  `ofRot`-image summands as `2·#(π/4) + 3·#(π/8)`.  But VANILLA Shor uses the EXACT inverse QFT,
  whose rung at distance `d` is at angle `π/2^(d+2)` — unbounded depth, outside the four-value
  Clifford+T alphabet — so that summand is not closed by the shallow table.  And the oracle's own
  rotation census (`gateRots (framedOracleGate …)`) has no counting theorem in the repo.

So the honest report is the CONDITIONAL one: §3's `shorD25_fits_iff_seams_le`.  Supplying an `M`
would make the figures look complete and be unverified — the failure mode this repo has shipped
before as a hand-transcribed ledger. -/

/-- **THE HONEST HEADLINE.**  Vanilla Shor at d = 25 under GE2021's machine runs `25·M` µs and fits
8 hours iff `M ≤ 1 152 000 000`, where `M` is the compiled program's seam count.  Both halves are
theorems; `M` is not yet a number. -/
theorem vanilla_shor_d25_headline (S : RoutingSpec) (mb k bits N a ainv anc : Nat) :
    wallclockUs ge2021_d25 (shorD25 S mb k bits N a ainv anc)
        = 25 * progMergesP
            (FormalRV.Descent.FixedBridgeProof.exactShorPPMFrame k bits N a ainv anc)
      ∧ (wallclockUs ge2021_d25 (shorD25 S mb k bits N a ainv anc) ≤ 28_800_000_000
          ↔ progMergesP
              (FormalRV.Descent.FixedBridgeProof.exactShorPPMFrame k bits N a ainv anc)
            ≤ 1_152_000_000) := by
  refine ⟨shorD25_wallclock S mb k bits N a ainv anc, ?_⟩
  rw [shorD25_wallclock]
  show (25 * _ ≤ 28_800_000_000) ↔ _
  omega

/-! ## §6. THE GATE. -/

#verify_clean ge2021_d25_ok
#verify_clean d25_uses_paper_timing
#verify_clean d25_tile_qubits
#verify_clean d25_tile_is_two_d_plus_one_sq
#verify_clean d25_syndrome_per_patch
#verify_clean d25_syndrome_is_d_sq_minus_one
#verify_clean d25_round_budget
#verify_clean d25_seam_budget
#verify_clean d25_ceiling_exceeds_d27
#verify_clean shorD25_rounds
#verify_clean shorD25_wallclock
#verify_clean shorD25_fits_iff_seams_le
#verify_clean shorD25_balanced
#verify_clean shorD25_attribution
#verify_clean d25_compute_qubits
#verify_clean d25_syndrome_bandwidth
#verify_clean d25_at_6200_patches
#verify_clean vanilla_shor_d25_headline

end FormalRV.System.VanillaShorD25
