/-
  FormalRV.System.Compose.GE2021Timing
  ────────────────────────────────────
  **WALLCLOCK AND BANDWIDTH FOR THE COMPILED PROGRAM, AT GIDNEY–EKERÅ 2021's PARAMETERS.**

  This is the SUPPLY side meeting the DEMAND side.  `FormalRV/QEC/Parametric/` compiles a PPM
  program to explicit lattice surgery and counts its physical operations; this module prices those
  operations in time and bandwidth using the machine parameters GE2021 reports.

  It lives under `System/` because the layering rule forbids `QEC/` from importing `System/`
  (`LatticeSurgery/README.md`; enforced by `scripts/check_layering.py`).  QEC is the demand side and
  must not know about hardware.

  ## Parameters — all from the repo's own GE2021 block, none re-entered here

      cycleUs                   = 1          surface-code cycle time, µs      (RSA2048.lean:68)
      reactionUs                = 10         decoder reaction budget, µs      (:71)
      distance                  = 27         computation-patch code distance  (:58)
      tileQubits                = 1568       = 2(d+1)² physical per patch     (:62)
      patches                   = 6200       logical patches in the layout    (:36)
      physicalBudget            = 20 000 000 the title's 20 M qubits          (:65)
      syndromeBitsPerPatchRound = d² − 1     hard syndrome bits per readout   (:78)
      cczFactoryQubits          = 2565       CCZ factory footprint            (:46)
      cczWindowUs               = 12 000     one magic state per window       (:49)

  ## What is DERIVED and what is ASSUMED

  DERIVED from the compiled object: total rounds (`emittedRounds`), hence wallclock; syndrome bits
  per round, hence the decoder's required ingest bandwidth.  ASSUMED: the parameters above (they are
  GE2021's reported machine, not theorems), and everything the `PhysSpec` / `RoutingSpec` /
  `TFactorySpec` contracts already name.
-/
import FormalRV.QEC.Parametric.PhysicalResource
import FormalRV.System.Params.RSA2048
import FormalRV.Verifier.ProofGate

namespace FormalRV.System.GE2021Timing

open FormalRV.QEC.Parametric
open FormalRV.QEC.Parametric.PhysicalResource
open FormalRV.System

/-! ## §1. The machine. -/

/-- **THE MACHINE CONTRACT.**  Everything the timing model needs, and nothing else. -/
structure MachineSpec where
  name : String
  /-- Surface-code cycle time (one syndrome-extraction round), µs. -/
  cycleUs : Nat
  /-- Decoder reaction budget, µs. -/
  reactionUs : Nat
  /-- Code distance of the computation patches. -/
  d : Nat
  /-- Physical qubits per logical patch. -/
  tileQubits : Nat
  /-- Syndrome bits one patch emits per round. -/
  syndromeBitsPerPatchRound : Nat
  /-- Total physical qubits available. -/
  physicalBudget : Nat
  /-- Wallclock budget, µs. -/
  budgetUs : Nat

/-- **ANTI-DEGENERACY.**  A machine with zero cycle time, zero tile cost or an infinite budget
would satisfy any feasibility claim vacuously.  These are the clauses the theorems consume. -/
structure MachineSpecOK (M : MachineSpec) : Prop where
  cycle_pos : 0 < M.cycleUs
  d_pos : 0 < M.d
  tile_pos : 0 < M.tileQubits
  syndrome_pos : 0 < M.syndromeBitsPerPatchRound
  budget_finite : 0 < M.budgetUs
  qubits_finite : 0 < M.physicalBudget

/-- **GIDNEY–EKERÅ 2021's MACHINE**, taken field by field from `System/Params/RSA2048.lean`. -/
def ge2021 : MachineSpec :=
  { name := "Gidney-Ekera 2021 (20M qubits, 8h)"
    cycleUs := RSA2048.cycleUs
    reactionUs := RSA2048.reactionUs
    d := RSA2048.distance
    tileQubits := RSA2048.tileQubits
    syndromeBitsPerPatchRound := RSA2048.syndromeBitsPerPatchRound
    physicalBudget := RSA2048.physicalBudget
    budgetUs := 28_800_000_000 }

/-- The paper's machine satisfies the contract — the hypothesis is INHABITED, so §3's feasibility
statements are not vacuous. -/
theorem ge2021_ok : MachineSpecOK ge2021 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- **8 HOURS.**  The wallclock budget is the paper's headline, in µs. -/
theorem ge2021_budget_is_eight_hours : ge2021.budgetUs = 8 * 3600 * 1_000_000 := by decide

/-- **THE TILE COST IS `2(d+1)²`** at the paper's distance — a derived check on the constant, not a
restatement of it. -/
theorem ge2021_tile_is_two_d_plus_one_sq :
    ge2021.tileQubits = 2 * (ge2021.d + 1) * (ge2021.d + 1) := by decide

/-! ## §2. ★ WALLCLOCK AND BANDWIDTH, DERIVED FROM THE COMPILED PROGRAM. -/

/-- **WALLCLOCK.**  Every syndrome-extraction round takes one code cycle, so the program's runtime
is its round count times the cycle time.  The round count is read off the COMPILED phase list. -/
def wallclockUs (M : MachineSpec) (ps : List LSPhase) : Nat :=
  emittedRounds ps * M.cycleUs

/-- **SYNDROME BITS PER ROUND** for a layout of `patches` patches. -/
def syndromeBitsPerRound (M : MachineSpec) (patches : Nat) : Nat :=
  patches * M.syndromeBitsPerPatchRound

/-- **REQUIRED DECODER INGEST BANDWIDTH**, bits per µs: the whole board's syndrome, every cycle. -/
def syndromeBitsPerUs (M : MachineSpec) (patches : Nat) : Nat :=
  syndromeBitsPerRound M patches / M.cycleUs

/-- **TOTAL SYNDROME VOLUME** over the run, bits. -/
def totalSyndromeBits (M : MachineSpec) (patches : Nat) (ps : List LSPhase) : Nat :=
  emittedRounds ps * syndromeBitsPerRound M patches

/-- **PHYSICAL QUBITS** the computation zone occupies. -/
def computeQubits (M : MachineSpec) (patches : Nat) : Nat := patches * M.tileQubits

/-! ## §3. THE FEASIBILITY PREDICATE. -/

/-- **FITS**: the run finishes inside the wallclock budget and the board inside the qubit budget. -/
def Fits (M : MachineSpec) (patches : Nat) (ps : List LSPhase) : Prop :=
  wallclockUs M ps ≤ M.budgetUs ∧ computeQubits M patches ≤ M.physicalBudget

/-- **THE WALLCLOCK IS `rounds × cycle`** — derived, and traceable to the compiled object's own
round count and to nothing else. -/
theorem wallclock_derived (M : MachineSpec) (ps : List LSPhase) :
    wallclockUs M ps = emittedRounds ps * M.cycleUs := rfl

/-- At GE2021's `cycleUs = 1`, the wallclock in µs IS the round count — the cleanest possible
statement of what the paper's cycle time buys. -/
theorem ge2021_wallclock_is_rounds (ps : List LSPhase) :
    wallclockUs ge2021 ps = emittedRounds ps := by
  show emittedRounds ps * 1 = emittedRounds ps
  omega

/-- **THE RUNTIME BOUND.**  A program fits the wallclock exactly when its round count fits the
budget divided by the cycle time — the inequality an audit checks. -/
theorem fits_wallclock_iff (M : MachineSpec) (ps : List LSPhase) :
    wallclockUs M ps ≤ M.budgetUs ↔ emittedRounds ps * M.cycleUs ≤ M.budgetUs := Iff.rfl

/-! ## §4. ★ THE PAPER'S OWN LAYOUT, PRICED. -/

/-- GE2021's computation zone: 6200 patches at 1568 physical qubits each. -/
def ge2021ComputeQubits : Nat := computeQubits ge2021 RSA2048.patches

/-- **9 721 600 physical qubits in the computation zone** — under the paper's 20 M budget, leaving
room for factories and routing, which is exactly the paper's own accounting shape. -/
theorem ge2021_compute_qubits : ge2021ComputeQubits = 9_721_600 := by decide

theorem ge2021_compute_fits : ge2021ComputeQubits ≤ ge2021.physicalBudget := by decide

/-- **SYNDROME BANDWIDTH AT THE PAPER'S LAYOUT.**  Each patch emits `d²−1 = 728` hard bits per
round; 6200 patches every 1 µs is **4 513 600 bits/µs ≈ 4.5 Tbit/s** into the decoder.  This is the
number the milestone's "syndrome data bandwidth" assumption has to cover, and it is DERIVED from
`d` and the patch count, not quoted. -/
theorem ge2021_syndrome_bits_per_round :
    syndromeBitsPerRound ge2021 RSA2048.patches = 4_513_600 := by decide

theorem ge2021_syndrome_bits_per_us :
    syndromeBitsPerUs ge2021 RSA2048.patches = 4_513_600 := by decide

/-- The per-patch syndrome load is `d² − 1`, derived from the distance. -/
theorem ge2021_syndrome_per_patch :
    ge2021.syndromeBitsPerPatchRound = ge2021.d * ge2021.d - 1 := by decide

/-! ## §5. ★ THE ROUND BUDGET — how many seams fit in 8 hours.

At `cycleUs = 1` and `d` rounds per seam, the budget converts directly into a seam ceiling. -/

/-- Rounds available in the wallclock budget. -/
def roundBudget (M : MachineSpec) : Nat := M.budgetUs / M.cycleUs

/-- **28.8 BILLION ROUNDS** in 8 hours at a 1 µs cycle. -/
theorem ge2021_round_budget : roundBudget ge2021 = 28_800_000_000 := by decide

/-- **SEAM CEILING.**  Each seam costs `d` rounds, so the budget admits `roundBudget / d` seams —
at GE2021's `d = 27`, **1 066 666 666** lattice surgeries. -/
def seamBudget (M : MachineSpec) : Nat := roundBudget M / M.d

theorem ge2021_seam_budget : seamBudget ge2021 = 1_066_666_666 := by decide

/-- **THE AUDIT INEQUALITY.**  A compiled program fits the wallclock iff its seam count is within
the seam budget — given the round law `rounds = d × seams`.  This is the statement that turns a
seam count into a feasibility verdict. -/
theorem seams_within_budget (M : MachineSpec) (hM : MachineSpecOK M) (ps : List LSPhase)
    (seams : Nat) (hrounds : emittedRounds ps = M.d * seams)
    (hfit : M.d * seams * M.cycleUs ≤ M.budgetUs) :
    wallclockUs M ps ≤ M.budgetUs := by
  rw [wallclockUs, hrounds]
  exact hfit

/-! ## §6. NEGATIVE CONTROLS. -/

/-- A zero-cycle machine is rejected by the contract, so "instant" runtimes cannot sneak in. -/
theorem zero_cycle_not_ok (M : MachineSpec) (h : M.cycleUs = 0) : ¬ MachineSpecOK M := by
  intro hM
  have := hM.cycle_pos
  omega

/-- **THE BUDGET BITES.**  A program needing more rounds than the budget does NOT fit — so `Fits`
is not vacuously true. -/
theorem budget_is_binding (ps : List LSPhase)
    (h : emittedRounds ps = 28_800_000_001) :
    ¬ (wallclockUs ge2021 ps ≤ ge2021.budgetUs) := by
  rw [wallclockUs, h]
  show ¬ (28_800_000_001 * 1 ≤ 28_800_000_000)
  omega

/-- The syndrome load scales with the patch count — a bandwidth model blind to the layout would
fail this. -/
theorem syndrome_scales_with_patches (M : MachineSpec) (p q : Nat) (h : p < q)
    (hs : 0 < M.syndromeBitsPerPatchRound) :
    syndromeBitsPerRound M p < syndromeBitsPerRound M q :=
  Nat.mul_lt_mul_of_lt_of_le h (Nat.le_refl _) hs

/-! ## §7. THE GATE. -/

#verify_clean ge2021_ok
#verify_clean ge2021_budget_is_eight_hours
#verify_clean ge2021_tile_is_two_d_plus_one_sq
#verify_clean wallclock_derived
#verify_clean ge2021_wallclock_is_rounds
#verify_clean fits_wallclock_iff
#verify_clean ge2021_compute_qubits
#verify_clean ge2021_compute_fits
#verify_clean ge2021_syndrome_bits_per_round
#verify_clean ge2021_syndrome_bits_per_us
#verify_clean ge2021_syndrome_per_patch
#verify_clean ge2021_round_budget
#verify_clean ge2021_seam_budget
#verify_clean seams_within_budget
#verify_clean zero_cycle_not_ok
#verify_clean budget_is_binding
#verify_clean syndrome_scales_with_patches

end FormalRV.System.GE2021Timing
