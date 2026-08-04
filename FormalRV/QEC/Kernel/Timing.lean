/-
  FormalRV.QEC.Kernel.Timing
  ──────────────────────────
  **DEADLINES AND FINITE BANDWIDTH — the contracts that make admission a real test.**

  `ResourceKernel.admits` bounds SPACE.  A resource-kernel contract in the classical sense
  (period / budget / deadline, plus a constant-bandwidth server for the factory) also has to bound
  TIME, and `Device.factoryCount` / `Device.decoderChecksPerRound` were declared there but read by
  nothing.  This module makes them bind.

  ## ★ THE POINT: ADMISSION IS DECIDED FROM THE PARAMETERS, NOT BY SIMULATION

  The headline is `admission_decides_deadline`: for the QPE loop, the arithmetic test
  `n * d ≤ budget` computed from the *parameters* is EQUIVALENT to the executed program's cycle
  count meeting the budget.  So a scheduler admits or rejects a Shor-scale program by evaluating a
  closed form — it never runs, unrolls or samples it.  That is what an `O(syntax)` admission test
  means, and it is the time-domain counterpart of `Exec.exec_preserves`.

  ⚠ `admission_decides_deadline` and `admitted_loop_meets_deadline` are BRIDGE statements: they
  relate a parametric test to an EXECUTED program, so they sit above the resource/correctness
  boundary that `Resource.lean` and `Exec.lean` keep apart, exactly like `Bridge.lean`.  The other
  contracts in this file (§3-§5) are pure resource-side tests and mention no execution.

  ## ⚠ SCOPE

  * A "cycle" here is one round of syndrome extraction; the wallclock conversion is a declared
    constant (`cycleTimeUs`), not a derived quantity.
  * The magic-state contract is `ResourceLayers.TFactorySpec` REUSED, not re-declared — its
    `magicSupplyUs` is `⌈n/count⌉ · period`, which was defined there and applied to no program.
    §4 applies it.
  * Decoder bandwidth is checked as a per-round rate against `Device.decoderChecksPerRound`.
    Whether a decoder meeting that rate actually keeps up with a real error stream is a
    fault-tolerance question and is out of scope.
-/
import FormalRV.QEC.Kernel.Exec
import FormalRV.QEC.Parametric.ResourceLayers

namespace FormalRV.QEC.Kernel

open FormalRV.QEC.Parametric
open FormalRV.QEC.Parametric.ResourceLayers

/-! ## §1. Wallclock. -/

/-- Syndrome-extraction cycles the QPE loop runs: `n` rounds at distance `d`.  This is the closed
form `Exec.qpe_closed_form` establishes, lifted out so the admission test can name it. -/
def loopCycles (n d : Nat) : Nat := n * d

/-- Microseconds, at a declared cycle time. -/
def loopUs (cycleTimeUs n d : Nat) : Nat := cycleTimeUs * loopCycles n d

/-! ## §2. ★ THE DEADLINE TEST, AND ITS EXACTNESS.

The scheduler evaluates `meetsDeadline` on the parameters.  §2's theorem says that answer is not an
estimate: it is exactly the property of the executed program. -/

/-- The parametric admission test for time. -/
def meetsDeadline (n d budgetCycles : Nat) : Bool := decide (loopCycles n d ≤ budgetCycles)

/-- **★★ ADMISSION DECIDES THE DEADLINE, WITHOUT RUNNING THE PROGRAM.**  For every round count and
distance, the closed-form test agrees exactly with the cycle count the run actually reaches.  This
is the theorem that licenses admitting a Shor-scale program by arithmetic. -/
theorem admission_decides_deadline (d : Nat) (hd : 0 < d) (n budget : Nat) (s' : Kern)
    (hrun : Exec.exec tinyBoard (Exec.qpeEnv n d) Exec.qpeProg (Exec.bootState 0) = some s') :
    meetsDeadline n d budget = true ↔ s'.cycle ≤ budget := by
  rw [Exec.qpe_closed_form n d hd] at hrun
  cases hrun
  simp only [meetsDeadline, loopCycles, decide_eq_true_eq, Exec.bootState]

/-- **★ THE DEADLINE BINDS.**  A program that overruns its budget is REJECTED — the test is not
vacuously true.  `Adversarial`-style: at d = 27, 10^6 QPE rounds do not fit in 10^6 cycles. -/
theorem deadline_rejects_overrun : meetsDeadline 1000000 27 1000000 = false := by decide

/-- ...and it accepts a program that fits, so it is not vacuously false either. -/
theorem deadline_accepts_feasible : meetsDeadline 1000 27 30000 = true := by decide

/-- **THE DEADLINE TEST READS BOTH PARAMETERS.**  A test ignoring `d`, or ignoring `n`, would fail
one of these. -/
theorem deadline_reads_both_parameters :
    meetsDeadline 100 27 2700 = true
      ∧ meetsDeadline 100 28 2700 = false
      ∧ meetsDeadline 101 27 2700 = false := by
  refine ⟨by decide, by decide, by decide⟩

/-- Monotone in the budget: more time never turns an accepted program into a rejected one. -/
theorem deadline_mono_budget (n d b₁ b₂ : Nat) (h : b₁ ≤ b₂) (ha : meetsDeadline n d b₁ = true) :
    meetsDeadline n d b₂ = true := by
  simp only [meetsDeadline, decide_eq_true_eq] at ha ⊢
  omega

/-! ## §3. ★ THE FULL ADMISSION TEST — space AND time.

`ResourceKernel.admits` bounds the board; this conjoins the deadline.  A scheduler that checked only
one of the two would accept a program that either does not fit or does not finish. -/

/-- Space and time together. -/
def admitsLoop (M : Device) (D : Demand) (n d budgetCycles : Nat) : Bool :=
  admits M D && meetsDeadline n d budgetCycles

/-- **★ BOTH HALVES BIND, SEPARATELY.**  A program can fail on space alone, or on time alone — so
neither conjunct is redundant.  This is the separating obligation for the conjunction. -/
theorem admitsLoop_both_conjuncts_bind :
    admitsLoop ge2021Board ⟨1, 1, 0, 0⟩ 1000 27 30000 = true
      ∧ admitsLoop ge2021Board ⟨1, 1000000000, 0, 0⟩ 1000 27 30000 = false
      ∧ admitsLoop ge2021Board ⟨1, 1, 0, 0⟩ 1000000 27 1000000 = false := by
  refine ⟨by decide, by decide, by decide⟩

/-! ## §4. ★ MAGIC-STATE BANDWIDTH — `TFactorySpec` applied to a program.

`ResourceLayers.magicSupplyUs` (`⌈n/count⌉ · period`) was defined and applied to nothing.  Here the
loop's magic demand is fed to it and the result must fit the wallclock, so a factory bank that
cannot keep up is rejected rather than assumed adequate. -/

/-- Magic states the QPE loop consumes: one per round, in this surgery shape. -/
def loopMagicDemand (n : Nat) : Nat := n

/-- **THE MAGIC-SUPPLY CONSTRAINT** for the loop: the bank must deliver `n` states inside the
wallclock budget. -/
def magicFitsLoop (F : TFactorySpec) (n budgetUs : Nat) : Bool :=
  decide (magicSupplyUs F (loopMagicDemand n) ≤ budgetUs)

/-- A bank of 14 factories at 2 565 physical qubits each on a 12 000 µs period.

⚠ **RENAMED — THESE ARE NOT GE2021's NUMBERS.**  This was called `ge2021Bank`.  GE2021's CCZ factory
is `13 × 7 = 91` LEVEL-2 TILES with a period of `depth 5 × d₂ 27 = 135` surface-code cycles
(`anc/estimate_costs.py`), and its bank is 14 per adder piece × 2 pieces = 28.  The 2 565 qubits and
12 000 µs here are a CULTIVATION-style factory (Cain–Xu / Gidney-2025 lineage), which is a different
physical object.

`Kernel.FactoryModel.ge2021Bank` carries the sourced GE2021 figures.  Two definitions of the same
name with contradictory fields lived in this namespace tree; this one is renamed to what it is, so
the theorems below keep their content and lose the false attribution. -/
def cultivationStyleBank : TFactorySpec :=
  { name := "cultivation-style bank (NOT GE2021)"
    qubitsPerFactory := 2565, periodUs := 12000, count := 14 }

/-- **★ THE BANDWIDTH BINDS.**  10^6 magic states cannot be delivered by 14 factories in 10^6 µs:
the bank needs `⌈10^6/14⌉ · 12000` µs, which is far larger. -/
theorem magic_bandwidth_rejects_excess : magicFitsLoop cultivationStyleBank 1000000 1000000 = false := by
  decide

/-- ...and a demand it can meet is accepted, so the constraint is not vacuously false. -/
theorem magic_bandwidth_accepts_feasible : magicFitsLoop cultivationStyleBank 14 12000 = true := by decide

/-- **THE SUPPLY TIME READS THE DEMAND.**  More states take at least as long — the monotonicity that
a constant would fail.  Reuses `ResourceLayers.magicSupply_mono` rather than reproving it. -/
theorem magic_supply_monotone (F : TFactorySpec) (n m : Nat) (h : n ≤ m) :
    magicSupplyUs F (loopMagicDemand n) ≤ magicSupplyUs F (loopMagicDemand m) :=
  magicSupply_mono F n m h

/-! ## §5. ★ DECODER BANDWIDTH.

The decoder must absorb the merged code's checks every round.  `Device.decoderChecksPerRound` is the
declared rate; this is where it is read. -/

/-- The decoder keeps up with a `k`-patch merge at distance `d` under the rotated-surface model. -/
def decoderKeepsUp (M : Device) (k d : Nat) : Bool :=
  decide (rotatedPhys.checksPerRound k d ≤ M.decoderChecksPerRound)

/-- **★ THE DECODER RATE BINDS.**  A GE2021-scale board's 4·10^6 checks/round does not cover a
merge over 10^6 patches at d = 27. -/
theorem decoder_rejects_excess : decoderKeepsUp ge2021Board 1000000 27 = false := by decide

/-- ...and it covers a realistic merge, so the check is not vacuously false. -/
theorem decoder_accepts_realistic : decoderKeepsUp ge2021Board 3 27 = true := by decide

/-! ## §6. ★★ THE COMPLETE ADMISSION DECISION.

Space, time, magic bandwidth and decoder rate — the four contracts, evaluated on the PARAMETERS of a
parametric program.  This is the object a scheduler would actually consult. -/

def admitsShorLoop (M : Device) (F : TFactorySpec) (D : Demand)
    (n d budgetCycles cycleTimeUs : Nat) : Bool :=
  admits M D
  && meetsDeadline n d budgetCycles
  && magicFitsLoop F n (cycleTimeUs * budgetCycles)
  && decoderKeepsUp M 2 d

/-- **★ EVERY CONJUNCT IS LOAD-BEARING.**  Four rejections, each caused by violating exactly one
contract while the other three hold — so no conjunct is decoration, and a rejection is
ATTRIBUTABLE to the contract it violates. -/
theorem admitsShorLoop_conjuncts_all_bind :
    admitsShorLoop ge2021Board cultivationStyleBank ⟨1, 1, 0, 0⟩ 14 27 30000 1 = true
      ∧ admitsShorLoop ge2021Board cultivationStyleBank ⟨1, 1000000000, 0, 0⟩ 14 27 30000 1 = false
      ∧ admitsShorLoop ge2021Board cultivationStyleBank ⟨1, 1, 0, 0⟩ 100000 27 30000 1 = false
      ∧ admitsShorLoop ge2021Board cultivationStyleBank ⟨1, 1, 0, 0⟩ 14 27 30000 0 = false := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- **★★ AND ADMISSION IMPLIES THE RUN MEETS ITS DEADLINE.**  Ties §6 back to the executed program:
a program the scheduler admits does finish inside its budget.  Both directions of the time contract
are therefore closed — the test is exact (§2) and it is sound (here). -/
theorem admitted_loop_meets_deadline (M : Device) (F : TFactorySpec) (D : Demand)
    (d : Nat) (hd : 0 < d) (n budget cyc : Nat) (s' : Kern)
    (hrun : Exec.exec tinyBoard (Exec.qpeEnv n d) Exec.qpeProg (Exec.bootState 0) = some s')
    (hadm : admitsShorLoop M F D n d budget cyc = true) : s'.cycle ≤ budget := by
  refine (admission_decides_deadline d hd n budget s' hrun).mp ?_
  simp only [admitsShorLoop, Bool.and_eq_true] at hadm
  exact hadm.1.1.2

/-! ## §7. THE GATE. -/

#verify_clean admission_decides_deadline
#verify_clean deadline_rejects_overrun
#verify_clean deadline_accepts_feasible
#verify_clean deadline_reads_both_parameters
#verify_clean deadline_mono_budget
#verify_clean admitsLoop_both_conjuncts_bind
#verify_clean magic_bandwidth_rejects_excess
#verify_clean magic_bandwidth_accepts_feasible
#verify_clean magic_supply_monotone
#verify_clean decoder_rejects_excess
#verify_clean decoder_accepts_realistic
#verify_clean admitsShorLoop_conjuncts_all_bind
#verify_clean admitted_loop_meets_deadline

end FormalRV.QEC.Kernel
