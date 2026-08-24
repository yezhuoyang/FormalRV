/-
  Audit · cain-xu-2026 · ⚠ CORRECTION TO `VanillaShorOnLP15` — THE THREE OMITTED COLUMNS
  ──────────────────────────────────────────────────────────────────────────────────────
  `VanillaShorOnLP15` reports 25,097 lattice surgeries and `155 + d` physical qubits and calls
  that "the complete resource ledger, with no symbol left".  **The seam count is right and the
  qubit count is wrong**, because three costs were never counted:

  1. **SYNDROME EXTRACTION.**  The memory blocks must be extracted every cycle for the whole
     runtime, not only during merges.  That is `84` measurements and `252` CNOTs per round,
     over every round of the computation — a column that did not appear at all.
  2. **THE MAGIC-STATE FACTORY.**  The program consumes 5,295 `T` states.  No factory qubits
     were counted, and no throughput was checked, even though `PPMContract.admit` exists
     precisely to check it.  Cain–Xu's own resource zone is 2,565 qubits — **17× the memory
     this ledger sizes** — so omitting it is not a rounding error, it is most of the machine.
  3. **THE CODE HAS NO ERROR CORRECTION.**  §1 proves `d ≤ 2` *from the verified basis itself*:
     a genuine weight-2 logical exists, so the distance cannot exceed 2.  A distance-2 code
     detects one error and corrects none.  Every time figure below is therefore a pipeline
     demonstration, not a resource estimate.

  ## ⚠ AND TWO CLAIMS IN THAT FILE'S SUMMARY WERE TOO STRONG

  * **"fully encode"** — there is NO encoding map.  `blocksFor 21 = 7` is the arithmetic
    `(21+3−1)/3`; no logical qubit is assigned to a `(block, index)` pair, and no theorem says
    the program's PPMs are expressible on such a layout.
  * **"provably correct"** — nothing here proves the compiled program computes Shor's
    algorithm on the LP code.  What is proved is (a) the logical basis is genuine, (b) parallel
    PPM targets are logically disjoint, (c) the resource counts.  The `Exec`/`QECProg` layer
    proves SPACE SAFETY only.  The semantic bridge from `exactShorPPMFrame`'s denotation to an
    LP encoding does not exist.

  This file adds the three columns and states the corrected totals.  It does not repair the two
  claims above; §5 records them as open.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Audit.CainXu2026.VanillaShorOnLP15
import FormalRV.QEC.Syscall.PPMContract

set_option maxRecDepth 100000

namespace FormalRV.Audit.CainXu2026.VanillaLP15C

open FormalRV.QEC.Codes.LP.Basis
open FormalRV.Audit.CainXu2026.VanillaLP15
open FormalRV.QEC.Kernel
open FormalRV.Framework.LDPC

/-! ## §1. ⚠ THE CODE CORRECTS NOTHING — proved from the certificate.

Code distance is the minimum weight of a genuine logical operator.  `LPLogicalBasis` certifies a
genuine logical of weight 2, so `d ≤ 2` — an UPPER bound, which is a consequence of exhibiting a
low-weight logical rather than a fault-tolerance claim, and therefore inside the scope this layer
verifies. -/

/-- The certified `X̄₀` has weight 2. -/
theorem certified_logical_weight_two :
    ((lp15LX.getD 0 []).filter id).length = 2 := by rfl

/-- **★ HENCE `d ≤ 2`.**  A distance-2 code detects a single error and corrects none, so the
`τ_s` below buys detection, not protection.  `lp15` is a pipeline vehicle. -/
theorem lp15_distance_le_two :
    ((lp15LX.getD 0 []).filter id).length = 2
    ∧ (∀ sel : BoolVec, row_combination sel lp15.hx ≠ lp15LX.getD 0 []) := by
  refine ⟨rfl, ?_⟩
  have h := lp15_logical0_genuine.1
  exact h

/-- The smallest surgery cycle the framework's own criterion `3τ_s ≥ 2d` admits at `d = 2`. -/
def tauS : Nat := 2

theorem tauS_admissible : 2 * 2 ≤ 3 * tauS := by norm_num [tauS]

/-! ## §2. ★ THE OMITTED COLUMN: SYNDROME EXTRACTION.

Every memory block is extracted every cycle, for the whole runtime — not only while a seam is
open.  `lp15` has 6 X-checks and 6 Z-checks, each of weight 3 (the LP stabilizer weight
`r_A + n_A = 1 + 2`). -/

/-- Checks per `lp15` block per round. -/
def checksPerBlock : Nat := 6 + 6
/-- CNOTs per `lp15` block per round — the total check weight. -/
def cnotsPerBlock : Nat := 12 * 3

theorem extraction_shape : checksPerBlock = 12 ∧ cnotsPerBlock = 36 := ⟨rfl, rfl⟩

/-- Seven blocks. -/
def blocks : Nat := 7

/-- **★ SYNDROME LOAD PER ROUND**: 84 measurements, 252 CNOTs — for the whole machine. -/
def syndromeMeasPerRound : Nat := blocks * checksPerBlock
def syndromeCnotsPerRound : Nat := blocks * cnotsPerBlock

theorem syndrome_per_round : syndromeMeasPerRound = 84 ∧ syndromeCnotsPerRound = 252 :=
  ⟨rfl, rfl⟩

/-- Total rounds: one per surgery cycle of every seam. -/
def totalRounds : Nat := shorTotalSeams * tauS

theorem totalRounds_val : totalRounds = 50194 := rfl

/-- **★★ THE SYNDROME COLUMN, WHICH THE EARLIER LEDGER OMITTED ENTIRELY.**
4.2 million measurements and 12.6 million CNOTs — against a "total" that reported neither. -/
theorem syndrome_totals :
    syndromeMeasPerRound * totalRounds = 4_216_296
    ∧ syndromeCnotsPerRound * totalRounds = 12_648_888 := by
  refine ⟨by norm_num [syndromeMeasPerRound, totalRounds, blocks, checksPerBlock,
                        shorTotalSeams, tauS],
          by norm_num [syndromeCnotsPerRound, totalRounds, blocks, cnotsPerBlock,
                        shorTotalSeams, tauS]⟩

/-! ## §3. ★ THE OMITTED ZONE: MAGIC STATES.

`LowerRotN.lowerRotN_magicT` charges exactly one `T` per rotation of depth `≥ 3`.  For this
program that is the oracle's 5,292 `π/8` rotations plus the exact IQFT's 3 deep rungs. -/

/-- `T` states the program consumes. -/
def tStates : Nat := 5292 + 3

theorem tStates_val : tStates = 5295 := rfl

/-- **★★ THE ADMISSION TEST FIRES — ONE FACTORY IS NOT ENOUGH.**  At Cain–Xu's own throughput
(10 states per 120 cycles, i.e. one per 12), 5,295 `T` states need 63,540 cycles while the
computation occupies only 50,194.  The program would STALL waiting for magic.

This is the failure a space-only ledger cannot see, and it is exactly why
`PPMContract.admit` reads `Device.factoryCount`. -/
theorem one_factory_insufficient : totalRounds < tStates * 12 := by
  norm_num [tStates, totalRounds, shorTotalSeams, tauS]

/-- **★ THE FACTORY IS MOST OF THE MACHINE.**  Cain–Xu's resource zone is 2,565 qubits
(`5·N_f + k_f·N_s`, main.tex:515).  The memory this ledger sizes is 147.  Omitting the factory
understated the total by a factor of more than seventeen. -/
def resourceZone : Nat := 2565

theorem factory_dwarfs_memory : 17 * memoryQubits < resourceZone := by
  norm_num [memoryQubits, blocksFor, lpFootprint, lpK, resourceZone]

/-- **TWO FACTORIES DO SUFFICE**, so the stall is a provisioning fact rather than an
impossibility. -/
theorem two_factories_suffice : tStates * 12 ≤ 2 * totalRounds := by
  norm_num [tStates, totalRounds, shorTotalSeams, tauS]

/-- **★★ HENCE THE TRUE RUNTIME IS MAGIC-LIMITED, NOT COMPUTE-LIMITED**, at one factory:
63,540 cycles rather than the 50,194 the seam count alone predicts — a 27% understatement that
the earlier ledger had no column to notice. -/
theorem magic_limited_rounds : tStates * 12 = 63_540 := by norm_num [tStates]

/-! ## §4. ★★ THE CORRECTED LEDGER, AND THE RUNNING TIME. -/

/-- **THE CORRECTED QUBIT TOTAL**: memory + operation zone + resource zone. -/
def correctedQubits : Nat := memoryQubits + (8 + 2) + resourceZone

theorem correctedQubits_val : correctedQubits = 2722 := by
  norm_num [correctedQubits, memoryQubits, blocksFor, lpFootprint, lpK, resourceZone]

/-- ...against the earlier file's `155 + d = 157` at `d = 2`.  The correction is a factor of 17. -/
theorem correction_factor : 17 * (155 + 2) < correctedQubits := by
  norm_num [correctedQubits, memoryQubits, blocksFor, lpFootprint, lpK, resourceZone]

/-- **★★★ THE RUNNING TIME AT CAIN–XU's PARAMETERS.**  Their cycle is 1 ms (main.tex:177), so a
round count IS a runtime in milliseconds.  Two figures, and the larger one governs:

* compute-limited (seams × τ_s):        50,194 ms ≈ 50.2 s
* magic-limited (one factory):          63,540 ms ≈ 63.5 s  ← **the actual runtime**

With two or more factories the magic bound falls below the compute bound and the run is
compute-limited at 50.2 s. -/
def runtimeMs : Nat := totalRounds * 1

theorem runtime_compute_limited : runtimeMs = 50194 := rfl

theorem runtime_magic_limited_one_factory : tStates * 12 * 1 = 63_540 := by
  norm_num [tStates]

theorem magic_bound_governs : runtimeMs < tStates * 12 * 1 := by
  norm_num [runtimeMs, totalRounds, shorTotalSeams, tauS, tStates]

/-- **⚠ AND WHAT IT WOULD BE AT THEIR PROCESSOR'S DISTANCE.**  `lp15` is `d ≤ 2`; their balanced
processor is `d = 20`, giving `τ_s = 14`.  Substituting THEIR `τ_s` into THIS program's seam count
gives 351,358 ms ≈ 5.9 minutes — recorded because it is the number a reader would otherwise
compute themselves, and flagged because mixing one code's distance with another's seam count is
exactly the "compare like with like" error this audit has caught before. -/
theorem runtime_at_their_tau : shorTotalSeams * 14 = 351_358 := by
  norm_num [shorTotalSeams]

/-- **THE CORRECTED HEADLINE.** -/
theorem corrected_ledger :
    shorTotalSeams = 25097
    ∧ totalRounds = 50194
    ∧ syndromeMeasPerRound * totalRounds = 4_216_296
    ∧ tStates = 5295
    ∧ correctedQubits = 2722
    ∧ runtimeMs = 50194
    ∧ tStates * 12 = 63540
    ∧ runtimeMs < tStates * 12 := by
  refine ⟨rfl, rfl, syndrome_totals.1, rfl, correctedQubits_val, rfl,
          magic_limited_rounds, magic_bound_governs⟩

/-! ## §5. ⚠ WHAT IS STILL NOT PROVED.

Recorded rather than glossed, because the earlier file's summary implied otherwise.

* **No encoding map.**  `blocksFor 21 = 7` is arithmetic.  There is no assignment of logical
  qubit `i` to a `(block, index)` pair, and no theorem that the program's PPMs are expressible
  on such a layout.  `QEC/BlockAddressing.lean` has the `BlockLayout` machinery this would need;
  it is not wired up here.
* **No correctness theorem.**  Nothing connects `exactShorPPMFrame`'s denotation to the LP
  encoding.  The verified statements are: the basis is genuine (`LPLogicalBasis`), parallel PPM
  targets are logically disjoint (`LPPPM`), space safety holds (`Kernel/Exec`), and the counts
  above.  "Provably correct Shor on an LP code" is NOT among them.
* **No decoder.**  4.2 million syndrome measurements are produced and nothing consumes them.
  `Device.decoderChecksPerRound` is checked against the per-round load by `admit`, but no
  decoder algorithm, latency or accuracy is modelled.
* **Distance is bounded above, never below.**  §1 gives `d ≤ 2` from an exhibited logical.  No
  lower bound is proved for any LP code here, and none is in scope.
* **The oracle census is evaluated, not closed.**  It has no counting theorem, so none of this
  extrapolates past parameters where the kernel can evaluate 9,885 rotations. -/

/-! ## §6. THE GATE. -/

#verify_clean certified_logical_weight_two
#verify_clean lp15_distance_le_two
#verify_clean tauS_admissible
#verify_clean extraction_shape
#verify_clean syndrome_per_round
#verify_clean totalRounds_val
#verify_clean syndrome_totals
#verify_clean tStates_val
#verify_clean one_factory_insufficient
#verify_clean factory_dwarfs_memory
#verify_clean two_factories_suffice
#verify_clean magic_limited_rounds
#verify_clean correctedQubits_val
#verify_clean correction_factor
#verify_clean runtime_compute_limited
#verify_clean runtime_magic_limited_one_factory
#verify_clean magic_bound_governs
#verify_clean runtime_at_their_tau
#verify_clean corrected_ledger

end FormalRV.Audit.CainXu2026.VanillaLP15C
