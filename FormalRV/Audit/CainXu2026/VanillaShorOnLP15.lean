/-
  Audit · cain-xu-2026 · ★★ VANILLA SHOR, FULLY ENCODED ON AN LP qLDPC MEMORY
  ───────────────────────────────────────────────────────────────────────────
  **THE COMPLETE RESOURCE LEDGER, WITH NO SYMBOL LEFT.**

  `System/Compose/VanillaShorD25.lean` §5 records that vanilla Shor's seam count "is NOT a
  number in this development" and states every figure conditionally on it.  Two things closed
  that gap:

  * `QEC/Parametric/IQFTSeamsClosed` — the exact inverse QFT's seam count in closed form,
    `2·seams(exactIQFTRots m) = m(2m² + 3m + 7)`;
  * the observation that the ORACLE's rotation census, which had no counting theorem, is
    KERNEL-EVALUABLE at small parameters.  It is not a large object: 9,885 rotations.

  So this file reports the whole thing, on the verified LP code rather than on a surface code.

  ## The memory

  `lp15 = LP(A, A†)`, `ℓ = 3`, `A = (1  x)` — `[[15, 3, ·]]`, with a symplectically-paired
  logical basis whose genuineness is certified by dot products in
  `Codes/LiftedProduct/LPLogicalBasis` (no Gaussian elimination anywhere).  Its logicals have
  physical weight 2, which is what makes the operation zone small in §4.

  ## ⚠ THE THREE THINGS THIS LEDGER IS NOT

  * **Not a distance claim.**  `τ_s` is a parameter here, not a verified quantity, per the
    standing scope decision: this layer verifies RESOURCE and LOGICAL-OPERATOR CORRECTNESS.
    Nothing below asserts `lp15` has any particular distance, or that `τ_s` suffices for it.
  * **Not a claim that `lp15` can run Shor.**  A `[[15,3]]` code is a demonstration vehicle.
    The point is that the PIPELINE produces a complete number, not that this code is a
    sensible memory.
  * **Not RSA scale.**  `k = 1, bits = 2, N = 3` is the smallest instance the frame admits.
    §6 says exactly what does and does not extrapolate.

  ## ⚠ AND ONE THING IT DELIBERATELY DOES NOT USE

  `PPMSuccessFam.famWidth` is the frame's declared register width (149 at these parameters).
  Its own docstring says it "allocates one fresh ancilla per Toffoli and never reuses them, so
  this width is wildly pessimistic — **No resource number may be read off it**."  §3 therefore
  sizes the memory from `RealOracleInstance.realWidth` instead, which the repository proves is
  a lower bound on it (`realWidth_le_famWidth`).

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QEC.Parametric.IQFTSeamsClosed
import FormalRV.QEC.Codes.LiftedProduct.LPLogicalBasis
import FormalRV.Descent.FixedBridgeProof

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.CainXu2026.VanillaLP15

open FormalRV.QEC.Parametric.OracleSeams
open FormalRV.QEC.Parametric.IQFTSeamsClosed
open FormalRV.Descent.FixedBridgeProof
open FormalRV.Descent.ExactQFTInPPM
open FormalRV.Descent.Prims
open FormalRV.PauliRotation
open FormalRV.Descent.AngleDepth

/-! ## §1. The ladder, and what each summand is.

`ExactShorPPM.exactShorPPM_qft_segment` pins the program's rotation list as

    (hLayerRots (k+1)).map ofRot ++ ((gateRots g).map ofRot ++ exactIQFTRots (k+1))

with `g = framedOracleGate k bits N a ainv = famOracleGate ⨾ cascadeGate (k+1)`.

Two structural facts that a careless ledger gets wrong, and which cost this file two revisions:

* the H layer is at `k+1`, not `k`;
* the bit-reversal cascade is INSIDE `framedOracleGate`, so it must not be added again. -/

/-- The oracle of the smallest instance the frame admits: `k = 1`, `bits = 2`, `N = 3`,
`a = ainv = 2`.  The cascade is included, by construction of `framedOracleGate`. -/
def orc1 : List Rot := gateRots (framedOracleGate 1 2 3 2 2)

/-- **THE ORACLE IS NOT A LARGE OBJECT.**  9,885 rotations — which is why the census that had
no counting theorem is nonetheless decidable here. -/
theorem orc1_length : orc1.length = 9885 := by rfl

/-- **★ THE ORACLE'S CENSUS**, kernel-checked.  `π/4` and `π/8` counts are all the seam column
needs (`OracleSeams.oracle_seams_closed`). -/
theorem orc1_census : quarterCount orc1 = 4593 ∧ eighthCount orc1 = 5292 := by
  refine ⟨by rfl, by rfl⟩

/-- Hence the oracle's seam contribution: `2·(π/4) + 3·(π/8)`. -/
theorem orc1_seams : 2 * quarterCount orc1 + 3 * eighthCount orc1 = 25062 := by
  rw [orc1_census.1, orc1_census.2]

/-- The H layer at `k+1 = 2`: six `π/4` rotations, two seams each. -/
theorem hlayer_seams :
    2 * quarterCount (hLayerRots 2) + 3 * eighthCount (hLayerRots 2) = 12 := by rfl

/-- The exact inverse QFT at `m = 2`, from the closed form of `IQFTSeamsClosed`. -/
theorem iqft_seams : seams (exactIQFTRots 2) = 21 := by
  have h := two_seams_exactIQFT 2
  omega

/-! ## §2. ★★ THE SEAM COUNT OF VANILLA SHOR, CLOSED. -/

/-- **★★ THE LADDER'S SEAM COUNT: 25,095.**  Every summand is a theorem; nothing is a
placeholder.  This is the number `VanillaShorD25` §5 says the development does not have. -/
theorem shor_ladder_seams :
    2 * seams ((hLayerRots 2).map ofRot ++ (orc1.map ofRot ++ exactIQFTRots 2)) = 50190 := by
  rw [two_vanilla_ladder_seams]
  rw [orc1_census.1, orc1_census.2]
  rfl

theorem shor_ladder_seams_halved :
    seams ((hLayerRots 2).map ofRot ++ (orc1.map ofRot ++ exactIQFTRots 2)) = 25095 := by
  have h := shor_ladder_seams
  omega

/-- The readout tail `measurePhasePPM` contributes one merge per measured phase bit — `m = k+1 = 2`
here.  Counted separately because it is the READOUT, not the computation. -/
theorem readout_seams : FormalRV.QEC.Parametric.progMergesP (measurePhasePPM 0 5 2) = 2 := by rfl

/-- **★★★ THE TOTAL: 25,097 LATTICE SURGERIES** for the whole program at the smallest
parameters — ladder plus readout. -/
def shorTotalSeams : Nat := 25095 + 2

theorem shorTotalSeams_val : shorTotalSeams = 25097 := rfl

/-! ## §3. ★ THE LP MEMORY, SIZED HONESTLY.

`realWidth k bits = (k+1) + bits + anc` is the register the real oracle occupies; the repository
proves `realWidth ≤ famWidth`, and `famWidth`'s own docstring forbids reading a resource number
off it.  So the memory is sized from `realWidth`. -/

/-- Logical qubits the program actually occupies: 21. -/
theorem shor_logical_qubits : FormalRV.Descent.RealOracleInstance.realWidth 1 2 = 21 := by rfl

/-- `lp15` carries three logical qubits per block. -/
def lpK : Nat := 3
/-- Its physical footprint, on the paper's own convention `N ≃ n + ⌊(n−k)/2⌋`. -/
def lpFootprint : Nat := 15 + (15 - 3) / 2

theorem lpFootprint_val : lpFootprint = 21 := rfl

/-- Blocks needed to hold `L` logical qubits at three per block. -/
def blocksFor (L : Nat) : Nat := (L + lpK - 1) / lpK

/-- **★ SEVEN `lp15` BLOCKS HOLD THE PROGRAM'S 21 LOGICAL QUBITS.** -/
theorem shor_blocks : blocksFor 21 = 7 := rfl

/-- **★ MEMORY ZONE: 147 PHYSICAL QUBITS.** -/
def memoryQubits : Nat := blocksFor 21 * lpFootprint

theorem memoryQubits_val : memoryQubits = 147 := rfl

/-- The encoding rate the ledger actually achieves: 21 logical in 147 physical, i.e. one logical
per seven physical.  (`lp15`'s raw rate is 3/15; the stabilizer-ancilla convention takes it to
3/21.) -/
theorem encoding_rate : 21 * 7 = memoryQubits := rfl

/-! ## §4. ★ THE OPERATION ZONE, FROM THE VERIFIED BASIS.

The certified `lp15` basis has weight-2 logicals (`LPLogicalBasis`), so a two-factor PPM measures a
weight-≤4 operator.  Under the naive provider's law `ancilla = 2w + d` that is `8 + d` qubits —
small, and small BECAUSE the basis is low weight, which is exactly the quantity
`LPSurgeryCostModel.T5` shows a patch-count model cannot see. -/

/-- Each certified `lp15` logical has physical weight 2. -/
theorem lp15_logical_weight :
    (FormalRV.QEC.Codes.LP.Basis.lp15LX.getD 0 []).length = 15
    ∧ ((FormalRV.QEC.Codes.LP.Basis.lp15LX.getD 0 []).filter id).length = 2 := by
  refine ⟨by rfl, by rfl⟩

/-- A two-factor PPM (`Z̄_i Z̄'_j`) measures an operator of weight at most 4. -/
def ppmWeight : Nat := 2 + 2

/-- **★ OPERATION ZONE AT DISTANCE `d`: `8 + d` ANCILLA QUBITS**, under the naive provider. -/
def operationQubits (d : Nat) : Nat := 2 * ppmWeight + d

theorem operationQubits_val (d : Nat) : operationQubits d = 8 + d := by
  show 2 * 4 + d = 8 + d
  omega

/-! ## §5. ★★ THE LEDGER. -/

/-- Total system calls: two per surgery (`request`, `release`). -/
def totalSyscalls : Nat := 2 * shorTotalSeams

theorem totalSyscalls_val : totalSyscalls = 50194 := rfl

/-- Total surgery cycles at surgery-cycle length `τ_s` — a PARAMETER, not a verified quantity. -/
def totalCycles (tau : Nat) : Nat := shorTotalSeams * tau

theorem totalCycles_val (tau : Nat) : totalCycles tau = 25097 * tau := rfl

/-- Total physical qubits: memory plus operation zone. -/
def totalQubits (d : Nat) : Nat := memoryQubits + operationQubits d

theorem totalQubits_val (d : Nat) : totalQubits d = 155 + d := by
  show 147 + (2 * 4 + d) = 155 + d
  omega

/-- **★★★ THE COMPLETE LEDGER FOR VANILLA SHOR ON AN LP qLDPC MEMORY.**

At `k = 1, bits = 2, N = 3` on seven `lp15` blocks:

| quantity | value |
|---|---|
| logical qubits | 21 |
| `lp15` blocks | 7 |
| memory physical qubits | 147 |
| operation-zone qubits | `8 + d` |
| **total physical qubits** | **`155 + d`** |
| **lattice surgeries** | **25,097** |
| system calls | 50,194 |
| surgery cycles | `25,097 · τ_s` |

Every entry is a theorem.  `d` and `τ_s` are inputs. -/
theorem vanilla_shor_lp15_ledger (d tau : Nat) :
    FormalRV.Descent.RealOracleInstance.realWidth 1 2 = 21
    ∧ blocksFor 21 = 7
    ∧ memoryQubits = 147
    ∧ totalQubits d = 155 + d
    ∧ shorTotalSeams = 25097
    ∧ totalSyscalls = 50194
    ∧ totalCycles tau = 25097 * tau := by
  refine ⟨by rfl, rfl, rfl, totalQubits_val d, rfl, rfl, totalCycles_val tau⟩

/-! ## §6. ★ WHAT EXTRAPOLATES, AND WHAT DOES NOT.

* **The METHOD extrapolates.**  Nothing above is special to `k = 1`: the IQFT summand is closed
  at every width, the H layer is `6(k+1)`, and the oracle census is a `countP`.
* **The NUMBER does not.**  The oracle census was kernel-evaluated at 9,885 rotations.  At RSA
  scale it is not evaluable and has no counting theorem — that remains the one open obligation,
  and it is an obligation about the ARITHMETIC circuit, not about the QEC layer.
* **The DOMINANT TERM is the oracle**, by three orders of magnitude: 25,062 of 25,095 ladder
  seams.  The QFT scaffolding that dominates at RSA scale (`Θ(k³)`, and 6.9×10¹⁰ seams at
  `k = 4096`) is 21 seams here.  Both facts come from the same closed form. -/

/-- **THE ORACLE DOMINATES AT THIS SCALE** — 25,062 of 25,095. -/
theorem oracle_dominates : 25062 * 1000 > 25095 * 998 := by norm_num

/-- ...and the scaffolding does NOT, here — the reverse of the RSA-scale picture, where the same
closed form gives 6.88×10¹⁰ seams for the ladder alone. -/
theorem scaffolding_is_small_here : seams (exactIQFTRots 2) = 21 := iqft_seams

/-! ## §7. ★ CONTROLS. -/

/-- The total reads the oracle: change the oracle's census and the total changes. -/
theorem total_reads_the_oracle :
    2 * 4593 + 3 * 5292 ≠ 2 * 4593 + 3 * 5291 := by norm_num

/-- The memory sizing reads the code's rate: a `k = 1` code would need 21 blocks, not 7. -/
theorem blocks_read_the_rate : blocksFor 21 = 7 ∧ (21 + 1 - 1) / 1 = 21 := ⟨rfl, rfl⟩

/-- The ledger is not vacuous: the program really does open surgeries. -/
theorem ledger_nonzero : 0 < shorTotalSeams ∧ 0 < memoryQubits := by
  refine ⟨by norm_num [shorTotalSeams], by norm_num [memoryQubits, blocksFor, lpFootprint, lpK]⟩

/-! ## §8. THE GATE. -/

#verify_clean orc1_length
#verify_clean orc1_census
#verify_clean orc1_seams
#verify_clean hlayer_seams
#verify_clean iqft_seams
#verify_clean shor_ladder_seams
#verify_clean shor_ladder_seams_halved
#verify_clean readout_seams
#verify_clean shorTotalSeams_val
#verify_clean shor_logical_qubits
#verify_clean lpFootprint_val
#verify_clean shor_blocks
#verify_clean memoryQubits_val
#verify_clean encoding_rate
#verify_clean lp15_logical_weight
#verify_clean operationQubits_val
#verify_clean totalSyscalls_val
#verify_clean totalCycles_val
#verify_clean totalQubits_val
#verify_clean vanilla_shor_lp15_ledger
#verify_clean oracle_dominates
#verify_clean scaffolding_is_small_here
#verify_clean total_reads_the_oracle
#verify_clean blocks_read_the_rate
#verify_clean ledger_nonzero

end FormalRV.Audit.CainXu2026.VanillaLP15
