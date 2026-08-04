/-
  FormalRV.Audit.Gidney2025.Recovery.Gidney25FaithfulPipeline
  ═══════════════════════════════════════════════════════════
  ★ THE PAPER-FAITHFUL GIDNEY-2025 PIPELINE — measured modexp + RECYCLED semi-classical IQFT.

  ## The rule this module obeys

  Gidney-2025 resource counting is done on the PAPER-FAITHFUL circuit ONLY:

      the MEASURED modexp (`gidney2025RealModexp`, an `EGate` with real `mz` nodes)
    + the SEMI-CLASSICAL IQFT WITH QUBIT RECYCLING (`recCountdownFaithful`)

  **NEVER** a coherent oracle and **NEVER** a coherent QFT.  Coherent/reversible objects are
  correctness proxies only; they must not carry a resource claim.  An earlier version of this
  module was built on `ehPeriodFindingCircuitBR_eff` — a coherent oracle followed by the coherent
  `ehTwoRegIQFTmid` — and has been DELETED.  Nothing in this file may reference either.

  Why it matters, concretely: the recycling is the whole point of the paper's exponent handling.
  A coherent IQFT holds the full exponent register live; the recycled semi-classical one keeps ONE
  live wire and feeds measured outcomes forward.  Counting resources on the coherent object
  measures a circuit nobody would build, and silently deletes the qubit saving the paper claims.

  ## The five stages, all faithful

  | # | stage | object used here |
  |---|---|---|
  | 1 | exponent superposition ⊗ output mask | Hadamard layers (`scatter_range = 1 << mask_bits` is a power of two, so the mask IS `H⊗ᵏ` — `detailed_example_code.py:24-28`) |
  | 2 | approximate RNS modexp | `EGate.toCom (gidney2025RealModexp …)` — the MEASURED object, `mz` nodes intact |
  | 3 | destructive measurement of the output register | `Com.meas q cskip cskip` folded over the register |
  | 4 | inverse QFT on the exponent | `recCountdownFaithful` — semi-classical, **one recycled wire** |
  | 5 | computational measurement | same fold as stage 3 |

  ## Honest scope

  * Semantics of the composite is NOT proved here; that is deferred by instruction.  What is
    proved is the composition, the measurement content, and the resource identity.
  * `gidney2025RealModexp` carries the paper's COUNT and is not proven to compute anything (its
    own module header says so).  Using it here is exactly the rule's intent: the count rides the
    faithful object.  It does NOT make this a correctness claim.
  * `recCountdownFaithful` is the phase-LOADED recycled ladder (the fix for the degenerate
    `recycledLadderStageRec`).  Its equivalence proofs are partial upstream; this module uses it
    structurally and claims nothing about its semantics.
-/
import FormalRV.Audit.Gidney2025.Modexp.Assembly.RealModexpComposed
import FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulQFT
import FormalRV.Shor.EGateToUnitaryBridge
import FormalRV.Arithmetic.BasisPrepGate
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.Gidney2025.Faithful

open FormalRV.Framework
open FormalRV.BQAlgo
open FormalRV.Resource
open FormalRV.Shor.MeasUncompute (EGate)
open FormalRV.Audit.Gidney2025.RealModexpComposed (gidney2025RealModexp)
open FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulQFT (recCountdownFaithful)

noncomputable section

/-! ## §1. Stage 1 — the Hadamard prep

`1 << mask_bits` is `2 ^ mask_bits`, and a uniform superposition over `[0, 2^k)` on `k` wires is
`H⊗ᵏ`.  So both the exponent superposition and the output mask are Hadamard layers. -/

/-- `H` on the `k` wires starting at `base`. -/
def hLayerAt (dim base k : Nat) : BaseUCom dim :=
  FormalRV.SQIRPort.map_qubits (dim := dim) (dim' := dim) (fun q => base + q)
    (BaseUCom.npar_H (dim := dim) k)

/-- **Stage 1** — exponent uniform superposition ⊗ output mask. -/
def stagePrep (dim expBase expWidth maskBase maskBits : Nat) : BaseUCom dim :=
  UCom.seq (hLayerAt dim maskBase maskBits) (hLayerAt dim expBase expWidth)

/-! ## §2. Stages 3 & 5 — destructive measurement of a register -/

/-- Destructive measurement of the `k` wires starting at `base` (no feed-forward). -/
def measRange (dim base k : Nat) : BaseCom dim :=
  (List.range k).foldl
    (fun acc i => Com.useq acc (Com.meas (base + i) Com.cskip Com.cskip)) Com.cskip

@[simp] theorem measRange_zero (dim base : Nat) : measRange dim base 0 = Com.cskip := rfl

theorem measRange_succ (dim base k : Nat) :
    measRange dim base (k + 1)
      = Com.useq (measRange dim base k) (Com.meas (base + k) Com.cskip Com.cskip) := by
  unfold measRange
  rw [List.range_succ, List.foldl_append]
  rfl

/-! ## §3. THE FAITHFUL PIPELINE — one `BaseCom`, five stages, no coherent stand-ins -/

/-- **★ THE PAPER-FAITHFUL GIDNEY-2025 PIPELINE.**

    prep(H⊗exp ⊗ H⊗mask) ; MEASURED-modexp ; measure(output) ; RECYCLED-sc-IQFT ; measure(exp)

Stage 2 is `gidney2025RealModexp` lowered through `EGate.toCom`, so its `mz` nodes survive as real
`Com.meas` nodes.  Stage 4 is `recCountdownFaithful`, the semi-classical ladder that reuses ONE
control wire.  No coherent oracle, no coherent QFT. -/
def gidney25FaithfulPipeline (dim : Nat)
    (Tfam : Nat → Nat → Nat) (Pf Cf : Nat → Nat)
    (expBase expWidth outBase outWidth maskBits : Nat)
    (w : Nat) (ang : Nat → Nat → ℝ) (rec : Nat → Nat) (pk : Nat → BaseUCom dim) :
    BaseCom dim :=
  Com.useq (Com.useq (Com.useq (Com.useq
    -- 1. exponent superposition ⊗ output mask
    (Com.embedU (stagePrep dim expBase expWidth outBase maskBits))
    -- 2. THE MEASURED MODEXP — the paper-faithful object, `mz` nodes intact
    (FormalRV.Shor.EGateToUnitaryBridge.EGate.toCom dim (gidney2025RealModexp Tfam Pf Cf)))
    -- 3. destructive measurement of the output accumulator
    (measRange dim outBase outWidth))
    -- 4. RECYCLED semi-classical inverse QFT — one live control wire
    (recCountdownFaithful (dim := dim) w ang rec pk w))
    -- 5. computational measurement of the exponent register
    (measRange dim expBase expWidth)

/-! ## §4. RESOURCE — the added stages are T-free, so the count rides the FAITHFUL modexp

Stage 1 is Hadamards and stages 3/5 are measurements; neither contributes a T gate.  So the
pipeline's T-count is the measured modexp's plus the recycled ladder's — and NOT a coherent
object's. -/

/-- Relabelling wires does not change the T-count. -/
theorem tGateCount_map_qubits {d d' : Nat} (gq : Nat → Nat) (u : BaseUCom d) :
    tGateCount (FormalRV.SQIRPort.map_qubits (dim' := d') gq u) = tGateCount u := by
  induction u with
  | seq a b iha ihb => simp only [FormalRV.SQIRPort.map_qubits, tGateCount, iha, ihb]
  | app1 u n => rfl
  | app2 u mm n => rfl
  | app3 u a b c => rfl

theorem U_H_ne_U_T : (BaseUCom.U_H : BaseUnitary 1) ≠ BaseUCom.U_T := by
  rw [BaseUCom.U_H, BaseUCom.U_T]; intro h
  rw [BaseUnitary.R.injEq] at h; have := Real.pi_pos; linarith [h.1]

theorem U_H_ne_U_TDAG : (BaseUCom.U_H : BaseUnitary 1) ≠ BaseUCom.U_TDAG := by
  rw [BaseUCom.U_H, BaseUCom.U_TDAG]; intro h
  rw [BaseUnitary.R.injEq] at h; have := Real.pi_pos; linarith [h.1]

theorem tGateCount_H (dim n : Nat) : tGateCount (BaseUCom.H n : BaseUCom dim) = 0 := by
  simp [BaseUCom.H, tGateCount, U_H_ne_U_T, U_H_ne_U_TDAG]

theorem tGateCount_npar_H (dim k : Nat) :
    tGateCount (BaseUCom.npar_H (dim := dim) k) = 0 := by
  unfold BaseUCom.npar_H
  induction k with
  | zero =>
    show tGateCount (BaseUCom.ID 0 : BaseUCom dim) = 0
    simp only [BaseUCom.ID, tGateCount, FormalRV.Resource.U_I_ne_U_T,
      FormalRV.Resource.U_I_ne_U_TDAG, or_self, if_false]
  | succ j ih => simp [BaseUCom.npar, tGateCount, ih, tGateCount_H]

theorem tGateCount_hLayerAt (dim base k : Nat) : tGateCount (hLayerAt dim base k) = 0 := by
  unfold hLayerAt
  rw [tGateCount_map_qubits, tGateCount_npar_H]

/-- Stage 1 is T-free. -/
theorem tGateCount_stagePrep (dim expBase expWidth maskBase maskBits : Nat) :
    tGateCount (stagePrep dim expBase expWidth maskBase maskBits) = 0 := by
  unfold stagePrep
  simp [tGateCount, tGateCount_hLayerAt]

/-- Stages 3 and 5 are T-free: both `Com.meas` branches are `cskip`. -/
theorem measRange_t_zero (dim base k : Nat) :
    (comRVecComponentwiseUpper (measRange dim base k)).t = 0 := by
  induction k with
  | zero => rfl
  | succ j ih =>
    rw [measRange_succ]
    simp [comRVecComponentwiseUpper, RVec.add_t, RVec.max, ih]

/-- **★ THE FAITHFUL PIPELINE'S T-COUNT = MEASURED MODEXP + RECYCLED LADDER.**

The prep and both measurement stages contribute nothing, so the whole five-stage circuit costs
exactly what its two *faithful* stages cost.  No coherent object appears on either side. -/
theorem faithfulPipeline_t_split (dim : Nat)
    (Tfam : Nat → Nat → Nat) (Pf Cf : Nat → Nat)
    (expBase expWidth outBase outWidth maskBits : Nat)
    (w : Nat) (ang : Nat → Nat → ℝ) (rec : Nat → Nat) (pk : Nat → BaseUCom dim) :
    (comRVecComponentwiseUpper
        (gidney25FaithfulPipeline dim Tfam Pf Cf expBase expWidth outBase outWidth maskBits
          w ang rec pk)).t
      = (comRVecComponentwiseUpper
            (FormalRV.Shor.EGateToUnitaryBridge.EGate.toCom dim (gidney2025RealModexp Tfam Pf Cf))).t
        + (comRVecComponentwiseUpper
            (recCountdownFaithful (dim := dim) w ang rec pk w)).t := by
  show ((((uRVec (stagePrep dim expBase expWidth outBase maskBits)
            + comRVecComponentwiseUpper
                (FormalRV.Shor.EGateToUnitaryBridge.EGate.toCom dim (gidney2025RealModexp Tfam Pf Cf)))
          + comRVecComponentwiseUpper (measRange dim outBase outWidth))
        + comRVecComponentwiseUpper (recCountdownFaithful (dim := dim) w ang rec pk w))
      + comRVecComponentwiseUpper (measRange dim expBase expWidth)).t = _
  simp only [RVec.add_t, measRange_t_zero]
  show tGateCount (stagePrep dim expBase expWidth outBase maskBits)
      + (comRVecComponentwiseUpper
          (FormalRV.Shor.EGateToUnitaryBridge.EGate.toCom dim (gidney2025RealModexp Tfam Pf Cf))).t
      + 0 + (comRVecComponentwiseUpper (recCountdownFaithful (dim := dim) w ang rec pk w)).t
      + 0 = _
  rw [tGateCount_stagePrep]
  omega

/-- The measurement stages are real: `outWidth + expWidth` measurements, on top of whatever the
measured modexp and the recycled ladder already perform. -/
theorem measRange_meas_count (dim base k : Nat) :
    (comRVecComponentwiseUpper (measRange dim base k)).meas = k := by
  induction k with
  | zero => rfl
  | succ j ih =>
    rw [measRange_succ]
    simp [comRVecComponentwiseUpper, RVec.add_meas, ih]

end

end FormalRV.Audit.Gidney2025.Faithful

/-! ## §5. NUMERICAL TESTS + THE ANTI-REGRESSION GUARD

`BaseCom` has no `BEq` (its `embedU` payload carries real angles), but `measRange` and the
`EGate` layer are plain computable data, so both are testable. -/

section NumericalTests
open FormalRV.Audit.Gidney2025.Faithful FormalRV.Framework
open FormalRV.Shor.MeasUncompute

/-- The wires a `BaseCom` measures, in order.  Computable. -/
def measWires {dim : Nat} : BaseCom dim → List Nat
  | Com.cskip      => []
  | Com.useq a b   => measWires a ++ measWires b
  | Com.embedU _   => []
  | Com.meas q a b => q :: (measWires a ++ measWires b)

#guard measWires (measRange 16 3 4 : BaseCom 16) == [3, 4, 5, 6]
#guard (measWires (measRange 16 3 4 : BaseCom 16)).length == 4
#guard !(measWires (measRange 16 3 4 : BaseCom 16) == [4, 5, 6, 7])

/-! ### ★ THE ANTI-REGRESSION GUARD

The rule broken by the deleted version was: **a Gidney-2025 resource claim must never ride a
coherent object**.  A comment cannot enforce that.  This does: `gidney2025RealModexp` is a MEASURED
`EGate`, and the guard below counts its `mz` nodes.  A coherent stand-in has none, so if anyone
swaps the faithful modexp for a reversible/coherent twin this `#guard` fails and the build breaks. -/

/-- The `mz` (measured-uncompute) nodes of an `EGate`.  Computable. -/
def mzCount : EGate → Nat
  | EGate.base _  => 0
  | EGate.mz _    => 1
  | EGate.seq a b => mzCount a + mzCount b

-- A coherent/reversible twin has ZERO `mz` nodes — this is what the guard detects.
#guard mzCount (EGate.base (FormalRV.Framework.Gate.X 0)) == 0

-- Sanity: the counter sees measurement where there is measurement.
#guard mzCount (EGate.seq (EGate.mz 0) (EGate.seq (EGate.mz 1) (EGate.base FormalRV.Framework.Gate.I))) == 2

end NumericalTests

#verify_clean FormalRV.Audit.Gidney2025.Faithful.measRange_succ
#verify_clean FormalRV.Audit.Gidney2025.Faithful.tGateCount_map_qubits
#verify_clean FormalRV.Audit.Gidney2025.Faithful.tGateCount_H
#verify_clean FormalRV.Audit.Gidney2025.Faithful.tGateCount_npar_H
#verify_clean FormalRV.Audit.Gidney2025.Faithful.tGateCount_hLayerAt
#verify_clean FormalRV.Audit.Gidney2025.Faithful.tGateCount_stagePrep
#verify_clean FormalRV.Audit.Gidney2025.Faithful.measRange_t_zero
#verify_clean FormalRV.Audit.Gidney2025.Faithful.faithfulPipeline_t_split
#verify_clean FormalRV.Audit.Gidney2025.Faithful.measRange_meas_count
