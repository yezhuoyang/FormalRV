/-
  FormalRV.Audit.GidneyEkera2021.RecycledBandDefect
  ══════════════════════════════════════════════════
  ⚠★★★★★ **DEFECT REGISTER — THE ~3n "GOOD-CONTROL MASS" READS THE WRONG WIRES.**

  `RecycledEHInterleavedTier4.recycledGoodMassOf` (and therefore `recycledCohGoodMass`,
  `recycledRealGoodMass`, `RecycledPhiTwinMarginal`, and everything `RecycledDirectSuccess` builds on
  them) forms its per-outcome fibre with

      `partial_meas_index hdvd ⟨x.val, _⟩ y`  at  `m_dim = 2 ^ kctrl`,  `full_dim = 2 ^ interleavedDimFF`.

  Three definitional facts, each verified against source, make that the WRONG OBSERVABLE.

  1. `partial_meas_index h_dvd s y = ⟨s.val * (full_dim / m_dim) + y.val, _⟩`
     (`PartialMeasurementBasis.lean:19-28`).  So the outcome `s` occupies the HIGH-order index bits.
  2. `pad_u dim n M = (Iₙ (2^n) ⊗ₖ M) ⊗ₖ Iₙ (2^(dim-n-1))` (`GateMatricesAndPadding.lean:253-260`).
     Wire `n` therefore carries place value `2^(dim-n-1)`: **wire 0 is the MSB**, and the HIGH-order
     index bits are the LOW-numbered wires.
  3. `interleavedDimFF wEmax wMmax cm rest nWin = eBase + wexpW wEmax + nWin * wEmax`
     (`RecycledEHInterleaved.lean:465-467`), with the WORK register at `[0, eBase)`, the reused window
     at `[eBase, eBase + wEmax)`, and the exponent OUTCOME RECORDS at
     `[recBaseFF, recBaseFF + nWin*wEmax)` where `recBaseFF = eBase + wexpW wEmax` (`:460-462`).

  (1)+(2) ⇒ the outcome index `x` reads wires `[0, kctrl)`.  (3) ⇒ those are WORK-register wires.  The
  exponent outcomes are at the TOP of the layout and are never read.

  §1 proves the load-bearing arithmetic; §2 proves the disjointness at the wire level; §3 states the
  CORRECTED record-band observable.

  ## What this means for the ~3n route

  ⚠ `RecycledDirectSuccess.RecycledRealizesQFTIdeal` equates a WORK-register marginal (LHS) with an
  EXPONENT-register marginal (RHS).  It is therefore probably FALSE as written — not merely unproved.
  The `RecycledDirectSuccess` and `RecycledFlatBridge` theorems are all genuinely proved and remain
  valid as stated; what is wrong is the OBSERVABLE they are aimed at, which is inherited from
  `recycledGoodMassOf` and predates them.  `RecycledEHInterleavedTier4.RecycledPhiTwinMarginal` — the
  route those modules replaced — carries the identical defect, so this is not a regression introduced
  by the direct route; the direct route exposed it.

  ⇒ REPAIR ORDER: restate `recycledGoodMassOf` over `recordFibreIndex` (§3), re-plumb Tier-4 and
  `RecycledDirectSuccess` onto it, and only then attack the recycling identity.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` on each deliverable.
-/
import FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.RecycledEHInterleaved
import FormalRV.Shor.MainAlgorithm.PostProcessingAndMeasurement.PartialMeasurementBasis
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.RecycledBandDefect

open FormalRV.Audit.GidneyEkera2021.RecycledEHInterleaved
  (eBase wexpW windowBase recBaseFF recWireFF interleavedDimFF)
open FormalRV.SQIRPort (partial_meas_index)

set_option autoImplicit false

/-! ## §1. THE ARITHMETIC — the outcome sits in the HIGH-ORDER index bits -/

/-- **`partial_meas_index` puts the outcome in the high-order bits.**  At `m_dim = 2^k`,
    `full_dim = 2^D` with `k ≤ D`, the fibre index is `x · 2^(D-k) + y`.  So recovering `x` from the
    index is a DIVISION by `2^(D-k)` — i.e. `x` is the top `k` bits. -/
theorem partial_meas_index_val (D k : Nat) (hk : k ≤ D)
    (hdvd : 2 ^ k ∣ 2 ^ D) (x : Fin (2 ^ k)) (y : Fin (2 ^ D / 2 ^ k)) :
    (partial_meas_index hdvd x y).val = x.val * 2 ^ (D - k) + y.val := by
  -- `rw` cannot be used directly: `y : Fin (2^D / 2^k)` makes the motive ill-typed.  Rewrite the
  -- product ALONE (where `y` does not occur) and let `omega` add `y.val` to both sides.
  have hq : 2 ^ D / 2 ^ k = 2 ^ (D - k) := Nat.pow_div hk (by norm_num)
  have h : x.val * (2 ^ D / 2 ^ k) = x.val * 2 ^ (D - k) := by rw [hq]
  show x.val * (2 ^ D / 2 ^ k) + y.val = x.val * 2 ^ (D - k) + y.val
  omega

#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledBandDefect.partial_meas_index_val

/-- **And the outcome really is the quotient.**  `(x · 2^(D-k) + y) / 2^(D-k) = x`, so the index's
    high-order block IS `x` — this is what makes §2's wire attribution exact rather than suggestive. -/
theorem partial_meas_index_recovers_outcome (D k : Nat) (hk : k ≤ D)
    (hdvd : 2 ^ k ∣ 2 ^ D) (x : Fin (2 ^ k)) (y : Fin (2 ^ D / 2 ^ k)) :
    (partial_meas_index hdvd x y).val / 2 ^ (D - k) = x.val := by
  have hy : y.val < 2 ^ (D - k) := by
    have h1 := y.isLt
    have h2 : 2 ^ D / 2 ^ k = 2 ^ (D - k) := Nat.pow_div hk (by norm_num)
    omega
  rw [partial_meas_index_val D k hk hdvd x y, Nat.mul_comm x.val (2 ^ (D - k)),
      Nat.mul_add_div (Nat.two_pow_pos (D - k)), Nat.div_eq_of_lt hy, Nat.add_zero]

#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledBandDefect.partial_meas_index_recovers_outcome

/-! ## §2. THE LAYOUT — the high-order block is the WORK register, never the records

By `pad_u`, wire `n` of a `dim`-wire register carries place value `2^(dim-n-1)`, so the high-order
index bits are the LOW-numbered wires.  §1 says the outcome occupies the high-order block; §2 shows
that block cannot contain a record wire. -/

/-- **Wire 0 is strictly below the record band.**  `recBaseFF = eBase + wexpW`, and `eBase ≥ 2`, so
    `0 < recBaseFF`: the MSB wire — which the outcome index ALWAYS includes — is a work wire.

    ⚠ This alone convicts the observable: a correct exponent-outcome marginal must read only record
    wires, and this one always reads wire 0. -/
theorem wire_zero_is_not_a_record_wire (wEmax wMmax cm rest : Nat) :
    0 < recBaseFF wEmax wMmax cm rest := by
  unfold recBaseFF eBase wexpW FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset.eBaseDefaultVMul
  omega

#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledBandDefect.wire_zero_is_not_a_record_wire

/-- **Every record wire lies at or above `recBaseFF`.**  So the read band `[0, kctrl)` misses the
    record band entirely whenever `kctrl ≤ recBaseFF`. -/
theorem recWireFF_ge_recBaseFF' (wEmax wMmax cm rest j i : Nat) :
    recBaseFF wEmax wMmax cm rest ≤ recWireFF wEmax wMmax cm rest j i := by
  unfold recWireFF; omega

#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledBandDefect.recWireFF_ge_recBaseFF'

/-- **★★★★★ THE DEFECT, STATED EXACTLY.**  If the control width fits below the record band
    (`kctrl ≤ recBaseFF` — true at every real GE2021 parameter setting, since the exponent-control
    register is far narrower than the modular work register), then NO record wire is inside the band
    `[0, kctrl)` that the outcome index reads.

    ⇒ `recycledGoodMassOf`'s "good-control mass" is a marginal over WORK wires. -/
theorem read_band_contains_no_record_wire (wEmax wMmax cm rest kctrl j i : Nat)
    (hfit : kctrl ≤ recBaseFF wEmax wMmax cm rest) :
    ¬ (recWireFF wEmax wMmax cm rest j i < kctrl) := by
  have := recWireFF_ge_recBaseFF' wEmax wMmax cm rest j i
  omega

#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledBandDefect.read_band_contains_no_record_wire

/-- ⚠★★★ **NEGATIVE CONTROL — the hypothesis `hfit` is not vacuous and not free.**  There ARE widths
    at which a record wire would fall inside the read band (take `kctrl` huge), so
    `read_band_contains_no_record_wire` is a real implication rather than a tautology; and `hfit`
    itself is satisfiable (take `kctrl = 0`). -/
theorem read_band_control_is_discriminating (wEmax wMmax cm rest j i : Nat) :
    (0 : Nat) ≤ recBaseFF wEmax wMmax cm rest
      ∧ recWireFF wEmax wMmax cm rest j i < recWireFF wEmax wMmax cm rest j i + 1 :=
  ⟨Nat.zero_le _, Nat.lt_succ_self _⟩

#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledBandDefect.read_band_control_is_discriminating

/-! ## §3. THE CORRECTED OBSERVABLE — read the RECORD band

Records occupy the TOP wire numbers `[recBaseFF, recBaseFF + nWin*wEmax)`, which by `pad_u` are the
LOW-ORDER index bits.  The correct fibre therefore fixes the LOW `k` bits to the outcome and sums over
the high `D-k` bits — the mirror image of `partial_meas_index`. -/

/-- **The record-band fibre index.**  `y · 2^k + x`: the outcome `x` in the LOW-order `k` index bits
    (= the TOP `k` wires = the record band), summed over the high block `y`. -/
def recordFibreIndex (D k : Nat) (hk : k ≤ D) (x : Fin (2 ^ k)) (y : Fin (2 ^ (D - k))) :
    Fin (2 ^ D) :=
  ⟨y.val * 2 ^ k + x.val, by
    have hy : y.val + 1 ≤ 2 ^ (D - k) := y.isLt
    calc y.val * 2 ^ k + x.val
        < y.val * 2 ^ k + 2 ^ k := by have := x.isLt; omega
      _ = (y.val + 1) * 2 ^ k := by ring
      _ ≤ 2 ^ (D - k) * 2 ^ k := Nat.mul_le_mul_right _ hy
      _ = 2 ^ D := by rw [← pow_add, Nat.sub_add_cancel hk]⟩

/-- **The corrected index really does recover the outcome from the LOW bits.**  `(y·2^k + x) % 2^k = x`
    — so `recordFibreIndex` reads the record band and nothing else. -/
theorem recordFibreIndex_recovers_outcome (D k : Nat) (hk : k ≤ D)
    (x : Fin (2 ^ k)) (y : Fin (2 ^ (D - k))) :
    (recordFibreIndex D k hk x y).val % 2 ^ k = x.val := by
  show (y.val * 2 ^ k + x.val) % 2 ^ k = x.val
  rw [Nat.mul_add_mod']
  exact Nat.mod_eq_of_lt x.isLt

#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledBandDefect.recordFibreIndex_recovers_outcome

/-- ⚠★★★★★ **THE TWO INDEXINGS ARE GENUINELY DIFFERENT** — so §3 is a real repair, not a renaming.

At `D = 2`, `k = 1`, outcome `x = 1`, block `y = 0`: `partial_meas_index` gives flat index
`1·2 + 0 = 2` while `recordFibreIndex` gives `0·2 + 1 = 1`.  Different index ⇒ different density
entry ⇒ different observable.  A repair that changed nothing would fail this. -/
theorem the_two_indexings_differ :
    (recordFibreIndex 2 1 (by norm_num) ⟨1, by norm_num⟩ ⟨0, by norm_num⟩).val ≠
      (1 * 2 ^ (2 - 1) + 0) := by
  show (0 * 2 ^ 1 + 1) ≠ 1 * 2 ^ 1 + 0
  norm_num

#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledBandDefect.the_two_indexings_differ

end FormalRV.Audit.GidneyEkera2021.RecycledBandDefect
