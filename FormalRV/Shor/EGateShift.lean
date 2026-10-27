/-
  FormalRV.Shor.EGateShift — relabel every qubit of a measured `EGate` by a constant base offset `+m`,
  the measured-IR analogue of `Arithmetic.GateShift.shiftGate`.
  ════════════════════════════════════════════════════════════════════════════════════════════

  A general reusable utility for placing a measured circuit at an arbitrary base in a wider register
  (e.g. the work register of a routed QPE stage sits at offset `m` above the QPE register).  Lifts
  `shiftGate` through the `EGate` structure (base gates via `shiftGate`, measured `mz q` to `mz (q+m)`,
  `seq` recursively) with the transport law, the below-offset frame, well-typedness, and count
  invariance.  Extracted from `GidneyRoutedStage` so it is reusable independently of Gidney specifics.

  No `sorry`, no `native_decide`, no axioms beyond the prelude (enforced by `#verify_clean`).
-/
import FormalRV.Shor.MeasUncompute
import FormalRV.Shor.EGateToUnitaryBridge
import FormalRV.Arithmetic.GateShift
import FormalRV.Verifier

namespace FormalRV.Shor.EGateShift

open FormalRV.Framework
open FormalRV.Framework.Gate
open FormalRV.Arithmetic
open FormalRV.Arithmetic
open FormalRV.Shor.MeasUncompute
open FormalRV.Shor.EGateToUnitaryBridge

/-- Relabel every qubit index of a measured `EGate` by `+m` (base gates via `GateShift.shiftGate`,
    measured `mz q` to `mz (q + m)`, `seq` recursively). -/
def shiftEGate (m : Nat) : EGate → EGate
  | .base g  => .base (shiftGate m g)
  | .mz q    => .mz (q + m)
  | .seq a b => .seq (shiftEGate m a) (shiftEGate m b)

/-- **The measured transport law.**  The `+m`-shifted `EGate` acts on index `i`: for `i ≥ m` it is the
    gate applied to the down-shifted register `(·+m)` read at `i-m`; for `i < m` it fixes `f i`.
    (The `mz` case: measurement resets `q+m`, matching the down-shifted reset of `q`.) -/
theorem applyNat_shiftEGate (m : Nat) (eg : EGate) :
    ∀ (f : Nat → Bool) (i : Nat),
      EGate.applyNat (shiftEGate m eg) f i
        = if m ≤ i then EGate.applyNat eg (fun j => f (j + m)) (i - m) else f i := by
  induction eg with
  | base g =>
      intro f i
      show Gate.applyNat (shiftGate m g) f i
        = if m ≤ i then Gate.applyNat g (fun j => f (j + m)) (i - m) else f i
      exact applyNat_shiftGate m g f i
  | mz q =>
      intro f i
      show Function.update f (q + m) false i
        = if m ≤ i then Function.update (fun j => f (j + m)) q false (i - m) else f i
      rw [Function.update_apply]
      by_cases h : m ≤ i
      · rw [if_pos h, Function.update_apply]
        by_cases hi : i = q + m
        · rw [if_pos hi, if_pos (show i - m = q by omega)]
        · rw [if_neg hi, if_neg (show i - m ≠ q by omega)]; congr 1; omega
      · rw [if_neg h, if_neg (show i ≠ q + m by omega)]
  | seq a b iha ihb =>
      intro f i
      show EGate.applyNat (shiftEGate m b) (EGate.applyNat (shiftEGate m a) f) i
        = if m ≤ i then EGate.applyNat b (EGate.applyNat a (fun j => f (j + m))) (i - m) else f i
      rw [ihb (EGate.applyNat (shiftEGate m a) f) i]
      by_cases h : m ≤ i
      · rw [if_pos h, if_pos h]
        have hAB : (fun j => EGate.applyNat (shiftEGate m a) f (j + m))
            = EGate.applyNat a (fun k => f (k + m)) := by
          funext j; rw [iha f (j + m), if_pos (Nat.le_add_left m j), Nat.add_sub_cancel]
        rw [hAB]
      · rw [if_neg h, if_neg h, iha f i, if_neg h]

/-- The shifted gate read at a shifted index is the down-shifted action. -/
theorem applyNat_shiftEGate_at (m : Nat) (eg : EGate) (f : Nat → Bool) (i : Nat) :
    EGate.applyNat (shiftEGate m eg) f (i + m) = EGate.applyNat eg (fun j => f (j + m)) i := by
  rw [applyNat_shiftEGate m eg f (i + m), if_pos (Nat.le_add_left m i), Nat.add_sub_cancel]

/-- **Left frame.**  The `+m`-shifted `EGate` fixes every qubit strictly below `m`. -/
theorem shiftEGate_frame (m : Nat) (eg : EGate) (f : Nat → Bool) (i : Nat) (hi : i < m) :
    EGate.applyNat (shiftEGate m eg) f i = f i := by
  rw [applyNat_shiftEGate m eg f i, if_neg (by omega)]

/-- Relabeling preserves the T-count. -/
theorem tcount_shiftEGate (m : Nat) (eg : EGate) : EGate.tcount (shiftEGate m eg) = EGate.tcount eg := by
  induction eg with
  | base g => exact tcount_shiftGate m g
  | mz q => rfl
  | seq a b iha ihb =>
      show EGate.tcount (shiftEGate m a) + EGate.tcount (shiftEGate m b)
        = EGate.tcount a + EGate.tcount b
      rw [iha, ihb]

/-- Relabeling preserves the Toffoli count. -/
theorem toffoli_shiftEGate (m : Nat) (eg : EGate) : EGate.toffoli (shiftEGate m eg) = EGate.toffoli eg := by
  unfold EGate.toffoli; rw [tcount_shiftEGate]

/-- **The shifted `EGate` is well-typed in the widened register.**  Every measured qubit and base gate
    of `eg` is `< dim`, so `shiftEGate m eg` is well-typed at `m + dim`. -/
theorem shiftEGate_wellTypedAt (m dim : Nat) :
    ∀ (eg : EGate), EGate.WellTypedAt dim eg → EGate.WellTypedAt (m + dim) (shiftEGate m eg) := by
  intro eg
  induction eg with
  | base g => intro h; exact shiftGate_wellTyped m dim g h
  | mz q => intro h; show q + m < m + dim; have : q < dim := h; omega
  | seq a b iha ihb => intro h; exact ⟨iha h.1, ihb h.2⟩

end FormalRV.Shor.EGateShift

-- ✅ the reusable measured `shiftEGate` transport / frame / well-typedness / count-invariance:
#verify_clean FormalRV.Shor.EGateShift.applyNat_shiftEGate
#verify_clean FormalRV.Shor.EGateShift.applyNat_shiftEGate_at
#verify_clean FormalRV.Shor.EGateShift.shiftEGate_frame
#verify_clean FormalRV.Shor.EGateShift.tcount_shiftEGate
#verify_clean FormalRV.Shor.EGateShift.toffoli_shiftEGate
#verify_clean FormalRV.Shor.EGateShift.shiftEGate_wellTypedAt
