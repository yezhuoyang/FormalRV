/-
  FormalRV.Shor.QFTinvWellTyped — the `dim`-POLYMORPHIC inverse-QFT well-typedness
  (Deliverable 2 of the framework `BaseComWellTyped` reduction).
  ════════════════════════════════════════════════════════════════════════════

  WHAT THIS ADDS.  `FormalRV.SQIRPort.wellTyped_QFTinv` (IQFTRecursiveArbitrary) only types the
  inverse-QFT layer `QFTinv m` on its OWN `m`-wire register (`dim = m`).  The measured-QPE
  skeleton, however, applies `QFTinv m` on the FULL ambient register `m + anc ≥ m` (the QPE
  precision block sits inside a wider data+ancilla register).  This file lifts the well-typedness
  to any `dim ≥ n`:

      `QFTinv_well_typed {dim} (n) (h : n ≤ dim) (hd : 0 < dim)
          : UCom.WellTyped dim (BaseUCom.QFTinv n)`.

  METHOD (mirrors the QFTinv branch of `QpeStageWellTyped.qpeStageUCom_well_typed`, generalized
  from the fixed `m + (n+anc)` register to any `dim ≥ n`):
    • `QFTinv_well_typed_of_layer_well_typed` peels `QFTinv n = real_QFTinv_layer n`;
    • splitting `dim = n + k` (`Nat.exists_eq_add_of_le h`), the polymorphic-lift bridge
      `real_QFTinv_layer_map_id_bridge n k n` rewrites the dim-`(n+k)` layer as `map_qubits id`
      of the dim-`n` layer;
    • the tiny `UCom.WellTyped` dim-monotonicity `wellTyped_map_qubits_id` (re-proved locally to
      avoid importing the heavy `GidneyInPlace` orbit stack) lifts the dim-`n` layer
      well-typedness (`wellTyped_QFTinv`, needing `0 < n`) to dim `n + k`.
    • The `n = 0` corner (`QFTinv 0 = SKIP = ID 0`, well-typed via `0 < dim`) is handled directly.

  Kernel-clean: no `sorry`, no `native_decide`, axioms ⊆ {propext, Classical.choice, Quot.sound}
  (enforced by `#verify_clean`).
-/
import FormalRV.QPE.QPE
import FormalRV.QFT.IQFTRecursiveArbitrary
import FormalRV.Shor.MainAlgorithm.QuantumAndContinuedFractions.QuantumPrimitives
import FormalRV.Verifier

namespace FormalRV.Shor.QFTinvWellTyped

open FormalRV.Framework
open FormalRV.Framework.BaseUCom

/-! ## §1. `map_qubits id` dim-rebase for `UCom.WellTyped`.

    Relabelling every qubit by the identity preserves the gate indices, so a circuit well-typed on
    `dim` qubits is well-typed on any `dim' ≥ dim` after the (structure-preserving) `map_qubits id`
    lift.  This is the `UCom.WellTyped` monotonicity the framework lacks (a fixed `c : BaseUCom dim`
    cannot retype to `BaseUCom dim'`, so the lift must go through `map_qubits id`).  Re-proved here
    (a copy of `QpeStageWellTyped.wellTyped_map_qubits_id`) to keep this file off the heavy
    `GidneyInPlace` orbit-state import path. -/
theorem wellTyped_map_qubits_id {dim dim' : Nat} (hle : dim ≤ dim')
    (c : FormalRV.Framework.BaseUCom dim) :
    UCom.WellTyped dim c → UCom.WellTyped dim' (FormalRV.SQIRPort.map_qubits id c) := by
  induction c with
  | seq c1 c2 ih1 ih2 =>
    intro h; cases h with | seq h1 h2 => exact UCom.WellTyped.seq (ih1 h1) (ih2 h2)
  | app1 u n =>
    intro h; cases h with | app1 hn => exact UCom.WellTyped.app1 (Nat.lt_of_lt_of_le hn hle)
  | app2 u a b =>
    intro h
    cases h with
    | app2 ha hb hab =>
      exact UCom.WellTyped.app2 (Nat.lt_of_lt_of_le ha hle) (Nat.lt_of_lt_of_le hb hle) hab
  | app3 u a b c =>
    intro h
    cases h with
    | app3 ha hb hc hab hbc hac =>
      exact UCom.WellTyped.app3 (Nat.lt_of_lt_of_le ha hle) (Nat.lt_of_lt_of_le hb hle)
        (Nat.lt_of_lt_of_le hc hle) hab hbc hac

/-! ## §2. `QFTinv n` is well-typed on any register `dim ≥ n`. -/

/-- **★ (Deliverable 2) The inverse-QFT layer `QFTinv n` is well-typed on any register `dim ≥ n`.**
    For `n = 0`, `QFTinv 0 = real_QFTinv_layer 0 = SKIP = ID 0`, well-typed from `0 < dim`.  For
    `0 < n`: peel `QFTinv = real_QFTinv_layer` (`QFTinv_well_typed_of_layer_well_typed`), split
    `dim = n + k`, rewrite via the polymorphic-lift bridge `real_QFTinv_layer_map_id_bridge`, and lift
    the dim-`n` layer well-typedness (`wellTyped_QFTinv`) through `wellTyped_map_qubits_id`. -/
theorem QFTinv_well_typed {dim : Nat} (n : Nat) (h : n ≤ dim) (hd : 0 < dim) :
    UCom.WellTyped dim (BaseUCom.QFTinv n : BaseUCom dim) := by
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · -- `QFTinv 0 = SKIP ; SKIP` (`= (ID 0) ; (ID 0)`); each `ID 0` is well-typed via `0 < dim`.
    subst hn0
    rw [BaseUCom.QFTinv_zero_unfold]
    exact UCom.WellTyped.seq (UCom.WellTyped.app1 hd) (UCom.WellTyped.app1 hd)
  · -- `0 < n`: peel the layer, split `dim = n + k`, use the polymorphic-lift bridge + rebase.
    refine BaseUCom.QFTinv_well_typed_of_layer_well_typed n ?_
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
    subst hk
    rw [FormalRV.SQIRPort.real_QFTinv_layer_map_id_bridge n k n]
    exact wellTyped_map_qubits_id (Nat.le_add_right n k)
      (BaseUCom.real_QFTinv_layer n) (FormalRV.SQIRPort.wellTyped_QFTinv n hnpos)

end FormalRV.Shor.QFTinvWellTyped

#verify_clean FormalRV.Shor.QFTinvWellTyped.QFTinv_well_typed
