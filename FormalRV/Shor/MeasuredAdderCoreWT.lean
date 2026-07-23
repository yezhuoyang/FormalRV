/-
  FormalRV.Shor.MeasuredAdderCoreWT — STRUCTURAL WELL-TYPEDNESS of the physical measured Gidney
  adder core `gidneyAdderMeasuredPhys`.
  ════════════════════════════════════════════════════════════════════════════════════════════

  This file proves ONE structural fact:

      baseComWellTyped_gidneyAdderMeasuredPhys :
        adder_n_qubits (n + 2) ≤ dim →
          BaseComWellTyped (gidneyAdderMeasuredPhys dim (n + 2))

  This is WELL-TYPEDNESS — every embedded unitary references only wires `< dim` and every `meas`
  node measures a wire `< dim` — a purely structural wire-bounds fact.  It is NOT a semantic /
  coherence theorem (those live in `MeasuredAdderCarryPhys.lean`).  It discharges the last
  hypothesis `hcore` of the Cain/Xu compiled physical resource ledger
  (`Audit.CainXu2026.PhysCoreFieldLedger`), whose obligation is
      `BaseComWellTyped (gidneyAdderMeasuredPhys ((n+1)+cGcPhysAnc w (n+1)) (n+2))`.

  STRUCTURE (bottom-up, mirroring the `_outer` fold recursions of `MeasuredAdderCarryPhys`):
    §1  `baseComWellTyped_measANDNUncompute` — the `H c ; meas c (X t;CZ r t;X t;X c) skip` channel.
    §2  first/interior/last physical reverse steps (CX embedU's + the measANDN channel).
    §3  the propagation-reverse / full-reverse cascades (by induction on the fold).
    §4  ★ `baseComWellTyped_gidneyAdderMeasuredPhys` — the unitary prefix (forward ; final_cx)
        plus the full physical reverse sweep.

  No `sorry`, no `native_decide`, no `axiom`, no non-safe code; no private counter framework.  Only the
  SHARED `BaseComWellTyped` structural predicate (Resource/BaseComResourceVector).  Each headline is
  gated with `#verify_clean` (axioms ⊆ {propext, Classical.choice, Quot.sound}).
-/
import FormalRV.Shor.MeasuredAdderCarryPhys
import FormalRV.Resource.BaseComResourceVector
import FormalRV.Verifier

namespace FormalRV.Shor.MeasuredAdderCarryPhys

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Framework.BaseUCom (H_well_typed X_well_typed CNOT_well_typed)
open FormalRV.BQAlgo
open FormalRV.Resource (BaseComWellTyped)
open FormalRV.Shor.MeasuredANDNUncompute (measANDNUncompute)
open FormalRV.Arithmetic.MeasuredAdder
open FormalRV.Arithmetic.ModularAdder.GidneyModAddRegWellTyped (gidneyAdderMeasured_wellTypedAt)

/-! ## §1. The `measANDNUncompute` channel is well-typed.

    `measANDNUncompute dim r t c = Com.useq (Com.embedU (H c)) (Com.meas c (fixup) Com.cskip)` with
    `fixup = X t ; CZ r t ; X t ; X c`.  `BaseComWellTyped` splits it as:
      • `Com.embedU (H c)`      → `UCom.WellTyped dim (H c)`      (from `hc`);
      • the `meas` node          → `c < dim` ∧ `BaseComWellTyped fixup` ∧ `BaseComWellTyped cskip`.
    Each fixup leaf is `Com.embedU` of an `X`/`CZ` unitary whose wire bounds come from `hr/ht/hc`;
    `cskip` is trivially `True`. -/
theorem baseComWellTyped_measANDNUncompute (dim r t c : Nat)
    (hr : r < dim) (ht : t < dim) (hc : c < dim) (hrt : r ≠ t) :
    BaseComWellTyped (measANDNUncompute dim r t c) := by
  -- CZ r t = H t ; CNOT r t ; H t is well-typed from the three wire bounds (needs r ≠ t).
  have hcz : UCom.WellTyped dim (BaseUCom.CZ r t : BaseUCom dim) :=
    UCom.WellTyped.seq (H_well_typed t ht)
      (UCom.WellTyped.seq (CNOT_well_typed r t hr ht hrt) (H_well_typed t ht))
  refine ⟨H_well_typed c hc, hc, ?_, trivial⟩
  -- the fixup `X t ; CZ r t ; X t ; X c` (each leaf an embedU of a well-typed unitary).
  exact ⟨X_well_typed t ht, hcz, X_well_typed t ht, X_well_typed c hc⟩

/-! ## §2. The three physical reverse-step shapes are well-typed.

    Each shape is a `Com.useq` chain of `Com.embedU (Gate.toUCom dim (Gate.CX …))` leaves followed
    by the `measANDNUncompute` channel (§1).  The CX well-typedness reuses the inline pattern from
    the `_outer` theorems (`Gate.WellTyped`, then `Gate.WellTyped_toUCom`); the wire bounds unfold
    `carry_idx/read_idx/target_idx` and discharge by `omega`. -/

/-- WT of one `Com.embedU (Gate.toUCom dim (Gate.CX a b))` leaf. -/
private theorem baseComWellTyped_embedU_CX (dim a b : Nat)
    (h : Gate.WellTyped dim (Gate.CX a b)) :
    BaseComWellTyped (Com.embedU (Gate.toUCom dim (Gate.CX a b))) :=
  Gate.WellTyped_toUCom dim (Gate.CX a b) h

/-- **First physical reverse step is well-typed.**  Wires: `carry_idx 0 = 2`, `target_idx 1 = 4`,
    `read_idx 1 = 3`, and the channel `read_idx 0 = 0`, `target_idx 0 = 1`, `carry_idx 0 = 2`.
    Max wire = `target_idx 1 = 4`, so `5 ≤ dim` suffices. -/
theorem baseComWellTyped_gidneyMeasFirstReversePhys (dim : Nat) (hdim : 5 ≤ dim) :
    BaseComWellTyped (gidneyMeasFirstReversePhys dim) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact baseComWellTyped_embedU_CX dim _ _
      (by simp only [Gate.WellTyped, carry_idx, target_idx]; refine ⟨?_, ?_, ?_⟩ <;> omega)
  · exact baseComWellTyped_embedU_CX dim _ _
      (by simp only [Gate.WellTyped, carry_idx, read_idx]; refine ⟨?_, ?_, ?_⟩ <;> omega)
  · exact baseComWellTyped_measANDNUncompute dim (read_idx 0) (target_idx 0) (carry_idx 0)
      (by simp only [read_idx]; omega) (by simp only [target_idx]; omega)
      (by simp only [carry_idx]; omega) (by simp only [read_idx, target_idx]; omega)

/-- **Interior physical reverse step is well-typed** (`i ≥ 1`).  Wires: `carry_idx i = 3i+2`,
    `target_idx (i+1) = 3i+4`, `read_idx (i+1) = 3i+3`, `carry_idx (i-1) = 3(i-1)+2`, and the
    channel `read_idx i = 3i`, `target_idx i = 3i+1`, `carry_idx i = 3i+2`.  Max wire =
    `target_idx (i+1) = 3i+4`, so `3*i+5 ≤ dim` suffices. -/
theorem baseComWellTyped_gidneyMeasInteriorReversePhys (dim i : Nat) (hi : 0 < i)
    (hdim : 3 * i + 5 ≤ dim) :
    BaseComWellTyped (gidneyMeasInteriorReversePhys dim i) := by
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · exact baseComWellTyped_embedU_CX dim _ _
      (by simp only [Gate.WellTyped, carry_idx, target_idx]; refine ⟨?_, ?_, ?_⟩ <;> omega)
  · exact baseComWellTyped_embedU_CX dim _ _
      (by simp only [Gate.WellTyped, carry_idx, read_idx]; refine ⟨?_, ?_, ?_⟩ <;> omega)
  · exact baseComWellTyped_embedU_CX dim _ _
      (by simp only [Gate.WellTyped, carry_idx]; refine ⟨?_, ?_, ?_⟩ <;> omega)
  · exact baseComWellTyped_measANDNUncompute dim (read_idx i) (target_idx i) (carry_idx i)
      (by simp only [read_idx]; omega) (by simp only [target_idx]; omega)
      (by simp only [carry_idx]; omega) (by simp only [read_idx, target_idx]; omega)

/-- **Last physical reverse step is well-typed** (`i ≥ 1`).  Wires: the chain CX
    `carry_idx (i-1)`, `carry_idx i = 3i+2`, and the channel `read_idx i = 3i`,
    `target_idx i = 3i+1`, `carry_idx i = 3i+2`.  Max wire = `carry_idx i = 3i+2`, so
    `3*i+3 ≤ dim` suffices. -/
theorem baseComWellTyped_gidneyMeasLastReversePhys (dim i : Nat) (hi : 0 < i)
    (hdim : 3 * i + 3 ≤ dim) :
    BaseComWellTyped (gidneyMeasLastReversePhys dim i) := by
  refine ⟨?_, ?_⟩
  · exact baseComWellTyped_embedU_CX dim _ _
      (by simp only [Gate.WellTyped, carry_idx]; refine ⟨?_, ?_, ?_⟩ <;> omega)
  · exact baseComWellTyped_measANDNUncompute dim (read_idx i) (target_idx i) (carry_idx i)
      (by simp only [read_idx]; omega) (by simp only [target_idx]; omega)
      (by simp only [carry_idx]; omega) (by simp only [read_idx, target_idx]; omega)

/-! ## §3. The reverse cascades are well-typed (induction mirroring the fold recursions). -/

/-- **The propagation-reverse cascade is well-typed.**  Mirrors `gidneyMeasPropReversePhys`:
    identity at 0 (needs `0 < dim`), first step at 1, interior steps folded top-down.
    `3*m+2 ≤ dim` bounds every sub-step (matching `gidneyMeasPropReversePhys_outer`'s `hdim`). -/
theorem baseComWellTyped_gidneyMeasPropReversePhys (dim : Nat) (hdim0 : 0 < dim) :
    ∀ (m : Nat), 3 * m + 2 ≤ dim → BaseComWellTyped (gidneyMeasPropReversePhys dim m)
  | 0, _ => by
      -- `Com.embedU (Gate.toUCom dim Gate.I)` : `UCom.WellTyped dim (Gate.toUCom dim Gate.I)`.
      exact Gate.WellTyped_toUCom dim Gate.I (show Gate.WellTyped dim Gate.I from hdim0)
  | 1, hdim => baseComWellTyped_gidneyMeasFirstReversePhys dim (by omega)
  | m + 2, hdim => by
      -- `Com.useq (interior (m+1)) (prop (m+1))`.
      refine ⟨?_, ?_⟩
      · exact baseComWellTyped_gidneyMeasInteriorReversePhys dim (m + 1) (by omega) (by omega)
      · exact baseComWellTyped_gidneyMeasPropReversePhys dim hdim0 (m + 1) (by omega)

/-- **The full-reverse cascade is well-typed.**  Mirrors `gidneyMeasFullReversePhys`:
    identity at 0 and 1 (needs `0 < dim`), else last step + propagation cascade.
    `3*n ≤ dim` bounds every sub-step (matching `gidneyMeasFullReversePhys_outer`'s `hdim`). -/
theorem baseComWellTyped_gidneyMeasFullReversePhys (dim n : Nat) (hdim0 : 0 < dim)
    (hdim : 3 * n ≤ dim) :
    BaseComWellTyped (gidneyMeasFullReversePhys dim n) := by
  rcases n with _ | (_ | m)
  · exact Gate.WellTyped_toUCom dim Gate.I (show Gate.WellTyped dim Gate.I from hdim0)
  · exact Gate.WellTyped_toUCom dim Gate.I (show Gate.WellTyped dim Gate.I from hdim0)
  · refine ⟨?_, ?_⟩
    · exact baseComWellTyped_gidneyMeasLastReversePhys dim (m + 1) (by omega) (by omega)
    · exact baseComWellTyped_gidneyMeasPropReversePhys dim (by omega) (m + 1) (by omega)

/-! ## §4. ★ THE HEADLINE — the whole physical measured Gidney adder core is well-typed. -/

/-- **★ STRUCTURAL WELL-TYPEDNESS OF THE PHYSICAL MEASURED GIDNEY ADDER CORE ★.**  Every embedded
    unitary of `gidneyAdderMeasuredPhys dim (n+2)` references only wires `< dim`, and every `meas`
    node measures a wire `< dim`, given `adder_n_qubits (n+2) ≤ dim`.  The program splits as
    `Com.useq (Com.embedU (Gate.toUCom dim (forward ; final_cx))) (full reverse sweep)`:
      • the unitary prefix WT is the first component of the measured adder's proven `WellTypedAt`
        (`gidneyAdderMeasured_wellTypedAt`), reused verbatim;
      • the reverse sweep WT is §3 at `n+2` (the bound `3*(n+2) ≤ dim` follows from
        `adder_n_qubits (n+2) = 3*(n+2)+2 ≤ dim`).
    This is the structural obligation `hcore` of `Audit.CainXu2026.PhysCoreFieldLedger`; the
    `dim = (n+1)+cGcPhysAnc w (n+1)` used there discharges `adder_n_qubits (n+2) ≤ dim` ledger-side.
    NOTE: this is well-typedness only, NOT a semantic/coherence claim. -/
theorem baseComWellTyped_gidneyAdderMeasuredPhys (dim n : Nat)
    (hdim : adder_n_qubits (n + 2) ≤ dim) :
    BaseComWellTyped (gidneyAdderMeasuredPhys dim (n + 2)) := by
  have hdim' : 3 * (n + 2) + 2 ≤ dim := hdim
  have hdim0 : 0 < dim := by omega
  refine ⟨?_, ?_⟩
  · -- prefix `Com.embedU (Gate.toUCom dim (forward ; final_cx))` — WT from the measured adder's
    -- proven `WellTypedAt` (first component).
    exact Gate.WellTyped_toUCom dim
      (Gate.seq (gidney_adder_forward_faithful_full (n + 2)) (gidney_final_cx_cascade (n + 2)))
      (gidneyAdderMeasured_wellTypedAt n 0 dim hdim).1
  · -- the full physical reverse sweep at width `n+2`.
    exact baseComWellTyped_gidneyMeasFullReversePhys dim (n + 2) hdim0 (by omega)

end FormalRV.Shor.MeasuredAdderCarryPhys

-- ✅ §1 the `measANDNUncompute` channel is well-typed:
#verify_clean FormalRV.Shor.MeasuredAdderCarryPhys.baseComWellTyped_measANDNUncompute
-- ✅ §2 the three physical reverse-step shapes are well-typed:
#verify_clean FormalRV.Shor.MeasuredAdderCarryPhys.baseComWellTyped_gidneyMeasFirstReversePhys
#verify_clean FormalRV.Shor.MeasuredAdderCarryPhys.baseComWellTyped_gidneyMeasInteriorReversePhys
#verify_clean FormalRV.Shor.MeasuredAdderCarryPhys.baseComWellTyped_gidneyMeasLastReversePhys
-- ✅ §3 the reverse cascades are well-typed:
#verify_clean FormalRV.Shor.MeasuredAdderCarryPhys.baseComWellTyped_gidneyMeasPropReversePhys
#verify_clean FormalRV.Shor.MeasuredAdderCarryPhys.baseComWellTyped_gidneyMeasFullReversePhys
-- ✅ ★ §4 THE HEADLINE — the whole physical measured Gidney adder core is well-typed (discharges
--    the Cain/Xu ledger's `hcore`):
#verify_clean FormalRV.Shor.MeasuredAdderCarryPhys.baseComWellTyped_gidneyAdderMeasuredPhys
