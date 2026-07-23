/-
  FormalRV.Resource.ShiftWellTyped — the SHARED well-typedness transport for the generic
  wire-shift combinators `shiftUCom` / `shiftCom`.
  ════════════════════════════════════════════════════════════════════════════════════════════

  These are the REUSABLE, cross-paper framework lemmas the project was missing: shifting every
  wire of a circuit by `+m` preserves well-typedness at the enlarged width.  They depend ONLY on

    • the shift DEFS `shiftUCom` / `shiftCom` (now in `FormalRV.Core.ShiftBaseComCore`, Core-safe),
    • `UCom.WellTyped`         (Core, `FormalRV/Core/QuantumGate.lean`), and
    • `BaseComWellTyped`       (Resource, `FormalRV/Resource/BaseComResourceVector.lean`),

  so they live in the shared Resource layer — NOT the Shor-specific layer — and this module
  imports ONLY Core/Resource modules (R3-clean; the `#verify_clean` gates live in the sibling
  umbrella `FormalRV/Resource.lean`, which is not under `FormalRV/Resource/`).

  No `sorry`, no `native_decide`, no axioms beyond the prelude
  (axioms ⊆ {propext, Classical.choice, Quot.sound}).
-/
import FormalRV.Core.ShiftBaseComCore
import FormalRV.Resource.BaseComResourceVector

namespace FormalRV.Resource

open FormalRV.Framework
open FormalRV.Shor.ShiftBaseCom

/-! ## §1. REUSABLE: `shiftUCom` preserves `UCom.WellTyped`.

    `shiftUCom m` relabels every wire `q → m + q`; each `app*` bound `q < dim` becomes
    `m + q < m + dim` and each distinctness `a ≠ b` becomes `m + a ≠ m + b`, so well-typedness is
    preserved verbatim (structural induction, closing each numeric side by `omega`). -/

/-- **★ REUSABLE — `shiftUCom` preserves `UCom.WellTyped`.**  The `+m`-shifted unitary is
    well-typed at the enlarged width `m + dim` whenever the original is well-typed at `dim`:
    every wire bound `q < dim` lifts to `m + q < m + dim`, every distinctness `a ≠ b` lifts to
    `m + a ≠ m + b`.  (The framework lacked this; it is the unitary half of the shiftCom
    well-typedness.) -/
theorem wellTyped_shiftUCom {dim : Nat} (m : Nat) (u : BaseUCom dim)
    (h : UCom.WellTyped dim u) :
    UCom.WellTyped (m + dim) (FormalRV.Shor.ShiftBaseCom.shiftUCom m u) := by
  induction u with
  | seq c₁ c₂ ih₁ ih₂ =>
      cases h with
      | seq h₁ h₂ =>
          exact UCom.WellTyped.seq (ih₁ h₁) (ih₂ h₂)
  | app1 g q =>
      cases h with
      | app1 hn =>
          exact UCom.WellTyped.app1 (by omega)
  | app2 g a b =>
      cases h with
      | app2 ha hb hab =>
          exact UCom.WellTyped.app2 (by omega) (by omega) (by omega)
  | app3 g a b c =>
      cases h with
      | app3 ha hb hc hab hbc hac =>
          exact UCom.WellTyped.app3 (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega)

/-! ## §2. REUSABLE: `shiftCom` preserves `BaseComWellTyped`.

    `shiftCom m` relabels `embedU u → embedU (shiftUCom m u)` (well-typed by §1), and
    `meas q → meas (m+q)` (its `m+q < m+dim` conjunct from `q < dim`); `useq`/`meas` branches by
    IH.  This is the `shiftCom` well-typedness the framework was missing. -/

/-- **★ REUSABLE — `shiftCom` preserves `BaseComWellTyped`.**  The `+m`-shifted density program is
    well-typed at the enlarged width `m + dim` whenever the original is well-typed at `dim`:
    embedded unitaries lift by `wellTyped_shiftUCom`, and each measured wire `q < dim` lifts to
    `m + q < m + dim`; the `useq`/`meas` continuation branches follow by induction.  (The
    framework's `shiftCom` had no well-typedness transport; this supplies it.) -/
theorem baseComWellTyped_shiftCom {dim : Nat} (m : Nat) (C : BaseCom dim)
    (h : BaseComWellTyped C) :
    BaseComWellTyped (FormalRV.Shor.ShiftBaseCom.shiftCom m C) := by
  induction C with
  | cskip => trivial
  | embedU u =>
      exact wellTyped_shiftUCom m u h
  | useq a b iha ihb =>
      exact ⟨iha h.1, ihb h.2⟩
  | meas q a b iha ihb =>
      obtain ⟨hq, ha, hb⟩ := h
      exact ⟨Nat.add_lt_add_left hq m, iha ha, ihb hb⟩

end FormalRV.Resource
