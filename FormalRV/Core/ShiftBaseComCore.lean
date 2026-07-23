/-
  FormalRV.Core.ShiftBaseComCore — the GENERIC wire-shift circuit combinators `shiftUCom`
  and `shiftCom`, relocated to the Core layer so cross-paper resource infrastructure does not
  live in the Shor-specific layer.
  ════════════════════════════════════════════════════════════════════════════════════════════

  This module holds ONLY the syntactic combinator DEFINITIONS (pure circuit-IR relabelling):

  • `shiftUCom (m) {dim} : BaseUCom dim → BaseUCom (m + dim)` — relabel every wire `q → m + q`
    of a unitary circuit (and re-type it at the enlarged width `m + dim`).
  • `shiftCom  (m) {dim} : BaseCom dim → BaseCom (m + dim)` — relabel every wire of a general
    (measured) density program by `+m`.

  The namespace is KEPT as `FormalRV.Shor.ShiftBaseCom` so the fully-qualified names
  `ShiftBaseCom.shiftUCom` / `ShiftBaseCom.shiftCom` are UNCHANGED for every downstream consumer;
  `FormalRV.Shor.ShiftBaseCom` re-exports these by importing this module.

  The SEMANTIC transport lemmas (`uc_eval_shiftUCom`, `c_eval_shiftCom_kron`,
  `c_eval_shiftCom_outer`, …) stay in `FormalRV.Shor.ShiftBaseCom`; the WELL-TYPEDNESS transport
  (`wellTyped_shiftUCom`, `baseComWellTyped_shiftCom`) lives in the shared Resource layer
  (`FormalRV.Resource.ShiftWellTyped`).

  No `sorry`, no `native_decide`, no axioms beyond the prelude.
-/
import FormalRV.Core.QuantumLib
import FormalRV.Core.DensitySem

namespace FormalRV.Shor.ShiftBaseCom

open FormalRV.Framework

/-! ## The shifted `UCom` (unitary circuit) -/

/-- Relabel every wire of a unitary circuit by `+m` (and re-type it at `m + dim` wires). -/
def shiftUCom (m : Nat) {dim : Nat} : Framework.BaseUCom dim → Framework.BaseUCom (m + dim)
  | UCom.seq c₁ c₂    => UCom.seq (shiftUCom m c₁) (shiftUCom m c₂)
  | UCom.app1 u q     => UCom.app1 u (m + q)
  | UCom.app2 u a b   => UCom.app2 u (m + a) (m + b)
  | UCom.app3 u a b c => UCom.app3 u (m + a) (m + b) (m + c)

/-! ## The shifted `Com` (general/measured density program) -/

/-- Relabel every wire of a general (measured) program by `+m`. -/
def shiftCom (m : Nat) {dim : Nat} : Framework.BaseCom dim → Framework.BaseCom (m + dim)
  | Com.cskip          => Com.cskip
  | Com.embedU u       => Com.embedU (shiftUCom m u)
  | Com.useq c₁ c₂     => Com.useq (shiftCom m c₁) (shiftCom m c₂)
  | Com.meas q c₁ c₂   => Com.meas (m + q) (shiftCom m c₁) (shiftCom m c₂)

end FormalRV.Shor.ShiftBaseCom
