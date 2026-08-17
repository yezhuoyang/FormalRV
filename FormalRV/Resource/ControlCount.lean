/-
  FormalRV.Resource.ControlCount
  ──────────────────────────────
  Gate-count laws for the `BaseUCom` control compiler
  (`BaseUCom.control`, Core/UnitaryOps.lean:991), stated on the canonical
  independent counters of `Resource/UComCount.lean` (`oneQCountU` /
  `cnotCountU` / `gateCountU` — honest structural tree-walks that never
  inspect angles).

  PER-ARM COSTS (each a `rfl` — forced by the syntax tree):
    • R-arm    `controlled_R q t θ φ λ` : 4 one-qubit gates + 2 CNOT
               (the 4 one-qubit gates include the control-wire phase
                `Rz ((φ+λ)/2) q`; on a diagonal body the emitted `R (θ/2) φ 0`
                arm degenerates to the identity rotation `R 0 0 0`, which is
                still counted — it is a real `app1` node).
    • CNOT-arm `CCX q a b`             : 9 one-qubit gates + 6 CNOT
               (the shipped 15-gate H/T/T†/CNOT Toffoli tree).

  COMPILER-LEVEL LAWS (structural induction; `app3` arm vacuous since
  `BaseUnitary 3` is uninhabited):
      oneQCountU (control q u) = 4·oneQCountU u + 9·cnotCountU u
      cnotCountU (control q u) = 2·oneQCountU u + 6·cnotCountU u
      gateCountU (control q u) = 6·oneQCountU u + 15·cnotCountU u

  ANTI-VACUITY: every `BaseUCom` contains at least one gate
  (`gateCountU_pos` — leaves are `app1`/`app2`; `app3` cannot be built), so
  compilation STRICTLY grows the term (`gateCountU_control_gt`) and therefore
  `control q u ≠ u` for EVERY `u` (`control_ne_self`) — the compiler is never
  the identity map, and the compiled term always contains named gates
  (e.g. `cnotCountU_control_H`: a compiled controlled-H contains 2 CNOTs).

  This file (rather than `Core/ControlCompile.lean`) owns the count theorems
  because layering keeps `Core.*` imports inside `Core.*` (R5) while
  `Resource/*` may import `Core.*` (R3) — the counters cannot move down, so
  the theorems move up.
-/
import FormalRV.Core.UnitaryOps
import FormalRV.Resource.UComCount

namespace FormalRV.Resource

open FormalRV.Framework
open FormalRV.Framework.BaseUCom

/-! ## §1. Per-arm counts (forced by the syntax tree; each is `rfl`). -/

@[simp] theorem oneQCountU_controlled_R {dim : Nat} (q t : Nat) (θ φ lam : ℝ) :
    oneQCountU (controlled_R q t θ φ lam : BaseUCom dim) = 4 := rfl

@[simp] theorem cnotCountU_controlled_R {dim : Nat} (q t : Nat) (θ φ lam : ℝ) :
    cnotCountU (controlled_R q t θ φ lam : BaseUCom dim) = 2 := rfl

@[simp] theorem gateCountU_controlled_R {dim : Nat} (q t : Nat) (θ φ lam : ℝ) :
    gateCountU (controlled_R q t θ φ lam : BaseUCom dim) = 6 := rfl

@[simp] theorem oneQCountU_CCX {dim : Nat} (a b c : Nat) :
    oneQCountU (BaseUCom.CCX a b c : BaseUCom dim) = 9 := rfl

@[simp] theorem cnotCountU_CCX {dim : Nat} (a b c : Nat) :
    cnotCountU (BaseUCom.CCX a b c : BaseUCom dim) = 6 := rfl

@[simp] theorem gateCountU_CCX {dim : Nat} (a b c : Nat) :
    gateCountU (BaseUCom.CCX a b c : BaseUCom dim) = 15 := rfl

/-! ## §2. Compiler-level count laws. -/

/-- One-qubit-gate count of the compiled control: each body `R` becomes 4
    one-qubit gates (A, B, C + the control-wire phase), each body CNOT becomes
    the CCX tree's 9. -/
theorem oneQCountU_control {dim : Nat} (q : Nat) (u : BaseUCom dim) :
    oneQCountU (control q u) = 4 * oneQCountU u + 9 * cnotCountU u := by
  induction u with
  | seq a b iha ihb =>
      rw [control_seq]
      simp only [oneQCountU_seq, cnotCountU_seq, iha, ihb]
      ring
  | app1 v n => cases v with | R θ φ lam => rfl
  | app2 v m n => cases v; rfl
  | app3 v _ _ _ => exact (nomatch v)

/-- CNOT count of the compiled control: each body `R` costs 2 CNOTs (the ABC
    sandwich), each body CNOT costs the CCX tree's 6. -/
theorem cnotCountU_control {dim : Nat} (q : Nat) (u : BaseUCom dim) :
    cnotCountU (control q u) = 2 * oneQCountU u + 6 * cnotCountU u := by
  induction u with
  | seq a b iha ihb =>
      rw [control_seq]
      simp only [cnotCountU_seq, oneQCountU_seq, iha, ihb]
      ring
  | app1 v n => cases v with | R θ φ lam => rfl
  | app2 v m n => cases v; rfl
  | app3 v _ _ _ => exact (nomatch v)

/-- Total gate count of the compiled control: 6 per body `R`, 15 per body
    CNOT.  (`+2 CNOT, +≤5 R` per `R`-arm from the task sheet is met with the
    exact values `+2 CNOT, +3 R` net — 4 R emitted replacing the body's 1.) -/
theorem gateCountU_control {dim : Nat} (q : Nat) (u : BaseUCom dim) :
    gateCountU (control q u) = 6 * oneQCountU u + 15 * cnotCountU u := by
  have h := gateCountU_eq_oneQ_add_cnot (control q u)
  rw [h, oneQCountU_control, cnotCountU_control]
  ring

/-! ## §3. Anti-vacuity: compilation strictly grows every term. -/

/-- Every `BaseUCom` contains at least one primitive gate: leaves are
    `app1`/`app2`, and `app3` is unbuildable (`BaseUnitary 3` empty). -/
theorem gateCountU_pos {dim : Nat} (u : BaseUCom dim) : 1 ≤ gateCountU u := by
  induction u with
  | seq a b iha ihb => simp only [gateCountU_seq]; omega
  | app1 _ _ => exact Nat.le_refl 1
  | app2 _ _ _ => exact Nat.le_refl 1
  | app3 v _ _ _ => exact (nomatch v)

/-- Compiling a control STRICTLY grows the gate count. -/
theorem gateCountU_control_gt {dim : Nat} (q : Nat) (u : BaseUCom dim) :
    gateCountU u < gateCountU (control q u) := by
  have h := gateCountU_control q u
  have h1 := gateCountU_pos u
  have h2 := gateCountU_eq_oneQ_add_cnot u
  omega

/-- The compiler is NEVER the identity map: `control q u ≠ u` for every `u`
    (the general form of the anti-vacuity witness in
    `Core/ControlCompile.lean`). -/
theorem control_ne_self {dim : Nat} (q : Nat) (u : BaseUCom dim) :
    control q u ≠ u := by
  intro h
  have hc := congrArg gateCountU h
  rw [gateCountU_control] at hc
  have h1 := gateCountU_pos u
  have h2 := gateCountU_eq_oneQ_add_cnot u
  omega

/-! ## §4. Named-gate content of compiled controls (smoke-level, `rfl`). -/

/-- A compiled controlled-H contains 2 CNOTs — the compiled term carries named
    gates, it is not a repackaged identity. -/
@[simp] theorem cnotCountU_control_H {dim : Nat} (q t : Nat) :
    cnotCountU (control q (BaseUCom.H t) : BaseUCom dim) = 2 := rfl

/-- A compiled controlled-H contains 4 one-qubit gates. -/
@[simp] theorem oneQCountU_control_H {dim : Nat} (q t : Nat) :
    oneQCountU (control q (BaseUCom.H t) : BaseUCom dim) = 4 := rfl

/-- A compiled controlled-CNOT is the 15-gate CCX tree. -/
@[simp] theorem gateCountU_control_CNOT {dim : Nat} (q m n : Nat) :
    gateCountU (control q (BaseUCom.CNOT m n) : BaseUCom dim) = 15 := rfl

end FormalRV.Resource
