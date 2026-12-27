import FormalRV.Audit.Semantic.Shared.FullState.Core.WordContract

/-!
# Full-state row of the `holdCtrl` leaf: the part that reads no program

The declarations of `FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Arithmetic.HoldCtrl` that read no
program: `x_gate_bits`, `x_gate_set`. Beverland2022, CainXu2026, GidneyEkera2021, Jacinto2026 and Zhou2025 use
them. `FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Arithmetic.HoldCtrl` keeps the rows that read
`GE2021.prog`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## The `holdCtrl` leaf under its full-state row

`Σ z α(z)|setReg(z, ctrl, 1, 0)⟩ ↦ Σ z α(z)|setReg(z, ctrl, 1, 1)⟩`: the leaf's own `X` gate on
the clear control wire. The gate's bit action (`x_gate_bits`, `x_gate_set`) is also the top
level's own `X(ctrl)`. -/

namespace GEFullStatePilot

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang FormalRV.Arithmetic
open FormalRV.QParam (elabAt)
open GEWordContract

/-! ### The gate -/

theorem x_gate_bits (c z q : Nat) :
    Gate.applyNat (Gate.X c) (Nat.testBit z) q = (z ^^^ 2 ^ c).testBit q := by
  show update (Nat.testBit z) c (!Nat.testBit z c) q = _
  rw [testBit_flip]
  by_cases hq : q = c
  · subst hq
    rw [FormalRV.Framework.update_eq, decide_eq_true rfl]
    cases z.testBit q <;> rfl
  · rw [FormalRV.Framework.update_neq _ _ _ _ hq, decide_eq_false (Ne.symm hq), Bool.xor_false]

theorem x_gate_set (c z : Nat) (hz : z.testBit c = false) : z ^^^ 2 ^ c = setRegN z c 1 1 := by
  apply Nat.eq_of_testBit_eq
  intro q
  rw [Nat.testBit_xor, Nat.testBit_two_pow, testBit_setRegN]
  by_cases hq : q = c
  · subst hq; simp [hz]
  · rw [ite_eq_right (by omega)]; simp [Ne.symm hq]

end GEFullStatePilot
