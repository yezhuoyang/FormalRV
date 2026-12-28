import FormalRV.Core.UnitaryOps
import FormalRV.Core.PadAction

/-!
# Non-deterministic semantics for `Com` and state-vector vocabulary

This module is a Lean translation of `SQIR/SQIR/NDSem.v`. It defines the pure-state vocabulary
`StateVec`, `basisState`, `zeroState` and `prob_outcome` (the probability `|ψ k 0|²` of a
computational-basis outcome), and the operational semantics `nd_eval c ψ ψ'` of programs with
measurement: from input `ψ`, program `c` can output `ψ'`, branching non-deterministically on `meas`.
The equivalence algebra for `Com` is `c_equiv` in `Core/DensitySem.lean`.
-/

namespace FormalRV.Core

/-- A `dim`-qubit pure state vector: a `2^dim`-dimensional complex column. -/
abbrev StateVec (dim : Nat) := Matrix (Fin (2^dim)) (Fin 1) ℂ

/-- The k-th computational basis state |k⟩ for `k : Fin (2^dim)`. -/
noncomputable def basisState {dim : Nat} (k : Fin (2^dim)) : StateVec dim :=
  fun i _ => if i = k then 1 else 0

/-- Probability of observing computational-basis outcome `k` when measuring
    state `ψ`: `|⟨k | ψ⟩|² = |ψ k 0|²`. -/
noncomputable def prob_outcome {dim : Nat} (ψ : StateVec dim) (k : Fin (2^dim)) : ℝ :=
  Complex.normSq (ψ k 0)

/-- The "all zeros" basis state |0...0⟩. -/
noncomputable def zeroState (dim : Nat) : StateVec dim :=
  basisState ⟨0, Nat.two_pow_pos dim⟩

open FormalRV.Core.BaseUCom in
/-- Operational semantics for `Com` (with measurement).
    `nd_eval c ψ ψ'` ↔ "from input ψ, program c can output ψ'".
    Non-deterministic on `meas` branches. -/
inductive nd_eval {dim : Nat} : BaseCom dim → StateVec dim → StateVec dim → Prop
  | cskip {ψ : StateVec dim} : nd_eval Com.cskip ψ ψ
  | embedU (u : BaseUCom dim) (ψ : StateVec dim) :
      nd_eval (Com.embedU u) ψ (uc_eval u * ψ)
  | meas_t {n : Nat} {c₁ c₂ : BaseCom dim} {ψ ψ'' : StateVec dim} :
      nd_eval c₁ (BaseUCom.proj n dim true * ψ) ψ'' →
      nd_eval (Com.meas n c₁ c₂) ψ ψ''
  | meas_f {n : Nat} {c₁ c₂ : BaseCom dim} {ψ ψ'' : StateVec dim} :
      nd_eval c₂ (BaseUCom.proj n dim false * ψ) ψ'' →
      nd_eval (Com.meas n c₁ c₂) ψ ψ''
  | useq {c₁ c₂ : BaseCom dim} {ψ ψ' ψ'' : StateVec dim} :
      nd_eval c₁ ψ ψ' → nd_eval c₂ ψ' ψ'' →
      nd_eval (Com.useq c₁ c₂) ψ ψ''

end FormalRV.Core
