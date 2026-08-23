/-
  FormalRV.Framework.NDSem — non-deterministic semantics for `Com`.

  Lean translation of `SQIR/SQIR/NDSem.v` (138 LOC of Coq).
  Defines the operational semantics of `Com` (programs with measurement)
  as a relation `nd_eval c ψ ψ'` meaning "starting from state ψ, program c
  can produce state ψ'". The relation is non-deterministic: measurement
  branches.

  ⚠ LANE REAP 2026-08-13.  This module used to carry a full `BaseCom.nd_equiv`
  ALGEBRA — the `nd_equiv` relation plus ~55 `nd_equiv_*` / `nd_*` structural
  and gate-cancellation theorems (lines 55–569 of the old file), a mirror of
  `DensitySem`'s `c_equiv_*` layer.  Every one of them had ZERO consumers
  outside this file (measured by whole-repo grep on each name), so the whole
  block was a rival rail nobody rode.  It is deleted; the original is in
  `.autoresearch/ge2021/salvage/lane-reap/NDSem.lean`.

  What survives is what is actually used: the state-vector vocabulary
  (`StateVec`, `basisState`, `prob_outcome`) — 78 / 42 external sites — and the
  `nd_eval` inductive itself, whose one consumer is
  `FormalRV/QParam/Ex3_MeasUncompute.lean`.  ★ Do NOT re-grow the equivalence
  algebra here: `Core/DensitySem.lean`'s `c_equiv` is the surviving one.
-/
import FormalRV.Core.UnitaryOps
import FormalRV.Core.PadAction

namespace FormalRV.Framework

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

open BaseUCom in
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

end FormalRV.Framework
