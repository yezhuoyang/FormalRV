import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.NumberTheory.PowModTotient
import Mathlib.Algebra.ContinuedFractions.Computation.Translations
import Mathlib.Data.Rat.Floor
import Mathlib.NumberTheory.DiophantineApproximation.ContinuedFractions
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.ContinuedFractions.Computation.Approximations
import Mathlib.Algebra.ContinuedFractions.Determinant
import Mathlib.Algebra.ContinuedFractions.ContinuantsRecurrence
import Mathlib.Algebra.ContinuedFractions.TerminatedStable
import Mathlib.Data.Int.GCD
import FormalRV.Core.QuantumGate
import FormalRV.Core.QuantumLib
import FormalRV.QPE.QPE
import FormalRV.QPE.QPEAmplitude
import FormalRV.Shor.OrderFinding.Eigenstate
import FormalRV.Shor.OrderFinding.TotientLowerBound

/-!
# Quantum primitives of the SQIR Shor port

This module defines the circuit and state primitives that the SQIR Shor port uses: `BaseUCom`,
`uc_well_typed`, `QState`, `basis_vector`, the unitary action `uc_eval`, the partial-measurement
probability `prob_partial_meas`, the qubit relabelling `map_qubits`, and the variable-multiplier
phase estimations `QPE_var` and `QPE_var_lsb` (with the reverse index `revIndex`).
-/

namespace FormalRV.SQIRPort

/-! ## §1. QuantumLib primitives -/

/-- A base unitary circuit on `n` qubits (Coq: `base_ucom n` from SQIR.UnitaryOps).
Realized as `FormalRV.Framework.BaseUCom`. -/
def BaseUCom (n : Nat) : Type := FormalRV.Framework.BaseUCom n

/-- Well-typedness predicate for unitary circuits (Coq: `uc_well_typed`).
Realized as `FormalRV.Framework.UCom.WellTyped`. -/
def uc_well_typed {n : Nat} (c : BaseUCom n) : Prop :=
  FormalRV.Framework.UCom.WellTyped n c

/-- A pure quantum state on a `dim`-dimensional Hilbert space.
Realized as a column vector (Matrix (Fin dim) (Fin 1) ℂ). -/
abbrev QState (dim : Nat) : Type := Matrix (Fin dim) (Fin 1) ℂ

/-- Computational basis vector `|k⟩` on a `dim`-dimensional space
(Coq: `QuantumLib.basis_vector dim k`).
Realized as `FormalRV.Framework.basis_vector`. -/
def basis_vector (dim k : Nat) : QState dim :=
  FormalRV.Framework.basis_vector dim k

/-- Unitary action: turn a `BaseUCom n` into a state transformation
(Coq: `uc_eval c`).
Realized as matrix-vector multiplication using
`FormalRV.Framework.uc_eval` (which returns the unitary matrix). -/
noncomputable def uc_eval {n : Nat} (c : BaseUCom n) (ψ : QState (2^n)) :
    QState (2^n) :=
  let U : Matrix (Fin (2^n)) (Fin (2^n)) ℂ := FormalRV.Framework.uc_eval c
  let v : Matrix (Fin (2^n)) (Fin 1) ℂ := ψ
  U * v

/-- Partial-measurement probability: probability of observing the
"first register" outcome `ψ : QState m_dim` when the joint state is
`φ : QState full_dim` (Coq: `prob_partial_meas`).

An operational Born's-rule definition. For
`m_dim ∣ full_dim` (the physically meaningful regime), let `k :=
full_dim / m_dim` (the size of the unmeasured second register). Then
`prob_partial_meas ψ φ = ∑_{y : Fin k} |⟨ψ ⊗ |y⟩ | φ⟩|²`, where the
inner product collapses to `∑_{x : Fin m_dim} conj(ψ_x) · φ_{x·k+y}`
(the `|y⟩` factor of the tensored bra selects index `y` on the second
register). For `¬ (m_dim ∣ full_dim)` (no meaningful tensor split), the
probability is `0`.

Indexing convention matches `Framework.QuantumLib.kron_vec`: the
first-register index occupies the high bits (`i = x · k + y`). -/
noncomputable def prob_partial_meas {m_dim full_dim : Nat}
    (ψ : QState m_dim) (φ : QState full_dim) : ℝ :=
  if h : m_dim ∣ full_dim then
    let k := full_dim / m_dim
    ∑ y : Fin k, Complex.normSq (
      ∑ x : Fin m_dim,
        starRingEnd ℂ (ψ x 0) *
        φ (Fin.cast (Nat.mul_div_cancel' h) ⟨x.val * k + y.val, by
          have hx : x.val < m_dim := x.isLt
          have hy : y.val < k := y.isLt
          calc x.val * k + y.val
              < x.val * k + k := by omega
            _ = (x.val + 1) * k := by ring
            _ ≤ m_dim * k := Nat.mul_le_mul_right k hx⟩) 0)
  else 0

/-- Shift qubit indices in a `UCom` AST. Purely structural: the `dim`
parameter is just a type-level annotation, and the gate constructors
themselves are not constrained by it, so we may freely change the
output dim. Used below to lift `f i : BaseUCom anc` (acting on the
data register) to `BaseUCom (m + anc)` (acting on positions [m, m+anc)
of the combined precision+data register) for `QPE_var`. -/
def map_qubits {U : Nat → Type} {dim dim' : Nat} (g : Nat → Nat) :
    FormalRV.Framework.UCom U dim → FormalRV.Framework.UCom U dim'
  | FormalRV.Framework.UCom.seq c₁ c₂ =>
      FormalRV.Framework.UCom.seq (map_qubits g c₁) (map_qubits g c₂)
  | FormalRV.Framework.UCom.app1 u n =>
      FormalRV.Framework.UCom.app1 u (g n)
  | FormalRV.Framework.UCom.app2 u m n =>
      FormalRV.Framework.UCom.app2 u (g m) (g n)
  | FormalRV.Framework.UCom.app3 u m n p =>
      FormalRV.Framework.UCom.app3 u (g m) (g n) (g p)

/-- Variable-multiplier quantum phase estimation
(Coq: `SQIR.QPEGeneral.QPE_var m anc f`).  Returns a unitary on
`m + anc` qubits given a family of `anc`-qubit unitaries indexed by
the precision register.

Realized via
the existing `Framework.QPE.QPE` (which takes a family on the
combined register) by shift-lifting each `f i : BaseUCom anc` to
`BaseUCom (m + anc)` with qubit indices remapped `q ↦ m + q`. This
places the data-register action at positions `[m, m + anc)` of the
combined register, matching SQIR's
`QPE_var = npar_H m ; controlled_powers (map_qubits (·+m) ∘ f) m ; QFTinv m`. -/
noncomputable def QPE_var (m anc : Nat) (f : Nat → BaseUCom anc) :
    BaseUCom (m + anc) :=
  FormalRV.Framework.BaseUCom.QPE m anc
    (fun i => map_qubits (fun q => m + q) (f i))

/-- **Reverse index** `revIndex m j := m - 1 - j`. Used by `QPE_var_lsb`
to pre-reverse the oracle family so the underlying MSB-first QPE
machinery sees the original LSB-first family in reversed order.

It lives here so that `Shor_final_state` can be defined in terms of
`QPE_var_lsb` without an import cycle. -/
def revIndex (m j : Nat) : Nat := m - 1 - j

/-- `revIndex m j < m` when `j < m`. -/
theorem revIndex_lt (m j : Nat) (hj : j < m) : revIndex m j < m := by
  unfold revIndex; omega

/-- **LSB-compatible variable-multiplier quantum phase estimation.**
Pre-reverses the oracle family so the underlying MSB-first QPE
machinery (built on `qpeEigenvalue m i θ = exp(2π·I · 2^(m-i-1) · θ)`)
sees the original LSB-first family in reversed order. Concretely:
`QPE_var_lsb m anc f := QPE_var m anc (fun j => f (revIndex m j))`.

This is the QPE circuit that Shor's algorithm uses (with LSB-first
oracle family `ModMulImpl a N n anc f`, i.e., `f i = U^{a^{2^i}}`).

It lives here so that `Shor_final_state` can be defined in terms of
it. -/
noncomputable def QPE_var_lsb (m anc : Nat) (f : Nat → BaseUCom anc) :
    BaseUCom (m + anc) :=
  QPE_var m anc (fun j => f (revIndex m j))

end FormalRV.SQIRPort
