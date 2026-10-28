import FormalRV.Core.UnitaryOps
import FormalRV.Core.NDSem
import FormalRV.Core.DensitySem
import FormalRV.Core.QuantumLib

/-!
# The quantum phase estimation circuit

This module defines, polymorphic in the register width and after SQIR's `QPEGeneral.v`, the
inverse-QFT circuit pieces `controlled_Rz`, `inverse_qft_phase_ladder`, `bit_reversal_swaps` and
`real_QFTinv_layer`, with `QFTinv n := real_QFTinv_layer n`; `controlled_powers f n`, which applies
`f i` controlled on qubit `i`; and `QPE k n c`, Hadamards on the measurement register, the
controlled powers, then `QFTinv k`.
The module proves only unfolding, well-typedness and base-case lemmas (`uc_eval_QPE`,
`uc_eval_controlled_powers_succ`, `uc_eval_QFTinv_zero_eq_one`); the matrix correctness of
`real_QFTinv_layer` is `SQIRPort.uc_eval_real_QFTinv_layer_eq_IQFT_matrix`.
-/

namespace FormalRV.Framework

namespace BaseUCom
open BaseUCom

/-! ## Inverse QFT — needed by QPE's measurement basis

    The inverse QFT (QFT†) decodes the phase.  The forward column of Hadamards is
    `npar_H` (`Core/UnitaryOps`). -/

/-! ### Real inverse-QFT circuit pieces (syntactic, polymorphic in dim)

The following four definitions are the syntactic circuit building
blocks for the real recursive inverse-QFT layer
`real_QFTinv_layer n`. They were originally formulated in
`SQIRPort/ControlledGates.lean` and `SQIRPort/PostQFT.lean`; moving
them down into the framework lets `Framework.QPE.QFTinv` directly
point to `real_QFTinv_layer n`, replacing the prior stub
`QFTinv n := invert (QFT n) = invert (npar_H n)` that was
semantically wrong (the stub was just inverted Hadamards, not the
real inverse QFT). All correctness proofs remain in
`SQIRPort/PostQFT.lean`. -/

/-- **Controlled-Rz (controlled-phase) decomposition.** Five-gate
sequence implementing controlled-Rz via Rz, CNOT, Rz, CNOT, Rz. -/
noncomputable def controlled_Rz {dim : Nat} (q t : Nat) (lam : ℝ) : BaseUCom dim :=
  UCom.seq (Rz (lam/2) q)
    (UCom.seq (CNOT q t)
      (UCom.seq (Rz (-(lam/2)) t)
        (UCom.seq (CNOT q t)
          (Rz (lam/2) t))))

/-- **Inverse-QFT phase ladder for one target.** Sequence of
controlled-Rz gates targeting qubit `target` from controls
`target+1, target+2, ..., n-1`, followed by `H target`. -/
noncomputable def inverse_qft_phase_ladder
    {dim : Nat} (n target : Nat) : BaseUCom dim :=
  let rec loop (j : Nat) : BaseUCom dim :=
    if j < n then
      UCom.seq (controlled_Rz j target (-(Real.pi / (2 ^ (j - target) : ℝ))))
               (loop (j + 1))
    else
      H target
  loop (target + 1)

/-- **Bit-reversal SWAP cascade for `n` qubits.** Swaps qubit `i`
with qubit `n-1-i` for `i < n/2`. Required at the end of the
inverse-QFT to undo the QFT's natural reverse-bit ordering. -/
noncomputable def bit_reversal_swaps {dim : Nat} (n : Nat) : BaseUCom dim :=
  let rec loop (i : Nat) : BaseUCom dim :=
    if i + i + 1 < n then
      UCom.seq (SWAP i (n - 1 - i)) (loop (i + 1))
    else
      SKIP
  loop 0

/-- **Recursive layer of the real inverse-QFT for `n` qubits.**
1. Bit-reversal SWAP cascade `bit_reversal_swaps n`.
2. For `target = n-1` down to `0`: `inverse_qft_phase_ladder n target`. -/
noncomputable def real_QFTinv_layer {dim : Nat} (n : Nat) : BaseUCom dim :=
  let rec countdown (k : Nat) : BaseUCom dim :=
    match k with
    | 0 => SKIP
    | k+1 => UCom.seq (inverse_qft_phase_ladder n k) (countdown k)
  UCom.seq (bit_reversal_swaps n) (countdown n)

/-- **Inverse QFT (QFT†)**: the real recursive inverse-QFT layer
`real_QFTinv_layer n`, whose matrix correctness is established by
`FormalRV.SQIRPort.uc_eval_real_QFTinv_layer_eq_IQFT_matrix`. -/
noncomputable def QFTinv {dim : Nat} (n : Nat) : BaseUCom dim :=
  real_QFTinv_layer n

/-! ### No QFT/QFTinv cancellation

`QFTinv n` is the real layer `real_QFTinv_layer n` and no forward QFT circuit is defined here (the
Hadamard column is `npar_H`), so no cancellation theorem is stated. `QFTinv 0` still collapses to
the identity (`uc_eval_QFTinv_zero_eq_one`). -/

/-- `QFTinv 0 = real_QFTinv_layer 0 = bit_reversal_swaps 0 ; SKIP =
    SKIP ; SKIP` (a definitional simplification). Distinct from the
    prior stub which gave `QFTinv 0 = SKIP` directly. Use
    `uc_eval_QFTinv_zero_eq_one` for the matrix-level identity. -/
theorem QFTinv_zero_unfold {dim : Nat} :
    (QFTinv 0 : BaseUCom dim) = UCom.seq SKIP SKIP := by
  show real_QFTinv_layer 0 = UCom.seq SKIP SKIP
  unfold real_QFTinv_layer real_QFTinv_layer.countdown
  show UCom.seq (bit_reversal_swaps 0 : BaseUCom dim) SKIP = UCom.seq SKIP SKIP
  congr 1
  unfold bit_reversal_swaps bit_reversal_swaps.loop
  rfl

/-- Matrix form of QFTinv's zero base case: `uc_eval (QFTinv 0) = 1`
    when `0 < dim`. The new `real_QFTinv_layer 0` is `SKIP ; SKIP`,
    whose `uc_eval` is `1 * 1 = 1`. -/
theorem uc_eval_QFTinv_zero_eq_one {dim : Nat} (h : 0 < dim) :
    uc_eval (QFTinv 0 : BaseUCom dim) = (1 : Square dim) := by
  rw [QFTinv_zero_unfold]
  show uc_eval (SKIP : BaseUCom dim) * uc_eval (SKIP : BaseUCom dim) = 1
  show uc_eval (ID 0 : BaseUCom dim) * uc_eval (ID 0 : BaseUCom dim) = 1
  rw [uc_eval_ID_eq_one h, Matrix.one_mul]

/-- The inverse QFT is WellTyped on `dim` qubits when `n ≤ dim` (so
    all gates fit) and `0 < dim` (so the SKIP base cases are valid).
    Proven via well-typedness of `real_QFTinv_layer`, which is
    established in `FormalRV.SQIRPort.PostQFT.lean` as
    `wellTyped_real_QFTinv_layer`. To avoid an import cycle, this
    theorem's proof is parameterized: the calling site supplies
    well-typedness of the inner layer (typically via the SQIRPort
    theorem). -/
theorem QFTinv_well_typed_of_layer_well_typed {dim : Nat} (n : Nat)
    (h_layer_wt : UCom.WellTyped dim (real_QFTinv_layer n : BaseUCom dim)) :
    UCom.WellTyped dim (QFTinv n : BaseUCom dim) := by
  show UCom.WellTyped dim (real_QFTinv_layer n : BaseUCom dim)
  exact h_layer_wt

/-! ## Controlled powers — `controlled_powers f n m` applies `f i` controlled
    on qubit `i` for i = 0..n-1.

    For QPE: `f i = U^(2^i)` controlled on qubit i, applied to a
    target register starting at qubit n. -/

/-- Apply `f i` controlled on qubit `i` for i in [0, n). -/
noncomputable def controlled_powers {dim : Nat} (f : Nat → BaseUCom dim) (n : Nat) : BaseUCom dim :=
  npar n (fun i => control i (f i))

/-- `controlled_powers f 0 = SKIP` — empty controlled-powers chain is no-op. -/
@[simp] theorem controlled_powers_zero {dim : Nat} (f : Nat → BaseUCom dim) :
    controlled_powers f 0 = (SKIP : BaseUCom dim) := rfl

/-- `controlled_powers f (n+1) = controlled_powers f n ; control n (f n)` —
    appending one more controlled-power at the end. -/
@[simp] theorem controlled_powers_succ {dim : Nat} (f : Nat → BaseUCom dim) (n : Nat) :
    controlled_powers f (n + 1)
      = UCom.seq (controlled_powers f n) (control n (f n)) := rfl

/-- Matrix form of controlled_powers' zero base case: equals SKIP. -/
theorem uc_eval_controlled_powers_zero {dim : Nat} (f : Nat → BaseUCom dim) :
    uc_eval (controlled_powers f 0) = uc_eval (SKIP : BaseUCom dim) := rfl

/-- Well-typed matrix form for the empty controlled-powers chain:
    `uc_eval (controlled_powers f 0) = 1` when 0 < dim. -/
theorem uc_eval_controlled_powers_zero_eq_one {dim : Nat}
    (f : Nat → BaseUCom dim) (hd : 0 < dim) :
    uc_eval (controlled_powers f 0) = (1 : Square dim) := by
  rw [uc_eval_controlled_powers_zero]
  exact uc_eval_ID_eq_one hd

/-- Matrix form of controlled_powers' succ unfold: appending `control n (f n)`
    left-multiplies by its uc_eval. -/
theorem uc_eval_controlled_powers_succ {dim : Nat} (f : Nat → BaseUCom dim) (n : Nat) :
    uc_eval (controlled_powers f (n + 1))
      = uc_eval (control n (f n)) * uc_eval (controlled_powers f n) := rfl

/-! ## QPE circuit (SQIR/examples/QPEGeneral.v line ~100)

    Matches SQIR signature: `QPE k n c : base_ucom (k + n)`.
    - k : measurement register size
    - n : data register size
    - c : unitary acting on the data register (n qubits)

    Steps:
    1. Apply Hadamards to the k measurement qubits
    2. Apply controlled powers of c (c controlled on qubit i, repeated 2^i times)
    3. Apply inverse QFT to measurement register -/

/-- The QPE circuit on k+n qubits (matches SQIR `QPE k n c`).
    The first k qubits are the measurement register, the next n are the
    data register where c acts. -/
noncomputable def QPE (k n : Nat) (c : Nat → BaseUCom (k + n)) : BaseUCom (k + n) :=
  let prep := npar_H k
  let phase := controlled_powers c k
  let measBasis := QFTinv k
  UCom.seq prep (UCom.seq phase measBasis)

/-- Definitional unfolding of QPE: exposes the 3-piece composition. -/
theorem QPE_def_unfold {k n : Nat} (c : Nat → BaseUCom (k + n)) :
    QPE k n c
      = UCom.seq (npar_H k) (UCom.seq (controlled_powers c k) (QFTinv k)) :=
  rfl

/-- Matrix form of QPE: the right-to-left chain
    `uc_eval (QFTinv k) * uc_eval (controlled_powers c k) * uc_eval (npar_H k)`. -/
theorem uc_eval_QPE {k n : Nat} (c : Nat → BaseUCom (k + n)) :
    uc_eval (QPE k n c)
      = uc_eval (QFTinv k) * uc_eval (controlled_powers c k) * uc_eval (npar_H k) :=
  rfl

/-! ## QPE correctness

    For any U with eigenstate |ψ⟩ (eigenvalue e^(2πi·θ)), measuring the QPE output gives k such
    that k/2^n ≈ θ with probability at least 4/π² — SQIR's `QPE_semantics_full`
    (`SQIR/examples/shor/QPEGeneral.v`).  The verified QPE peak bound is
    `FormalRV.SQIRPort.QPE_MMI_correct` (`FormalRV/Shor/PostQFT/PostQFTCompletion.lean`). -/

end BaseUCom
end FormalRV.Framework
