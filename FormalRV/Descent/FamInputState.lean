/-
  FormalRV.Descent.FamInputState
  ──────────────────────────────
  **RESIDUAL (b3) OF `PPMSuccessFam` §7: THE INPUT.  DISCHARGED, PARAMETRICALLY.**

  ## §0 What this file does, and what it does NOT do

  `PPMSuccessFam.famSuccessProb_ge_kappa` quantifies over an ARBITRARY `ψ : Fin (2 ^ famWidth …) → ℂ`
  and carries two obligations about it:

  * `hψ : nrm2 ψ = 1` — the unit-norm hypothesis of the Born quotient;
  * (inside the bridge's own proof obligation) the CLEAN-ANCILLA hypothesis
    `∀ q, realWidth k bits ≤ q → (y : Nat).testBit q = false`, which is what
    `PPMSuccessFam.applyMat_famOracleGate` and
    `PPMSuccessFam.uc_eval_famOracleGate_eq_controlled_powers` need per column.

  This file exhibits ONE state — `famInitState` — that satisfies BOTH, at every parameter tuple with
  `1 ≤ bits`, and it is not an arbitrary convenient vector: it is the repo's own SQIR Shor input
  `SQIRPort.Shor_initial_state (k+1) bits (sqir_modmult_rev_anc bits)` padded with the `ctrlAnc`
  control-ancilla block in the all-zero state (§3, `famInitAt_block`, gives the tensor form).

  **What is DISCHARGED.**  `hψ` — as a THEOREM, `nrm2_famInitState`, with the single hypothesis
  `1 ≤ bits` (which the multiplier's own preconditions already carry).  §6 restates the two capstones
  with `hψ` GONE.  Also non-vacuity: `famInitState_ne_zero`.

  **What is NOT discharged, and is not touched here.**  `FamPhaseMarginalBridge` itself.  Fixing the
  input does not make the bridge true; it removes one of the four things the bridge's statement was
  free in.  Residuals (b1b) — the width/frame transport — and (b4) — `bitRevResidual` — remain exactly
  as `PPMSuccessFam` §7 states them.  ⚠ `#verify_clean` cannot see vacuity: §6's conclusions are
  conditional on `FamPhaseMarginalBridge` at THIS state, which is not proved anywhere.

  **⚠ THE ENDIANNESS CAVEAT, STATED RATHER THAN HIDDEN — AND EXHIBITED IN §7.**  `applyMat` reads
  wire `q` as bit `q` of the index (`BasisAction.lean:232`, LSB-first), while `f_to_vec` /
  `funbool_to_nat` put wire `0` in the MOST significant position (`QuantumLib.lean:34,298`,
  MSB-first).  The consumer of the clean-ancilla condition is `applyMat`, so THAT is the frame in
  which this file works: the ctrlAnc ancilla WIRES `[realWidth, famWidth)` are the HIGH index bits,
  and `famInitState` is supported on indices with those bits `0`.

  What is therefore claimed, precisely: `famInitState`'s low block IS
  `SQIRPort.Shor_initial_state (k+1) bits (sqir_modmult_rev_anc bits)`, entry for entry, **at
  matching numerical indices**.  Whether that numerical identification is the physically right one —
  i.e. whether the Descent layer's LSB-first reading of the low block agrees with SQIR's MSB-first
  one — is residuals (b1b)/(b4), and it is **NOT** settled here.  §7's guards make the gap concrete:
  the SQIR support index is `2 ^ sqir_modmult_rev_anc bits`, which the Descent frame reads as "a
  multiplier-ancilla wire is set" and the SQIR frame reads as "the last DATA wire is set".  Fixing
  the input does not align the frames.  No theorem below mentions `revPerm`.

  No `sorry`, no `axiom`, no `native_decide`, no `admit`, and no `by decide` in any theorem.
-/
import FormalRV.Descent.PPMSuccessFam
import FormalRV.Descent.WholeProgram
import FormalRV.Verifier.ProofGate

set_option maxHeartbeats 1600000

namespace FormalRV.Descent.FamInputState

open FormalRV.Framework
open FormalRV.PauliRotation
open FormalRV.BQAlgo
open FormalRV.Descent
open FormalRV.Descent.PPMBorn (nrm2)
open FormalRV.Descent.PPMSuccessFam

/-! ## §1. THE SQIR INPUT STATE, READ AT THE REAL (PRE-`ctrlAnc`) REGISTER WIDTH.

`RealOracleInstance.realWidth k bits` IS `(k+1) + (bits + sqir_modmult_rev_anc bits)` — the width at
which `SQIRPort.Shor_initial_state (k+1) bits (sqir_modmult_rev_anc bits)` lives.  `realWidth_eq` is
`rfl`, so §1 introduces no new object: it only reads the repo's own state as a `Fin _ → ℂ` (the shape
the Born layer's `ψ` slot has) instead of as a `QState` (a `Matrix _ (Fin 1) ℂ`). -/

/-- **ANCHOR (`rfl`).**  The real register width is exactly the SQIR input state's dimension
exponent — phase register `k+1`, data register `bits`, multiplier ancillas
`sqir_modmult_rev_anc bits`. -/
theorem realWidth_eq (k bits : Nat) :
    FormalRV.Descent.RealOracleInstance.realWidth k bits
      = (k + 1) + (bits + FormalRV.BQAlgo.sqir_modmult_rev_anc bits) := rfl

/-- The repo's SQIR Shor input state `|0…0⟩_{k+1} ⊗ |1⟩_bits ⊗ |0…0⟩_anc`, as a vector on the real
register.  This is `SQIRPort.Shor_initial_state` itself, not a re-derivation. -/
noncomputable def shorInitReal (k bits : Nat) :
    Fin (2 ^ FormalRV.Descent.RealOracleInstance.realWidth k bits) → ℂ :=
  fun i => FormalRV.SQIRPort.Shor_initial_state (k + 1) bits
    (FormalRV.BQAlgo.sqir_modmult_rev_anc bits) i 0

/-- **ANCHOR (`rfl`).**  `shorInitReal` is the SQIR object, entry for entry. -/
theorem shorInitReal_eq (k bits : Nat)
    (i : Fin (2 ^ FormalRV.Descent.RealOracleInstance.realWidth k bits)) :
    shorInitReal k bits i
      = FormalRV.SQIRPort.Shor_initial_state (k + 1) bits
          (FormalRV.BQAlgo.sqir_modmult_rev_anc bits) i 0 := rfl

/-! ### §1.1 The SQIR input state has mass EXACTLY one when the data register is non-degenerate.

`WholeProgram.sum_normSq_Shor_initial_state_le_one` proves `≤ 1` at every `(m, n, anc)`; the `≤` is
forced by the `n = 0` degeneracy it documents (`basis_vector (2^0) 1` is the ZERO vector).  The Born
quotient needs `= 1`, so the degenerate branch has to be excluded — `1 ≤ n` does it, and `1 ≤ bits`
is already a hypothesis of every theorem in `PPMSuccessFam` §4 onwards. -/

/-- **★ THE SQIR INPUT STATE IS A UNIT VECTOR** as soon as the data register has at least one wire.
Same three reused ingredients as `WholeProgram.sum_normSq_Shor_initial_state_le_one`
(`sum_normSq_QState_cast`, `kron_vec_normSq_sum`, `Pure_State_Vector_kron_zeros`), with the
`basis_vector` factor discharged by `Pure_State_Vector_basis_vector` instead of bounded. -/
theorem sum_normSq_Shor_initial_state_eq_one (m n anc : Nat) (hn : 1 ≤ n) :
    (∑ i : Fin (2 ^ (m + (n + anc))),
        Complex.normSq (FormalRV.SQIRPort.Shor_initial_state m n anc i 0)) = 1 := by
  have h1 : 1 < 2 ^ n := by
    have h2 : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    simp only [pow_one] at h2
    omega
  unfold FormalRV.SQIRPort.Shor_initial_state
  rw [FormalRV.Descent.WholeProgram.sum_normSq_QState_cast,
    FormalRV.Framework.kron_vec_normSq_sum, FormalRV.Framework.kron_vec_normSq_sum,
    FormalRV.Framework.Pure_State_Vector_kron_zeros m,
    FormalRV.Framework.Pure_State_Vector_kron_zeros anc, one_mul, mul_one]
  exact FormalRV.Framework.Pure_State_Vector_basis_vector (2 ^ n) 1 h1

/-- The same fact at the real Shor register, in the `nrm2` spelling the Born layer uses. -/
theorem nrm2_shorInitReal (k bits : Nat) (hbits : 1 ≤ bits) :
    nrm2 (shorInitReal k bits) = 1 :=
  sum_normSq_Shor_initial_state_eq_one (k + 1) bits
    (FormalRV.BQAlgo.sqir_modmult_rev_anc bits) hbits

/-! ## §2. THE PAD, AND THE PADDED STATE.

`famWidth k bits N a ainv` is `realWidth k bits` PLUS the block of control ancillas `ctrlAnc`
allocates (`PPMSuccessFam.realWidth_le_famWidth`).  Under `applyMat`'s wire↔bit convention (wire `q`
is bit `q` of the index) that block occupies the HIGH index bits, so "the ancilla block is clean"
is literally "the index is below `2 ^ realWidth`". -/

/-- The size of the `ctrlAnc` control-ancilla block the family cascade adds.

⚠ **RESOURCE WARNING** (inherited from `PPMSuccessFam` §4): `ctrlAnc` allocates one fresh ancilla per
Toffoli and never reuses them, so this pad is wildly pessimistic — one wire would do.  No resource
number may be read off it. -/
def ancPad (k bits N a ainv : Nat) : Nat :=
  famWidth k bits N a ainv - FormalRV.Descent.RealOracleInstance.realWidth k bits

theorem realWidth_add_ancPad (k bits N a ainv : Nat) :
    FormalRV.Descent.RealOracleInstance.realWidth k bits + ancPad k bits N a ainv
      = famWidth k bits N a ainv := by
  have := realWidth_le_famWidth k bits N a ainv
  simp only [ancPad]
  omega

/-- The padded amplitude at a RAW index: the SQIR input's amplitude on the low block, and `0` on
every index whose ancilla bits are dirty. -/
noncomputable def famInitAt (k bits : Nat) (v : Nat) : ℂ :=
  if h : v < 2 ^ FormalRV.Descent.RealOracleInstance.realWidth k bits
  then shorInitReal k bits ⟨v, h⟩ else 0

/-- **★★★ THE PADDED SHOR INPUT STATE** at the family program's own register width: the SQIR input
state on the real wires, tensored with the `ctrlAnc` control-ancilla block in `|0…0⟩`. -/
noncomputable def famInitState (k bits N a ainv : Nat) :
    Fin (2 ^ famWidth k bits N a ainv) → ℂ :=
  fun y => famInitAt k bits (y : Nat)

theorem famInitAt_of_lt (k bits v : Nat)
    (h : v < 2 ^ FormalRV.Descent.RealOracleInstance.realWidth k bits) :
    famInitAt k bits v = shorInitReal k bits ⟨v, h⟩ := dif_pos h

theorem famInitAt_of_ge (k bits v : Nat)
    (h : ¬ v < 2 ^ FormalRV.Descent.RealOracleInstance.realWidth k bits) :
    famInitAt k bits v = 0 := dif_neg h

/-- **ANCHOR (`rfl`).**  The padded state's entry at index `y` is the raw-index amplitude. -/
theorem famInitState_apply (k bits N a ainv : Nat) (y : Fin (2 ^ famWidth k bits N a ainv)) :
    famInitState k bits N a ainv y = famInitAt k bits (y : Nat) := rfl

/-! ## §3. THE TENSOR FORM — "padded with clean ancillas" is a theorem, not a name.

`kron_zeros d` is `basis_vector (2^d) 0` (`QuantumLib.lean:84`), whose amplitude at index `j` is
`if j = 0 then 1 else 0`.  §3 proves the padded state factors exactly that way across the block
split `index = j · 2^realWidth + i`: the ancilla block carries `kron_zeros`' amplitude and the low
block carries the SQIR state's.  No `Fin` cast is needed because the statement is at raw indices. -/

/-- `kron_zeros`' amplitude, unfolded (`rfl`). -/
theorem kron_zeros_apply (d : Nat) (j : Fin (2 ^ d)) :
    FormalRV.Framework.kron_zeros d j 0 = if (j : Nat) = 0 then 1 else 0 := rfl

/-- **★★★ THE PADDED STATE IS A TENSOR PRODUCT.**  At the composite index
`j · 2^realWidth + i` (ancilla block `j`, real register `i`), the amplitude is
`kron_zeros`' amplitude at `j` times the SQIR input's amplitude at `i`.  So `famInitState` really is
"the SQIR initial state ⊗ clean ctrlAnc ancillas", with the ancilla block on the HIGH index bits —
the placement `applyMat`'s wire↔bit convention forces. -/
theorem famInitAt_block (k bits j i : Nat)
    (hi : i < 2 ^ FormalRV.Descent.RealOracleInstance.realWidth k bits) :
    famInitAt k bits (j * 2 ^ FormalRV.Descent.RealOracleInstance.realWidth k bits + i)
      = (if j = 0 then (1 : ℂ) else 0) * shorInitReal k bits ⟨i, hi⟩ := by
  by_cases hj : j = 0
  · subst hj
    rw [if_pos rfl, one_mul, Nat.zero_mul, Nat.zero_add, famInitAt_of_lt k bits i hi]
  · rw [if_neg hj, zero_mul, famInitAt_of_ge]
    have h1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj
    have : 2 ^ FormalRV.Descent.RealOracleInstance.realWidth k bits
        ≤ j * 2 ^ FormalRV.Descent.RealOracleInstance.realWidth k bits :=
      Nat.le_mul_of_pos_left _ h1
    omega

/-! ## §4. ★★★★ THE TWO HYPOTHESES.

§4.1 is the clean-ancilla condition in the exact shape `PPMSuccessFam.applyMat_famOracleGate` and
`uc_eval_famOracleGate_eq_controlled_powers` consume; §4.2 is the unit-norm condition
`famSuccessProb_ge_kappa` carries. -/

/-! ### §4.1 The clean-ancilla condition. -/

/-- Off the low block the padded state vanishes — the support statement. -/
theorem famInitState_eq_zero_of_dirty (k bits N a ainv : Nat)
    (y : Fin (2 ^ famWidth k bits N a ainv)) (q : Nat)
    (hq : FormalRV.Descent.RealOracleInstance.realWidth k bits ≤ q)
    (hbit : (y : Nat).testBit q = true) :
    famInitState k bits N a ainv y = 0 := by
  rw [famInitState_apply, famInitAt_of_ge]
  intro hlt
  have hle : (2 : Nat) ^ FormalRV.Descent.RealOracleInstance.realWidth k bits ≤ 2 ^ q :=
    Nat.pow_le_pow_right (by norm_num) hq
  rw [Nat.testBit_lt_two_pow (by omega : (y : Nat) < 2 ^ q)] at hbit
  exact Bool.noConfusion hbit

/-- **★★★★ THE CLEAN-ANCILLA HYPOTHESIS, IN THE FORM CONSUMERS USE.**

Every index at which the padded state is non-zero has all its `ctrlAnc` ancilla bits `0`.  This is
verbatim the hypothesis `hy` of `PPMSuccessFam.applyMat_famOracleGate` and, after `beta`, the
hypothesis `hf` of `PPMSuccessFam.uc_eval_famOracleGate_eq_controlled_powers` and
`applyNat_famOracleGate`.

⚠ Read `PPMSuccessFam`'s HARD LIMIT: this is a statement about a SECTOR, and no theorem removes it —
on a dirty control ancilla `ctrlAnc`'s uncompute leaves the ancilla flipped, so `ctrlAnc` ↔ `control`
is an equality of vectors on a sector and never a matrix identity.  What §4.1 does is supply a state
that LIES in the sector; it does not enlarge the sector. -/
theorem famInitState_clean (k bits N a ainv : Nat)
    (y : Fin (2 ^ famWidth k bits N a ainv)) (hy : famInitState k bits N a ainv y ≠ 0) :
    ∀ q, FormalRV.Descent.RealOracleInstance.realWidth k bits ≤ q →
      (y : Nat).testBit q = false := by
  intro q hq
  by_cases hbit : (y : Nat).testBit q
  · exact absurd (famInitState_eq_zero_of_dirty k bits N a ainv y q hq hbit) hy
  · exact Bool.not_eq_true _ |>.mp hbit

/-- The same fact stated on the index instead of on the support: the padded state lives on the low
block. -/
theorem famInitState_support_lt (k bits N a ainv : Nat)
    (y : Fin (2 ^ famWidth k bits N a ainv)) (hy : famInitState k bits N a ainv y ≠ 0) :
    (y : Nat) < 2 ^ FormalRV.Descent.RealOracleInstance.realWidth k bits := by
  by_contra h
  exact hy (by rw [famInitState_apply, famInitAt_of_ge k bits _ h])

/-! ### §4.2 The unit-norm condition. -/

/-- **★★★★★ THE PADDED SHOR INPUT STATE IS A UNIT VECTOR** — `hψ` of
`PPMSuccessFam.famSuccessProb_ge_kappa` and `famOracle_ppmSuccess_at_15`, DISCHARGED, parametrically
in `(k, bits, N, a, ainv)`, on the single hypothesis `1 ≤ bits` that the multiplier's own
preconditions already carry.

The pad contributes nothing: the padded state's mass is the SQIR state's mass, because the ancilla
block is in a basis state. -/
theorem nrm2_famInitState (k bits N a ainv : Nat) (hbits : 1 ≤ bits) :
    nrm2 (famInitState k bits N a ainv) = 1 := by
  have hle : (2 : Nat) ^ FormalRV.Descent.RealOracleInstance.realWidth k bits
      ≤ 2 ^ famWidth k bits N a ainv :=
    Nat.pow_le_pow_right (by norm_num) (realWidth_le_famWidth k bits N a ainv)
  have hsub : Finset.range (2 ^ FormalRV.Descent.RealOracleInstance.realWidth k bits)
      ⊆ Finset.range (2 ^ famWidth k bits N a ainv) :=
    fun x hx => Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hx) hle)
  calc nrm2 (famInitState k bits N a ainv)
      = ∑ v ∈ Finset.range (2 ^ famWidth k bits N a ainv),
          Complex.normSq (famInitAt k bits v) :=
        Fin.sum_univ_eq_sum_range (fun v => Complex.normSq (famInitAt k bits v)) _
    _ = ∑ v ∈ Finset.range (2 ^ FormalRV.Descent.RealOracleInstance.realWidth k bits),
          Complex.normSq (famInitAt k bits v) :=
        (Finset.sum_subset hsub (fun x _ hx => by
          rw [famInitAt_of_ge k bits x (by simpa only [Finset.mem_range] using hx)]
          simp)).symm
    _ = ∑ i : Fin (2 ^ FormalRV.Descent.RealOracleInstance.realWidth k bits),
          Complex.normSq (famInitAt k bits (i : Nat)) :=
        (Fin.sum_univ_eq_sum_range (fun v => Complex.normSq (famInitAt k bits v)) _).symm
    _ = ∑ i : Fin (2 ^ FormalRV.Descent.RealOracleInstance.realWidth k bits),
          Complex.normSq (shorInitReal k bits i) :=
        Finset.sum_congr rfl (fun i _ => by
          rw [famInitAt_of_lt k bits (i : Nat) i.isLt])
    _ = 1 := nrm2_shorInitReal k bits hbits

/-! ## §5. NON-VACUITY — with a CONCRETE support index, not just an existence argument. -/

/-- The multiplier's ancilla block is a strict sub-block of the real register, so `2 ^ anc` is a
legal index of it. -/
theorem two_pow_anc_lt_realWidth (k bits : Nat) :
    2 ^ FormalRV.BQAlgo.sqir_modmult_rev_anc bits
      < 2 ^ FormalRV.Descent.RealOracleInstance.realWidth k bits :=
  Nat.pow_lt_pow_right (by norm_num)
    (by show FormalRV.BQAlgo.sqir_modmult_rev_anc bits
          < (k + 1) + (bits + FormalRV.BQAlgo.sqir_modmult_rev_anc bits)
        omega)

theorem two_pow_anc_lt_famWidth (k bits N a ainv : Nat) :
    2 ^ FormalRV.BQAlgo.sqir_modmult_rev_anc bits < 2 ^ famWidth k bits N a ainv :=
  lt_of_lt_of_le (two_pow_anc_lt_realWidth k bits)
    (Nat.pow_le_pow_right (by norm_num) (realWidth_le_famWidth k bits N a ainv))

/-- **★★★ THE SQIR INPUT STATE'S SUPPORT INDEX, COMPUTED.**  `Shor_initial_state`'s single non-zero
entry sits at index `2 ^ sqir_modmult_rev_anc bits`, with amplitude `1`.

This is a LAYOUT fact, and it is the one that makes the frame residual concrete: the index
`2 ^ anc` is `kron_vec`'s MSB-first encoding of `|0…0⟩_{k+1} ⊗ |1⟩_bits ⊗ |0…0⟩_anc` (phase register
in the high bits, the data register's `1` just above the ancilla block).  Under the Descent layer's
LSB-first reading (`applyMat`) the SAME index says "wire `sqir_modmult_rev_anc bits` is set", which
is a MULTIPLIER-ANCILLA wire.  §7's guards exhibit that discrepancy numerically; it is residual
(b1b)/(b4) and is not closed here. -/
theorem shorInitReal_at_data_one (k bits : Nat) (hbits : 1 ≤ bits) :
    shorInitReal k bits
        ⟨2 ^ FormalRV.BQAlgo.sqir_modmult_rev_anc bits, two_pow_anc_lt_realWidth k bits⟩ = 1 := by
  have h2 : 1 < 2 ^ bits := by
    have h3 := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hbits
    simp only [pow_one] at h3
    omega
  simp only [shorInitReal, FormalRV.SQIRPort.Shor_initial_state, FormalRV.SQIRPort.QState.cast,
    FormalRV.Framework.kron_vec_apply, FormalRV.Framework.kron_vec_high,
    FormalRV.Framework.kron_vec_low, FormalRV.Framework.kron_zeros,
    FormalRV.Framework.basis_vector_apply, Fin.cast]
  have e1 : 2 ^ FormalRV.BQAlgo.sqir_modmult_rev_anc bits
      / 2 ^ FormalRV.BQAlgo.sqir_modmult_rev_anc bits / 2 ^ bits = 0 := by
    rw [Nat.div_self (Nat.two_pow_pos _)]; exact Nat.div_eq_of_lt h2
  have e2 : 2 ^ FormalRV.BQAlgo.sqir_modmult_rev_anc bits
      / 2 ^ FormalRV.BQAlgo.sqir_modmult_rev_anc bits % 2 ^ bits = 1 := by
    rw [Nat.div_self (Nat.two_pow_pos _)]; exact Nat.mod_eq_of_lt h2
  have e3 : 2 ^ FormalRV.BQAlgo.sqir_modmult_rev_anc bits
      % 2 ^ FormalRV.BQAlgo.sqir_modmult_rev_anc bits = 0 := Nat.mod_self _
  simp only [e1, e2, e3]
  norm_num

/-- **★★★ THE PADDED STATE'S CONCRETE SUPPORT INDEX.**  Amplitude `1` at index
`2 ^ sqir_modmult_rev_anc bits`, which lies in the low (clean-ancilla) block.  So §4.1's hypothesis
`hy` is satisfiable at an explicit index, not merely non-vacuously. -/
theorem famInitState_at_data_one (k bits N a ainv : Nat) (hbits : 1 ≤ bits) :
    famInitState k bits N a ainv
        ⟨2 ^ FormalRV.BQAlgo.sqir_modmult_rev_anc bits,
         two_pow_anc_lt_famWidth k bits N a ainv⟩ = 1 := by
  rw [famInitState_apply,
    famInitAt_of_lt k bits _ (two_pow_anc_lt_realWidth k bits),
    shorInitReal_at_data_one k bits hbits]

/-- **★★ THE PADDED STATE IS NOT THE ZERO VECTOR**, so §6's specialisations are not vacuous.
Immediate from §4.2: a zero vector has mass `0`, not `1`. -/
theorem famInitState_ne_zero (k bits N a ainv : Nat) (hbits : 1 ≤ bits) :
    famInitState k bits N a ainv ≠ 0 := by
  intro h
  have h1 : nrm2 (famInitState k bits N a ainv) = 1 := nrm2_famInitState k bits N a ainv hbits
  rw [h] at h1
  simp only [nrm2, Pi.zero_apply, map_zero, Finset.sum_const_zero] at h1
  exact absurd h1 (by norm_num)

/-- …and the support is genuinely non-empty, CONSTRUCTIVELY: an explicit index of the low block
carries amplitude `1`.  This is what makes §4.1's hypothesis `hy` satisfiable rather than empty. -/
theorem exists_clean_support (k bits N a ainv : Nat) (hbits : 1 ≤ bits) :
    ∃ y : Fin (2 ^ famWidth k bits N a ainv), famInitState k bits N a ainv y ≠ 0
      ∧ (y : Nat) < 2 ^ FormalRV.Descent.RealOracleInstance.realWidth k bits :=
  ⟨⟨2 ^ FormalRV.BQAlgo.sqir_modmult_rev_anc bits, two_pow_anc_lt_famWidth k bits N a ainv⟩,
   by rw [famInitState_at_data_one k bits N a ainv hbits]; exact one_ne_zero,
   two_pow_anc_lt_realWidth k bits⟩

/-! ## §6. WHAT THE DISCHARGE BUYS — the two capstones with `hψ` REMOVED.

Nothing else changes.  `FamPhaseMarginalBridge` is still a hypothesis, and it is still the ONLY
questionable one; (b1b) and (b4) of `PPMSuccessFam` §7 are still open.  ⚠ `#verify_clean` cannot see
vacuity: if the bridge is false at this state, §6 is a vacuous implication. -/

/-- **★★★★★ THE FAMILY PROGRAM'S SUCCESS BOUND, AT THE PADDED SHOR INPUT STATE.**

`PPMSuccessFam.famSuccessProb_ge_kappa` with the input SPECIALISED to the padded SQIR Shor state and
its unit-norm obligation DISCHARGED (§4.2).  The remaining hypotheses are exactly `hbridge` and the
three number-theoretic side conditions the relaxed setting needs.  `hψ` is gone.

⚠ `hbridge` is still an ASSUMPTION, and specialising the input does not weaken it: its residual
content is now (b1b) — the width/frame transport — and (b4) — `bitRevResidual`.  (b1a) is a theorem
in `PPMSuccessFam` §3–§4.2, (b2)'s H-layer identity is a theorem in `PPMBridgeResiduals`, and (b3) is
this file; but the bridge as a WHOLE is proved nowhere, so this conclusion is conditional and could
be vacuous.

⚠⚠ **FRAME DEFECT (audit 2026-07-29) — the name `_on_shor_input` overpromises.**  `famInitState` is
built from the repo's genuine `Shor_initial_state`, but it is the **frame-wrong representative** for
composing with `FamWidthTransport`.  That file's RHS applies the narrow SQIR stage to the
`revPerm`-TRANSPORTED narrow block, and at the toy tuple `(k=1, bits=2)` with `realWidth = 21`:

    famInitState support index   = 2 ^ 17 = 131072
    bitReverseVal 21 (2 ^ 17)    = 8
    so the narrow SQIR operator receives a vector supported at 8, NOT at 2 ^ 17.

In the LSB/`applyMat` frame index `8` is "wire 3 set" — the last DATA wire, which is the correct
`|1⟩` — while `2 ^ 17` is "wire 17 set", a MULTIPLIER-ANCILLA wire.  **The composable input is
`famInitState`'s narrow bit-reversal, not `famInitState`.**

Consequence, which the audit drew and this file originally did not: the bridge's LHS at
`famInitState` runs the compiled program on a basis state with a multiplier ancilla set and the data
register at `0`, so there is POSITIVE REASON TO EXPECT
`FamPhaseMarginalBridge k bits N a ainv (famInitState …)` to be **FALSE** — which would make this
theorem and the `N = 15` one below VACUOUS implications.  Neither has been proved false.  The repair
is to define the state as the bit-reversal of this one, or to state the bridge in the MSB frame. -/
theorem famSuccessProb_ge_kappa_on_shor_input (a ainv r N bits k anc : Nat)
    (hbits : 1 ≤ bits) (hN_pos : 0 < N) (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits)
    (hbridge : FamPhaseMarginalBridge k bits N a ainv (famInitState k bits N a ainv))
    (h_basic_r : FormalRV.BQAlgo.BasicSettingRelaxed a r N (k + 1) bits)
    (h_sizing : FormalRV.BQAlgo.VerifiedCircuitSizing N bits)
    (h_inv : a * ainv % N = 1) :
    famSuccessProb a ainv r N bits k anc (famInitState k bits N a ainv)
      ≥ FormalRV.SQIRPort.κ / (Nat.log2 N : ℝ) ^ 4 :=
  famSuccessProb_ge_kappa a ainv r N bits k anc hbits hN_pos hN hN2
    (famInitState k bits N a ainv) (nrm2_famInitState k bits N a ainv hbits) hbridge
    h_basic_r h_sizing h_inv

/-- **★★★★ THE `N = 15` WITNESS, ON THE REAL SHOR INPUT STATE.**  `PPMSuccessFam`'s own witness
(`a = 2, ainv = 8, r = 4, bits = 5, k = 7`, eight controlled powers of the verified multiplier) with
`hψ` discharged.  `hbridge` is the only hypothesis left. -/
theorem famOracle_ppmSuccess_at_15_on_shor_input (anc : Nat)
    (hbridge : FamPhaseMarginalBridge 7 5 15 2 8 (famInitState 7 5 15 2 8)) :
    famSuccessProb 2 8 4 15 5 7 anc (famInitState 7 5 15 2 8)
      ≥ FormalRV.SQIRPort.κ / (Nat.log2 15 : ℝ) ^ 4 :=
  famOracle_ppmSuccess_at_15 anc (famInitState 7 5 15 2 8)
    (nrm2_famInitState 7 5 15 2 8 (by norm_num)) hbridge

/-- **★★★ THE ORACLE STAGE ON THE PADDED INPUT, UNCONDITIONALLY.**

`PPMSuccessFam.applyMat_famOracleGate` is a per-COLUMN identity gated on that column being clean.  On
the padded input state every contributing column IS clean (§4.1), so the gate disappears: the family
oracle's matrix, applied to `famInitState`, is the controlled-powers reference action `ctrlAct` with
NO ancilla hypothesis left in the statement.

This is the form residual (b1b) has to consume, and it is the reason §4.1 is stated as a support
condition rather than as a hypothesis. -/
theorem mulVec_applyMat_famOracleGate_famInitState (k bits N a ainv : Nat)
    (hbits : 1 ≤ bits) (hN_pos : 0 < N) (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits)
    (x : Fin (2 ^ famWidth k bits N a ainv)) :
    (applyMat (famWidth k bits N a ainv) (famOracleGate k bits N a ainv)).mulVec
        (famInitState k bits N a ainv) x
      = ∑ y : Fin (2 ^ famWidth k bits N a ainv),
          (if ∀ p, p < famWidth k bits N a ainv →
                (x : Nat).testBit p
                  = ctrlAct (famBody (k + 1) bits N a ainv) (k + 1)
                      (fun b => (y : Nat).testBit b) p
           then (1 : ℂ) else 0) * famInitState k bits N a ainv y := by
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  by_cases hy : famInitState k bits N a ainv y = 0
  · rw [hy, mul_zero, mul_zero]
  · rw [applyMat_famOracleGate k bits N a ainv hbits hN_pos hN hN2 x y
      (famInitState_clean k bits N a ainv y hy)]

/-- **★★★ (b1a) AT THE PADDED INPUT'S SUPPORT.**  `PPMSuccessFam` §4.2's identity — the compiled
`Gate` and SQIR's `controlled_powers` over the family `shorOracleStage` itself uses — instantiated at
every basis column the padded Shor input actually occupies.  The clean-ancilla hypothesis is supplied
by §4.1 rather than assumed.

⚠ Still a per-column identity on a SECTOR, and still at the width `famWidth`: this composes (b1a)
with (b3), and does NOT touch the width/frame transport (b1b). -/
theorem uc_eval_famOracleGate_eq_controlled_powers_on_support (k bits N a ainv : Nat)
    (hbits : 1 ≤ bits) (hN_pos : 0 < N) (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits)
    (y : Fin (2 ^ famWidth k bits N a ainv)) (hy : famInitState k bits N a ainv y ≠ 0) :
    uc_eval (Gate.toUCom (famWidth k bits N a ainv) (famOracleGate k bits N a ainv))
        * f_to_vec (famWidth k bits N a ainv) (fun b => (y : Nat).testBit b)
      = uc_eval (BaseUCom.controlled_powers (famRefFamily k bits N a ainv) (k + 1))
        * f_to_vec (famWidth k bits N a ainv) (fun b => (y : Nat).testBit b) :=
  uc_eval_famOracleGate_eq_controlled_powers k bits N a ainv hbits hN_pos hN hN2
    (fun b => (y : Nat).testBit b) (famInitState_clean k bits N a ainv y hy)

/-! ## §7. NUMERIC VALIDATION OF THE OBJECT — the index arithmetic, with negative controls.

The amplitudes are `ℂ`, so they are not `#guard`-able; what IS decidable is the block split the whole
file rests on, and that is what is measured here, at `PPMSuccessFam` §9's own toy tuple
`(k = 1, bits = 2, N = 3, a = ainv = 2)`. -/

-- (A) the block split is real: 21 real wires, 128 ctrlAnc ancillas, 149 total
#guard FormalRV.Descent.RealOracleInstance.realWidth 1 2 == 21
#guard famWidth 1 2 3 2 2 == 149
#guard ancPad 1 2 3 2 2 == 128
#guard 0 < ancPad 1 2 3 2 2
#guard FormalRV.Descent.RealOracleInstance.realWidth 1 2 + ancPad 1 2 3 2 2 == famWidth 1 2 3 2 2

-- (B) the SQIR input state's own non-zero index is `2 ^ anc` (phase register 0, data register |1⟩,
-- multiplier ancillas 0, in `kron_vec`'s MSB-first layout), and it lies in the LOW block
#guard FormalRV.BQAlgo.sqir_modmult_rev_anc 2 == 17
#guard (2 ^ 17 : Nat) < 2 ^ FormalRV.Descent.RealOracleInstance.realWidth 1 2

-- (C) §4.1's predicate holds at that index: every ctrlAnc ancilla wire reads 0
#guard (List.range 149).all (fun q =>
  !(decide (FormalRV.Descent.RealOracleInstance.realWidth 1 2 ≤ q))
    || ((2 ^ 17 : Nat).testBit q == false))
-- NEGATIVE CONTROL: the predicate is NOT vacuous — an index with a dirty ancilla bit FAILS it, so
-- (C) is not "true for every index".  `2 ^ 21` is the first index above the low block.
#guard ¬ ((List.range 149).all (fun q =>
  !(decide (FormalRV.Descent.RealOracleInstance.realWidth 1 2 ≤ q))
    || ((2 ^ 21 : Nat).testBit q == false)))
-- …and that dirty index is a genuine member of the family register, not out of range
#guard (2 ^ 21 : Nat) < 2 ^ famWidth 1 2 3 2 2

-- (D) the low-block test discriminates: the clean index is in, the dirty one is out
#guard (2 ^ 17 : Nat) < 2 ^ FormalRV.Descent.RealOracleInstance.realWidth 1 2
#guard ¬ ((2 ^ 21 : Nat) < 2 ^ FormalRV.Descent.RealOracleInstance.realWidth 1 2)

-- (E) ★★ THE FRAME DISCREPANCY, EXHIBITED — the thing this file does NOT close.
-- `shorInitReal_at_data_one` proves the SQIR support index is `2 ^ 17` at `bits = 2`.  Under
-- `f_to_vec`/`funbool_to_nat`'s MSB-first reading at width 21 that index says "wire 3 is set" —
-- wire 3 is the LAST DATA wire (the data register is `[k+1, k+1+bits) = [2, 4)` at `k = 1`).
#guard FormalRV.Framework.funbool_to_nat 21 (fun q => decide (q = 3)) == 2 ^ 17
-- Under `applyMat`'s LSB-first reading the SAME index says "wire 17 is set" — and wire 17 is a
-- MULTIPLIER-ANCILLA wire (that block is `[4, 21)`), NOT a data wire.
#guard (2 ^ 17 : Nat).testBit 17 == true
#guard (2 ^ 17 : Nat).testBit 3 == false
-- NEGATIVE CONTROL: the two readings are genuinely different maps, not the same one written twice —
-- the MSB-first encoding of "wire 17 set" is `2 ^ 3`, not `2 ^ 17`.
#guard FormalRV.Framework.funbool_to_nat 21 (fun q => decide (q = 17)) == 2 ^ 3
#guard ¬ (FormalRV.Framework.funbool_to_nat 21 (fun q => decide (q = 17)) == 2 ^ 17)
-- Both readings agree that the ctrlAnc ANCILLA block is clean at this index, which is all §4.1
-- claims: the index is below `2 ^ 21`, so no bit at position ≥ 21 is set under either reading.
#guard (2 ^ 17 : Nat) < 2 ^ 21

/-! ## §8. GATES. -/

#verify_clean FormalRV.Descent.FamInputState.realWidth_eq
#verify_clean FormalRV.Descent.FamInputState.shorInitReal_eq
#verify_clean FormalRV.Descent.FamInputState.sum_normSq_Shor_initial_state_eq_one
#verify_clean FormalRV.Descent.FamInputState.nrm2_shorInitReal
#verify_clean FormalRV.Descent.FamInputState.realWidth_add_ancPad
#verify_clean FormalRV.Descent.FamInputState.famInitAt_of_lt
#verify_clean FormalRV.Descent.FamInputState.famInitAt_of_ge
#verify_clean FormalRV.Descent.FamInputState.famInitState_apply
#verify_clean FormalRV.Descent.FamInputState.kron_zeros_apply
#verify_clean FormalRV.Descent.FamInputState.famInitAt_block
#verify_clean FormalRV.Descent.FamInputState.famInitState_eq_zero_of_dirty
#verify_clean FormalRV.Descent.FamInputState.famInitState_clean
#verify_clean FormalRV.Descent.FamInputState.famInitState_support_lt
#verify_clean FormalRV.Descent.FamInputState.nrm2_famInitState
#verify_clean FormalRV.Descent.FamInputState.two_pow_anc_lt_realWidth
#verify_clean FormalRV.Descent.FamInputState.two_pow_anc_lt_famWidth
#verify_clean FormalRV.Descent.FamInputState.shorInitReal_at_data_one
#verify_clean FormalRV.Descent.FamInputState.famInitState_at_data_one
#verify_clean FormalRV.Descent.FamInputState.famInitState_ne_zero
#verify_clean FormalRV.Descent.FamInputState.exists_clean_support
#verify_clean FormalRV.Descent.FamInputState.famSuccessProb_ge_kappa_on_shor_input
#verify_clean FormalRV.Descent.FamInputState.famOracle_ppmSuccess_at_15_on_shor_input
#verify_clean FormalRV.Descent.FamInputState.mulVec_applyMat_famOracleGate_famInitState
#verify_clean FormalRV.Descent.FamInputState.uc_eval_famOracleGate_eq_controlled_powers_on_support

end FormalRV.Descent.FamInputState
