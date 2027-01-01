import Mathlib.Data.Matrix.Block
import Mathlib.Basic.Complex.Basic

/-!
# Controlled ladders compose (C2's representative argument)

Design: `docs/design/QEC_TO_SYS_PASSES.md` §4.2a.  OCaml:
`compiler/lib/qec_to_sys/templates/sysc_templates.ml` (`check_dispatch`, `check_merge`).

A merge round measures a logical Pauli `P` through a check qubit: `H`, a ladder of controlled
Paulis onto the data, and a measurement.  C2 checks each representative's ladder gate by gate
and simulates the round at one instance.  The statements here carry that to every instance:

* `ctrl_list_prod` — a ladder of controlled gates from one control is the control of their
  product, so the ladders of several factors (on distinct or on the same block) are the
  control of the product Pauli;
* `ctrl_neg` — a negative row is its positive ladder followed by `Z` on the control;
* `ctrl_conj` — controlling a conjugate is conjugating by the data-only unitary on both
  branches.  With `W` a data Clifford taking one Pauli to another, the round's other gates act
  on the check and helper qubits only and commute with it, so a round verified for one
  non-identity Hermitian Pauli is verified for every one that commutes with the checks.

A controlled gate acts on `control ⊕ data` basis states: `fromBlocks 1 0 0 U`.
-/

set_option autoImplicit false

namespace FormalRV.Compile.SysPasses.Ladder

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Controlled-`U`: the identity when the control is 0, `U` when it is 1. -/
def ctrl (U : Matrix n n ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ := fromBlocks 1 0 0 U

/-- A data operator applied on both branches of the control. -/
def both (W : Matrix n n ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ := fromBlocks W 0 0 W

/-- `Z` on the control. -/
def zc : Matrix (n ⊕ n) (n ⊕ n) ℂ := fromBlocks 1 0 0 (-1)

theorem ctrl_mul (U V : Matrix n n ℂ) : ctrl U * ctrl V = ctrl (U * V) := by
  simp [ctrl, fromBlocks_multiply]

omit [Fintype n] in
theorem ctrl_one : ctrl (1 : Matrix n n ℂ) = 1 := by
  simp [ctrl, fromBlocks_one]

/-- A ladder of controlled gates from one control is the controlled product. -/
theorem ctrl_list_prod (Us : List (Matrix n n ℂ)) : (Us.map ctrl).prod = ctrl Us.prod := by
  induction Us with
  | nil => simp [ctrl_one]
  | cons U Us ih => simp [List.prod_cons, ih, ctrl_mul]

/-- A negative row: controlled `-U` is controlled `U` followed by `Z` on the control. -/
theorem ctrl_neg (U : Matrix n n ℂ) : ctrl (-U) = zc * ctrl U := by
  simp [ctrl, zc, fromBlocks_multiply]

/-- Controlling a conjugate is conjugating the control by the data operator on both branches. -/
theorem ctrl_conj (U W Winv : Matrix n n ℂ) (h : Winv * W = 1) :
    ctrl (Winv * U * W) = both Winv * ctrl U * both W := by
  simp [ctrl, both, fromBlocks_multiply, h, Matrix.mul_assoc]

/-! ### The check round measures its row

A check round prepares the check qubit in `|0⟩` (a request), applies `H`, the ladder `ctrl P`,
and reads the check in the `X` basis, which is `H` followed by a `Z` readout.  With
`hc = √2 · H` on the control, the round is `½ · hc * ctrl P * hc`.  Its column for the control
in `|0⟩` is the pair of branches `(proj false P, proj true P)`: outcome `0` applies `(1 + P)/2`
to the data and outcome `1` applies `(1 − P)/2`.  For a Hermitian involution `P` (every declared
row, with its sign), these are complementary orthogonal Hermitian projectors, so the round is
the projective measurement of `P`.  C2 checks that each emitted ladder is `ctrl P` for the
declared row `P` (gate by gate, and by the lemmas above for representatives and products). -/

/-- `√2 · H` on the control. -/
def hc : Matrix (n ⊕ n) (n ⊕ n) ℂ := fromBlocks 1 1 1 (-1)

theorem hc_sq : (hc : Matrix (n ⊕ n) (n ⊕ n) ℂ) * hc = (2 : ℂ) • 1 := by
  simp only [hc, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_smul]
  congr 1 <;> ext i j <;> simp [Matrix.add_apply, Matrix.one_apply] <;> split_ifs <;> norm_num

theorem round_blocks (P : Matrix n n ℂ) :
    hc * ctrl P * hc = fromBlocks (1 + P) (1 - P) (1 - P) (1 + P) := by
  simp only [hc, ctrl, fromBlocks_multiply]
  congr 1 <;> ext i j <;> simp [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply] <;> ring

/-- The branch of outcome `s` (`false` = 0, `true` = 1) of measuring `P`. -/
noncomputable def proj (s : Bool) (P : Matrix n n ℂ) : Matrix n n ℂ :=
  (1 / 2 : ℂ) • (if s then 1 - P else 1 + P)

/-- The normalized round: its control-`|0⟩` column is the pair of outcome branches. -/
theorem round_measures (P : Matrix n n ℂ) :
    (1 / 2 : ℂ) • (hc * ctrl P * hc) =
      fromBlocks (proj false P) (proj true P) (proj true P) (proj false P) := by
  rw [round_blocks]; simp [proj, fromBlocks_smul]

theorem proj_idem (P : Matrix n n ℂ) (h : P * P = 1) (s : Bool) :
    proj s P * proj s P = proj s P := by
  cases s <;> simp only [proj, Bool.false_eq_true, ite_false, ite_true, smul_mul_smul_comm,
    add_mul, mul_add, sub_mul, mul_sub, h, one_mul, mul_one] <;>
    ext i j <;> simp [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply] <;> ring

theorem proj_orth (P : Matrix n n ℂ) (h : P * P = 1) :
    proj false P * proj true P = 0 := by
  simp only [proj, Bool.false_eq_true, ite_false, ite_true, smul_mul_smul_comm, add_mul, mul_sub,
    h, one_mul, mul_one]
  ext i j; simp [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply]; ring

omit [Fintype n] in
theorem proj_sum (P : Matrix n n ℂ) : proj false P + proj true P = 1 := by
  ext i j; simp [proj, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply]; ring

omit [Fintype n] in
theorem proj_herm (P : Matrix n n ℂ) (h : Pᴴ = P) (s : Bool) : (proj s P)ᴴ = proj s P := by
  cases s <;> simp [proj, conjTranspose_smul, conjTranspose_sub, conjTranspose_add, h]

end FormalRV.Compile.SysPasses.Ladder
