import FormalRV.QPE.ControlledGates
import FormalRV.QFT.IQFTDefinitions
import FormalRV.QFT.IQFTCircuitCorrectness.CountdownDecomposition
import FormalRV.Verifier.ProofGate

/-!
# Commutation and by-target fold structure of `controlled_Rz` ladders

Generic QFT-layer infrastructure (shared, not paper-local): every `controlled_Rz` is DIAGONAL in the
computational basis (it scales each basis vector `f_to_vec f` by `if f q ∧ f t then exp(iλ) else 1`), so any
two of them COMMUTE — with NO wire-disjointness needed.  This gives:

* `controlled_Rz_comm` — two `controlled_Rz` gates commute (the diagonality fact);
* `crz_fold_comm_head` — one `controlled_Rz` commutes past a whole *fold* of `controlled_Rz` (identity-seeded,
  so the empty fold is a true triviality — no false-at-empty hazard);
* `inverse_qft_phase_ladder_uc_eval_fold` — the REAL `inverse_qft_phase_ladder n target` (at the REAL angles
  `-(π / 2^(j-target))`) unfolds to `uc_eval (H target) * (fold of controlled_Rz over j = target+1 … n-1)`.

These are the coherent-side (unitary/matrix) enablers of the by-target → by-control regrouping.  They do NOT
touch the density/measurement model, do NOT cross ladders (they cannot move a `controlled_Rz` past the `H`
gates of other ladders), and make NO distribution/success claim — see the honest gap statement in
`FormalRV/Audit/GidneyEkera2021/SemiClassicalQFT.lean`.
-/

namespace FormalRV.QFT.ControlledRzCommute

open FormalRV.Framework
-- Selective open: bring the SQIRPort *gate* names but NOT `SQIRPort.uc_eval` (the QState→QState function
-- form), so `uc_eval` resolves to the matrix `Framework.uc_eval`.  We also avoid `open BaseUCom` because it
-- would re-introduce `BaseUCom.controlled_Rz` and clash with `SQIRPort.controlled_Rz`.
open FormalRV.SQIRPort (controlled_Rz controlled_Rz_acts_on_basis_correct matrix_eq_of_f_to_vec_action
  inverse_qft_phase_ladder ladder_loop_step ladder_loop_base)

/-- **Two `controlled_Rz` gates commute.**  Both are diagonal in the computational basis, so on every basis
    column `f_to_vec f` each acts as a scalar; scalars in `ℂ` commute.  NO wire-disjointness is required (the
    gates may share the control, share the target, or overlap) — only each gate's own well-definedness
    `q ≠ t`.  This is exactly the QFT-by-control situation (many controls onto one target, or one control onto
    many targets). -/
theorem controlled_Rz_comm {dim : Nat} (qa ta qb tb : Nat) (lama lamb : ℝ)
    (hqa : qa < dim) (hta : ta < dim) (hqta : qa ≠ ta)
    (hqb : qb < dim) (htb : tb < dim) (hqtb : qb ≠ tb) :
    (uc_eval (controlled_Rz qa ta lama : BaseUCom dim) : Square dim)
        * uc_eval (controlled_Rz qb tb lamb : BaseUCom dim)
      = (uc_eval (controlled_Rz qb tb lamb : BaseUCom dim) : Square dim)
        * uc_eval (controlled_Rz qa ta lama : BaseUCom dim) := by
  apply matrix_eq_of_f_to_vec_action
  intro f
  rw [Matrix.mul_assoc, controlled_Rz_acts_on_basis_correct dim qb tb hqb htb hqtb lamb f,
      Matrix.mul_smul, controlled_Rz_acts_on_basis_correct dim qa ta hqa hta hqta lama f,
      Matrix.mul_assoc, controlled_Rz_acts_on_basis_correct dim qa ta hqa hta hqta lama f,
      Matrix.mul_smul, controlled_Rz_acts_on_basis_correct dim qb tb hqb htb hqtb lamb f,
      smul_smul, smul_smul, mul_comm]

/-- **A `controlled_Rz` commutes past a whole fold of `controlled_Rz`.**  The fold is seeded with the identity
    matrix `1` (the empty product), so the base case `g * 1 = 1 * g` is a true triviality — there is no
    false-at-empty hazard.  Proof: append-induction, swapping `g` past the newly-added gate via
    `controlled_Rz_comm` then past the rest via the IH. -/
theorem crz_fold_comm_head {dim : Nat} (g : Nat × Nat × ℝ) (gs : List (Nat × Nat × ℝ))
    (hg : g.1 < dim ∧ g.2.1 < dim ∧ g.1 ≠ g.2.1)
    (hgs : ∀ s ∈ gs, s.1 < dim ∧ s.2.1 < dim ∧ s.1 ≠ s.2.1) :
    (uc_eval (controlled_Rz g.1 g.2.1 g.2.2 : BaseUCom dim) : Square dim)
        * (gs.foldl (fun (M : Square dim) s =>
            uc_eval (controlled_Rz s.1 s.2.1 s.2.2 : BaseUCom dim) * M) 1)
      = (gs.foldl (fun (M : Square dim) s =>
            uc_eval (controlled_Rz s.1 s.2.1 s.2.2 : BaseUCom dim) * M) 1)
        * uc_eval (controlled_Rz g.1 g.2.1 g.2.2 : BaseUCom dim) := by
  induction gs using List.reverseRecOn with
  | nil => simp only [List.foldl_nil, Matrix.mul_one, Matrix.one_mul]
  | append_singleton l x ih =>
    have hx := hgs x (by simp)
    have hl := ih (fun s hs => hgs s (by simp [hs]))
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ← Matrix.mul_assoc,
        controlled_Rz_comm g.1 g.2.1 x.1 x.2.1 g.2.2 x.2.2 hg.1 hg.2.1 hg.2.2 hx.1 hx.2.1 hx.2.2,
        Matrix.mul_assoc, hl, ← Matrix.mul_assoc]

/-- Accumulator law for a left-multiplying fold: seeding with `a` factors out on the right. -/
private theorem foldl_leftmul_acc {dim : Nat} (g : Nat → Square dim) (l : List Nat) (a : Square dim) :
    l.foldl (fun M k => g k * M) a = (l.foldl (fun M k => g k * M) 1) * a := by
  induction l generalizing a with
  | nil => simp only [List.foldl_nil, Matrix.one_mul]
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih (g x * a), ih (g x * 1), Matrix.mul_one, Matrix.mul_assoc]

/-- Internal-`loop` fold form: `loop j` (the `inverse_qft_phase_ladder` inner recursion) equals `H target`
    times the left-multiplying fold of `controlled_Rz k target (-(π/2^(k-target)))` over `k ∈ [j, n)`. -/
theorem inverse_qft_phase_ladder_loop_uc_eval_fold (n target : Nat) :
    ∀ (m j : Nat), n - j = m →
      (uc_eval (inverse_qft_phase_ladder.loop n target j : BaseUCom n) : Square n)
        = uc_eval (BaseUCom.H target : BaseUCom n)
          * ((List.range' j (n - j)).foldl
              (fun (M : Square n) k =>
                uc_eval (controlled_Rz k target (-(Real.pi / (2 ^ (k - target) : ℝ))) : BaseUCom n) * M) 1) := by
  intro m
  induction m with
  | zero =>
    intro j hj
    rw [ladder_loop_base n target j (by omega), hj]
    simp only [List.range'_zero, List.foldl_nil, Matrix.mul_one]
  | succ m ih =>
    intro j hj
    have hjn : j < n := by omega
    have seq_eq : ∀ a b : BaseUCom n,
        (uc_eval (UCom.seq a b) : Square n) = uc_eval b * uc_eval a := fun _ _ => rfl
    rw [ladder_loop_step n target j hjn, seq_eq, ih (j + 1) (by omega),
        show n - j = (n - (j + 1)) + 1 from by omega, List.range'_succ, List.foldl_cons]
    conv_rhs => rw [foldl_leftmul_acc, Matrix.mul_one]
    rw [Matrix.mul_assoc]

/-- **★ (ii) REAL-QFT CONNECTION.**  The REAL coherent `inverse_qft_phase_ladder n target`, at the REAL QFT
    angles `-(π / 2^(j-target))`, unfolds to `uc_eval (H target)` times the (identity-seeded) left-multiplying
    fold of its `controlled_Rz` gates over the controls `j ∈ [target+1, n)`.  This exhibits the ladder as a
    genuine `controlled_Rz` fold on the true object — the coherent side of the by-target grouping.  (It does
    NOT perform the cross-ladder by-control regroup, touch the `H`/swap gates of OTHER ladders, or reach the
    density model — see the honest gap statement in `SemiClassicalQFT.lean`.) -/
theorem inverse_qft_phase_ladder_uc_eval_fold (n target : Nat) :
    (uc_eval (inverse_qft_phase_ladder n target : BaseUCom n) : Square n)
      = uc_eval (BaseUCom.H target : BaseUCom n)
        * ((List.range' (target + 1) (n - (target + 1))).foldl
            (fun (M : Square n) k =>
              uc_eval (controlled_Rz k target (-(Real.pi / (2 ^ (k - target) : ℝ))) : BaseUCom n) * M) 1) := by
  show (uc_eval (inverse_qft_phase_ladder.loop n target (target + 1) : BaseUCom n) : Square n) = _
  exact inverse_qft_phase_ladder_loop_uc_eval_fold n target (n - (target + 1)) (target + 1) rfl

#verify_clean FormalRV.QFT.ControlledRzCommute.controlled_Rz_comm
#verify_clean FormalRV.QFT.ControlledRzCommute.crz_fold_comm_head
#verify_clean FormalRV.QFT.ControlledRzCommute.inverse_qft_phase_ladder_loop_uc_eval_fold
#verify_clean FormalRV.QFT.ControlledRzCommute.inverse_qft_phase_ladder_uc_eval_fold

end FormalRV.QFT.ControlledRzCommute
