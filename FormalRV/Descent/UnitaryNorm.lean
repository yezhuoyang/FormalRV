/-
  FormalRV.Descent.UnitaryNorm — GAP (C1) of the approximate-QFT error chain.
  ════════════════════════════════════════════════════════════════════════════

  `FormalRV.Descent.ApproxError` proves the telescoping bound

      ‖Us.prod − Vs.prod‖ ≤ ∑ᵢ ‖Uᵢ − Vᵢ‖      (`prod_dist_le`)

  under the *hypotheses* `hU : ∀ U ∈ Us, ‖U‖ ≤ 1`, `hV : ∀ V ∈ Vs, ‖V‖ ≤ 1`, and
  `hone : ‖(1 : Matrix …)‖ ≤ 1`.  Those hypotheses are TRUE for circuit semantics — every
  well-typed `BaseUCom` evaluates to a unitary — but nothing in the repo connected the two.
  This file makes them automatic:

    • `norm_one_le_one`        — `‖1‖ ≤ 1` (stated as `≤`, since at the empty index type the
                                 matrix ring is trivial and `‖1‖ = 0`);
    • `norm_le_one_of_unitary` — `Uᴴ U = 1 → ‖U‖ ≤ 1` in the L2 operator norm, via Mathlib's
                                 C*-identity `Matrix.l2_opNorm_conjTranspose_mul_self`;
    • `norm_uc_eval_le_one`    — the headline: `WellTyped dim c → ‖uc_eval c‖ ≤ 1`, by feeding
                                 `FormalRV.Framework.uc_eval_unitary_of_wellTyped` into the above;
    • AQFT specialisations for `SKIP`, `controlled_Rz`, `compileRot`, `compileLadder`;
    • `aqft_circuit_error_le_of_wellTyped` — `ApproxError.aqft_circuit_error_le` with `hone`,
      `hU`, `hV` DISCHARGED, so the only remaining input is the per-position drop bound (gap C3).

  REUSE NOTES (nothing here duplicates existing repo content):
    • unitarity itself is NOT reproved — `uc_eval_unitary_of_wellTyped` (Core/UComUnitary.lean:139)
      is consumed verbatim;
    • the telescoping/product machinery is NOT reproved — `ApproxError` is consumed verbatim;
    • the operator-norm facts are Mathlib's (`l2_opNorm_conjTranspose_mul_self`,
      `l2_opNorm_diagonal`); no new norm theory is developed;
    • `controlled_Rz_wellTyped` is proved locally from `Core.UnitaryOps`'s `Rz_well_typed` /
      `CNOT_well_typed` rather than importing `FormalRV.SQIRPort.controlled_Rz_well_typed`
      (QFT/IQFTRecursiveArbitrary.lean:634): that module is a heavy import for a five-line fact,
      and the name `controlled_Rz` is overloaded there between two identical-bodied definitions
      (`Framework.BaseUCom.controlled_Rz` and `SQIRPort.controlled_Rz`).  Ours is stated on the
      one `compileRot` actually emits, `FormalRV.Framework.BaseUCom.controlled_Rz`.

  Kernel-clean: no `sorry`, no `native_decide`, no new axioms.
-/
import Mathlib.Analysis.CStarAlgebra.Matrix
import FormalRV.Core.UComUnitary
import FormalRV.QFT.AQFTCompile
import FormalRV.Descent.ApproxError
import FormalRV.Verifier.ProofGate

namespace FormalRV.Descent.UnitaryNorm

open scoped Matrix.Norms.L2Operator
open scoped Matrix
open FormalRV.Framework
open FormalRV.Framework.BaseUCom
open FormalRV.Framework.AQFTCompile

/-! ## §1. The two norm facts, for an arbitrary finite index type. -/

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- **`‖1‖ ≤ 1`** in the L2 operator norm on square matrices.

Stated as `≤` rather than `=` on purpose: when the index type is empty the matrix ring is
trivial and `‖1‖ = ‖0‖ = 0`, so equality is FALSE there while `≤ 1` holds in both cases.  This is
exactly the `hone` argument of `ApproxError.prod_norm_le_one` / `prod_dist_le`. -/
theorem norm_one_le_one : ‖(1 : Matrix m m ℂ)‖ ≤ 1 := by
  rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 ?_
  intro i
  simp

/-- **★ A unitary has L2 operator norm at most one.**

`‖U‖ · ‖U‖ = ‖Uᴴ · U‖` is the C*-identity, which Mathlib supplies for the L2 operator norm on
matrices as `Matrix.l2_opNorm_conjTranspose_mul_self`; with `Uᴴ U = 1` the right side is `‖1‖ ≤ 1`
(`norm_one_le_one`), and `‖U‖ ≥ 0` gives `‖U‖ ≤ 1`.

(The bound is `≤`, not `=`, for the same trivial-ring reason as `norm_one_le_one`.) -/
theorem norm_le_one_of_unitary (U : Matrix m m ℂ) (h : Uᴴ * U = 1) : ‖U‖ ≤ 1 := by
  have key : ‖U‖ * ‖U‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, h]
    exact norm_one_le_one
  nlinarith [norm_nonneg U]

/-- The same, phrased with `Matrix.conjTranspose` spelled out — the exact form in which
`FormalRV.Framework.uc_eval_unitary_of_wellTyped` delivers its conclusion. -/
theorem norm_le_one_of_conjTranspose_mul (U : Matrix m m ℂ)
    (h : U.conjTranspose * U = 1) : ‖U‖ ≤ 1 :=
  norm_le_one_of_unitary U h

/-! ## §2. The headline: a well-typed circuit's semantics is a contraction. -/

/-- **★★ GAP (C1) CLOSED.**  Every well-typed `BaseUCom` has `‖uc_eval c‖ ≤ 1`.

This is the fact the AQFT error chain needed and did not have: it turns the `hU` / `hV`
hypotheses of `ApproxError.prod_dist_le` from assumptions into theorems for any list of
well-typed circuits.  Proof: `uc_eval_unitary_of_wellTyped` (Core/UComUnitary.lean) gives genuine
matrix unitarity, and §1 converts unitarity to the norm bound. -/
theorem norm_uc_eval_le_one {dim : Nat} (c : BaseUCom dim)
    (hwt : UCom.WellTyped dim c) : ‖uc_eval c‖ ≤ 1 :=
  norm_le_one_of_conjTranspose_mul _ (uc_eval_unitary_of_wellTyped c hwt)

/-- **List form** — exactly the shape `ApproxError.prod_dist_le` consumes for `hU` / `hV`. -/
theorem norm_le_one_of_mem_map_uc_eval {dim : Nat} (cs : List (BaseUCom dim))
    (hcs : ∀ c ∈ cs, UCom.WellTyped dim c) :
    ∀ U ∈ cs.map uc_eval, ‖U‖ ≤ 1 := by
  intro U hU
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hU
  exact norm_uc_eval_le_one c (hcs c hc)

/-! ## §3. Well-typedness of the AQFT compiler's output, and its norm bound.

`compileRot c r` is either `controlled_Rz r.q r.t (−π/2^r.m)` or `SKIP`; both are well-typed
under `r.q < dim`, `r.t < dim`, `r.q ≠ r.t` (`SKIP = ID 0` needs only `0 < dim`, which follows
from `r.q < dim`).  So the compiled ladder is a contraction. -/

/-- `SKIP = ID 0` is well-typed as soon as there is a qubit at all. -/
theorem skip_wellTyped {dim : Nat} (hd : 0 < dim) :
    UCom.WellTyped dim (SKIP : BaseUCom dim) :=
  UCom.WellTyped.app1 hd

/-- `‖uc_eval SKIP‖ ≤ 1`.  (`uc_eval SKIP` is in fact the identity, but the bound is all the
telescoping lemma needs, and this route avoids re-deriving `uc_eval SKIP = 1`.) -/
theorem norm_uc_eval_skip_le_one {dim : Nat} (hd : 0 < dim) :
    ‖uc_eval (SKIP : BaseUCom dim)‖ ≤ 1 :=
  norm_uc_eval_le_one _ (skip_wellTyped hd)

/-- The framework's `controlled_Rz` (the one `compileRot` emits) is well-typed when both
qubits are in range and distinct.  Five-gate seq: `Rz q ; CNOT q t ; Rz t ; CNOT q t ; Rz t`. -/
theorem controlled_Rz_wellTyped {dim : Nat} (q t : Nat) (lam : ℝ)
    (hq : q < dim) (ht : t < dim) (hqt : q ≠ t) :
    UCom.WellTyped dim (BaseUCom.controlled_Rz q t lam : BaseUCom dim) := by
  unfold BaseUCom.controlled_Rz
  refine UCom.WellTyped.seq (Rz_well_typed _ q hq) ?_
  refine UCom.WellTyped.seq (CNOT_well_typed _ _ hq ht hqt) ?_
  refine UCom.WellTyped.seq (Rz_well_typed _ t ht) ?_
  refine UCom.WellTyped.seq (CNOT_well_typed _ _ hq ht hqt) ?_
  exact Rz_well_typed _ t ht

/-- `‖uc_eval (controlled_Rz q t λ)‖ ≤ 1`. -/
theorem norm_uc_eval_controlled_Rz_le_one {dim : Nat} (q t : Nat) (lam : ℝ)
    (hq : q < dim) (ht : t < dim) (hqt : q ≠ t) :
    ‖uc_eval (BaseUCom.controlled_Rz q t lam : BaseUCom dim)‖ ≤ 1 :=
  norm_uc_eval_le_one _ (controlled_Rz_wellTyped q t lam hq ht hqt)

/-- **The compiler's per-rotation output is well-typed** — in BOTH branches of the cutoff test. -/
theorem compileRot_wellTyped {dim : Nat} (c : Nat) (r : PhaseRot)
    (hq : r.q < dim) (ht : r.t < dim) (hqt : r.q ≠ r.t) :
    UCom.WellTyped dim (compileRot c r : BaseUCom dim) := by
  unfold compileRot
  split
  · exact controlled_Rz_wellTyped _ _ _ hq ht hqt
  · exact skip_wellTyped (Nat.lt_of_le_of_lt (Nat.zero_le r.q) hq)

/-- **★ `‖uc_eval (compileRot c r)‖ ≤ 1`** — one of the two convenience corollaries the AQFT
error assembly asks for. -/
theorem norm_uc_eval_compileRot_le_one {dim : Nat} (c : Nat) (r : PhaseRot)
    (hq : r.q < dim) (ht : r.t < dim) (hqt : r.q ≠ r.t) :
    ‖uc_eval (compileRot c r : BaseUCom dim)‖ ≤ 1 :=
  norm_uc_eval_le_one _ (compileRot_wellTyped c r hq ht hqt)

/-- **The whole compiled ladder is well-typed**, given that every rotation addresses two distinct
in-range qubits (plus `0 < dim` for the `SKIP` at the end of the fold). -/
theorem compileLadder_wellTyped {dim : Nat} (c : Nat) (rs : List PhaseRot)
    (hd : 0 < dim)
    (hrs : ∀ r ∈ rs, r.q < dim ∧ r.t < dim ∧ r.q ≠ r.t) :
    UCom.WellTyped dim (compileLadder c rs : BaseUCom dim) := by
  unfold compileLadder
  induction rs with
  | nil => exact skip_wellTyped hd
  | cons r rs ih =>
      rw [List.foldr_cons]
      obtain ⟨hq, ht, hqt⟩ := hrs r List.mem_cons_self
      exact UCom.WellTyped.seq (compileRot_wellTyped c r hq ht hqt)
        (ih (fun s hs => hrs s (List.mem_cons_of_mem _ hs)))

/-- **★ `‖uc_eval (compileLadder c rs)‖ ≤ 1`** — the compiled approximate inverse-QFT ladder is a
contraction. -/
theorem norm_uc_eval_compileLadder_le_one {dim : Nat} (c : Nat) (rs : List PhaseRot)
    (hd : 0 < dim)
    (hrs : ∀ r ∈ rs, r.q < dim ∧ r.t < dim ∧ r.q ≠ r.t) :
    ‖uc_eval (compileLadder c rs : BaseUCom dim)‖ ≤ 1 :=
  norm_uc_eval_le_one _ (compileLadder_wellTyped c rs hd hrs)

/-- Every `compileRot` in a list of ladder rotations gives a contraction — the `hU` / `hV`
argument of `prod_dist_le`, specialised to the AQFT compiler. -/
theorem norm_le_one_of_mem_map_compileRot {dim : Nat} (c : Nat) (rs : List PhaseRot)
    (hrs : ∀ r ∈ rs, r.q < dim ∧ r.t < dim ∧ r.q ≠ r.t) :
    ∀ U ∈ rs.map (fun r => uc_eval (compileRot c r : BaseUCom dim)), ‖U‖ ≤ 1 := by
  intro U hU
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hU
  obtain ⟨hq, ht, hqt⟩ := hrs r hr
  exact norm_uc_eval_compileRot_le_one c r hq ht hqt

/-! ## §4. The payoff: `ApproxError`'s bounds with the norm side-conditions DISCHARGED. -/

/-- **`prod_dist_le` with `hone` / `hU` / `hV` discharged.**  For two equal-length lists of
well-typed circuits, the products of their semantics differ by at most the sum of the per-gate
differences — no norm hypotheses at all. -/
theorem prod_dist_le_of_wellTyped {dim : Nat} (cs ds : List (BaseUCom dim))
    (hlen : cs.length = ds.length)
    (hcs : ∀ x ∈ cs, UCom.WellTyped dim x) (hds : ∀ x ∈ ds, UCom.WellTyped dim x) :
    ‖(cs.map uc_eval).prod - (ds.map uc_eval).prod‖
      ≤ (((cs.map uc_eval).zip (ds.map uc_eval)).map (fun p => ‖p.1 - p.2‖)).sum :=
  FormalRV.Descent.Approx.prod_dist_le norm_one_le_one _ _
    (by simpa using hlen)
    (norm_le_one_of_mem_map_uc_eval cs hcs)
    (norm_le_one_of_mem_map_uc_eval ds hds)

/-- **★★★ CLAIM C, with gap (C1) removed.**

`ApproxError.aqft_circuit_error_le` required four side conditions: `hone`, `hU`, `hV`, `hdrop`.
For lists of WELL-TYPED circuits the first three are now theorems, so the compiled product
differs from the exact product by at most `2π/2^c` given only the per-position drop bound.

What remains for the full Claim C is therefore exactly gaps (C2) — writing
`uc_eval (compileLadder c rs)` as such a `List.prod` — and (C3) — the `hdrop` input. -/
theorem aqft_circuit_error_le_of_wellTyped {dim : Nat} (c n : ℕ) (hcn : c ≤ n)
    (cs ds : List (BaseUCom dim))
    (hlen : cs.length = ds.length)
    (hcs : ∀ x ∈ cs, UCom.WellTyped dim x) (hds : ∀ x ∈ ds, UCom.WellTyped dim x)
    (hdrop : (((cs.map uc_eval).zip (ds.map uc_eval)).map (fun p => ‖p.1 - p.2‖)).sum
              ≤ ∑ k ∈ Finset.Ico c n, (Real.pi / 2 ^ k)) :
    ‖(cs.map uc_eval).prod - (ds.map uc_eval).prod‖ ≤ 2 * Real.pi / 2 ^ c :=
  FormalRV.Descent.Approx.aqft_circuit_error_le c n hcn _ _ norm_one_le_one
    (by simpa using hlen)
    (norm_le_one_of_mem_map_uc_eval cs hcs)
    (norm_le_one_of_mem_map_uc_eval ds hds)
    hdrop

/-! ## §5. Non-vacuity witness.

An axiom-clean theorem can still be useless if its hypotheses are jointly unsatisfiable.  Here is
an explicit instance of `aqft_circuit_error_le_of_wellTyped` at `dim = 1` with a NON-EMPTY gate
list, discharging every hypothesis concretely — so the theorem above genuinely applies. -/

/-- **Non-vacuity.**  Every hypothesis of `aqft_circuit_error_le_of_wellTyped` is simultaneously
satisfiable by a non-empty list of real circuits (`[SKIP]` at one qubit, cutoff `c = 1`). -/
theorem aqft_circuit_error_le_of_wellTyped_witness :
    ‖(([SKIP] : List (BaseUCom 1)).map uc_eval).prod
        - (([SKIP] : List (BaseUCom 1)).map uc_eval).prod‖ ≤ 2 * Real.pi / 2 ^ 1 := by
  refine aqft_circuit_error_le_of_wellTyped 1 2 (by norm_num) [SKIP] [SKIP] rfl
    (fun x hx => by
      rw [List.mem_singleton.1 hx]; exact skip_wellTyped (dim := 1) (by norm_num))
    (fun x hx => by
      rw [List.mem_singleton.1 hx]; exact skip_wellTyped (dim := 1) (by norm_num)) ?_
  have hpi : (0 : ℝ) ≤ Real.pi := Real.pi_nonneg
  simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right,
    List.sum_cons, List.sum_nil, sub_self, norm_zero, add_zero]
  rw [Finset.sum_Ico_succ_top (by norm_num : (1:ℕ) ≤ 1)]
  simp only [Finset.Ico_self, Finset.sum_empty, zero_add]
  positivity

/-! ## Gates. -/

#verify_clean FormalRV.Descent.UnitaryNorm.norm_one_le_one
#verify_clean FormalRV.Descent.UnitaryNorm.norm_le_one_of_unitary
#verify_clean FormalRV.Descent.UnitaryNorm.norm_le_one_of_conjTranspose_mul
#verify_clean FormalRV.Descent.UnitaryNorm.norm_uc_eval_le_one
#verify_clean FormalRV.Descent.UnitaryNorm.norm_le_one_of_mem_map_uc_eval
#verify_clean FormalRV.Descent.UnitaryNorm.skip_wellTyped
#verify_clean FormalRV.Descent.UnitaryNorm.norm_uc_eval_skip_le_one
#verify_clean FormalRV.Descent.UnitaryNorm.controlled_Rz_wellTyped
#verify_clean FormalRV.Descent.UnitaryNorm.norm_uc_eval_controlled_Rz_le_one
#verify_clean FormalRV.Descent.UnitaryNorm.compileRot_wellTyped
#verify_clean FormalRV.Descent.UnitaryNorm.norm_uc_eval_compileRot_le_one
#verify_clean FormalRV.Descent.UnitaryNorm.compileLadder_wellTyped
#verify_clean FormalRV.Descent.UnitaryNorm.norm_uc_eval_compileLadder_le_one
#verify_clean FormalRV.Descent.UnitaryNorm.norm_le_one_of_mem_map_compileRot
#verify_clean FormalRV.Descent.UnitaryNorm.prod_dist_le_of_wellTyped
#verify_clean FormalRV.Descent.UnitaryNorm.aqft_circuit_error_le_of_wellTyped
#verify_clean FormalRV.Descent.UnitaryNorm.aqft_circuit_error_le_of_wellTyped_witness

end FormalRV.Descent.UnitaryNorm
