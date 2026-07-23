import FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT
import FormalRV.Verifier.ProofGate

/-!
# SWAP relocation kernel — UNITARY layer

Conjugating a circuit by the two-qubit `SWAP a b` gate relocates its wires by the
transposition `a ↔ b`.  This is the load-bearing foundation for a cross-dimensional QFT
proof (`map_qubits` reindex of a QFT sub-register by a SWAP network).

Delivered here (UNITARY layer):

* `swapFn` — the transposition `a ↔ b` as a `Nat → Nat` (self-inverse).
* `swap_involution` — `SWAP² = I`.
* `swap_self_adjoint` — `SWAPᴴ = SWAP` (real symmetric permutation matrix).

Building blocks reused (NOT reinvented):
* `FormalRV.Framework.SWAP` / `SWAP_well_typed` — the 3-CNOT swap gate + its typing.
* `FormalRV.Framework.f_to_vec_SWAP` — SWAP acts on a basis state by the double `update`.
* `FormalRV.QPE.matrix_eq_of_f_to_vec_action` — matrix equality from `f_to_vec`-column action.
* `FormalRV.Core.uc_eval_unitary_of_wellTyped` — `Uᴴ * U = 1` for WellTyped `U`.

Kernel-clean: no `sorry`, no `native_decide`, no new axioms
(axioms ⊆ {propext, Classical.choice, Quot.sound}).
-/

open FormalRV.Framework
open FormalRV.Framework.BaseUCom (SWAP SWAP_well_typed)
open FormalRV.SQIRPort (matrix_eq_of_f_to_vec_action)
open scoped Matrix

namespace FormalRV.QFT.RecycledQFT.Support.SwapRelocation

/-- The transposition `a ↔ b` as a wire-reindexing function.  Self-inverse. -/
def swapFn (a b : Nat) : Nat → Nat := fun q => if q = a then b else if q = b then a else q

/-- `swapFn` is its own inverse: applying it twice is the identity. -/
theorem swapFn_involutive (a b : Nat) : ∀ q, swapFn a b (swapFn a b q) = q := by
  intro q
  unfold swapFn
  by_cases hqa : q = a
  · subst hqa
    by_cases hab : q = b <;> simp [hab]
  · by_cases hqb : q = b
    · subst hqb
      by_cases hab : q = a
      · simp [hab]
      · simp [hqa]
    · simp [hqa, hqb]

/-- **(1) SWAP involution — `SWAP² = I`.**  Proven by `matrix_eq_of_f_to_vec_action`:
    both sides agree on every basis column `f_to_vec dim f`, and `f_to_vec_SWAP` twice
    returns `f` (the double `update` is self-inverse). -/
theorem swap_involution {dim : Nat} (a b : Nat) (ha : a < dim) (hb : b < dim) (hab : a ≠ b) :
    uc_eval (SWAP a b : BaseUCom dim) * uc_eval (SWAP a b : BaseUCom dim) = 1 := by
  apply matrix_eq_of_f_to_vec_action
  intro f
  -- `SWAP a b` unfolds definitionally to the seq in `f_to_vec_SWAP`.
  rw [Matrix.one_mul, Matrix.mul_assoc]
  show uc_eval (UCom.seq (BaseUCom.CNOT a b : BaseUCom dim)
                (UCom.seq (BaseUCom.CNOT b a) (BaseUCom.CNOT a b)))
        * (uc_eval (UCom.seq (BaseUCom.CNOT a b : BaseUCom dim)
                (UCom.seq (BaseUCom.CNOT b a) (BaseUCom.CNOT a b)))
            * f_to_vec dim f) = f_to_vec dim f
  rw [f_to_vec_SWAP dim a b ha hb hab f]
  rw [f_to_vec_SWAP dim a b ha hb hab _]
  -- The double `update` applied twice returns `f` (the swap on a basis state is self-inverse).
  congr 1
  funext k
  simp only [update_apply]
  by_cases hka : k = a
  · subst hka; simp [hab, Ne.symm hab]
  · by_cases hkb : k = b
    · subst hkb; simp [hab, Ne.symm hab]
    · simp [hka, hkb]

/-- **(2) SWAP self-adjoint — `SWAPᴴ = SWAP`.**  SWAP is a real symmetric permutation
    matrix.  Proof: `SWAP` is WellTyped so `SWAPᴴ * SWAP = 1` (`uc_eval_unitary_of_wellTyped`);
    combined with the involution `SWAP * SWAP = 1` we get
    `SWAPᴴ = SWAPᴴ * (SWAP * SWAP) = (SWAPᴴ * SWAP) * SWAP = SWAP`. -/
theorem swap_self_adjoint {dim : Nat} (a b : Nat) (ha : a < dim) (hb : b < dim) (hab : a ≠ b) :
    (uc_eval (SWAP a b : BaseUCom dim))ᴴ = uc_eval (SWAP a b : BaseUCom dim) := by
  have hunit : (uc_eval (SWAP a b : BaseUCom dim))ᴴ * uc_eval (SWAP a b : BaseUCom dim) = 1 :=
    uc_eval_unitary_of_wellTyped (SWAP a b : BaseUCom dim) (SWAP_well_typed a b ha hb hab)
  have hinv : uc_eval (SWAP a b : BaseUCom dim) * uc_eval (SWAP a b : BaseUCom dim) = 1 :=
    swap_involution a b ha hb hab
  calc (uc_eval (SWAP a b : BaseUCom dim))ᴴ
      = (uc_eval (SWAP a b : BaseUCom dim))ᴴ * 1 := by rw [Matrix.mul_one]
    _ = (uc_eval (SWAP a b : BaseUCom dim))ᴴ
          * (uc_eval (SWAP a b : BaseUCom dim) * uc_eval (SWAP a b : BaseUCom dim)) := by rw [hinv]
    _ = ((uc_eval (SWAP a b : BaseUCom dim))ᴴ * uc_eval (SWAP a b : BaseUCom dim))
          * uc_eval (SWAP a b : BaseUCom dim) := by rw [Matrix.mul_assoc]
    _ = 1 * uc_eval (SWAP a b : BaseUCom dim) := by rw [hunit]
    _ = uc_eval (SWAP a b : BaseUCom dim) := by rw [Matrix.one_mul]

/-! ### SWAP acting on a basis state, expressed via `swapFn`

The `f_to_vec_SWAP` double-`update` is exactly precomposition with the transposition `swapFn a b`:
`update (update f a (f b)) b (f a) = f ∘ swapFn a b`.  This turns the value-level swap into a clean
wire-reindex, which is what the corollaries below need. -/

/-- The double `update` from `f_to_vec_SWAP` is precomposition by `swapFn a b`. -/
theorem swap_update_eq_comp (a b : Nat) (hab : a ≠ b) (f : Nat → Bool) :
    (update (update f a (f b)) b (f a)) = fun q => f (swapFn a b q) := by
  funext q
  simp only [swapFn, update_apply]
  by_cases hqa : q = a
  · subst hqa; simp [hab, Ne.symm hab]
  · by_cases hqb : q = b
    · subst hqb; simp [hab, Ne.symm hab]
    · simp [hqa, hqb]

/-- **SWAP on a basis column, `swapFn` form.**  `uc_eval (SWAP a b) * f_to_vec dim f
    = f_to_vec dim (f ∘ swapFn a b)`.  Reusable bridge from the gate to the wire-reindex. -/
theorem swap_f_to_vec {dim : Nat} (a b : Nat) (ha : a < dim) (hb : b < dim) (hab : a ≠ b)
    (f : Nat → Bool) :
    uc_eval (SWAP a b : BaseUCom dim) * f_to_vec dim f
      = f_to_vec dim (fun q => f (swapFn a b q)) := by
  show uc_eval (UCom.seq (BaseUCom.CNOT a b : BaseUCom dim)
                (UCom.seq (BaseUCom.CNOT b a) (BaseUCom.CNOT a b))) * f_to_vec dim f = _
  rw [f_to_vec_SWAP dim a b ha hb hab f]
  congr 1
  exact swap_update_eq_comp a b hab f

/-- Read-through: the swapped basis function reads position `c` from `f`'s position `swapFn a b c`. -/
theorem swap_read (a b c : Nat) (f : Nat → Bool) :
    (fun q => f (swapFn a b q)) c = f (swapFn a b c) := rfl

/-- Commuting `update` past the transposition: `(update (f ∘ σ) c v) ∘ σ = update f (σ c) v`,
    where `σ = swapFn a b` is self-inverse.  The load-bearing coordinate identity for pushing a
    single-qubit gate (which produces `update`s at the *swapped* wire) back out through SWAP. -/
theorem swap_update_comm (a b c : Nat) (v : Bool) (f : Nat → Bool) :
    (fun q => (update (fun q' => f (swapFn a b q')) c v) (swapFn a b q))
      = update f (swapFn a b c) v := by
  funext q
  simp only [update_apply]
  -- `swapFn a b (swapFn a b q) = q` (self-inverse), and `swapFn` matches on `c` iff the argument does.
  have hσσ : swapFn a b (swapFn a b q) = q := swapFn_involutive a b q
  by_cases hqc : swapFn a b q = c
  · -- then `swapFn a b q = c`, i.e. `q = swapFn a b c`; both sides give `v`.
    have hq : q = swapFn a b c := by rw [← hqc, hσσ]
    rw [if_pos hqc, if_pos hq]
  · have hq : q ≠ swapFn a b c := by
      intro h; apply hqc; rw [h, swapFn_involutive a b c]
    rw [if_neg hqc, if_neg hq, hσσ]

/-- **(4a) SWAP conjugation of `H` — wire relocation.**  Conjugating a Hadamard on wire `c` by
    `SWAP a b` moves it to wire `swapFn a b c`.  Proven by `matrix_eq_of_f_to_vec_action`: on every
    basis column, unfold `H = pad_u hMatrix`, use `f_to_vec_H_proved`, and push the two SWAPs through
    the resulting superposition via `swap_f_to_vec` + `swap_update_comm`.  Requires `c < dim`. -/
theorem swap_conj_H {dim : Nat} (a b c : Nat) (ha : a < dim) (hb : b < dim) (hab : a ≠ b)
    (hc : c < dim) :
    uc_eval (SWAP a b : BaseUCom dim) * uc_eval (BaseUCom.H c : BaseUCom dim)
        * uc_eval (SWAP a b : BaseUCom dim)
      = uc_eval (BaseUCom.H (swapFn a b c) : BaseUCom dim) := by
  have hHc : uc_eval (BaseUCom.H c : BaseUCom dim) = pad_u dim c hMatrix := by
    show ueval_r dim c BaseUCom.U_H = _
    simp only [BaseUCom.U_H, ueval_r]; rw [rotation_H]
  have hσc : swapFn a b c < dim := by
    unfold swapFn; split <;> [exact hb; split] <;> [exact ha; exact hc]
  have hHσc : uc_eval (BaseUCom.H (swapFn a b c) : BaseUCom dim) = pad_u dim (swapFn a b c) hMatrix := by
    show ueval_r dim (swapFn a b c) BaseUCom.U_H = _
    simp only [BaseUCom.U_H, ueval_r]; rw [rotation_H]
  rw [hHc, hHσc]
  apply matrix_eq_of_f_to_vec_action
  intro f
  -- RHS: H acting at swapped wire on f.
  rw [Matrix.mul_assoc, Matrix.mul_assoc, swap_f_to_vec a b ha hb hab f,
      f_to_vec_H_proved dim c hc (fun q => f (swapFn a b q)),
      f_to_vec_H_proved dim (swapFn a b c) hσc f]
  -- Distribute the outer SWAP over the two-term sum, then push through each `update` column.
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
      swap_f_to_vec a b ha hb hab (update (fun q => f (swapFn a b q)) c false),
      swap_f_to_vec a b ha hb hab (update (fun q => f (swapFn a b q)) c true)]
  rw [swap_update_comm a b c false f, swap_update_comm a b c true f]

/-- `swapFn a b` is injective (it is its own inverse). -/
theorem swapFn_injective (a b : Nat) : Function.Injective (swapFn a b) := by
  intro x y hxy
  have := congrArg (swapFn a b) hxy
  rwa [swapFn_involutive, swapFn_involutive] at this

/-- **(4b) SWAP conjugation of `controlled_Rz` — wire relocation.**  Conjugating a controlled-`Rz`
    on control `q`, target `t` by `SWAP a b` relocates it to `swapFn a b q`, `swapFn a b t`.  The gate
    is diagonal, so the proof is a clean scalar/phase match: `SWAP` moves the phase's read-positions by
    the transposition, and the double `SWAP` on the (scaled) basis column returns `f_to_vec f`.
    Requires `q < dim`, `t < dim`, `q ≠ t`. -/
theorem swap_conj_controlled_Rz {dim : Nat} (a b q t : Nat)
    (ha : a < dim) (hb : b < dim) (hab : a ≠ b)
    (hq : q < dim) (ht : t < dim) (hqt : q ≠ t) (θ : ℝ) :
    uc_eval (SWAP a b : BaseUCom dim) * uc_eval (FormalRV.SQIRPort.controlled_Rz q t θ : BaseUCom dim)
        * uc_eval (SWAP a b : BaseUCom dim)
      = uc_eval (FormalRV.SQIRPort.controlled_Rz (swapFn a b q) (swapFn a b t) θ : BaseUCom dim) := by
  have hσq : swapFn a b q < dim := by
    unfold swapFn; split <;> [exact hb; split] <;> [exact ha; exact hq]
  have hσt : swapFn a b t < dim := by
    unfold swapFn; split <;> [exact hb; split] <;> [exact ha; exact ht]
  have hσqt : swapFn a b q ≠ swapFn a b t := fun h => hqt (swapFn_injective a b h)
  apply matrix_eq_of_f_to_vec_action
  intro f
  rw [Matrix.mul_assoc, Matrix.mul_assoc, swap_f_to_vec a b ha hb hab f,
      FormalRV.SQIRPort.controlled_Rz_acts_on_basis_correct dim q t hq ht hqt θ
        (fun q' => f (swapFn a b q')),
      FormalRV.SQIRPort.controlled_Rz_acts_on_basis_correct dim (swapFn a b q) (swapFn a b t)
        hσq hσt hσqt θ f]
  -- Pull the scalar out of the outer SWAP, and the double SWAP returns `f_to_vec f`.
  rw [Matrix.mul_smul, swap_f_to_vec a b ha hb hab (fun q' => f (swapFn a b q'))]
  -- `(f ∘ σ) ∘ σ = f` and the read-positions match: `(f∘σ) q = f (σ q)`, `(f∘σ) t = f (σ t)`.
  have hff : (fun q' => f (swapFn a b (swapFn a b q'))) = f := by
    funext q'; rw [swapFn_involutive]
  rw [hff]

/-! ### General single-qubit `pad_u` action and its SWAP conjugation

`app1 u n` in `BaseUCom` always carries `u = BaseUnitary.R θ ϕ λ` (the ONLY `BaseUnitary 1`
constructor), and `uc_eval (app1 (R θ ϕ λ) n) = pad_u dim n (rotation θ ϕ λ)`.  So a SWAP
conjugation lemma for a GENERAL 2×2 matrix `pad_u dim n M` covers every single-qubit gate.
We first give the general column action of `pad_u dim n M` (generalizing `f_to_vec_H_proved`),
then conjugate it by SWAP exactly as `swap_conj_H` does. -/

/-- **General single-qubit `pad_u` action on a `padEquiv` basis column.**  For ANY 2×2 matrix
    `M`, `pad_u dim n M` on the basis state with middle bit `kM` is the two-term column
    `M 0 kM • |mid=0⟩ + M 1 kM • |mid=1⟩`.  Verbatim generalization of
    `pad_u_H_on_basis_vector_padEquiv` (uses `pad_u_basis_vector_entry` for the entries). -/
theorem pad_u_matrix_on_basis_vector_padEquiv {dim n : Nat} (h : n < dim)
    (M : Matrix (Fin 2) (Fin 2) ℂ)
    (kH : Fin (2^n)) (kM : Fin 2) (kL : Fin (2^(dim-n-1))) :
    pad_u dim n M * basis_vector (2^dim)
        (padEquiv dim n h ((kH, kM), kL)).val
      = M 0 kM • basis_vector (2^dim) (padEquiv dim n h ((kH, (0 : Fin 2)), kL)).val
        + M 1 kM • basis_vector (2^dim) (padEquiv dim n h ((kH, (1 : Fin 2)), kL)).val := by
  ext r jj
  have hj : jj = 0 := Subsingleton.elim _ _
  subst hj
  obtain ⟨⟨⟨rH, rM⟩, rL⟩, hr⟩ : ∃ x, padEquiv dim n h x = r :=
    ⟨(padEquiv dim n h).symm r, (padEquiv dim n h).apply_symm_apply r⟩
  rw [← hr]
  rw [pad_u_basis_vector_entry h M kH kM kL rH rM rL]
  simp only [Matrix.add_apply, Matrix.smul_apply, basis_vector_apply, smul_eq_mul]
  have h_iff_0 : (padEquiv dim n h ((rH, rM), rL)).val =
                 (padEquiv dim n h ((kH, (0 : Fin 2)), kL)).val
               ↔ (rH = kH ∧ rM = (0 : Fin 2) ∧ rL = kL) := by
    rw [padEquiv_val_eq_iff]; simp [Prod.mk.injEq, and_assoc]
  have h_iff_1 : (padEquiv dim n h ((rH, rM), rL)).val =
                 (padEquiv dim n h ((kH, (1 : Fin 2)), kL)).val
               ↔ (rH = kH ∧ rM = (1 : Fin 2) ∧ rL = kL) := by
    rw [padEquiv_val_eq_iff]; simp [Prod.mk.injEq, and_assoc]
  simp only [h_iff_0, h_iff_1]
  by_cases h1 : rH = kH
  · by_cases h3 : rL = kL
    · subst h1; subst h3
      fin_cases rM <;> simp <;> ring
    · simp [h1, h3]
  · simp [h1]

/-- **General single-qubit `pad_u` action on `f_to_vec`.**  For ANY 2×2 matrix `M`,
    `pad_u dim n M * f_to_vec dim f = M 0 (f n) • f_to_vec (update f n false)
    + M 1 (f n) • f_to_vec (update f n true)`, where `f n : Bool` is read as its `Fin 2` index.
    Generalizes `f_to_vec_H_proved`.  This is the reusable single-qubit column action. -/
theorem pad_u_matrix_on_f_to_vec (dim n : Nat) (h : n < dim)
    (M : Matrix (Fin 2) (Fin 2) ℂ) (f : Nat → Bool) :
    pad_u dim n M * f_to_vec dim f
      = M 0 ⟨if f n then 1 else 0, by split_ifs <;> omega⟩ • f_to_vec dim (update f n false)
        + M 1 ⟨if f n then 1 else 0, by split_ifs <;> omega⟩ • f_to_vec dim (update f n true) := by
  rw [f_to_vec_eq_basis_padEquiv dim n h f]
  rw [pad_u_matrix_on_basis_vector_padEquiv h M]
  rw [← f_to_vec_update_false_eq_padEquiv dim n h f]
  rw [← f_to_vec_update_true_eq_padEquiv dim n h f]

/-- **SWAP conjugation of a general single-qubit gate `pad_u dim n M` — wire relocation.**
    Conjugating any single-qubit gate `pad_u dim c M` by `SWAP a b` moves it to wire
    `swapFn a b c`.  Verbatim generalization of `swap_conj_H` (the 2×2 matrix `hMatrix`
    is replaced by an arbitrary `M`, using `pad_u_matrix_on_f_to_vec`).  Requires `c < dim`. -/
theorem swap_conj_pad_u {dim : Nat} (a b c : Nat) (ha : a < dim) (hb : b < dim) (hab : a ≠ b)
    (hc : c < dim) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    uc_eval (SWAP a b : BaseUCom dim) * pad_u dim c M * uc_eval (SWAP a b : BaseUCom dim)
      = pad_u dim (swapFn a b c) M := by
  have hσc : swapFn a b c < dim := by
    unfold swapFn; split <;> [exact hb; split] <;> [exact ha; exact hc]
  apply matrix_eq_of_f_to_vec_action
  intro f
  -- `(f ∘ σ) c = f (σ c)` definitionally, so the two middle-bit indices agree by defeq.
  rw [Matrix.mul_assoc, Matrix.mul_assoc, swap_f_to_vec a b ha hb hab f,
      pad_u_matrix_on_f_to_vec dim c hc M (fun q => f (swapFn a b q)),
      pad_u_matrix_on_f_to_vec dim (swapFn a b c) hσc M f]
  -- Push the outer SWAP over the two-term sum and through each `update` column.
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
      swap_f_to_vec a b ha hb hab (update (fun q => f (swapFn a b q)) c false),
      swap_f_to_vec a b ha hb hab (update (fun q => f (swapFn a b q)) c true),
      swap_update_comm a b c false f, swap_update_comm a b c true f]

/-! ### The centerpiece: SWAP conjugation of an arbitrary circuit = wire relabel by `swapFn`

`map_qubits (swapFn a b)` relabels every gate's wire(s) by the transposition.  Conjugating a
WellTyped circuit by `SWAP a b` realizes exactly that relabelling.  Proved by structural
induction on `U`, reducing the base gates to `swap_conj_pad_u` (single-qubit, all `app1` gates)
and `swap_conj_cnot` (two-qubit CNOT). -/

open FormalRV.SQIRPort (map_qubits)

/-- WellTyped is preserved under `map_qubits (swapFn a b)` (each wire stays `< dim`, and
    the transposition preserves distinctness).  Needed to feed the seq-case IH. -/
theorem map_qubits_swapFn_wellTyped {dim : Nat} (a b : Nat) (ha : a < dim) (hb : b < dim)
    (U : BaseUCom dim) (hwt : UCom.WellTyped dim U) :
    UCom.WellTyped dim (map_qubits (swapFn a b) U) := by
  have hσ : ∀ q, q < dim → swapFn a b q < dim := by
    intro q _; unfold swapFn; split <;> [exact hb; split] <;> [exact ha; assumption]
  induction hwt with
  | seq _ _ ih₁ ih₂ => exact UCom.WellTyped.seq ih₁ ih₂
  | app1 hn => rename_i u n; exact UCom.WellTyped.app1 (hσ n hn)
  | app2 hm hn hmn =>
      rename_i u m n
      exact UCom.WellTyped.app2 (hσ m hm) (hσ n hn) (fun h => hmn (swapFn_injective a b h))
  | app3 hm hn hp hmn hnp hmp =>
      rename_i u m n p
      exact UCom.WellTyped.app3 (hσ m hm) (hσ n hn) (hσ p hp)
        (fun h => hmn (swapFn_injective a b h)) (fun h => hnp (swapFn_injective a b h))
        (fun h => hmp (swapFn_injective a b h))

/-- SWAP conjugation of a bare CNOT — wire relocation.  Two-qubit companion to
    `swap_conj_pad_u`.  `uc_eval (CNOT m n) = pad_ctrl dim m n σx = ueval_cnot dim m n`. -/
theorem swap_conj_cnot {dim : Nat} (a b m n : Nat) (ha : a < dim) (hb : b < dim) (hab : a ≠ b)
    (hm : m < dim) (hn : n < dim) (hmn : m ≠ n) :
    uc_eval (SWAP a b : BaseUCom dim) * uc_eval (BaseUCom.CNOT m n : BaseUCom dim)
        * uc_eval (SWAP a b : BaseUCom dim)
      = uc_eval (BaseUCom.CNOT (swapFn a b m) (swapFn a b n) : BaseUCom dim) := by
  have hσm : swapFn a b m < dim := by
    unfold swapFn; split <;> [exact hb; split] <;> [exact ha; exact hm]
  have hσn : swapFn a b n < dim := by
    unfold swapFn; split <;> [exact hb; split] <;> [exact ha; exact hn]
  have hσmn : swapFn a b m ≠ swapFn a b n := fun h => hmn (swapFn_injective a b h)
  apply matrix_eq_of_f_to_vec_action
  intro f
  rw [Matrix.mul_assoc, Matrix.mul_assoc, swap_f_to_vec a b ha hb hab f,
      f_to_vec_CNOT_proved dim m n (fun q => f (swapFn a b q)) hm hn hmn,
      f_to_vec_CNOT_proved dim (swapFn a b m) (swapFn a b n) f hσm hσn hσmn]
  -- Push the outer SWAP through the resulting `update` column, then commute past the transposition.
  -- `(f∘σ) n = f (σn)`, `(f∘σ) m = f (σm)` (rfl), so the xor values match; `swap_update_comm` aligns
  -- the wire.  Give the explicit column to `swap_f_to_vec` to avoid a `whnf` blowup.
  rw [swap_f_to_vec a b ha hb hab
        (update (fun q => f (swapFn a b q)) n
          (xor (f (swapFn a b n)) (f (swapFn a b m)))),
      swap_update_comm a b n (xor (f (swapFn a b n)) (f (swapFn a b m))) f]

/-- **CENTERPIECE — SWAP conjugation is wire relabel by the transposition.**
    For any WellTyped circuit `U`, conjugating by `SWAP a b` equals `map_qubits (swapFn a b) U`
    (every wire relabelled by the transposition `a ↔ b`).  Proved by induction on WellTyped `U`:
    `seq` inserts `SWAP² = 1` between the two factors; base gates reduce to `swap_conj_pad_u`
    (all `app1`, since `BaseUnitary 1 = R θ ϕ λ` only) and `swap_conj_cnot`. -/
theorem swap_conj_map_qubits {dim : Nat} (a b : Nat) (U : BaseUCom dim)
    (hwt : UCom.WellTyped dim U) (ha : a < dim) (hb : b < dim) (hab : a ≠ b) :
    uc_eval (SWAP a b : BaseUCom dim) * uc_eval U * uc_eval (SWAP a b : BaseUCom dim)
      = uc_eval (map_qubits (swapFn a b) U) := by
  induction hwt with
  | seq h₁ h₂ ih₁ ih₂ =>
      rename_i c₁ c₂
      -- uc_eval (seq c₁ c₂) = uc_eval c₂ * uc_eval c₁; map_qubits distributes over seq.  Insert
      -- SWAP·SWAP = 1 between the two factors, then apply the two IHs.
      have hmq : (map_qubits (swapFn a b) (UCom.seq c₁ c₂) : BaseUCom dim)
          = UCom.seq (map_qubits (swapFn a b) c₁) (map_qubits (swapFn a b) c₂) := rfl
      have hSS : uc_eval (SWAP a b : BaseUCom dim) * uc_eval (SWAP a b : BaseUCom dim) = 1 :=
        swap_involution a b ha hb hab
      rw [hmq, uc_eval_seq, uc_eval_seq]
      set S := uc_eval (SWAP a b : BaseUCom dim) with hSdef
      -- Rewrite each map_qubits factor back via the IHs, then it is a pure associativity fact.
      rw [← ih₂, ← ih₁]
      -- Goal: S * (c₂ * c₁) * S = (S * c₂ * S) * (S * c₁ * S).  Reduce the RHS using S·S = 1.
      set A := uc_eval c₂ with hA
      set B := uc_eval c₁ with hB
      have key : (S * A * S) * (S * B * S) = S * (A * B) * S := by
        rw [← Matrix.mul_assoc (S * A * S) (S * B) S,
            Matrix.mul_assoc (S * A) S (S * B),
            ← Matrix.mul_assoc S S B, hSS, Matrix.one_mul,
            Matrix.mul_assoc S A B]
      exact key.symm
  | app1 hn =>
      rename_i u n
      -- Every BaseUnitary 1 is R θ ϕ λ; uc_eval (app1 (R θ ϕ λ) n) = pad_u dim n (rotation …).
      cases u with
      | R θ ϕ lam =>
          show uc_eval (SWAP a b : BaseUCom dim) * pad_u dim n (rotation θ ϕ lam)
                * uc_eval (SWAP a b : BaseUCom dim) = _
          rw [swap_conj_pad_u a b n ha hb hab hn (rotation θ ϕ lam)]
          rfl
  | app2 hm hn hmn =>
      rename_i u m n
      -- Every BaseUnitary 2 is CNOT; uc_eval (app2 CNOT m n) = ueval_cnot dim m n.
      cases u with
      | CNOT =>
          exact swap_conj_cnot a b m n ha hb hab hm hn hmn
  | app3 hm hn hp hmn hnp hmp =>
      rename_i u m n p
      -- No BaseUnitary 3 constructor; `u : BaseUnitary 3` is impossible.
      nomatch u

#verify_clean swap_involution
#verify_clean swap_self_adjoint
#verify_clean swap_update_eq_comp
#verify_clean swap_f_to_vec
#verify_clean swap_update_comm
#verify_clean swap_conj_H
#verify_clean swapFn_injective
#verify_clean swap_conj_controlled_Rz
#verify_clean pad_u_matrix_on_basis_vector_padEquiv
#verify_clean pad_u_matrix_on_f_to_vec
#verify_clean swap_conj_pad_u
#verify_clean map_qubits_swapFn_wellTyped
#verify_clean swap_conj_cnot
#verify_clean swap_conj_map_qubits

/-! ### DENSITY-level relocation: SWAP conjugation on the projector / measurement / bit-fixed layer

The unitary layer above conjugates matrices.  Here we lift it to the density-matrix superoperator
`c_eval`, where the objects of interest are the computational projectors `proj q dim b`, the
measurement command `measure`, and the "bit-fixed" predicate (a qubit already carries a definite
value, so re-measuring / relocating it is invisible).

Reused (NOT reinvented):
* `swap_conj_pad_u` — the unitary-layer conjugation of a general single-qubit `pad_u`.
* `SemiClassicalQFTMarginal.proj_conjTranspose` — `proj` is self-adjoint.
* `proj_mul_proj` — `proj` is idempotent.
* `proj_false_on_f_to_vec` — a `false`-projector kills a basis column whose bit is `true`.
* `c_eval_measure` / `c_eval_embedU` — density semantics of measure / a unitary.
-/

open FormalRV.QFT.SemiClassical.SemiClassicalQFTMarginal (proj_conjTranspose)

/-- **(F1) SWAP conjugation of a computational projector — wire relocation.**  Conjugating the
    projector `proj q dim c` by `SWAP a b` moves it to wire `swapFn a b q`.  Immediate corollary of
    `swap_conj_pad_u`: `proj q dim c` is *definitionally* `pad_u dim q (bool_to_matrix c)`. -/
theorem swap_proj_relocate {dim : Nat} (a b q : Nat) (ha : a < dim) (hb : b < dim) (hab : a ≠ b)
    (hq : q < dim) (c : Bool) :
    uc_eval (SWAP a b : BaseUCom dim) * BaseUCom.proj q dim c * uc_eval (SWAP a b : BaseUCom dim)
      = BaseUCom.proj (swapFn a b q) dim c := by
  show uc_eval (SWAP a b : BaseUCom dim) * pad_u dim q (BaseUCom.bool_to_matrix c)
        * uc_eval (SWAP a b : BaseUCom dim) = pad_u dim (swapFn a b q) (BaseUCom.bool_to_matrix c)
  exact swap_conj_pad_u a b q ha hb hab hq (BaseUCom.bool_to_matrix c)

/-- **`BitFixed q b ρ`** — qubit `q` of the density matrix `ρ` already carries the definite value
    `b`: the projector `proj q dim b` sandwiches `ρ` to itself.  (Matches the `.conjTranspose`
    convention of `c_eval_measure`/`c_eval_embedU`.) -/
def BitFixed {dim : Nat} (q : Nat) (b : Bool) (ρ : DensityMat dim) : Prop :=
  BaseUCom.proj q dim b * ρ * (BaseUCom.proj q dim b).conjTranspose = ρ

/-- Left half of `BitFixed`: `proj q dim b * ρ = ρ`.  From `P ρ Pᴴ = ρ` and `P·P = P`:
    `P ρ = P (P ρ Pᴴ) = (P P) ρ Pᴴ = P ρ Pᴴ = ρ`. -/
theorem bitFixed_left {dim : Nat} (q : Nat) (b : Bool) (ρ : DensityMat dim)
    (h : BitFixed q b ρ) : BaseUCom.proj q dim b * ρ = ρ := by
  unfold BitFixed at h
  have hPP : BaseUCom.proj q dim b * BaseUCom.proj q dim b = BaseUCom.proj q dim b :=
    BaseUCom.proj_mul_proj q dim b
  calc BaseUCom.proj q dim b * ρ
      = BaseUCom.proj q dim b * (BaseUCom.proj q dim b * ρ * (BaseUCom.proj q dim b).conjTranspose) :=
        by rw [h]
    _ = (BaseUCom.proj q dim b * BaseUCom.proj q dim b) * ρ * (BaseUCom.proj q dim b).conjTranspose :=
        by simp only [Matrix.mul_assoc]
    _ = BaseUCom.proj q dim b * ρ * (BaseUCom.proj q dim b).conjTranspose := by
        rw [hPP]
    _ = ρ := h

/-- Right half of `BitFixed`: `ρ * proj q dim b = ρ`.  From `P ρ Pᴴ = ρ`, `Pᴴ = P`, `P·P = P`:
    `ρ P = (P ρ Pᴴ) P = P ρ (Pᴴ P) = P ρ (P P) = P ρ P = P ρ Pᴴ = ρ`. -/
theorem bitFixed_right {dim : Nat} (q : Nat) (b : Bool) (ρ : DensityMat dim)
    (h : BitFixed q b ρ) : ρ * BaseUCom.proj q dim b = ρ := by
  have hself : (BaseUCom.proj q dim b).conjTranspose = BaseUCom.proj q dim b := proj_conjTranspose q b
  unfold BitFixed at h
  calc ρ * BaseUCom.proj q dim b
      = (BaseUCom.proj q dim b * ρ * (BaseUCom.proj q dim b).conjTranspose) * BaseUCom.proj q dim b :=
        by rw [h]
    _ = BaseUCom.proj q dim b * ρ
          * ((BaseUCom.proj q dim b).conjTranspose * BaseUCom.proj q dim b) := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc]
    _ = BaseUCom.proj q dim b * ρ
          * (BaseUCom.proj q dim b * BaseUCom.proj q dim b) := by rw [hself]
    _ = BaseUCom.proj q dim b * ρ * BaseUCom.proj q dim b := by rw [BaseUCom.proj_mul_proj]
    _ = BaseUCom.proj q dim b * ρ * (BaseUCom.proj q dim b).conjTranspose := by rw [hself]
    _ = ρ := h

/-- Helper: `SWAP a b` fixes the product of the two `false`-projectors on wires `a`, `b`.
    On a basis column `f`, the double projector kills every `f` with `f a = true` or `f b = true`;
    the survivors have `f a = f b = false`, which the transposition `swapFn a b` leaves invariant, so
    `SWAP` acts as the identity on them. -/
theorem swap_proj_both_false {dim : Nat} (a b : Nat) (ha : a < dim) (hb : b < dim) (hab : a ≠ b) :
    uc_eval (SWAP a b : BaseUCom dim)
        * (BaseUCom.proj a dim false * BaseUCom.proj b dim false)
      = BaseUCom.proj a dim false * BaseUCom.proj b dim false := by
  apply matrix_eq_of_f_to_vec_action
  intro f
  rw [Matrix.mul_assoc, Matrix.mul_assoc]
  -- Reduce the two `false`-projectors on the basis column.
  rw [proj_false_on_f_to_vec dim b hb f]
  by_cases hfb : f b
  · -- `f b = true`: the b-projector already kills the column; both sides are 0.
    rw [if_pos hfb, Matrix.mul_zero, Matrix.mul_zero]
  · rw [if_neg hfb, proj_false_on_f_to_vec dim a ha f]
    by_cases hfa : f a
    · rw [if_pos hfa, Matrix.mul_zero]
    · rw [if_neg hfa, swap_f_to_vec a b ha hb hab f]
      -- Survivors have `f a = f b = false`; `f ∘ swapFn a b = f`.
      have hfa' : f a = false := Bool.not_eq_true _ |>.mp hfa
      have hfb' : f b = false := Bool.not_eq_true _ |>.mp hfb
      congr 1
      funext k
      simp only [swapFn]
      by_cases hka : k = a
      · subst hka; rw [if_pos rfl, hfb', hfa']
      · by_cases hkb : k = b
        · subst hkb; rw [if_neg (Ne.symm hab), if_pos rfl, hfa', hfb']
        · rw [if_neg hka, if_neg hkb]

/-- **(F4) SWAP is invisible when both its wires are bit-fixed to `false`.**  If both `a` and `b`
    carry the definite value `false` in `ρ`, then `c_eval (embedU (SWAP a b)) ρ = ρ`.  Proof:
    write `ρ = P ρ Pᴴ` with `P = proj a false · proj b false` (via `bitFixed_left`/`bitFixed_right`,
    the two projectors commuting on distinct wires), then `SWAP·P = P` (`swap_proj_both_false`) and
    `SWAP` is self-adjoint. -/
theorem swap_fixes_bitFixed_zero {dim : Nat} (a b : Nat) (ha : a < dim) (hb : b < dim) (hab : a ≠ b)
    (ρ : DensityMat dim) (hA : BitFixed a false ρ) (hB : BitFixed b false ρ) :
    BaseCom.c_eval (Com.embedU (SWAP a b : BaseUCom dim)) ρ = ρ := by
  set S := uc_eval (SWAP a b : BaseUCom dim) with hSdef
  set Pa := BaseUCom.proj a dim false with hPa
  set Pb := BaseUCom.proj b dim false with hPb
  -- `ρ = (Pa*Pb) * ρ * (Pa*Pb)ᴴ`.
  have hPaρ : Pa * ρ = ρ := bitFixed_left a false ρ hA
  have hρPb : ρ * Pb = ρ := bitFixed_right b false ρ hB
  have hshell : (Pa * Pb) * ρ * (Pa * Pb).conjTranspose = ρ := by
    rw [Matrix.conjTranspose_mul]
    calc (Pa * Pb) * ρ * (Pb.conjTranspose * Pa.conjTranspose)
        = Pa * (Pb * ρ) * Pb.conjTranspose * Pa.conjTranspose := by
          simp only [Matrix.mul_assoc]
      -- Pb commutes with ρ from the RIGHT via `hρPb`, but here Pb is on the LEFT; use hB directly.
      _ = Pa * (Pb * ρ * Pb.conjTranspose) * Pa.conjTranspose := by simp only [Matrix.mul_assoc]
      _ = Pa * ρ * Pa.conjTranspose := by rw [hB]
      _ = ρ := hA
  -- Now unfold the density action and reduce with `swap_proj_both_false` + self-adjointness.
  rw [BaseCom.c_eval_embedU]
  have hSself : S.conjTranspose = S := by rw [hSdef]; exact swap_self_adjoint a b ha hb hab
  have hSP : S * (Pa * Pb) = Pa * Pb := by rw [hSdef, hPa, hPb]; exact swap_proj_both_false a b ha hb hab
  calc S * ρ * S.conjTranspose
      = S * ((Pa * Pb) * ρ * (Pa * Pb).conjTranspose) * S.conjTranspose := by rw [hshell]
    _ = (S * (Pa * Pb)) * ρ * ((S * (Pa * Pb)).conjTranspose) := by
        simp only [Matrix.conjTranspose_mul, hSself, Matrix.mul_assoc]
    _ = (Pa * Pb) * ρ * ((Pa * Pb).conjTranspose) := by rw [hSP]
    _ = ρ := hshell

/-- **(F3) SWAP relocates a measurement.**  Measuring wire `b` equals: SWAP `a↔b`, measure wire
    `a`, SWAP `a↔b` back.  Proof: unfold both `c_eval_measure` and `c_eval_embedU`, insert the two
    `SWAP·SWAP = 1` cancellations so each outcome term becomes `(S·proj a c·S) ρ (S·proj a c·S)ᴴ`,
    and `S·proj a c·S = proj b c` by `swap_proj_relocate` (`swapFn a b a = b`). -/
theorem swap_measure_relocate {dim : Nat} (a b : Nat) (ha : a < dim) (hb : b < dim) (hab : a ≠ b)
    (ρ : DensityMat dim) :
    BaseCom.c_eval (BaseCom.measure b) ρ
      = BaseCom.c_eval (Com.embedU (SWAP a b : BaseUCom dim))
          (BaseCom.c_eval (BaseCom.measure a)
            (BaseCom.c_eval (Com.embedU (SWAP a b : BaseUCom dim)) ρ)) := by
  set S := uc_eval (SWAP a b : BaseUCom dim) with hSdef
  have hSself : S.conjTranspose = S := by rw [hSdef]; exact swap_self_adjoint a b ha hb hab
  have hSS : S * S = 1 := by rw [hSdef]; exact swap_involution a b ha hb hab
  -- `swapFn a b a = b`.
  have hσa : swapFn a b a = b := by simp only [swapFn, if_pos]
  -- Relocation of the `a`-projector: `S · proj a c · S = proj b c`.
  have hreloc : ∀ c : Bool, S * BaseUCom.proj a dim c * S = BaseUCom.proj b dim c := by
    intro c
    have := swap_proj_relocate a b a ha hb hab ha c
    rw [hσa] at this
    rw [hSdef]; exact this
  -- Per-outcome term equality: `S·(proj a c · (S ρ S) · (proj a c)ᴴ)·S = proj b c · ρ · (proj b c)ᴴ`.
  have hterm : ∀ c : Bool,
      S * (BaseUCom.proj a dim c * (S * ρ * S.conjTranspose)
              * (BaseUCom.proj a dim c).conjTranspose) * S.conjTranspose
        = BaseUCom.proj b dim c * ρ * (BaseUCom.proj b dim c).conjTranspose := by
    intro c
    rw [hSself]
    have hbc : (BaseUCom.proj b dim c).conjTranspose = BaseUCom.proj b dim c := proj_conjTranspose b c
    have hac : (BaseUCom.proj a dim c).conjTranspose = BaseUCom.proj a dim c := proj_conjTranspose a c
    rw [hac, hbc]
    -- Regroup: S (Pa (S ρ S) Pa) S = (S Pa S) ρ (S Pa S), using S·S = 1 between the inner factors.
    calc S * (BaseUCom.proj a dim c * (S * ρ * S) * BaseUCom.proj a dim c) * S
        = (S * BaseUCom.proj a dim c * S) * ρ * (S * BaseUCom.proj a dim c * S)
            + 0 := by
          rw [add_zero]
          -- pure associativity + two `S*S = 1` cancellations
          have e1 : S * (BaseUCom.proj a dim c * (S * ρ * S) * BaseUCom.proj a dim c) * S
              = (S * BaseUCom.proj a dim c) * (S * ρ * S) * (BaseUCom.proj a dim c * S) := by
            simp only [Matrix.mul_assoc]
          rw [e1]
          have e2 : (S * BaseUCom.proj a dim c) * (S * ρ * S) * (BaseUCom.proj a dim c * S)
              = (S * BaseUCom.proj a dim c * S) * ρ * (S * BaseUCom.proj a dim c * S) := by
            simp only [Matrix.mul_assoc]
          rw [e2]
      _ = BaseUCom.proj b dim c * ρ * BaseUCom.proj b dim c := by rw [add_zero, hreloc c]
  -- Assemble: RHS outcome-sum → LHS via the two per-outcome equalities.
  rw [BaseCom.c_eval_embedU, BaseCom.c_eval_measure, BaseCom.c_eval_embedU, BaseCom.c_eval_measure]
  -- Refold `uc_eval (SWAP a b)` back to `S`, distribute the outer SWAP over the two-outcome sum.
  rw [← hSdef, Matrix.mul_add, Matrix.add_mul, hterm true, hterm false]

#verify_clean swap_proj_relocate
#verify_clean bitFixed_left
#verify_clean bitFixed_right
#verify_clean swap_proj_both_false
#verify_clean swap_fixes_bitFixed_zero
#verify_clean swap_measure_relocate

end FormalRV.QFT.RecycledQFT.Support.SwapRelocation
