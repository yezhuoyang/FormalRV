/-
  FormalRV.Shor.CFS.EHTwoRegIQFT — the two-register QFT acting on a MIDDLE window, for the welded EH
  circuit.

  The welded gate `selectTruncEHModexpOf` holds the concatenated `x`/`y` registers in the window
  `[gidney25Dim, gidney25Dim + nx+ny)`, with the Gidney data below and the guard scratch above.  To
  apply the Ekerå–Håstad two-register inverse-QFT (`IQFT nx ⊗ IQFT ny`) to that window, we lift the
  leading two-register circuit `TwoRegisterQFT.twoRegQFT nx ny` to the middle via the SAME
  shift/control-kron composition used by `MidRegisterIQFT.uc_eval_IQFT_kron_mid`, then compose with the
  tensor law `uc_eval_twoRegQFT_kron` to obtain the explicit `IQFT_matrix nx ⊗ IQFT_matrix ny` action on
  the two sub-registers.

  Contents:
    • `uc_eval_twoRegQFT_kron_mid`  — `twoRegQFT nx ny` shifted to start at qubit `a`, in a
      `data(a) ; window(nx+ny) ; scratch(anc)` layout, acts as `twoRegQFT` on the window, identity on
      data/scratch.
    • `uc_eval_twoRegQFT_mid_split` — with the window itself a tensor `ψx ⊗ ψy`, the action is the
      explicit `data ⊗ (IQFT_matrix nx · ψx) ⊗ (IQFT_matrix ny · ψy) ⊗ scratch`.

  Pure reuse (`map_qubits_comp`, the shift/control-kron lemmas, `uc_eval_twoRegQFT_kron`).  No
  `sorry`/`admit`/`native_decide`/new axioms.
-/
import FormalRV.Shor.CFS.MidRegisterIQFT

namespace FormalRV.CFS

open FormalRV.Framework (uc_eval kron_vec basis_vector kron_vec_smul_left kron_vec_smul_right)
open FormalRV.SQIRPort (map_qubits IQFT_matrix uc_eval_control_register_circuit_kron_vec
  kron_vec_sum_left kron_vec_sum_right)
open FormalRV.QFT.TwoRegisterQFT (twoRegQFT twoRegQFT_wellTyped uc_eval_twoRegQFT_kron
  uc_eval_map_qubits_shift_kron_vec wellTyped_map_qubits_id_embed)
open scoped BigOperators

/-- **★ Two-register QFT on a MIDDLE window.**  `twoRegQFT nx ny` shifted to start at qubit `a`
    (`map_qubits (·+a)`), inside a `data(a) ; window(nx+ny) ; scratch(anc)` layout, acts as
    `twoRegQFT nx ny` on the window factor and the identity on `data` and `scratch`.  Same composition
    as `uc_eval_IQFT_kron_mid`, with `twoRegQFT` in place of `IQFT`. -/
theorem uc_eval_twoRegQFT_kron_mid (a nx ny anc : Nat) (hnx : 0 < nx) (hny : 0 < ny)
    (left : Matrix (Fin (2 ^ a)) (Fin 1) ℂ) (mid : Matrix (Fin (2 ^ (nx + ny))) (Fin 1) ℂ)
    (right : Matrix (Fin (2 ^ anc)) (Fin 1) ℂ) :
    uc_eval (map_qubits (fun q => a + q) (twoRegQFT nx ny)
          : FormalRV.Framework.BaseUCom (a + ((nx + ny) + anc)))
        * kron_vec left (kron_vec mid right)
      = kron_vec left (kron_vec (uc_eval (twoRegQFT nx ny) * mid) right) := by
  have hcomp : (map_qubits (fun q => a + q) (twoRegQFT nx ny)
        : FormalRV.Framework.BaseUCom (a + ((nx + ny) + anc)))
      = map_qubits (fun q => a + q)
          (map_qubits (fun q => q) (twoRegQFT nx ny)
            : FormalRV.Framework.BaseUCom ((nx + ny) + anc)) :=
    (map_qubits_comp (fun q => a + q) (fun q => q) (twoRegQFT nx ny)).symm
  rw [hcomp,
      uc_eval_map_qubits_shift_kron_vec
        (map_qubits (fun q => q) (twoRegQFT nx ny)
          : FormalRV.Framework.BaseUCom ((nx + ny) + anc))
        (wellTyped_map_qubits_id_embed (by omega) (twoRegQFT nx ny)
          (twoRegQFT_wellTyped nx ny hnx hny))
        left (kron_vec mid right),
      uc_eval_control_register_circuit_kron_vec (twoRegQFT nx ny)
        (twoRegQFT_wellTyped nx ny hnx hny) mid right]

/-- **★★ Two-register IQFT on a middle window, EXPLICIT tensor form.**  When the window is itself the
    tensor `ψx ⊗ ψy` of the two sub-registers, the shifted `twoRegQFT nx ny` yields the explicit
    `data ⊗ (IQFT_matrix nx · ψx) ⊗ (IQFT_matrix ny · ψy) ⊗ scratch` — each sub-register inverse-QFT'd
    independently.  This is the product-kernel action the two-register Born marginal reads off. -/
theorem uc_eval_twoRegQFT_mid_split (a nx ny anc : Nat) (hnx : 0 < nx) (hny : 0 < ny)
    (left : Matrix (Fin (2 ^ a)) (Fin 1) ℂ) (ψx : Matrix (Fin (2 ^ nx)) (Fin 1) ℂ)
    (ψy : Matrix (Fin (2 ^ ny)) (Fin 1) ℂ) (right : Matrix (Fin (2 ^ anc)) (Fin 1) ℂ) :
    uc_eval (map_qubits (fun q => a + q) (twoRegQFT nx ny)
          : FormalRV.Framework.BaseUCom (a + ((nx + ny) + anc)))
        * kron_vec left (kron_vec (kron_vec ψx ψy) right)
      = kron_vec left (kron_vec (kron_vec (IQFT_matrix nx * ψx) (IQFT_matrix ny * ψy)) right) := by
  rw [uc_eval_twoRegQFT_kron_mid a nx ny anc hnx hny left (kron_vec ψx ψy) right,
      uc_eval_twoRegQFT_kron nx ny hnx hny ψx ψy]

/-- **Inner bilinear IQFT expansion.**  The tensor of the two inverse-QFT'd basis states expands into
    the double Fourier sum with the PRODUCT kernel `IQFT_matrix nx j⟨x⟩ · IQFT_matrix ny k⟨y⟩`.  Reuses
    `IQFT_matrix_mul_basis_sum` per register + kron bilinearity. -/
theorem kron_two_basis_iqft (nx ny x y : Nat) (hx : x < 2 ^ nx) (hy : y < 2 ^ ny) :
    kron_vec (IQFT_matrix nx * basis_vector (2 ^ nx) x) (IQFT_matrix ny * basis_vector (2 ^ ny) y)
      = ∑ j : Fin (2 ^ nx), ∑ k : Fin (2 ^ ny),
          (IQFT_matrix nx j ⟨x, hx⟩ * IQFT_matrix ny k ⟨y, hy⟩)
            • kron_vec (basis_vector (2 ^ nx) j.val) (basis_vector (2 ^ ny) k.val) := by
  rw [IQFT_matrix_mul_basis_sum nx ⟨x, hx⟩, IQFT_matrix_mul_basis_sum ny ⟨y, hy⟩, kron_vec_sum_left]
  apply Finset.sum_congr rfl; intro j _
  rw [kron_vec_smul_left, kron_vec_sum_right, Finset.smul_sum]
  apply Finset.sum_congr rfl; intro k _
  rw [kron_vec_smul_right, smul_smul]

/-- **★★★ TWO-REGISTER MIDDLE-WINDOW IQFT BASIS EXPANSION.**  The lifted two-register inverse-QFT on
    the middle window, applied to `left ⊗ (|x⟩ ⊗ |y⟩) ⊗ data` (grouped middle), yields the explicit
    double Fourier superposition with the PRODUCT kernel `IQFT_matrix nx j⟨x⟩ · IQFT_matrix ny k⟨y⟩`
    over outcomes `(j,k)`, the two exponent windows overwritten to `j`,`k`.  Reuses
    `uc_eval_twoRegQFT_mid_split` (no new QFT proof) + `kron_two_basis_iqft` + kron bilinearity. -/
theorem ehTwoRegIQFT_expand (pre nx ny anc x y : Nat) (hnx : 0 < nx) (hny : 0 < ny)
    (hx : x < 2 ^ nx) (hy : y < 2 ^ ny)
    (left : Matrix (Fin (2 ^ pre)) (Fin 1) ℂ) (data : Matrix (Fin (2 ^ anc)) (Fin 1) ℂ) :
    uc_eval (map_qubits (fun q => pre + q) (twoRegQFT nx ny)
          : FormalRV.Framework.BaseUCom (pre + ((nx + ny) + anc)))
        * kron_vec left (kron_vec (kron_vec (basis_vector (2 ^ nx) x) (basis_vector (2 ^ ny) y)) data)
      = ∑ j : Fin (2 ^ nx), ∑ k : Fin (2 ^ ny),
          (IQFT_matrix nx j ⟨x, hx⟩ * IQFT_matrix ny k ⟨y, hy⟩)
            • kron_vec left (kron_vec (kron_vec (basis_vector (2 ^ nx) j.val)
                (basis_vector (2 ^ ny) k.val)) data) := by
  rw [uc_eval_twoRegQFT_mid_split pre nx ny anc hnx hny left (basis_vector (2 ^ nx) x)
        (basis_vector (2 ^ ny) y) data,
      kron_two_basis_iqft nx ny x y hx hy,
      kron_vec_sum_left, kron_vec_sum_right]
  apply Finset.sum_congr rfl; intro j _
  rw [kron_vec_sum_left, kron_vec_sum_right]
  apply Finset.sum_congr rfl; intro k _
  rw [kron_vec_smul_left, kron_vec_smul_right]

#verify_clean uc_eval_twoRegQFT_kron_mid
#verify_clean uc_eval_twoRegQFT_mid_split
#verify_clean kron_two_basis_iqft
#verify_clean ehTwoRegIQFT_expand

end FormalRV.CFS
