/-
  FormalRV.Shor.CFS.MidRegisterIQFT — a REUSABLE "inverse-QFT on a middle register" action lemma.

  The masked period-finding circuit applies `SQIRPort.IQFT m` to the EXPONENT register, which sits in
  the MIDDLE of the layout (`data ; exponent(m) ; scratch`).  The existing `uc_eval_map_qubits_shift_kron_vec`
  only handles a TRAILING register (nothing above), and `uc_eval_control_register_circuit_kron_vec` only a
  LEADING one.  This file composes the two — EXACTLY as `QFT.BitReverseAdapter.bit_reversal_adapter_kron_mid`
  does for the bit-reversal swaps — to obtain the middle-factor action:

      uc_eval (map_qubits (·+a) (IQFT m)) * (left ⊗ mid ⊗ right) = left ⊗ ((uc_eval (IQFT m) * mid) ⊗ right)

  and, via `iqft_correct`, the explicit `IQFT_matrix m`-on-`mid` form.  No new QFT framework — pure reuse of
  the shift/control kron lemmas + a structural `map_qubits` composition lemma.  No sorry / axiom / native_decide.
-/
import FormalRV.QFT.IQFTCorrectness
import FormalRV.QFT.IQFTCircuitCorrectness.CountdownOutputAndBitReversal
import FormalRV.QPE.PhaseKickback.ControlFactorization
import FormalRV.QPE.PhaseKickback.ControlSideLinearity
import FormalRV.QFT.TwoRegisterQFT.Circuit
import FormalRV.QPE.PhaseKickback.PadEquivBridge
import FormalRV.Arithmetic.Correctness
import FormalRV.Verifier.ProofGate

namespace FormalRV.CFS

open FormalRV.Framework (uc_eval f_to_vec basis_vector kron_vec f_to_vec_kron_split funbool_to_nat
  funbool_to_nat_lt kron_vec_smul_left kron_vec_smul_right basis_vector_eq_f_to_vec_nat nat_to_funbool)
open FormalRV.SQIRPort (map_qubits IQFT uc_eval_control_register_circuit_kron_vec vec_eq_sum_basis
  IQFT_matrix iqft_correct iqft_wellTyped IQFT_matrix_mul_basis_apply f_to_vec_congr
  kron_vec_sum_left kron_vec_sum_right)
open FormalRV.QFT.TwoRegisterQFT (uc_eval_map_qubits_shift_kron_vec wellTyped_map_qubits_id_embed)
open scoped BigOperators

/-- **`map_qubits` composition** (structural): remapping by `h` then by `g` is remapping by `g ∘ h`.
    The dimension indices are phantom (`map_qubits` recurses on the `UCom` term, not the dim), so this is
    a plain structural induction. -/
theorem map_qubits_comp {U : Nat → Type} {d0 d1 d2 : Nat} (g h : Nat → Nat)
    (c : FormalRV.Framework.UCom U d0) :
    (map_qubits g (map_qubits h c : FormalRV.Framework.UCom U d1) : FormalRV.Framework.UCom U d2)
      = (map_qubits (fun q => g (h q)) c : FormalRV.Framework.UCom U d2) := by
  induction c with
  | seq c₁ c₂ ih₁ ih₂ => simp only [map_qubits, ih₁, ih₂]
  | app1 u n => rfl
  | app2 u m n => rfl
  | app3 u m n p => rfl

/-- **★ Inverse-QFT on a MIDDLE register.**  `IQFT m` shifted to start at qubit `a` (`map_qubits (·+a)`),
    inside a `data(a) ; middle(m) ; scratch(anc)` layout, acts as `IQFT` on the middle factor and the
    identity on `data` and `scratch`.  Reuses `uc_eval_map_qubits_shift_kron_vec` (skip `left`) then
    `uc_eval_control_register_circuit_kron_vec` (act on `mid`, id on `right`) — the same composition as
    `bit_reversal_adapter_kron_mid`. -/
theorem uc_eval_IQFT_kron_mid (a m anc : Nat) (hm : 0 < m)
    (left : Matrix (Fin (2 ^ a)) (Fin 1) ℂ) (mid : Matrix (Fin (2 ^ m)) (Fin 1) ℂ)
    (right : Matrix (Fin (2 ^ anc)) (Fin 1) ℂ) :
    uc_eval (map_qubits (fun q => a + q) (IQFT m) : FormalRV.Framework.BaseUCom (a + (m + anc)))
        * kron_vec left (kron_vec mid right)
      = kron_vec left (kron_vec (uc_eval (IQFT m) * mid) right) := by
  have hcomp : (map_qubits (fun q => a + q) (IQFT m) : FormalRV.Framework.BaseUCom (a + (m + anc)))
      = map_qubits (fun q => a + q)
          (map_qubits (fun q => q) (IQFT m) : FormalRV.Framework.BaseUCom (m + anc)) :=
    (map_qubits_comp (fun q => a + q) (fun q => q) (IQFT m)).symm
  rw [hcomp,
      uc_eval_map_qubits_shift_kron_vec
        (map_qubits (fun q => q) (IQFT m) : FormalRV.Framework.BaseUCom (m + anc))
        (wellTyped_map_qubits_id_embed (by omega) (IQFT m) (iqft_wellTyped m hm))
        left (kron_vec mid right),
      uc_eval_control_register_circuit_kron_vec (IQFT m) (iqft_wellTyped m hm) mid right]

/-- **`IQFT_matrix` on a basis state = explicit Fourier sum.**  `IQFT_matrix m · |x⟩ = ∑_y (IQFT_matrix m y x)·|y⟩`
    — the amplitude on outcome `|y⟩` is exactly the matrix entry `IQFT_matrix m y x = (1/√2^m)·exp(-2πi·x·y/2^m)`. -/
theorem IQFT_matrix_mul_basis_sum (m : Nat) (x : Fin (2 ^ m)) :
    IQFT_matrix m * basis_vector (2 ^ m) x.val
      = ∑ y : Fin (2 ^ m), IQFT_matrix m y x • basis_vector (2 ^ m) y.val := by
  conv_lhs => rw [vec_eq_sum_basis (2 ^ m) (IQFT_matrix m * basis_vector (2 ^ m) x.val)]
  apply Finset.sum_congr rfl
  intro y _
  rw [IQFT_matrix_mul_basis_apply m x y]

/-- Overwrite the `m`-bit window `[a, a+m)` of a funbool `f` with the MSB-first bits (`nat_to_funbool`)
    of `y`, leaving everything else (`< a` and `≥ a+m`) unchanged.  The post-IQFT basis states differ from
    the pre-IQFT output exactly by this window overwrite (exponent register ↦ Fourier outcome `y`). -/
def overwriteWindow (a m : Nat) (f : Nat → Bool) (y : Nat) : Nat → Bool :=
  fun p => if p < a then f p else if p < a + m then nat_to_funbool m y (p - a) else f p

/-- **Reassemble** a `data ⊗ |y⟩ ⊗ scratch` tensor into a single basis state whose middle window holds
    `y`.  The reverse of the two `f_to_vec_kron_split`s, matching the window bits via `f_to_vec_congr`. -/
theorem kron_expWindow_reassemble (a m : Nat) (f : Nat → Bool) (y : Nat) (hy : y < 2 ^ m) :
    kron_vec (f_to_vec a f)
        (kron_vec (basis_vector (2 ^ m) y) (f_to_vec m (fun i => f (a + (m + i)))))
      = f_to_vec (a + (m + m)) (overwriteWindow a m f y) := by
  rw [basis_vector_eq_f_to_vec_nat m y hy,
      f_to_vec_kron_split a (m + m) (overwriteWindow a m f y),
      f_to_vec_kron_split m m (fun j => overwriteWindow a m f y (a + j))]
  congr 1
  · exact f_to_vec_congr a f (overwriteWindow a m f y)
      (fun i hi => by simp only [overwriteWindow, if_pos hi])
  · congr 1
    · exact f_to_vec_congr m (nat_to_funbool m y) (fun j => overwriteWindow a m f y (a + j))
        (fun j hj => by
          simp only [overwriteWindow]
          rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left])
    · exact f_to_vec_congr m (fun i => f (a + (m + i)))
        (fun i => overwriteWindow a m f y (a + (m + i)))
        (fun i _ => by
          simp only [overwriteWindow]
          rw [if_neg (by omega), if_neg (by omega)])

/-- **★★ Inverse-QFT on the exponent WINDOW, explicit Fourier expansion.**  Applying `IQFT m` (shifted to
    start at qubit `a`) to a basis state `f` in a `data(a) ; window(m) ; scratch(m)` layout produces the
    explicit finite superposition over outcomes `y`: the amplitude on the basis state with the window
    OVERWRITTEN to `y` is exactly the matrix entry `IQFT_matrix m y v`, where `v = funbool_to_nat m (window
    bits of f)` is the window's numeric (MSB-first) value.  Same circuit, no approximation — the honest
    per-basis action of the actual shifted `IQFT`. -/
theorem uc_eval_IQFT_expWindow_sum (a m : Nat) (hm : 0 < m) (f : Nat → Bool) :
    uc_eval (map_qubits (fun q => a + q) (IQFT m) : FormalRV.Framework.BaseUCom (a + (m + m)))
        * f_to_vec (a + (m + m)) f
      = ∑ y : Fin (2 ^ m),
          IQFT_matrix m y ⟨funbool_to_nat m (fun j => f (a + j)), funbool_to_nat_lt m _⟩
            • f_to_vec (a + (m + m)) (overwriteWindow a m f y.val) := by
  rw [f_to_vec_kron_split a (m + m) f, f_to_vec_kron_split m m (fun j => f (a + j)),
      uc_eval_IQFT_kron_mid a m m hm, iqft_correct m hm]
  have hmid : IQFT_matrix m * f_to_vec m (fun j => f (a + j))
      = ∑ y : Fin (2 ^ m),
          IQFT_matrix m y ⟨funbool_to_nat m (fun j => f (a + j)), funbool_to_nat_lt m _⟩
            • basis_vector (2 ^ m) y.val := by
    have hbv : f_to_vec m (fun j => f (a + j))
        = basis_vector (2 ^ m) (funbool_to_nat m (fun j => f (a + j))) := rfl
    rw [hbv, IQFT_matrix_mul_basis_sum m
      ⟨funbool_to_nat m (fun j => f (a + j)), funbool_to_nat_lt m _⟩]
  rw [hmid, kron_vec_sum_left, kron_vec_sum_right]
  apply Finset.sum_congr rfl
  intro y _
  rw [kron_vec_smul_left, kron_vec_smul_right]
  congr 1
  exact kron_expWindow_reassemble a m f y.val y.isLt

#verify_clean map_qubits_comp
#verify_clean uc_eval_IQFT_kron_mid
#verify_clean IQFT_matrix_mul_basis_sum
#verify_clean kron_expWindow_reassemble
#verify_clean uc_eval_IQFT_expWindow_sum

end FormalRV.CFS
