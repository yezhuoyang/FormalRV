/-
  FormalRV.Shor.TwoRegWindowedModexpLadder — Task 3C: the syntactic two-register controlled
  modular-exponentiation ladder and its full-footprint basis action.

  The ladder is `controlled_powers familty (a+b)` over the combined control register `[0, a+b)`:
    • control `q < a`     drives the shifted mod-N multiplier by `g^(2^(a-q-1)) % N` (inverse
      `ginv^(2^(a-q-1)) % N`);
    • control `q = a+r`   drives it by `y_inv^(2^(b-r-1)) % N` (inverse `y_inv_inv^(2^(b-r-1)) % N`).
  Each multiplier is lifted ABOVE the control register by `map_qubits (·+(a+b))` over `Gate.toUCom foot`,
  so the q=0-capable per-step bridge `controlled_mapShift_windowedModNMul_basis_action` applies at every
  control wire (no dummy qubit; no use of the old `shiftGate` controlled theorem).

  HEADLINE `twoRegWindowedModexpLadder_basis_action`: from `|x⟩|y⟩ ⊗ |mulInputOf 1⟩` the ladder produces
  `|x⟩|y⟩ ⊗ |mulInputOf ((g^x · y_inv^y) % N)⟩` — over the ACTUAL (large) `mulInputOf` footprint, NOT a
  compact `twoRegOracleState` (Task 4).  Honest assumptions only: `0<w`, `numWin*w=bits`, `1<N`,
  `2*N ≤ 2^bits`, `g*ginv%N=1`, `y_inv*y_inv_inv%N=1` (y_inv NOT assumed self-inverse).

  Reuse only: `controlled_mapShift_windowedModNMul_basis_action` (Task 3A),
  `twoReg_prod_reduced_controlBit_collapse_mod` (Task 3C.1), `mul_pow_mod_one`,
  `uc_eval_controlled_powers_succ`/`uc_eval_controlled_powers_zero_eq_one`.  No `sorry`/axioms/native.
-/
import FormalRV.Shor.CtrlWindowedModNMulStep
import FormalRV.QPE.PhaseKickback.ControlBitProductCollapse
import FormalRV.QPE.QPE
import FormalRV.Arithmetic.ModExp.ModExpCorrectness
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.TwoRegWindowedModexpLadder

open FormalRV.Framework FormalRV.BQAlgo
open FormalRV.Framework.BaseUCom (control controlled_powers uc_eval_controlled_powers_succ
  uc_eval_controlled_powers_zero_eq_one)
open FormalRV.SQIRPort (map_qubits controlBit controlBitNat)
open FormalRV.Framework (kron_vec_combine)
open FormalRV.Shor.WindowedCircuit (mulInputOf windowedModNMulGate)
open FormalRV.Shor.WindowedModNMulFootprint (modNMulFoot)
open FormalRV.Shor.CtrlWindowedModNMulStep (controlled_mapShift_windowedModNMul_basis_action)
open FormalRV.QPE.ControlBitProductCollapse (twoReg_prod_reduced_controlBit_collapse_mod)

/-- The `(constant, inverse-constant)` driven by control wire `i`, already reduced mod `N`. -/
def ladderConst (g ginv y_inv y_inv_inv N a b i : Nat) : Nat × Nat :=
  if i < a then (g ^ 2 ^ (a - i - 1) % N, ginv ^ 2 ^ (a - i - 1) % N)
  else (y_inv ^ 2 ^ (b - (i - a) - 1) % N, y_inv_inv ^ 2 ^ (b - (i - a) - 1) % N)

/-- The uncontrolled multiplier family passed to `controlled_powers`: the `i`-th gate is the mod-N
    multiplier by `(ladderConst … i).1`, lifted ABOVE the `a+b` control wires by `map_qubits (·+(a+b))`. -/
noncomputable def ladderFamily (w bits N numWin g ginv y_inv y_inv_inv a b : Nat) :
    Nat → BaseUCom ((a + b) + modNMulFoot w bits numWin) :=
  fun i => map_qubits (fun r => (a + b) + r)
    (Gate.toUCom (modNMulFoot w bits numWin)
      (windowedModNMulGate w bits N numWin
        (ladderConst g ginv y_inv y_inv_inv N a b i).1
        (ladderConst g ginv y_inv y_inv_inv N a b i).2))

/-- The full syntactic ladder over the `a+b` control wires. -/
noncomputable def twoRegWindowedModexpLadder (w bits N numWin g ginv y_inv y_inv_inv a b : Nat) :
    BaseUCom ((a + b) + modNMulFoot w bits numWin) :=
  controlled_powers (ladderFamily w bits N numWin g ginv y_inv y_inv_inv a b) (a + b)

/-- The running residue after the first `n` controlled steps (reduced product over the set control
    bits of the combined basis `|x⟩|y⟩`). -/
noncomputable def ladderAccProd (g ginv y_inv y_inv_inv N a b : Nat)
    (x : Fin (2 ^ a)) (y : Fin (2 ^ b)) (n : Nat) : Nat :=
  (∏ q ∈ Finset.range n,
    (ladderConst g ginv y_inv y_inv_inv N a b q).1 ^
      (if h : q < a + b then controlBitNat (a + b) q h (kron_vec_combine x y) else 0)) % N

/-- `modNMulFoot` is always positive. -/
theorem modNMulFoot_pos (w bits numWin : Nat) : 0 < modNMulFoot w bits numWin := by
  unfold modNMulFoot; omega

/-- The inverse constant is a residue `< N`. -/
theorem ladderConst_snd_lt (g ginv y_inv y_inv_inv N a b : Nat) (i : Nat) (hN : 0 < N) :
    (ladderConst g ginv y_inv y_inv_inv N a b i).2 < N := by
  unfold ladderConst; split <;> exact Nat.mod_lt _ hN

/-- The constant times its inverse constant is `1` mod `N` (from `g*ginv%N=1` / `y_inv*y_inv_inv%N=1`). -/
theorem ladderConst_inv (g ginv y_inv y_inv_inv N a b : Nat) (i : Nat) (hN1 : 1 < N)
    (hg : g * ginv % N = 1) (hyi : y_inv * y_inv_inv % N = 1) :
    (ladderConst g ginv y_inv y_inv_inv N a b i).1
      * (ladderConst g ginv y_inv y_inv_inv N a b i).2 % N = 1 := by
  unfold ladderConst
  split
  · exact mul_pow_mod_one g ginv N (2 ^ (a - i - 1)) hN1 hg
  · exact mul_pow_mod_one y_inv y_inv_inv N (2 ^ (b - (i - a) - 1)) hN1 hyi

/-- `ladderAccProd … 0 = 1`. -/
theorem ladderAccProd_zero (g ginv y_inv y_inv_inv N a b : Nat)
    (x : Fin (2 ^ a)) (y : Fin (2 ^ b)) (hN1 : 1 < N) :
    ladderAccProd g ginv y_inv y_inv_inv N a b x y 0 = 1 := by
  unfold ladderAccProd
  rw [Finset.prod_range_zero, Nat.mod_eq_of_lt hN1]

/-- `ladderAccProd … n < N`. -/
theorem ladderAccProd_lt (g ginv y_inv y_inv_inv N a b : Nat)
    (x : Fin (2 ^ a)) (y : Fin (2 ^ b)) (n : Nat) (hN : 0 < N) :
    ladderAccProd g ginv y_inv y_inv_inv N a b x y n < N :=
  Nat.mod_lt _ hN

/-- One-step recurrence of the accumulator (the controlled-gate fold), in `c^bit` form. -/
theorem ladderAccProd_succ (g ginv y_inv y_inv_inv N a b : Nat)
    (x : Fin (2 ^ a)) (y : Fin (2 ^ b)) (n : Nat) (hn : n < a + b) :
    ladderAccProd g ginv y_inv y_inv_inv N a b x y (n + 1)
      = ((ladderConst g ginv y_inv y_inv_inv N a b n).1
            ^ controlBitNat (a + b) n hn (kron_vec_combine x y)
          * ladderAccProd g ginv y_inv y_inv_inv N a b x y n) % N := by
  unfold ladderAccProd
  rw [Finset.prod_range_succ, dif_pos hn, Nat.mul_comm]
  exact (Nat.ModEq.mul_left _ (Nat.mod_modEq _ N)).symm

/-- **Step induction:** after `n ≤ a+b` controlled steps the footprint holds `mulInputOf (ladderAccProd n)`. -/
theorem ladder_step (w bits N numWin g ginv y_inv y_inv_inv a b : Nat)
    (x : Fin (2 ^ a)) (y : Fin (2 ^ b))
    (hw : 0 < w) (hbits : numWin * w = bits) (hN1 : 1 < N) (hN2 : 2 * N ≤ 2 ^ bits)
    (hg : g * ginv % N = 1) (hyi : y_inv * y_inv_inv % N = 1) :
    ∀ n, n ≤ a + b →
      uc_eval (controlled_powers (ladderFamily w bits N numWin g ginv y_inv y_inv_inv a b) n)
        * kron_vec (basis_vector (2 ^ (a + b)) (kron_vec_combine x y).val)
            (f_to_vec (modNMulFoot w bits numWin) (mulInputOf cuccaroAdder w bits numWin 1))
      = kron_vec (basis_vector (2 ^ (a + b)) (kron_vec_combine x y).val)
          (f_to_vec (modNMulFoot w bits numWin)
            (mulInputOf cuccaroAdder w bits numWin
              (ladderAccProd g ginv y_inv y_inv_inv N a b x y n))) := by
  have hN_pos : 0 < N := by omega
  have hdim : 0 < (a + b) + modNMulFoot w bits numWin := by
    have := modNMulFoot_pos w bits numWin; omega
  intro n
  induction n with
  | zero =>
      intro _
      rw [uc_eval_controlled_powers_zero_eq_one _ hdim, Matrix.one_mul,
          ladderAccProd_zero g ginv y_inv y_inv_inv N a b x y hN1]
  | succ n ih =>
      intro hn
      have hn' : n < a + b := by omega
      rw [uc_eval_controlled_powers_succ, Matrix.mul_assoc, ih (by omega)]
      simp only [ladderFamily]
      refine (controlled_mapShift_windowedModNMul_basis_action w bits N numWin
            (ladderConst g ginv y_inv y_inv_inv N a b n).1
            (ladderConst g ginv y_inv y_inv_inv N a b n).2
            (a + b) n (ladderAccProd g ginv y_inv y_inv_inv N a b x y n)
            hw hbits hN_pos hN2
            (ladderAccProd_lt g ginv y_inv y_inv_inv N a b x y n hN_pos)
            (ladderConst_snd_lt g ginv y_inv y_inv_inv N a b n hN_pos)
            (ladderConst_inv g ginv y_inv y_inv_inv N a b n hN1 hg hyi)
            hn' (kron_vec_combine x y)).trans ?_
      rw [ladderAccProd_succ g ginv y_inv y_inv_inv N a b x y n hn']
      by_cases hcb : controlBit (a + b) n hn' (kron_vec_combine x y)
      · rw [if_pos hcb,
            show controlBitNat (a + b) n hn' (kron_vec_combine x y) = 1 by
              unfold controlBitNat; rw [if_pos hcb], pow_one]
      · rw [if_neg hcb,
            show controlBitNat (a + b) n hn' (kron_vec_combine x y) = 0 by
              unfold controlBitNat; rw [if_neg hcb], pow_zero, one_mul,
            Nat.mod_eq_of_lt (ladderAccProd_lt g ginv y_inv y_inv_inv N a b x y n hN_pos)]

/-- **HEADLINE (Task 3C.3): full-footprint two-register controlled modexp basis action.** -/
theorem twoRegWindowedModexpLadder_basis_action
    (w bits N numWin g ginv y_inv y_inv_inv a b : Nat) (x : Fin (2 ^ a)) (y : Fin (2 ^ b))
    (hw : 0 < w) (hbits : numWin * w = bits) (hN1 : 1 < N) (hN2 : 2 * N ≤ 2 ^ bits)
    (hg : g * ginv % N = 1) (hyi : y_inv * y_inv_inv % N = 1) :
    uc_eval (twoRegWindowedModexpLadder w bits N numWin g ginv y_inv y_inv_inv a b)
      * kron_vec (basis_vector (2 ^ (a + b)) (kron_vec_combine x y).val)
          (f_to_vec (modNMulFoot w bits numWin) (mulInputOf cuccaroAdder w bits numWin 1))
      = kron_vec (basis_vector (2 ^ (a + b)) (kron_vec_combine x y).val)
          (f_to_vec (modNMulFoot w bits numWin)
            (mulInputOf cuccaroAdder w bits numWin ((g ^ x.val * y_inv ^ y.val) % N))) := by
  unfold twoRegWindowedModexpLadder
  rw [ladder_step w bits N numWin g ginv y_inv y_inv_inv a b x y hw hbits hN1 hN2 hg hyi (a + b)
        (le_refl _)]
  -- ladderAccProd (a+b) = (g^x · y_inv^y) % N
  have hfin : ladderAccProd g ginv y_inv y_inv_inv N a b x y (a + b)
      = (g ^ x.val * y_inv ^ y.val) % N := by
    unfold ladderAccProd
    rw [Finset.prod_range_add]
    rw [← twoReg_prod_reduced_controlBit_collapse_mod g y_inv a b N x y]
    congr 1
    congr 1
    · apply Finset.prod_congr rfl
      intro q hq
      rw [Finset.mem_range] at hq
      have hqab : q < a + b := by omega
      rw [dif_pos hqab, dif_pos hq,
          show (ladderConst g ginv y_inv y_inv_inv N a b q).1 = g ^ 2 ^ (a - q - 1) % N by
            unfold ladderConst; rw [if_pos hq]]
    · apply Finset.prod_congr rfl
      intro r hr
      rw [Finset.mem_range] at hr
      have hrab : a + r < a + b := by omega
      rw [dif_pos hrab, dif_pos hr,
          show (ladderConst g ginv y_inv y_inv_inv N a b (a + r)).1 = y_inv ^ 2 ^ (b - r - 1) % N by
            unfold ladderConst
            rw [if_neg (by omega), show a + r - a = r by omega]]
  rw [hfin]

#verify_clean FormalRV.Shor.TwoRegWindowedModexpLadder.twoRegWindowedModexpLadder_basis_action

end FormalRV.Shor.TwoRegWindowedModexpLadder
