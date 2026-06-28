/-
  FormalRV.Shor.EHConstStream — the reusable LINEAR Ekerå–Håstad constant stream for the two control
  registers, and the proof that the flat exact two-register modexp ladder
  (`TwoRegWindowedModexpLadder.twoRegWindowedModexpLadder`) factors through it and computes
  `(g^x · y_inv^y) % N`.

  The stream is the per-control multiplier the ladder applies, reduced mod `N`:
    • control `q < a` (high register, base `g`):       `g ^ 2^(a−q−1) % N`
    • control `a ≤ a+r < a+b` (low register, base `y_inv`): `y_inv ^ 2^(b−r−1) % N`

  This is exactly the forward component `(ladderConst …).1`, packaged as a standalone object so the
  OPTIMIZED `WindowedComposedAt.modExpAt` can later be shown to realize the SAME stream value (the common
  interface for the flat↔optimized arithmetic weld).  No new arithmetic: reuses
  `ControlBitProductCollapse.twoReg_prod_reduced_controlBit_collapse_mod` and the existing ladder action.
  No sorry/axioms/native_decide.
-/
import FormalRV.Shor.TwoRegWindowedModexpLadder
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.EHConstStream

open FormalRV.Framework FormalRV.BQAlgo
open FormalRV.SQIRPort (controlBitNat)
open FormalRV.Framework (kron_vec_combine)
open FormalRV.Shor.WindowedCircuit (mulInputOf)
open FormalRV.Shor.WindowedModNMulFootprint (modNMulFoot)
open FormalRV.Shor.TwoRegWindowedModexpLadder (twoRegWindowedModexpLadder twoRegWindowedModexpLadder_basis_action)
open FormalRV.QPE.ControlBitProductCollapse (twoReg_prod_reduced_controlBit_collapse_mod)

/-- **The EH per-control constant stream.**  Control `i < a` multiplies the accumulator by
    `g^(2^(a−i−1)) % N`; control `a ≤ i < a+b` by `y_inv^(2^(b−(i−a)−1)) % N`.  Both reduced mod `N`. -/
def ehConstStream (g y_inv N a b : Nat) (i : Nat) : Nat :=
  if i < a then g ^ 2 ^ (a - i - 1) % N else y_inv ^ 2 ^ (b - (i - a) - 1) % N

/-- High-register branch of the stream (`i < a`). -/
theorem ehConstStream_lt (g y_inv N a b i : Nat) (h : i < a) :
    ehConstStream g y_inv N a b i = g ^ 2 ^ (a - i - 1) % N := by
  unfold ehConstStream; rw [if_pos h]

/-- Low-register branch of the stream (index `a + r`). -/
theorem ehConstStream_add (g y_inv N a b r : Nat) :
    ehConstStream g y_inv N a b (a + r) = y_inv ^ 2 ^ (b - r - 1) % N := by
  unfold ehConstStream
  rw [if_neg (by omega), Nat.add_sub_cancel_left]

/-- The stream is exactly the forward multiplier of the flat ladder's `ladderConst`. -/
theorem ehConstStream_eq_ladderConst_fst (g ginv y_inv y_inv_inv N a b i : Nat) :
    ehConstStream g y_inv N a b i
      = (FormalRV.Shor.TwoRegWindowedModexpLadder.ladderConst g ginv y_inv y_inv_inv N a b i).1 := by
  unfold ehConstStream FormalRV.Shor.TwoRegWindowedModexpLadder.ladderConst
  split <;> rfl

/-- **The EH constant stream collapses to `(g^x · y_inv^y) % N`.**  The control-bit-weighted product of
    the stream over the two registers of the combined basis `|x⟩|y⟩` equals the EH oracle value.  Reuses
    `twoReg_prod_reduced_controlBit_collapse_mod` (no new product algebra). -/
theorem ehConstStream_two_register_collapse (g y_inv N a b : Nat) (x : Fin (2 ^ a)) (y : Fin (2 ^ b)) :
    ((∏ q ∈ Finset.range a, ehConstStream g y_inv N a b q ^
          (if h : q < a then controlBitNat (a + b) q (Nat.lt_of_lt_of_le h (Nat.le_add_right a b))
              (kron_vec_combine x y) else 0))
        * (∏ r ∈ Finset.range b, ehConstStream g y_inv N a b (a + r) ^
          (if h : r < b then controlBitNat (a + b) (a + r) (by omega) (kron_vec_combine x y) else 0))) % N
      = (g ^ x.val * y_inv ^ y.val) % N := by
  have e1 : (∏ q ∈ Finset.range a, ehConstStream g y_inv N a b q ^
          (if h : q < a then controlBitNat (a + b) q (Nat.lt_of_lt_of_le h (Nat.le_add_right a b))
              (kron_vec_combine x y) else 0))
        = (∏ q ∈ Finset.range a, (g ^ 2 ^ (a - q - 1) % N) ^
          (if h : q < a then controlBitNat (a + b) q (Nat.lt_of_lt_of_le h (Nat.le_add_right a b))
              (kron_vec_combine x y) else 0)) :=
    Finset.prod_congr rfl (fun q hq => by rw [ehConstStream_lt g y_inv N a b q (Finset.mem_range.mp hq)])
  have e2 : (∏ r ∈ Finset.range b, ehConstStream g y_inv N a b (a + r) ^
          (if h : r < b then controlBitNat (a + b) (a + r) (by omega) (kron_vec_combine x y) else 0))
        = (∏ r ∈ Finset.range b, (y_inv ^ 2 ^ (b - r - 1) % N) ^
          (if h : r < b then controlBitNat (a + b) (a + r) (by omega) (kron_vec_combine x y) else 0)) :=
    Finset.prod_congr rfl (fun r _ => by rw [ehConstStream_add g y_inv N a b r])
  rw [e1, e2]
  exact twoReg_prod_reduced_controlBit_collapse_mod g y_inv a b N x y

/-- **★ The flat exact EH ladder factors through the constant stream.**  On basis controls `|x⟩|y⟩` and
    accumulator `1`, the actual syntactic ladder `twoRegWindowedModexpLadder` produces the accumulator
    holding the control-bit-weighted product of `ehConstStream` — which by `ehConstStream_two_register_collapse`
    is `(g^x · y_inv^y) % N`.  Pure repackaging of `twoRegWindowedModexpLadder_basis_action`. -/
theorem twoRegWindowedModexpLadder_factors_ehConstStream
    (w bits N numWin g ginv y_inv y_inv_inv a b : Nat) (x : Fin (2 ^ a)) (y : Fin (2 ^ b))
    (hw : 0 < w) (hbits : numWin * w = bits) (hN1 : 1 < N) (hN2 : 2 * N ≤ 2 ^ bits)
    (hg : g * ginv % N = 1) (hyi : y_inv * y_inv_inv % N = 1) :
    uc_eval (twoRegWindowedModexpLadder w bits N numWin g ginv y_inv y_inv_inv a b)
        * kron_vec (basis_vector (2 ^ (a + b)) (kron_vec_combine x y).val)
            (f_to_vec (modNMulFoot w bits numWin) (mulInputOf cuccaroAdder w bits numWin 1))
      = kron_vec (basis_vector (2 ^ (a + b)) (kron_vec_combine x y).val)
          (f_to_vec (modNMulFoot w bits numWin)
            (mulInputOf cuccaroAdder w bits numWin
              (((∏ q ∈ Finset.range a, ehConstStream g y_inv N a b q ^
                    (if h : q < a then controlBitNat (a + b) q (Nat.lt_of_lt_of_le h (Nat.le_add_right a b))
                        (kron_vec_combine x y) else 0))
                  * (∏ r ∈ Finset.range b, ehConstStream g y_inv N a b (a + r) ^
                    (if h : r < b then controlBitNat (a + b) (a + r) (by omega) (kron_vec_combine x y)
                        else 0))) % N))) := by
  rw [ehConstStream_two_register_collapse g y_inv N a b x y]
  exact twoRegWindowedModexpLadder_basis_action w bits N numWin g ginv y_inv y_inv_inv a b x y
    hw hbits hN1 hN2 hg hyi

/-- **The inverse EH constant stream.**  Per-control modular inverse of `ehConstStream`: control `q < a`
    by `ginv^(2^(a−q−1)) % N`, control `a+r` by `y_inv_inv^(2^(b−r−1)) % N`.  Used to instantiate the
    stream-parametric reduction block's per-iterate inverse `Cinv i`. -/
def ehConstStreamInv (ginv y_inv_inv N a b : Nat) (i : Nat) : Nat :=
  if i < a then ginv ^ 2 ^ (a - i - 1) % N else y_inv_inv ^ 2 ^ (b - (i - a) - 1) % N

/-- **Per-index invertibility of the EH constant stream.**  `ehConstStream i * ehConstStreamInv i ≡ 1
    (mod N)` for every iterate `i`, given the two register-base inverse relations.  Reuses
    `mul_pow_mod_one` (BQAlgo).  This is the `C i * Cinv i % N = 1` hypothesis the stream-parametric
    reduction residue theorem requires. -/
theorem ehConstStream_mul_inv_mod (g ginv y_inv y_inv_inv N a b i : Nat) (hN : 1 < N)
    (hg : g * ginv % N = 1) (hyi : y_inv * y_inv_inv % N = 1) :
    ehConstStream g y_inv N a b i * ehConstStreamInv ginv y_inv_inv N a b i % N = 1 := by
  unfold ehConstStream ehConstStreamInv
  split_ifs with h
  · exact mul_pow_mod_one g ginv N (2 ^ (a - i - 1)) hN hg
  · exact mul_pow_mod_one y_inv y_inv_inv N (2 ^ (b - (i - a) - 1)) hN hyi

/-- The EH constant stream is reduced mod `N`, hence `< N`. -/
theorem ehConstStream_lt_N (g y_inv N a b i : Nat) (hN : 0 < N) :
    ehConstStream g y_inv N a b i < N := by
  unfold ehConstStream; split <;> exact Nat.mod_lt _ hN

/-- The inverse EH constant stream is reduced mod `N`, hence `< N`. -/
theorem ehConstStreamInv_lt_N (ginv y_inv_inv N a b i : Nat) (hN : 0 < N) :
    ehConstStreamInv ginv y_inv_inv N a b i < N := by
  unfold ehConstStreamInv; split <;> exact Nat.mod_lt _ hN

#verify_clean FormalRV.Shor.EHConstStream.ehConstStream_lt_N
#verify_clean FormalRV.Shor.EHConstStream.ehConstStreamInv_lt_N
#verify_clean FormalRV.Shor.EHConstStream.ehConstStream_mul_inv_mod
#verify_clean FormalRV.Shor.EHConstStream.ehConstStream_two_register_collapse
#verify_clean FormalRV.Shor.EHConstStream.twoRegWindowedModexpLadder_factors_ehConstStream

end FormalRV.Shor.EHConstStream
