/-
  FormalRV.Shor.CFS.DlogWindowed -- GAP-2 Milestone 2 for the Gidney 2025 (2505.15917) CFS
  formalization: WINDOWING of the discrete-log post-processing.

  The paper (main.tex:931-934) batches  w1  exponent bits per lookup: it iterates the exponent
  e  in chunks of  w1  qubits, and a  2^w1 -entry table holds the discrete log of the COMBINED
  product for each window value.  This reduces the number of iterations from  m  to
  ceil(m / w1) = numWin  (with  m = numWin * w1 ).

  This file proves the arithmetic identity that makes the windowed schedule land on the SAME
  reconstructed pseudo-residue as Milestone 1's per-bit schedule.  Concretely:

    * windowDlog D w1 k v = sum_{i<w1} D (k*w1 + i) * bit v i
      is the discrete log of the combined product for window index  k  and window value  v .
      (Since  D  is linear-in-the-exponent by construction -- the product's dlog is the sum of
      the factor dlogs -- the combined-window dlog is exactly this per-window partial sum.)

    * windowed_sum_eq : summing  windowDlog  over the  numWin  windows, feeding each window the
      low  w1  bits of  e  starting at bit  k*w1 , reproduces the flat per-bit sum
      sum_{j < numWin*w1} D j * bit e j  that Milestone 1's value heart consumes.

    * dlog_value_heart_windowed : consequently the whole  dlog_value_heart  reconstruction lifts
      verbatim to the windowed exponent sum, with  m := numWin * w1 .

  The crux is the LOW-BIT PRESERVATION fact  bit_window : for  i < w1 , the  i -th bit of the
  window slice  (e / 2^(k*w1)) % 2^w1  is the  (k*w1 + i) -th bit of  e .  Extracting bit  i  of
  a window (a divide-by-2^(k*w1) followed by a mask to  w1  bits) is the same as reading bit
  k*w1 + i  of the original  e , because the mask  % 2^w1  only clears bits at index  >= w1 .
  This is proved through  Nat.testBit  (the mask is  Nat.testBit_mod_two_pow , the shift is
  Nat.testBit_div_two_pow ), using the bridge  bit e m = (Nat.testBit e m).toNat .

  This file is ASCII-only (no Unicode anywhere, including comments): the Lean-syntax tokens use
  the ASCII forms  forall / exists / fun / <-  and ASCII names, so lean_verify does not hit the
  Windows charmap decode crash.
-/
import FormalRV.Shor.CFS.DlogValueHeart

namespace FormalRV.CFS

/-! ## Bridge: the per-bit extractor  bit  is  Nat.testBit .

    bit e m = e / 2^m % 2  is exactly  (Nat.testBit e m).toNat .  This lets us reason about bit
    positions through the mathlib  testBit  lemmas ( _mod_two_pow , _div_two_pow ) below. -/
theorem bit_eq_testBit (e m : Nat) : bit e m = (Nat.testBit e m).toNat := by
  unfold bit
  rw [Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (e / 2 ^ m) with h | h <;> simp [h]

/-! ## Low-bit preservation: reading bit  i  of a window equals reading bit  k*w1 + i  of  e .

    The window slice  (e / 2^(k*w1)) % 2^w1  is  e  shifted right by  k*w1  bits then masked to
    its low  w1  bits.  For  i < w1  the mask is transparent, so bit  i  of the slice is bit
    (k*w1 + i)  of  e .  This is the single arithmetic fact that lets a per-window table act on
    the flat exponent  e . -/
theorem bit_window (e w1 k i : Nat) (hi : i < w1) :
    bit ((e / 2 ^ (k * w1)) % 2 ^ w1) i = bit e (k * w1 + i) := by
  rw [bit_eq_testBit, bit_eq_testBit]
  congr 1
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  rw [Nat.add_comm (k * w1) i]
  simp [hi]

/-! ## The windowed table entry.

    windowDlog D w1 k v  is the discrete log of the combined multiplier for window index  k  and
    window value  v : the  w1 -term partial sum of the flat dlog contributions  D j  over the bit
    positions  j = k*w1 + i  covered by this window, weighted by the window value's bits. -/
def windowDlog (D : Nat -> Nat) (w1 k v : Nat) : Nat :=
  (Finset.range w1).sum (fun i => D (k * w1 + i) * bit v i)

/-! ## The windowing identity.

    Summing  windowDlog  over the  numWin  windows -- each fed the window slice
    (e / 2^(k*w1)) % 2^w1  of the exponent  e  -- reproduces the FLAT per-bit dlog sum
    sum_{j < numWin*w1} D j * bit e j .  Proof: induction on  numWin ; the successor step peels
    the top window with  Finset.sum_range_succ  on the left, splits the flat range into the old
    block and the new  w1 -length block with  Finset.sum_range_add  on the right, and identifies
    the block with the new window via  bit_window . -/
theorem windowed_sum_eq (D : Nat -> Nat) (w1 e : Nat) : forall numWin,
    (Finset.range numWin).sum (fun k => windowDlog D w1 k ((e / 2 ^ (k * w1)) % 2 ^ w1))
      = (Finset.range (numWin * w1)).sum (fun j => D j * bit e j)
  | 0 => by simp
  | numWin + 1 => by
      rw [Finset.sum_range_succ, windowed_sum_eq D w1 e numWin]
      -- RHS range is  (numWin+1)*w1 = numWin*w1 + w1 ; split off the new w1-length block.
      rw [Nat.succ_mul]
      rw [Finset.sum_range_add]
      -- Old blocks agree; match the new window against the [numWin*w1, numWin*w1+w1) block.
      congr 1
      unfold windowDlog
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      rw [bit_window e w1 numWin i hi]

/-! ## Milestone 1 lifted to windows.

    The value heart  dlog_value_heart  reconstructs  modexpProd g N m e % pj  from the flat
    per-bit dlog sum with  m := numWin * w1 .  Rewriting with  windowed_sum_eq  puts the windowed
    sum on the left, so the windowed schedule reconstructs the SAME pseudo-residue the GAP-1
    bridge consumes.  The table contract  hD  is required only on the covered bit range
    k < numWin * w1  (exactly what the value heart uses). -/
theorem dlog_value_heart_windowed
    (g N pj numWin w1 e gp : Nat) (D : Nat -> Nat)
    (hpj : Nat.Prime pj)
    (hgp : Nat.Coprime gp pj)
    (hD  : forall k, k < numWin * w1 -> gp ^ (D k) % pj = Mconst g N k % pj)
    : gp ^ ((Finset.range numWin).sum
        (fun k => windowDlog D w1 k ((e / 2 ^ (k * w1)) % 2 ^ w1)) % (pj - 1)) % pj
        = modexpProd g N (numWin * w1) e % pj := by
  rw [windowed_sum_eq D w1 e numWin]
  exact dlog_value_heart g N pj (numWin * w1) e gp D hpj hgp hD

/-! ## Axiom audit: the windowing identity and the lifted value heart are axiom-clean
    (subset of {propext, Classical.choice, Quot.sound}).  Enforced (build-failing) via #verify_clean. -/

#verify_clean windowed_sum_eq
#verify_clean dlog_value_heart_windowed

/-! ## Committed non-vacuity witness (re-checked every build).

    numWin = 2, w1 = 2 (so m = 4), prime pj = 7, generator gp = 3 (a primitive root mod 7),
    table D = [1, 4, 0, 0] (each D k a genuine dlog of Mconst 3 5 k mod 7), e = 3.  The first
    example forces all three hypotheses (incl. the joint table contract hD over the covered range)
    to be discharged concretely -- ruling out joint unsatisfiability -- and yields the WINDOWED
    reconstruction equality; the second pins both sides to the concrete value 5 (= 12 % 7). -/
example :
    (3 : Nat) ^ ((Finset.range 2).sum
        (fun k => windowDlog (fun j => if j = 0 then 1 else if j = 1 then 4 else 0) 2 k
          ((3 / 2 ^ (k * 2)) % 2 ^ 2)) % (7 - 1)) % 7
      = modexpProd 3 5 (2 * 2) 3 % 7 :=
  dlog_value_heart_windowed 3 5 7 2 2 3 3
    (fun j => if j = 0 then 1 else if j = 1 then 4 else 0)
    (by norm_num) (by decide) (by intro k hk; interval_cases k <;> decide)

example : modexpProd 3 5 (2 * 2) 3 % 7 = 5 := by decide

end FormalRV.CFS

#verify_clean FormalRV.CFS.bit_eq_testBit
#verify_clean FormalRV.CFS.bit_window
