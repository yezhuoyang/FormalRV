/-
  FormalRV.Shor.CFS.DlogLoop1 -- GAP-2 Milestone 3 for the Gidney 2025 (2505.15917) CFS
  formalization: the WINDOWED DISCRETE-LOG ACCUMULATION LOOP as a REAL syntactic circuit,
  and the FIRST object on which VALUE and RESOURCE-COUNT coincide (same Gate, two theorems).

  The paper (main.tex:931-934) batches  w1  exponent bits per lookup: for each of  numWin
  windows it reads the  w1 -bit slice of the exponent  e  and ADDS that window's discrete-log
  table contribution  windowDlog D w1 k v  into a running accumulator  S .  Milestone 2
  (DlogWindowed.lean) proved the ARITHMETIC identity that this windowed schedule reconstructs
  the same pseudo-residue as the per-bit schedule.  This file builds the CIRCUIT that realizes
  that schedule, on the SAME  Gate  IR + adder-generic windowed-multiplier machinery that the
  Gidney-Ekera windowed multiplier uses (WindowedGrayLookup.lean), and proves:

    * dlogLoop1  is a CONCRETE  Gate  (a  numWin -fold of copy ; gray-lookup-add ; uncopy),
      built from the SAME reusable gates as  grayWindowedMulCircuitOf , with the per-window
      table  (fun v => windowDlog D w1 k v)  in the lookup slot.  It is NOT an abstract stand-in.

    * VALUE (dlogLoop1_value):  running  dlogLoop1  on the encoded input  mulInputOf ...  (ctrl
      set, exponent  e  in the y-register, everything else clean) leaves in the accumulator
        (Sum_{k<numWin} windowDlog D w1 k ((e / 2^(k*w1)) % 2^w1)) % 2^bits
      -- exactly the windowed dlog sum that Milestone 2's  windowed_sum_eq  /
      dlog_value_heart_windowed  consume.  Composing with  dlog_value_heart_windowed  (see
      dlogLoop1_reconstructs_residue) shows the accumulator (mod  pj-1 , exponentiated) equals
      the pseudo-residue  modexpProd g N (numWin*w1) e % pj .

    * RESOURCE (tcount_dlogLoop1):  the SAME  dlogLoop1  gate has closed-form T-count
        numWin * (2 * (14 * (2^w1 - 1)) + tcount (A.circuit bits (1 + 2*w1)))
      via the shared  Gate.tcount  and the reused  tcount_grayLookupAddAtOf /
      tcount_grayWindowStepOf .  Cuccaro closed form  numWin * (28*(2^w1 - 1) + 14*bits)  T.
      This is a SYMBOLIC formula (the 2048-bit ~6.5e9 Toffoli literal is a later milestone).

  The TABLE-GENERIC Gray-code windowed-accumulation machinery this file consumes -- the defs
  grayWindowStepTOf / grayWindowedMulTOf / grayWindowedMulCircuitTOf, the invariant step/fold
  grayStepInv_stepT / grayStepInv_foldT, and the T-counts tcount_grayWindowStepTOf /
  tcount_grayWindowedMulTOf -- all live in the SHARED arithmetic layer
  (WindowedGrayLookup.lean, namespace FormalRV.Shor.WindowedCircuit), where the hard-wired
  multiplier versions (grayWindowStepOf etc.) are recovered as the Tfam j := fun v => a*(2^w)^j*v
  instances.  This file only INSTANTIATES that machinery at Tfam k := windowDlog D w1 k; it holds
  NO generic table-family defs of its own.

  This file is ASCII-only (no Unicode anywhere, including comments): the Lean-syntax tokens use
  the ASCII forms  forall / exists / fun / <-  and ASCII names, so lean_verify does not hit the
  Windows charmap decode crash.
-/
import FormalRV.Shor.CFS.DlogWindowed
import FormalRV.Arithmetic.Windowed.WindowedGrayLookup

namespace FormalRV.CFS

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor
open FormalRV.Shor.WindowedCircuit

/-! ## Section 1. dlogLoop1 : the windowed discrete-log accumulation loop.

  The TABLE-GENERIC Gray-code windowed accumulation machinery (defs
  `grayWindowStepTOf` / `grayWindowedMulTOf` / `grayWindowedMulCircuitTOf`, the invariant
  step/fold `grayStepInv_stepT` / `grayStepInv_foldT`, and the T-counts
  `tcount_grayWindowStepTOf` / `tcount_grayWindowedMulTOf`) now lives in the shared arithmetic
  layer (`FormalRV/Arithmetic/Windowed/WindowedGrayLookup.lean`, namespace
  `FormalRV.Shor.WindowedCircuit`, opened above), alongside the hard-wired multiplier versions
  (`grayWindowStepOf` etc., which are recovered there as the `Tfam j := fun v => a*(2^w)^j*v`
  instances).  This paper file only INSTANTIATES that shared machinery at the discrete-log
  table family `fun k => windowDlog D w1 k`. -/

/-- dlogLoop1 -- the windowed discrete-log ACCUMULATION LOOP (main.tex:931-934).
    For each of `numWin` windows `k`, reads the `w1`-bit slice of the exponent (held in the
    y-register) into the lookup address and Gray-code-lookup-ADDS that window's discrete-log
    contribution `windowDlog D w1 k v` into the accumulator (adder `A`'s augend), then uncopies.

    This is the `Tfam k := windowDlog D w1 k` instance of the table-generic Gray-code windowed
    loop `grayWindowedMulCircuitTOf`, at window size `w := w1` -- a CONCRETE `Gate`, the same
    circuit family as the Gidney-Ekera windowed multiplier `grayWindowedMulCircuitOf`, differing
    ONLY in the per-window table. -/
def dlogLoop1 (A : Adder) (D : Nat -> Nat) (w1 bits numWin : Nat) : Gate :=
  grayWindowedMulCircuitTOf A w1 bits (fun k => windowDlog D w1 k) numWin

/-! ## Section 2. VALUE on dlogLoop1: the accumulator decodes to the windowed dlog sum.

  A bridge from  WindowedArith.window w1 e k  to the DlogWindowed window slice
  (e / 2^(k*w1)) % 2^w1  (they are propositionally equal:  (2^w1)^k = 2^(k*w1)), so the fold's
  telescoped sum is exactly the  windowed_sum_eq  /  dlog_value_heart_windowed  argument. -/

/-- `WindowedArith.window w1 e k = (e / 2^(k*w1)) % 2^w1` (the DlogWindowed slice). -/
theorem window_eq_dlogSlice (w1 e k : Nat) :
    WindowedArith.window w1 e k = (e / 2 ^ (k * w1)) % 2 ^ w1 := by
  unfold WindowedArith.window
  rw [<- pow_mul, Nat.mul_comm w1 k]

/-- VALUE HEADLINE.  Running `dlogLoop1 A D w1 bits numWin` on the encoded input
    `mulInputOf A w1 bits numWin e` (ctrl set, exponent `e` in the y-register, everything else
    clean) leaves in the accumulator (adder `A`'s augend register at base `1+2w1`) exactly the
    windowed discrete-log sum reduced mod `2^bits`:
      (Sum_{k<numWin} windowDlog D w1 k ((e / 2^(k*w1)) % 2^w1)) % 2^bits.
    This is the SAME sum that Milestone-2's `windowed_sum_eq` / `dlog_value_heart_windowed`
    consume.  Requires only `0 < w1` and the adder's ancilla block clean (the fold telescopes
    over ALL of `e` with no wrap assumption -- the earlier `e < 2^(w1*numWin)` bound was DEAD). -/
theorem dlogLoop1_value (A : Adder) (D : Nat -> Nat) (w1 bits numWin e : Nat)
    (hw : 0 < w1)
    (hclean : A.ancClean (mulInputOf A w1 bits numWin e) bits (1 + 2 * w1)) :
    decodeAccOf A (Gate.applyNat (dlogLoop1 A D w1 bits numWin)
        (mulInputOf A w1 bits numWin e)) (1 + 2 * w1) bits
      = (Finset.sum (Finset.range numWin)
          (fun k => windowDlog D w1 k ((e / 2 ^ (k * w1)) % 2 ^ w1))) % 2 ^ bits := by
  have hfold := (grayStepInv_foldT A w1 bits (fun k => windowDlog D w1 k) numWin e hw hclean
    numWin (le_refl numWin)).2.2.2
  -- Rewrite the fold's window slices into the DlogWindowed slice form.
  have hsum : (Finset.sum (Finset.range numWin)
        (fun k => windowDlog D w1 k (WindowedArith.window w1 e k)))
      = Finset.sum (Finset.range numWin)
          (fun k => windowDlog D w1 k ((e / 2 ^ (k * w1)) % 2 ^ w1)) :=
    Finset.sum_congr rfl (fun k _ => by rw [window_eq_dlogSlice w1 e k])
  rw [hsum] at hfold
  show decodeReg (A.augendIdx (1 + 2 * w1)) bits
      (Gate.applyNat (dlogLoop1 A D w1 bits numWin)
        (mulInputOf A w1 bits numWin e)) = _
  unfold dlogLoop1 grayWindowedMulCircuitTOf
  exact hfold

/-- VALUE + Milestone-2 fusion: dlogLoop1 reconstructs the pseudo-residue.
    Composing `dlogLoop1_value` with Milestone-2's `dlog_value_heart_windowed`: if the
    accumulator width is wide enough not to truncate the windowed dlog sum
    (`hfit`), then exponentiating the decoded accumulator (mod `pj-1`) by `gp` recovers the
    pseudo-residue `modexpProd g N (numWin*w1) e % pj`.  Consumes the Milestone-2 heart, NOT a
    re-derived abstract sum. -/
theorem dlogLoop1_reconstructs_residue (A : Adder) (D : Nat -> Nat)
    (g N pj w1 bits numWin e gp : Nat)
    (hw : 0 < w1)
    (hclean : A.ancClean (mulInputOf A w1 bits numWin e) bits (1 + 2 * w1))
    (hpj : Nat.Prime pj) (hgp : Nat.Coprime gp pj)
    (hD : forall k, k < numWin * w1 -> gp ^ (D k) % pj = Mconst g N k % pj)
    (hfit : (Finset.sum (Finset.range numWin)
        (fun k => windowDlog D w1 k ((e / 2 ^ (k * w1)) % 2 ^ w1))) < 2 ^ bits) :
    gp ^ (decodeAccOf A (Gate.applyNat (dlogLoop1 A D w1 bits numWin)
          (mulInputOf A w1 bits numWin e)) (1 + 2 * w1) bits % (pj - 1)) % pj
      = modexpProd g N (numWin * w1) e % pj := by
  rw [dlogLoop1_value A D w1 bits numWin e hw hclean, Nat.mod_eq_of_lt hfit]
  exact dlog_value_heart_windowed g N pj numWin w1 e gp D hpj hgp hD

/-! ## Section 3. RESOURCE on dlogLoop1 (the SAME gate): closed-form T-count.

  Reuses the shared  Gate.tcount  and the shared  tcount_grayWindowedMulTOf  (now in
  WindowedGrayLookup.lean).  This is the object where VALUE (Section 2) and RESOURCE-COUNT
  coincide -- both  dlogLoop1_value  and  tcount_dlogLoop1  are about the SAME def  dlogLoop1 . -/

/-- RESOURCE HEADLINE -- closed-form T-count of dlogLoop1.  The SAME `dlogLoop1` gate whose
    value is characterized in `dlogLoop1_value`: `numWin` windows, each two `14*(2^w1 - 1)`-T
    Gray-code reads plus the adder `A` at base `1+2w1`.  Symbolic formula (NOT evaluated to a
    2048-bit literal). -/
theorem tcount_dlogLoop1 (A : Adder) (D : Nat -> Nat) (w1 bits numWin : Nat) :
    tcount (dlogLoop1 A D w1 bits numWin)
      = numWin * (2 * (14 * (2 ^ w1 - 1)) + tcount (A.circuit bits (1 + 2 * w1))) := by
  unfold dlogLoop1 grayWindowedMulCircuitTOf
  rw [tcount_grayWindowedMulTOf]

/-- Cuccaro closed form: `numWin * (28*(2^w1 - 1) + 14*bits)` T -- the factor `w1` on the
    lookup term is GONE (Gray-code amortization), exactly as for the multiplier
    `tcount_grayWindowedMulCircuit_cuccaro`. -/
theorem tcount_dlogLoop1_cuccaro (D : Nat -> Nat) (w1 bits numWin : Nat) :
    tcount (dlogLoop1 cuccaroAdder D w1 bits numWin)
      = numWin * (28 * (2 ^ w1 - 1) + 14 * bits) := by
  rw [tcount_dlogLoop1]
  show numWin * (2 * (14 * (2 ^ w1 - 1))
        + tcount (cuccaro_n_bit_adder_full bits (1 + 2 * w1))) = _
  rw [tcount_cuccaro_n_bit_adder_full]
  ring

/-! ## Section 4. Axiom audit: every headline is #verify_clean (subset of
    {propext, Classical.choice, Quot.sound}).  Enforced (build-failing).  The generic
    `grayStepInv_stepT` / `grayStepInv_foldT` audited here now resolve to the SHARED lemmas
    (WindowedGrayLookup.lean, opened above); the dlog-specific headlines follow. -/

#verify_clean grayStepInv_stepT
#verify_clean grayStepInv_foldT
#verify_clean dlogLoop1_value
#verify_clean dlogLoop1_reconstructs_residue
#verify_clean tcount_dlogLoop1
#verify_clean tcount_dlogLoop1_cuccaro

/-! ## Section 5. Committed non-vacuity witness (re-checked every build).

  numWin = 2, w1 = 2 (so covered range = 4), Cuccaro adder, bits = 4, dlog table
  D = [1, 4, 0, 0], exponent e = 3.  The value theorem is instantiated CONCRETELY (both
  remaining hypotheses discharged), and both the value sum and the Cuccaro T-count are pinned to
  concrete values.  This rules out joint unsatisfiability of the hypotheses and exhibits a real
  numWin>=2, w1>=2 instance of dlogLoop1. -/

/-- Concrete instance of the VALUE theorem at numWin=2, w1=2, Cuccaro, e=3. -/
example :
    decodeAccOf cuccaroAdder
      (Gate.applyNat
        (dlogLoop1 cuccaroAdder
          (fun j => if j = 0 then 1 else if j = 1 then 4 else 0) 2 4 2)
        (mulInputOf cuccaroAdder 2 4 2 3)) (1 + 2 * 2) 4
      = (Finset.sum (Finset.range 2)
          (fun k => windowDlog (fun j => if j = 0 then 1 else if j = 1 then 4 else 0) 2 k
            ((3 / 2 ^ (k * 2)) % 2 ^ 2))) % 2 ^ 4 :=
  dlogLoop1_value cuccaroAdder
    (fun j => if j = 0 then 1 else if j = 1 then 4 else 0) 2 4 2 3
    (by norm_num)
    (by
      show mulInputOf cuccaroAdder 2 4 2 3 (1 + 2 * 2) = false
      exact mulInputOf_low cuccaroAdder 2 4 2 3 _
        (by unfold ulookup_ctrl_idx; omega) (by decide))

/-- The concrete windowed dlog sum evaluates to `5`: window 0 slice = 3, window 1 slice = 0, so
    windowDlog gives (1*1 + 4*1) + 0 = 5, and 5 % 16 = 5. -/
example :
    (Finset.sum (Finset.range 2)
      (fun k => windowDlog (fun j => if j = 0 then 1 else if j = 1 then 4 else 0) 2 k
        ((3 / 2 ^ (k * 2)) % 2 ^ 2))) % 2 ^ 4 = 5 := by decide

/-- Concrete Cuccaro T-count of this dlogLoop1 instance: numWin=2, w1=2, bits=4 gives
    2 * (28*(2^2 - 1) + 14*4) = 2 * (84 + 56) = 280 T. -/
example :
    tcount (dlogLoop1 cuccaroAdder
      (fun j => if j = 0 then 1 else if j = 1 then 4 else 0) 2 4 2) = 280 := by
  rw [tcount_dlogLoop1_cuccaro]; decide

end FormalRV.CFS

#verify_clean FormalRV.CFS.window_eq_dlogSlice
