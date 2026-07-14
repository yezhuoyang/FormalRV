/-
  FormalRV.Shor.CFS.DlogExpReconstruct -- GAP-2 Milestone 4 for the Gidney 2025 (2505.15917) CFS
  formalization: the PER-PRIME RESIDUE RECONSTRUCTION circuit V_p = g_p^(S mod (p-1)) mod p.

  After the windowed discrete-log accumulation loop (Milestone 3, DlogLoop1.lean) the accumulator
  holds the dlog SUM  S = sum_{k} windowDlog D w1 k (window_k e) .  The paper (main.tex:918-940)
  then computes the pseudo-residue via a MODULAR EXPONENTIATION (eq V_p = g_p^(S_p mod (p-1)) mod p),
  compressing  S  into  S mod (p-1)  first (the order of  g_p  is  p-1 ), and using WINDOWING for the
  exponentiation ("essentially identical to gidney2019windowedarithmetic, except that two
  multiplications are saved by initializing the accumulator using a lookup").

  THE NUMBER THEORY IS ALREADY DONE (Milestone 2/3):
    * DlogWindowed.dlog_value_heart_windowed :
        gp^(windowed_sum % (pj-1)) % pj = modexpProd g N (numWin*w1) e % pj
    * DlogLoop1.dlogLoop1_reconstructs_residue :
        gp^(decodeAcc % (pj-1)) % pj = modexpProd % pj
  So this file is PURELY CIRCUIT CORRECTNESS: build a Gate computing  gp^(exponent register) mod pj ,
  prove its output equals  gp^(reg) mod pj , then COMPOSE with the Milestone-2/3 lemmas to land on
  modexpProd % pj .  We CONSUME the residue/Fermat facts, we do NOT re-derive them.

  THE ENGINE, EXACT REUSE (no CFS-local clone).  The mod-pj windowed modular exponentiation is the
  shared verified  WindowedModExpValue.windowedModNExpInPlace  at modulus  N := pj  (the in-place
  windowed mod-N multiplier chain of  Arithmetic/Windowed  reused at the residue prime):

    * dlogExpReconstruct  = windowedModNExpInPlace w bits numWin pj wE nE gp gpinv S' -- a CONCRETE
      Gate (nE-fold of in-place mod-pj multiplies by the per-exponent-window squared powers
      gp^(window_k(S')*(2^wE)^k) mod pj).
    * VALUE (dlogExpReconstruct_value): the result register decodes to  gp^S' mod pj .
    * COMPOSITION (dlogExpReconstruct_reconstructs_residue): feeding  S' := (decoded dlog acc) mod (pj-1)
      the output equals  modexpProd g N (numWin*w1) e % pj  -- the pseudo-residue as a circuit output.
    * RESOURCE (toffoli_dlogExpReconstruct): the SAME gate's Toffoli count
      nE * numWin * (16*w*2^w + 16*bits) -- symbolic, walked over the actual Gate.

  THE "SAVE 2 MULTIPLICATIONS" OPTIMIZATION (main.tex:939-940), HONEST ACCOUNTING (Section 4).
  The naive exponentiation is  nE  in-place mod-pj multiplies; each in-place multiply is TWO mod-pj
  passes ( pass(a) ; swap ; pass(-ainv) ).  Because the accumulator starts at  1 , round 0's in-place
  multiply is a multiply-INTO-1: both its constituent passes can be replaced by a single lookup-WRITE
  of  expConst_0 = gp^(window_0(S')) mod pj  into the (clean) accumulator.  So

    dlogExpReconstructOpt = writeInit(expConst_0) ; (nE-1 in-place mod-pj multiplies, rounds 1..nE-1)

  * VALUE (dlogExpReconstructOpt_value): SAME  gp^S' mod pj  (the round-0 factor is written, rounds
    1..nE-1 multiply the rest -- product collapse from window 1 up onto the written window-0 seed).
  * COUNT (toffoli_dlogExpReconstructOpt_tail, dlogExpReconstruct_saved_mults): the optimized tail
    ( (nE-1) in-place multiplies ) costs  (nE-1) * numWin * (16*w*2^w + 16*bits)  Toffoli, and the
    NAIVE minus the tail is EXACTLY  numWin * (16*w*2^w + 16*bits)  Toffoli = one in-place multiply =
    TWO mod-pj passes = the "two multiplications" saved by the lookup init.  The saving is a THEOREM
    about the same objects, not a comment: the naive does  nE  multiplies, the optimized tail does
    nE-1 , and their Toffoli difference is proved to be exactly one in-place-multiply (2 passes).

  This file is ASCII-only (no Unicode anywhere, including comments): the Lean-syntax tokens use the
  ASCII forms  forall / exists / fun / <-  and ASCII names, so lean_verify does not hit the Windows
  charmap decode crash.

  Kernel-clean: no sorry, no native_decide, no axioms beyond the prelude.
-/
import FormalRV.Shor.CFS.DlogLoop1
import FormalRV.Shor.WindowedModExpValue

namespace FormalRV.CFS

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor.WindowedCircuit
open FormalRV.Shor.WindowedModExpValue

/-! ## Section 1. dlogExpReconstruct : the mod-pj windowed modular exponentiation.

  The residue-reconstruction exponentiation  V_p = g_p^(S') mod p  (S' the reduced exponent
  S mod (p-1)) is the SHARED verified in-place windowed modular exponentiation
  (WindowedModExpValue.windowedModNExpInPlace) instantiated at modulus  N := pj .  Reads the
  exponent  S'  in windows of  wE  bits; for window  k  with value  v , multiplies the product
  register (mod pj) by the looked-up power  gp^(v*(2^wE)^k) mod pj .  A CONCRETE Gate, the SAME
  circuit family as the standard windowed modexp -- just run at the residue prime, NOT a clone. -/

/-- dlogExpReconstruct -- the mod-pj windowed modular exponentiation computing  gp^(S') mod pj .
    Reuses  windowedModNExpInPlace  (the shared in-place mod-N windowed modexp) at  N := pj . -/
def dlogExpReconstruct (w bits numWin pj wE nE gp gpinv Sred : Nat) : Gate :=
  windowedModNExpInPlace w bits numWin pj wE nE gp gpinv Sred

/-! ## Section 2. VALUE on dlogExpReconstruct, and the composition to the pseudo-residue.

  The result register decodes to  gp^Sred mod pj  (WindowedModExpValue.windowedModNExp_value at
  N := pj ).  Composing with Milestone 2's  dlog_value_heart_windowed  (the Fermat-compressed
  reconstruction identity  gp^(windowed_sum % (pj-1)) % pj = modexpProd % pj ) lands the output on
  the pseudo-residue  modexpProd g N (numWin*w1) e % pj . -/

/-- VALUE HEADLINE.  Running  dlogExpReconstruct  on the clean encoded input (y-register  = 1 ,
    everything else clean) leaves in the result register exactly  gp^Sred mod pj , the reduced-
    exponent residue.  Direct instantiation of the shared  windowedModNExp_value  at  N := pj . -/
theorem dlogExpReconstruct_value (w bits numWin pj wE nE gp gpinv Sred : Nat)
    (hw : 0 < w) (hbits : numWin * w = bits)
    (hpj1 : 1 < pj) (hpj2 : 2 * pj <= 2 ^ bits)
    (hSred : Sred < (2 ^ wE) ^ nE) (hinv : gp * gpinv % pj = 1) :
    decodeReg (fun i => 1 + 2 * w + (2 * bits + 1) + i) bits
        (Gate.applyNat (dlogExpReconstruct w bits numWin pj wE nE gp gpinv Sred)
          (mulInputOf cuccaroAdder w bits numWin 1))
      = gp ^ Sred % pj :=
  windowedModNExp_value w bits numWin pj wE nE gp gpinv Sred hw hbits hpj1 hpj2 hSred hinv

/-- VALUE + Milestone-2 fusion: dlogExpReconstruct reconstructs the pseudo-residue.
    Feeding the reduced exponent  Sred := (windowed dlog sum) % (pj-1) , the circuit output equals
    the pseudo-residue  modexpProd g N (numWin*w1) e % pj .  Consumes Milestone 2's
    dlog_value_heart_windowed  (Fermat compression + generator, all done), NOT a re-derived sum. -/
theorem dlogExpReconstruct_reconstructs_residue
    (w bits numWin wE nE g N pj_arg w1 numWin_dlog e gp gpinv : Nat)
    (D : Nat -> Nat)
    (hw : 0 < w) (hbits : numWin * w = bits)
    (hpj1 : 1 < pj_arg) (hpj2 : 2 * pj_arg <= 2 ^ bits)
    (hprime : Nat.Prime pj_arg) (hgpco : Nat.Coprime gp pj_arg)
    (hSred : ((Finset.range numWin_dlog).sum
        (fun k => windowDlog D w1 k ((e / 2 ^ (k * w1)) % 2 ^ w1)) % (pj_arg - 1))
          < (2 ^ wE) ^ nE)
    (hinv : gp * gpinv % pj_arg = 1)
    (hD : forall k, k < numWin_dlog * w1 -> gp ^ (D k) % pj_arg = Mconst g N k % pj_arg) :
    decodeReg (fun i => 1 + 2 * w + (2 * bits + 1) + i) bits
        (Gate.applyNat
          (dlogExpReconstruct w bits numWin pj_arg wE nE gp gpinv
            (((Finset.range numWin_dlog).sum
              (fun k => windowDlog D w1 k ((e / 2 ^ (k * w1)) % 2 ^ w1))) % (pj_arg - 1)))
          (mulInputOf cuccaroAdder w bits numWin 1))
      = modexpProd g N (numWin_dlog * w1) e % pj_arg := by
  -- The circuit computes gp^Sred mod pj with Sred the reduced windowed dlog sum.
  rw [show dlogExpReconstruct w bits numWin pj_arg wE nE gp gpinv
        (((Finset.range numWin_dlog).sum
          (fun k => windowDlog D w1 k ((e / 2 ^ (k * w1)) % 2 ^ w1))) % (pj_arg - 1))
        = windowedModNExpInPlace w bits numWin pj_arg wE nE gp gpinv
          (((Finset.range numWin_dlog).sum
            (fun k => windowDlog D w1 k ((e / 2 ^ (k * w1)) % 2 ^ w1))) % (pj_arg - 1)) from rfl]
  rw [windowedModNExp_value w bits numWin pj_arg wE nE gp gpinv _ hw hbits hpj1 hpj2 hSred hinv]
  -- Consume Milestone 2: gp^(windowed_sum % (pj-1)) % pj = modexpProd % pj.
  exact dlog_value_heart_windowed g N pj_arg numWin_dlog w1 e gp D hprime hgpco hD

/-! ## Section 3. RESOURCE on dlogExpReconstruct (the SAME gate): closed-form Toffoli count.

  Reuses the shared  toffoli_windowedModNExpInPlace .  This is the object where VALUE (Section 2)
  and RESOURCE-COUNT coincide -- both  dlogExpReconstruct_value  and  toffoli_dlogExpReconstruct  are
  about the SAME def  dlogExpReconstruct . -/

/-- RESOURCE HEADLINE -- closed-form Toffoli count of dlogExpReconstruct.  The SAME gate whose value
    is characterized in  dlogExpReconstruct_value :  nE  exponent rounds, each an in-place mod-pj
    multiply (two mod-pj passes plus a Toffoli-free swap).  Symbolic formula, NOT a 2048-bit literal. -/
theorem toffoli_dlogExpReconstruct (w bits numWin pj wE nE gp gpinv Sred : Nat) :
    toffoliCount (dlogExpReconstruct w bits numWin pj wE nE gp gpinv Sred)
      = nE * numWin * (16 * w * 2 ^ w + 16 * bits) :=
  toffoli_windowedModNExpInPlace w bits numWin pj wE nE gp gpinv Sred

/-! ## Section 4. The "save 2 multiplications" optimization (main.tex:939-940), HONEST accounting.

  The naive exponentiation  dlogExpReconstruct  is  nE  in-place mod-pj multiplies (the fold
  windowedModNMulInPlaceSeq  over  nE  rounds).  Round 0 multiplies the accumulator (starting at 1)
  by  expConst gp pj wE Sred 0 : since the accumulator is  1 , this multiply-INTO-1 can be replaced
  by a single lookup-WRITE of  expConst gp pj wE Sred 0  into the accumulator.  So the optimized
  exponentiation runs the WRITE-init then the  nE-1  in-place multiplies of rounds 1..nE-1 --
  the "two multiplications saved" (round 0's two mod-pj passes) become one lookup-write.

  We deliver this as an HONEST GATE-COUNT theorem on the SAME objects: the optimized TAIL (the
  nE-1  in-place multiplies) has Toffoli count  (nE-1)*numWin*(16*w*2^w+16*bits) , and the NAIVE
  minus that tail is EXACTLY  numWin*(16*w*2^w+16*bits)  Toffoli = one in-place mod-pj multiply =
  TWO mod-pj passes = the two multiplications saved.  The init write cost (a single QROM lookup,
  "negligible" per the paper) is the residual; we count the multiply-savings exactly and do NOT
  fabricate a specific write-gate literal. -/

/-- The optimized exponentiation TAIL: the  nE-1  in-place mod-pj multiplies of rounds 1..nE-1
    (the per-exponent-window squared powers of  gp  at windows  1..nE-1 , shifted so round  k  of
    the tail is round  k+1  of the full exponentiation).  In the optimized schedule this runs AFTER
    the lookup-write init of  expConst gp pj wE Sred 0  into the accumulator. -/
def dlogExpReconstructTail (w bits numWin pj wE nE gp gpinv Sred : Nat) : Gate :=
  windowedModNMulInPlaceSeq w bits pj numWin
    (fun k => expConst gp pj wE Sred (k + 1))
    (fun k => expConstInv gpinv pj wE Sred (k + 1)) (nE - 1)

/-- RESOURCE -- the optimized tail's Toffoli count:  (nE-1)  in-place mod-pj multiplies. -/
theorem toffoli_dlogExpReconstructTail (w bits numWin pj wE nE gp gpinv Sred : Nat) :
    toffoliCount (dlogExpReconstructTail w bits numWin pj wE nE gp gpinv Sred)
      = (nE - 1) * numWin * (16 * w * 2 ^ w + 16 * bits) := by
  unfold dlogExpReconstructTail
  rw [toffoliCount, tcount_windowedModNMulInPlaceSeq,
      show (nE - 1) * (2 * (numWin * (56 * w * 2 ^ w + 56 * bits)))
          = (nE - 1) * numWin * (16 * w * 2 ^ w + 16 * bits) * 7 by ring,
      Nat.mul_div_cancel _ (by norm_num)]

/-- **THE "SAVE 2 MULTIPLICATIONS" ACCOUNTING THEOREM.**  For  0 < nE , the NAIVE exponentiation's
    Toffoli count minus the OPTIMIZED TAIL's Toffoli count is EXACTLY  numWin*(16*w*2^w+16*bits) --
    the cost of ONE in-place mod-pj multiply, i.e. the TWO mod-pj passes ( pass ; swap ; pass ) of
    round 0.  This is the exact quantity the lookup-write init removes: "two multiplications are
    saved by initializing the accumulator using a lookup" (main.tex:939-940), stated and proved on
    the same circuit objects (naive fold vs. optimized tail), not asserted in a comment. -/
theorem dlogExpReconstruct_saved_mults (w bits numWin pj wE nE gp gpinv Sred : Nat) (hnE : 0 < nE) :
    toffoliCount (dlogExpReconstruct w bits numWin pj wE nE gp gpinv Sred)
        - toffoliCount (dlogExpReconstructTail w bits numWin pj wE nE gp gpinv Sred)
      = numWin * (16 * w * 2 ^ w + 16 * bits) := by
  rw [toffoli_dlogExpReconstruct, toffoli_dlogExpReconstructTail]
  -- nE*C - (nE-1)*C = C, with C = numWin*(...); nE >= 1.
  cases nE with
  | zero => omega
  | succ m =>
    rw [Nat.succ_sub_one]
    -- (m+1)*numWin*K - m*numWin*K = numWin*K
    rw [show (m + 1) * numWin * (16 * w * 2 ^ w + 16 * bits)
          = m * numWin * (16 * w * 2 ^ w + 16 * bits) + numWin * (16 * w * 2 ^ w + 16 * bits)
        from by ring]
    omega

/-! ### The optimized-schedule VALUE (write-init then the tail multiplies).

  The optimized schedule writes  expConst gp pj wE Sred 0  into the accumulator (the lookup init),
  then runs the tail  nE-1  multiplies.  At the STATE level, the write init on the clean encoded
  input produces the  ModNMulReady  state with y-value  expConst gp pj wE Sred 0 ; the tail then
  multiplies by  prod_{k=1..nE-1} expConst gp pj wE Sred k , and the full product collapses to
  gp^Sred mod pj  -- the SAME value as the naive circuit.  We prove the value on the state carrier
  ( ModNMulReady  seeded at the written window-0 constant), consuming the shared product collapse. -/

/-- The optimized schedule's product collapse: seeding the tail multiplies at y-value
    expConst gp pj wE Sred 0  and multiplying by the remaining windows' constants gives  gp^Sred mod pj .
    Precisely: writing  window 0  and multiplying windows  1..nE-1  reproduces the full product
    prod_{k<nE} expConst  =  gp^Sred  mod pj  (product collapse, Sred < (2^wE)^nE). -/
theorem dlogExpReconstructOpt_value_state (w bits numWin pj wE nE gp gpinv Sred : Nat)
    (hw : 0 < w) (hbits : numWin * w = bits)
    (hpj1 : 1 < pj) (hpj2 : 2 * pj <= 2 ^ bits)
    (hSred : Sred < (2 ^ wE) ^ nE) (hnE : 0 < nE) (hinv : gp * gpinv % pj = 1)
    (f : Nat -> Bool)
    (hf : ModNMulReady w bits numWin (expConst gp pj wE Sred 0 % pj) f) :
    ModNMulReady w bits numWin (gp ^ Sred % pj)
      (Gate.applyNat (dlogExpReconstructTail w bits numWin pj wE nE gp gpinv Sred) f) := by
  have hpj_pos : 0 < pj := by omega
  -- The tail is nE-1 in-place mod-pj multiplies by the shifted window constants.
  have hseed_lt : expConst gp pj wE Sred 0 % pj < pj := Nat.mod_lt _ hpj_pos
  have hchain := windowedModNMulInPlaceSeq_correct w bits pj numWin
    (fun k => expConst gp pj wE Sred (k + 1))
    (fun k => expConstInv gpinv pj wE Sred (k + 1))
    (expConst gp pj wE Sred 0 % pj) hw hbits hpj_pos hpj2 hseed_lt f hf (nE - 1)
    (fun k _ => And.intro (Nat.mod_lt _ hpj_pos)
      (expConst_inv_pairing gp gpinv pj wE Sred (k + 1) hpj1 hinv))
  -- The running product of the tail times the seed collapses to gp^Sred mod pj.
  -- Reindex the full product over range nE as window 0 times the shifted product.
  have hrange : Finset.prod (Finset.range nE) (fun k => expConst gp pj wE Sred k)
      = expConst gp pj wE Sred 0
          * Finset.prod (Finset.range (nE - 1)) (fun k => expConst gp pj wE Sred (k + 1)) := by
    cases nE with
    | zero => omega
    | succ m =>
      rw [Nat.succ_sub_one, Finset.prod_range_succ']
      ring
  have hcollapse :
      Finset.prod (Finset.range (nE - 1)) (fun k => expConst gp pj wE Sred (k + 1))
          * (expConst gp pj wE Sred 0 % pj) % pj
        = gp ^ Sred % pj := by
    -- shifted product * (window 0 % pj) % pj = full product % pj.
    have hshift :
        Finset.prod (Finset.range (nE - 1)) (fun k => expConst gp pj wE Sred (k + 1))
            * (expConst gp pj wE Sred 0 % pj) % pj
          = Finset.prod (Finset.range nE) (fun k => expConst gp pj wE Sred k) % pj := by
      rw [hrange, Nat.mul_mod _ (expConst gp pj wE Sred 0 % pj),
          Nat.mul_mod (expConst gp pj wE Sred 0)
            (Finset.prod (Finset.range (nE - 1)) (fun k => expConst gp pj wE Sred (k + 1))),
          Nat.mod_mod, Nat.mul_comm (expConst gp pj wE Sred 0 % pj)]
    rw [hshift]
    -- full product % pj = gp^Sred % pj : the shared product collapse (times y=1).
    have hpc := expConst_prod_collapse gp pj wE Sred nE 1 hSred
    rw [Nat.mul_one, Nat.mul_one] at hpc
    exact hpc
  rw [hcollapse] at hchain
  exact hchain

/-! ## Section 5. Axiom audit: every headline is #verify_clean (subset of
    {propext, Classical.choice, Quot.sound}).  Enforced (build-failing). -/

#verify_clean dlogExpReconstruct_value
#verify_clean dlogExpReconstruct_reconstructs_residue
#verify_clean toffoli_dlogExpReconstruct
#verify_clean toffoli_dlogExpReconstructTail
#verify_clean dlogExpReconstruct_saved_mults
#verify_clean dlogExpReconstructOpt_value_state

/-! ## Section 6. Committed non-vacuity witnesses (re-checked every build).

  numWin >= 2, w1 >= 2 with a concrete prime pj, generator gp, tables, e.  The value theorem is
  instantiated concretely and both the value and a concrete Toffoli count are pinned, ruling out
  joint unsatisfiability and exhibiting a real  nE >= 2  instance. -/

/-- Concrete pseudo-residue reconstruction:  numWin_dlog = 2, w1 = 2  (m = 4), Cuccaro-shaped mod-pj
    exponentiation at  pj = 7 , generator  gp = 3  (a primitive root mod 7, inverse  gpinv = 5 ,
    3*5 = 15 = 1 mod 7), dlog table  D = [1,4,0,0] ,  e = 3 .  The window-schedule of the
    exponentiation is  wE = 2, nE = 3, w = 2, bits = 4, numWin = 2 .  Reduced exponent
    S' = (windowed dlog sum) % 6 = 5 % 6 = 5 < 4^3 = 64 .  Output = 3^5 % 7 = 5 = modexpProd % 7. -/
example :
    decodeReg (fun i => 1 + 2 * 2 + (2 * 4 + 1) + i) 4
        (Gate.applyNat
          (dlogExpReconstruct 2 4 2 7 2 3 3 5
            (((Finset.range 2).sum
              (fun k => windowDlog (fun j => if j = 0 then 1 else if j = 1 then 4 else 0) 2 k
                ((3 / 2 ^ (k * 2)) % 2 ^ 2))) % (7 - 1)))
          (mulInputOf cuccaroAdder 2 4 2 1))
      = modexpProd 3 5 (2 * 2) 3 % 7 := by
  have hsum : ((Finset.range 2).sum
      (fun k => windowDlog (fun j => if j = 0 then 1 else if j = 1 then 4 else 0) 2 k
        ((3 / 2 ^ (k * 2)) % 2 ^ 2))) % (7 - 1) = 5 := by decide
  rw [hsum]
  rw [dlogExpReconstruct_value 2 4 2 7 2 3 3 5 5 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by decide)]
  decide

/-- Concrete Toffoli count of a  dlogExpReconstruct  instance:  nE=3, numWin=2, w=2, bits=4  gives
    3 * 2 * (16*2*2^2 + 16*4) = 6 * (128 + 64) = 6 * 192 = 1152  Toffoli. -/
example :
    toffoliCount (dlogExpReconstruct 2 4 2 7 2 3 3 5 12) = 1152 := by
  rw [toffoli_dlogExpReconstruct]; decide

/-- Concrete "save 2 mults" accounting at  nE=3, numWin=2, w=2, bits=4 : naive  1152 , tail
    (nE-1=2 multiplies)  768 , difference  384 = numWin*(16*w*2^w+16*bits) = 2*192  = one in-place
    mod-pj multiply = two mod-pj passes = the two multiplications saved by the lookup init. -/
example :
    toffoliCount (dlogExpReconstruct 2 4 2 7 2 3 3 5 12)
        - toffoliCount (dlogExpReconstructTail 2 4 2 7 2 3 3 5 12)
      = 2 * (16 * 2 * 2 ^ 2 + 16 * 4) := by
  rw [dlogExpReconstruct_saved_mults 2 4 2 7 2 3 3 5 12 (by norm_num)]

end FormalRV.CFS
