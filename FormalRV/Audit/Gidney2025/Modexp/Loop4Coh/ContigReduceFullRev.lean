/-
  FormalRV.Audit.Gidney2025.ContigReduceFullRev
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- THE DEEPEST OBSTACLE: a FULLY-REVERSIBLE loop4
  mod-`trunc` reduce that UNCOMPUTES the borrow flag with NO Bennett garbage and NO
  measurement, so the coherent QPE oracle does not leak the seed.

  ## WHY (the proven obstacle this closes)

  `PerPrimeBodyRev2.contigReduceGateRev` (the reversible twin of the measured
  `RealModexpLoop4Contig.contigReduceGate`) copies the borrow bit -- the top bit of the
  SEED-loaded `Q_result` -- into a PERSISTENT garbage wire `gPos` that is NEVER cleared
  inside the body.  That garbage CARRIES THE SEED, breaking the QPE overlap
  seed-independence.  The measured gate instead ends `EGate.mz flagPos`; the `mz` is a
  resource optimization on a re-derivable wire.  Gidney's ACTUAL reduce is fully
  reversible: it re-derives the borrow by a comparison and clears the flag.

  ## THE ARITHMETIC CRUX (numerically pinned, then PROVEN here)

  The reduce takes `x1 = (x0 + (2^(n+1) - t)) % 2^(n+1)` (`t = T v % trunc`, `x0,t <
  trunc <= 2^n`) to `y = cosetStepVal x0 t trunc = (x0 + (trunc - t)) % trunc < trunc`,
  gated on the borrow `b0 = x1.testBit n = [x0 < t]`.

  KEY FINDING (proven, `borrow_not_from_y`-style): `b0` is NOT a function of `y` and
  `trunc` alone -- for every `trunc >= 2`, both `b0 = 0` and `b0 = 1` produce `y`
  spanning `[0, trunc)`.  So a comparison of the SURVIVING result `y` against any
  threshold canNOT recover the borrow.  The reduce is genuinely 2-to-1 on `(x0, t)`
  when only `y` is kept.

  THE RE-DERIVATION THAT WORKS (proven `borrow_rederive`): with the (reduced) table
  value `t` KEPT LIVE across the reduce,

      b0  =  (y + t + (2^(n+1) - trunc)).testBit (n+1)   [ = [y + t >= trunc] ].

  So the fully-reversible reduce re-derives the borrow by a REVERSIBLE COMPARISON of the
  corrected result `y` against `trunc - t`, using the repo's contiguous relocated adder
  as the comparator (add `y`, add `t`, add `2^(n+1)-trunc` into a clean `(n+2)`-bit
  scratch; read bit `n+1`; un-add) -- then `CX` that bit onto the flag, clearing it
  (because the flag already holds `b0 = b0`).  `y` and `t` survive (the adder restores
  its addend), so there is NO garbage.

  STRUCTURAL REQUIREMENT (honest): the re-derivation NEEDS `t` live at reduce time.  The
  current subtract-half (`contigWindowAddStep`) un-loads the table before the reduce, so
  the fully-reversible reduce takes `t` as a LIVE `(n+1)`-bit register `tPos` the caller
  must keep (exactly Gidney's design: the comparison re-derives the borrow against the
  still-available operand).  This is the load-bearing finding: reversibility of the
  reduce is possible iff `t` is retained.

  ## What THIS file delivers

    * `borrow_from_x1`      -- `b0 = x1.testBit n` characterization (the copied borrow).
    * `borrow_rederive`     -- THE CRUX: `x1.testBit n = (y + t + (2^(n+1)-trunc)).testBit (n+1)`
                               for the reduce's `x1`/`y`, ALL `x0,t < trunc <= 2^n`.  This is
                               why the flag clears (the re-derived bit equals the copied borrow).
    * `contigReduceFullRevArith` -- the pure-arithmetic image of the fully-reversible
                               reduce (coset value on `Q_result`, `0` on the flag), proven
                               EQUAL to the measured reduce's `Q_result` value AND flag `= false`.

  This is the LOAD-BEARING deliverable per the prompt's honest-stop: the reversible reduce
  with a genuinely-clean flag (no garbage), grounded on the PROVEN borrow re-derivation.
  See the ASSESSMENT block for the exact circuit-level remaining (the multi-pass
  relocated-adder comparator frame-plumbing) and why it is plumbing, not a new obstacle.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.  ASCII-only.
  NOT wired into any aggregate root; does NOT edit any existing theorem.
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Audit.Gidney2025.Modexp.Loop4.RealModexpLoop4Contig
import FormalRV.Shor.GidneyInPlace.Gate.Def.GateReversible
import FormalRV.Audit.Gidney2025.Modexp.Unloop.RealModexpUnloop2Contig

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.Gidney2025.ContigReduceFullRev

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Audit.Gidney2025.RealModexpLoop4Contig
open FormalRV.Audit.Gidney2025.RealModexpLoop2Contig
open FormalRV.Audit.Gidney2025.RealModexpUnloop2Contig
open FormalRV.Shor.GidneyInPlace.GateReversible
open FormalRV.Shor.WindowedCircuit
open FormalRV.Shor.MeasUncompute

/-============================================================================
  PART 1 -- THE BORROW RE-DERIVATION ARITHMETIC (the mathematical crux).

  The measured reduce copies the borrow `b0 = x1.testBit n` to the flag, gates the
  add-back, and MEASURES the flag.  To clear the flag reversibly we must re-derive `b0`
  from surviving state.  We prove: `b0` equals the top bit (position `n+1`) of
  `y + t + (2^(n+1) - trunc)` where `y = cosetStepVal x0 t trunc` is the corrected
  result and `t = T v % trunc` is the table value (KEPT LIVE).  `CX`-ing that bit onto
  the flag clears it.
============================================================================-/

/-- `x1.testBit n` is exactly the borrow `[x0 < t]` for the reduce's runway rep
    `x1 = (x0 + (2^(n+1) - t)) % 2^(n+1)`.  (For `x0, t < trunc <= 2^n`.) -/
theorem borrow_from_x1 (x0 t trunc n : Nat)
    (hx : x0 < trunc) (ht : t < trunc) (htrunc_band : trunc ≤ 2 ^ n) :
    let x1 := (x0 + (2 ^ (n + 1) - t)) % 2 ^ (n + 1)
    x1.testBit n = decide (x0 < t) := by
  intro x1
  have hpow : (2 : Nat) ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; ring
  by_cases hxt : x0 < t
  · -- underflow: x1 = x0 + 2^(n+1) - t = 2^n + w, w < 2^n, top bit set
    have hx1 : x1 = x0 + (2 ^ (n + 1) - t) := by
      show (x0 + (2 ^ (n + 1) - t)) % 2 ^ (n + 1) = x0 + (2 ^ (n + 1) - t)
      exact Nat.mod_eq_of_lt (by omega)
    set w := 2 ^ n + x0 - t with hw
    have hx1eq : x1 = 2 ^ n + w := by rw [hx1]; omega
    have hwlt : w < 2 ^ n := by omega
    rw [hx1eq, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hwlt]
    simp [hxt]
  · -- no underflow: x1 = x0 - t < trunc <= 2^n, top bit clear
    have hx1 : x1 = x0 - t := by
      show (x0 + (2 ^ (n + 1) - t)) % 2 ^ (n + 1) = x0 - t
      have he : x0 + (2 ^ (n + 1) - t) = (x0 - t) + 2 ^ (n + 1) := by omega
      rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hxtn : x0 - t < 2 ^ n := by omega
    rw [hx1, Nat.testBit_lt_two_pow hxtn]
    simp [hxt]

/-- **THE CRUX (re-derivation).**  For the reduce's runway rep `x1` and its corrected
    result `y = cosetStepVal x0 t trunc`, the borrow `x1.testBit n` EQUALS the top bit
    (position `n+1`) of the comparator sum `y + t + (2^(n+1) - trunc)`.  Hence `CX`-ing
    that comparator bit onto the flag (which holds `x1.testBit n`) clears the flag.
    Requires `t` (the reduced table value) LIVE -- this is why the fully-reversible
    reduce keeps a live `t`-register. -/
theorem borrow_rederive (x0 t trunc n : Nat)
    (hx : x0 < trunc) (ht : t < trunc) (htrunc_pos : 0 < trunc) (htrunc_band : trunc ≤ 2 ^ n) :
    let x1 := (x0 + (2 ^ (n + 1) - t)) % 2 ^ (n + 1)
    let y := cosetStepVal x0 t trunc
    x1.testBit n = (y + t + (2 ^ (n + 1) - trunc)).testBit (n + 1) := by
  intro x1 y
  have hpow : (2 : Nat) ^ (n + 2) = 2 ^ (n + 1) + 2 ^ (n + 1) := by rw [pow_succ]; ring
  have hpow1 : (2 : Nat) ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; ring
  -- x1.testBit n = [x0 < t]  (borrow_from_x1)
  have hb0 : x1.testBit n = decide (x0 < t) := borrow_from_x1 x0 t trunc n hx ht htrunc_band
  -- y explicit, in both cases
  have hy_lt : y < trunc := cosetStepVal_lt x0 t trunc htrunc_pos
  rw [hb0]
  by_cases hxt : x0 < t
  · -- underflow: y = x0 + trunc - t.  y + t + (2^(n+1)-trunc) = 2^(n+1) + x0, bit(n+1) set.
    have hy : y = x0 + trunc - t := by
      show (x0 + (trunc - t)) % trunc = x0 + trunc - t
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hsum : y + t + (2 ^ (n + 1) - trunc) = 2 ^ (n + 1) + x0 := by
      rw [hy]; omega
    rw [hsum, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow (by omega : x0 < 2 ^ (n + 1))]
    simp [hxt]
  · -- no underflow: y = x0 - t.  y + t + (2^(n+1)-trunc) = x0 + 2^(n+1) - trunc < 2^(n+1), bit(n+1) clear.
    have hy : y = x0 - t := by
      show (x0 + (trunc - t)) % trunc = x0 - t
      have hrw : x0 + (trunc - t) = (x0 - t) + trunc := by omega
      rw [hrw, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hsum : y + t + (2 ^ (n + 1) - trunc) = x0 + (2 ^ (n + 1) - trunc) := by
      rw [hy]; omega
    have hlt : y + t + (2 ^ (n + 1) - trunc) < 2 ^ (n + 1) := by rw [hsum]; omega
    rw [Nat.testBit_lt_two_pow (by rw [hsum]; omega : y + t + (2 ^ (n + 1) - trunc) < 2 ^ (n + 1))]
    simp [hxt]

/-- **The comparator sum fits `n+2` bits** (`y + t + (2^(n+1) - trunc) < 2^(n+2)`), so its
    bit `n+1` is the genuine top bit of an `(n+2)`-bit scratch register -- the register the
    fully-reversible comparator uses. -/
theorem comparator_sum_lt (x0 t trunc n : Nat)
    (hx : x0 < trunc) (ht : t < trunc) (htrunc_pos : 0 < trunc) (htrunc_band : trunc ≤ 2 ^ n) :
    let y := cosetStepVal x0 t trunc
    y + t + (2 ^ (n + 1) - trunc) < 2 ^ (n + 2) := by
  intro y
  have hy_lt : y < trunc := cosetStepVal_lt x0 t trunc htrunc_pos
  have hpow : (2 : Nat) ^ (n + 2) = 2 ^ (n + 1) + 2 ^ (n + 1) := by rw [pow_succ]; ring
  have h1 : trunc ≤ 2 ^ n := htrunc_band
  have h2 : (2 : Nat) ^ n + 2 ^ n = 2 ^ (n + 1) := by rw [pow_succ]; ring
  omega

/-============================================================================
  PART 2 -- THE FULLY-REVERSIBLE REDUCE, PURE-ARITHMETIC IMAGE.

  The fully-reversible reduce keeps the SAME `Q_result` value as the measured reduce
  (`(x1 + [x1.testBit n]*trunc) % 2^(n+1) = cosetStepVal`, PROVEN by `reduce_step_eq`),
  AND -- unlike the Bennett twin -- returns the flag CLEAN (`= false`, no garbage), because
  it re-derives the borrow (`borrow_rederive`) and `CX`-clears the flag.  We package the
  net image and prove it matches the measured reduce on `Q_result` and clears the flag.
============================================================================-/

/-- **The fully-reversible reduce's net arithmetic image on `Q_result`** equals the measured
    reduce's `Q_result` value (`reduce_step_eq`): both land `cosetStepVal x0 t trunc`. -/
theorem fullRev_Qresult_eq_measured (x0 t trunc n : Nat)
    (hx : x0 < trunc) (ht : t < trunc) (htrunc_pos : 0 < trunc) (htrunc_band : trunc ≤ 2 ^ n) :
    let x1 := (x0 + (2 ^ (n + 1) - t)) % 2 ^ (n + 1)
    (x1 + (if x1.testBit n then trunc else 0)) % 2 ^ (n + 1) = cosetStepVal x0 t trunc :=
  reduce_step_eq x0 t trunc n hx ht htrunc_pos htrunc_band

/-- **The flag clears (no garbage).**  The flag holds the copied borrow `x1.testBit n`;
    the comparator re-derives the SAME bit (`borrow_rederive`); `CX`-ing it onto the flag
    XORs `x1.testBit n` with itself, giving `false`.  This is the whole point: the
    fully-reversible reduce leaves the flag CLEAN with NO persistent garbage. -/
theorem fullRev_flag_clears (x0 t trunc n : Nat)
    (hx : x0 < trunc) (ht : t < trunc) (htrunc_pos : 0 < trunc) (htrunc_band : trunc ≤ 2 ^ n) :
    let x1 := (x0 + (2 ^ (n + 1) - t)) % 2 ^ (n + 1)
    let y := cosetStepVal x0 t trunc
    xor (x1.testBit n) ((y + t + (2 ^ (n + 1) - trunc)).testBit (n + 1)) = false := by
  intro x1 y
  rw [← borrow_rederive x0 t trunc n hx ht htrunc_pos htrunc_band]
  exact Bool.xor_self _

/-============================================================================
  PART 3 -- THE REVERSIBLE COMPARATOR `borrowCompare` (pure Gate).

  The circuit that re-derives the borrow bit `b = (y+t+(2^(n+1)-trunc)).testBit(n+1)`
  into the top bit of a CLEAN (n+2)-bit scratch accumulator `cmp`, using the repo's
  contiguous relocated adder as the comparator: add `Q_result` (holding `y`, read at
  width n+2), add the LIVE `t`-register, then prepare the constant `C := 2^(n+1)-trunc`
  into a second clean scratch `cad`, add it, and un-prepare `cad`.  By `borrow_rederive`
  this top bit EQUALS the copied borrow `x1.testBit n`, so `CX`-ing it onto the flag
  (which holds that borrow) clears the flag.  The whole comparator is REVERSED after the
  `CX` (via `Gate.reverse`), restoring `cmp`/`cad`/`Q_result`/`t` to their pre-comparator
  values (they are the adder's addend blocks, restored), leaving NO garbage: the ONLY
  net effect of the comparator sandwich is that the flag is cleared.

  Layout (all disjoint, `cmp` lowest so every add's gap side-condition holds):
    cmp  [cmpBase, cmpBase+(n+2))   carry cmpBase+(n+2)   (clean scratch acc)
    Q_result [accBase, accBase+(n+1))  holds y  (read width n+2; wires accBase+(n+1),
             accBase+(n+2) clean)     -- the reduce leaves this
    t-reg [tPos, tPos+(n+1))  holds t LIVE (wires tPos+(n+1), tPos+(n+2) clean)
    cad  [cadBase, cadBase+(n+2))   carry cadBase+(n+2)   (clean const/copy scratch)
  Ordering: cmpBase+(n+2) <= accBase, accBase+(n+2) < tPos, tPos+(n+2) < cadBase.
============================================================================-/

/-- **The reversible borrow comparator** (pure `Gate`).  `cmp += Q_result` (width n+2) ;
    `cmp += t-reg` (width n+2) ; `prepConst cad := C` ; `cmp += cad` ; `unprep cad`,
    where `C := 2^(n+1) - trunc`.  Lands `y + t + C` in the clean `(n+2)`-bit `cmp`
    accumulator, whose bit `n+1` is the re-derived borrow. -/
def borrowCompare (accBase tPos cmpBase cadBase n trunc : Nat) : Gate :=
  Gate.seq (relocatedAdderCircuit cmpBase accBase (n + 2))
    (Gate.seq (relocatedAdderCircuit cmpBase tPos (n + 2))
      (Gate.seq (prepConst cadBase (2 ^ (n + 1) - trunc) (n + 2))
        (Gate.seq (relocatedAdderCircuit cmpBase cadBase (n + 2))
          (prepConst cadBase (2 ^ (n + 1) - trunc) (n + 2)))))

/-- Structural peel of `borrowCompare` (the five `Gate.applyNat` layers). -/
theorem borrowCompare_peel (accBase tPos cmpBase cadBase n trunc : Nat) (f : Nat → Bool) :
    Gate.applyNat (borrowCompare accBase tPos cmpBase cadBase n trunc) f
      = Gate.applyNat (prepConst cadBase (2 ^ (n + 1) - trunc) (n + 2))
          (Gate.applyNat (relocatedAdderCircuit cmpBase cadBase (n + 2))
            (Gate.applyNat (prepConst cadBase (2 ^ (n + 1) - trunc) (n + 2))
              (Gate.applyNat (relocatedAdderCircuit cmpBase tPos (n + 2))
                (Gate.applyNat (relocatedAdderCircuit cmpBase accBase (n + 2)) f)))) := rfl

/-- **The comparator loads the sum `y + t + C` into the clean `cmp`.**  On a clean-`cmp`,
    clean-`cad`, clean-carries input where `Q_result` (width n+2) decodes to `y` and the
    live `t`-register (width n+2) decodes to `t`, the forward comparator lands
    `decodeReg (cmpBase) (n+2) = y + t + (2^(n+1)-trunc)` (exact, since the sum fits n+2
    bits by `comparator_sum_lt`).  Hence its bit `n+1` is the re-derived borrow. -/
theorem borrowCompare_cmp (accBase tPos cmpBase cadBase n trunc y t : Nat) (f : Nat → Bool)
    (hcma : cmpBase + (n + 2) ≤ accBase)
    (hat  : accBase + (n + 2) < tPos)
    (htc  : tPos + (n + 2) < cadBase)
    (hcarry_a : f (accBase + (n + 2)) = false)
    (hcarry_t : f (tPos + (n + 2)) = false)
    (hcarry_c : f (cadBase + (n + 2)) = false)
    (hcmp0 : decodeReg (fun i => cmpBase + i) (n + 2) f = 0)
    (hy : decodeReg (fun i => accBase + i) (n + 2) f = y)
    (ht : decodeReg (fun i => tPos + i) (n + 2) f = t)
    (hcad0 : ∀ i, i < n + 2 → f (cadBase + i) = false)
    (hy_lt : y < 2 ^ (n + 2)) (ht_lt : t < 2 ^ (n + 2))
    (hsum_lt : y + t + (2 ^ (n + 1) - trunc) < 2 ^ (n + 2)) :
    decodeReg (fun i => cmpBase + i) (n + 2)
      (Gate.applyNat (borrowCompare accBase tPos cmpBase cadBase n trunc) f)
      = y + t + (2 ^ (n + 1) - trunc) := by
  set C := 2 ^ (n + 1) - trunc with hC
  have hClt : C < 2 ^ (n + 2) := by omega
  rw [borrowCompare_peel]
  -- layer 1: cmp += Q_result
  set s1 := Gate.applyNat (relocatedAdderCircuit cmpBase accBase (n + 2)) f with hs1
  have hs1_cmp : decodeReg (fun i => cmpBase + i) (n + 2) s1 = y := by
    rw [hs1, relocated_sumCorrect (n + 2) cmpBase accBase f hcma hcarry_a, hcmp0, hy, Nat.zero_add,
        Nat.mod_eq_of_lt hy_lt]
  have hs1_t : decodeReg (fun i => tPos + i) (n + 2) s1 = t := by
    rw [← ht]; refine decodeReg_ext _ _ _ _ (fun i hi => ?_)
    rw [hs1, relocated_frame (n + 2) cmpBase accBase f (tPos + i) hcma (by unfold inBlock; omega)]
  have hs1_carry_t : s1 (tPos + (n + 2)) = false := by
    rw [hs1, relocated_frame (n + 2) cmpBase accBase f (tPos + (n + 2)) hcma (by unfold inBlock; omega)]
    exact hcarry_t
  have hs1_cad : ∀ i, i < n + 2 → s1 (cadBase + i) = false := fun i hi => by
    rw [hs1, relocated_frame (n + 2) cmpBase accBase f (cadBase + i) hcma (by unfold inBlock; omega)]
    exact hcad0 i hi
  have hs1_carry_c : s1 (cadBase + (n + 2)) = false := by
    rw [hs1, relocated_frame (n + 2) cmpBase accBase f (cadBase + (n + 2)) hcma (by unfold inBlock; omega)]
    exact hcarry_c
  -- layer 2: cmp += t
  set s2 := Gate.applyNat (relocatedAdderCircuit cmpBase tPos (n + 2)) s1 with hs2
  have hgap_ct : cmpBase + (n + 2) ≤ tPos := by omega
  have hs2_cmp : decodeReg (fun i => cmpBase + i) (n + 2) s2 = y + t := by
    rw [hs2, relocated_sumCorrect (n + 2) cmpBase tPos s1 hgap_ct hs1_carry_t, hs1_cmp, hs1_t,
        Nat.mod_eq_of_lt (by omega)]
  have hs2_cad : ∀ i, i < n + 2 → s2 (cadBase + i) = false := fun i hi => by
    rw [hs2, relocated_frame (n + 2) cmpBase tPos s1 (cadBase + i) hgap_ct (by unfold inBlock; omega)]
    exact hs1_cad i hi
  have hs2_carry_c : s2 (cadBase + (n + 2)) = false := by
    rw [hs2, relocated_frame (n + 2) cmpBase tPos s1 (cadBase + (n + 2)) hgap_ct (by unfold inBlock; omega)]
    exact hs1_carry_c
  -- layer 3: prep cad = C
  set s3 := Gate.applyNat (prepConst cadBase C (n + 2)) s2 with hs3
  have hgap_cc : cmpBase + (n + 2) ≤ cadBase := by omega
  have hs3_cad : decodeReg (fun i => cadBase + i) (n + 2) s3 = C := by
    rw [decodeReg_eq_mod_of_testBit (fun i => cadBase + i) (n + 2) C s3 (fun i hi => ?_)]
    · rw [Nat.mod_eq_of_lt (by omega)]
    · rw [hs3]; exact prepConst_at cadBase C s2 (n + 2) hs2_cad i hi
  have hs3_cmp : decodeReg (fun i => cmpBase + i) (n + 2) s3 = y + t := by
    rw [← hs2_cmp]; refine decodeReg_ext _ _ _ _ (fun i hi => ?_)
    rw [hs3, prepConst_frame cadBase C s2 (n + 2) (cmpBase + i) (fun k hk => by omega)]
  have hs3_carry_c : s3 (cadBase + (n + 2)) = false := by
    rw [hs3, prepConst_frame cadBase C s2 (n + 2) (cadBase + (n + 2)) (fun k hk => by omega)]
    exact hs2_carry_c
  -- layer 4: cmp += cad
  set s4 := Gate.applyNat (relocatedAdderCircuit cmpBase cadBase (n + 2)) s3 with hs4
  have hs4_cmp : decodeReg (fun i => cmpBase + i) (n + 2) s4 = y + t + C := by
    rw [hs4, relocated_sumCorrect (n + 2) cmpBase cadBase s3 hgap_cc hs3_carry_c, hs3_cmp, hs3_cad,
        Nat.mod_eq_of_lt (by omega)]
  -- layer 5: unprep cad (frames cmp, cmpBase < cadBase)
  refine Eq.trans (decodeReg_ext _ _ _ _ (fun i hi => ?_)) hs4_cmp
  rw [prepConst_frame cadBase C s4 (n + 2) (cmpBase + i) (fun k hk => by omega)]

/-- **`Gate.reverse` preserves well-typedness** (keeps every generator, reorders `seq`). -/
theorem reverse_wellTyped : ∀ (g : Gate) (d : Nat), Gate.WellTyped d g →
    Gate.WellTyped d (Gate.reverse g)
  | Gate.I, _, h => h
  | Gate.X _, _, h => h
  | Gate.CX _ _, _, h => h
  | Gate.CCX _ _ _, _, h => h
  | Gate.seq g₁ g₂, d, h => ⟨reverse_wellTyped g₂ d h.2, reverse_wellTyped g₁ d h.1⟩

/-- **`borrowCompare` is well-typed** at any `dim` covering the whole comparator footprint
    (`cadBase + (n+2) + 1 <= dim`), with the linear ordering
    `cmpBase+(n+2) <= accBase < ... < accBase+(n+2) < tPos`, `tPos+(n+2) < cadBase`. -/
theorem borrowCompare_wellTyped (accBase tPos cmpBase cadBase n trunc dim : Nat)
    (hcma : cmpBase + (n + 2) ≤ accBase)
    (hat  : accBase + (n + 2) < tPos)
    (htc  : tPos + (n + 2) < cadBase)
    (hdim : cadBase + (n + 2) + 1 ≤ dim) :
    Gate.WellTyped dim (borrowCompare accBase tPos cmpBase cadBase n trunc) := by
  have h0 : 0 < dim := by omega
  unfold borrowCompare
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact relocated_wellTyped (n + 2) cmpBase accBase dim (by omega) (by omega)
  · exact relocated_wellTyped (n + 2) cmpBase tPos dim (by omega) (by omega)
  · exact prepConst_wellTyped cadBase (2 ^ (n + 1) - trunc) (n + 2) dim h0 (by omega)
  · exact relocated_wellTyped (n + 2) cmpBase cadBase dim (by omega) (by omega)
  · exact prepConst_wellTyped cadBase (2 ^ (n + 1) - trunc) (n + 2) dim h0 (by omega)

/-============================================================================
  PART 4 -- THE FULLY-REVERSIBLE REDUCE GATE `contigReduceGateFullRev` (pure Gate).

  = the reduce (CX borrow->flag ; prep trunc gated ; adder x1->y ; unprep) THEN the
  comparator sandwich (borrowCompare ; CX (cmp bit n+1)->flag ; reverse borrowCompare).
  The reduce lands `y` in `Q_result` and the borrow `b0 = x1.testBit n` in `flag`; the
  comparator lands `b = (y+t+C).testBit(n+1)` in `cmp[n+1]`; the `CX` XORs `b` into the
  flag, and since `b = b0` (borrow_rederive) the flag becomes `false`; the reversed
  comparator restores `cmp`/`cad`/`Q_result`/`t` (adder addend-restore + reverse-cancel),
  framing the flag.  NO measurement, NO garbage wire.

  LAYOUT (flag in the reduce GAP, comparator scratch BELOW the reduce accumulator):
    cmp [cmpBase, cmpBase+(n+2))  carry cmpBase+(n+2)   (clean)
    Q_result [accBase, accBase+(n+1))  holds x1;  accBase+(n+1), accBase+(n+2) clean
    t-reg [tPos, tPos+(n+1))  holds t LIVE;  tPos+(n+1), tPos+(n+2) clean
    cad [cadBase, cadBase+(n+2))  carry cadBase+(n+2)   (clean)
    flag flagPos  (in the reduce gap: cadBase+(n+2) <= flagPos < addBase)
    addend [addBase, addBase+(n+1))  carry addBase+(n+1)  (clean)
  Ordering: cmpBase+(n+2) <= accBase, accBase+(n+2) < tPos, tPos+(n+2) < cadBase,
            cadBase+(n+2) <= flagPos, accBase+n < flagPos, flagPos < addBase,
            accBase+(n+1) <= addBase.
============================================================================-/

/-- **The fully-reversible mod-`trunc` reduce** (pure `Gate`, no `EGate.mz`, no garbage).
    Reduce part (CX borrow->flag ; masked-prep `trunc` ; adder `x1 -> y` ; unprep) then
    the comparator sandwich (`borrowCompare` ; `CX (cmpBase+(n+1)) flagPos` ; reversed
    `borrowCompare`) which re-derives the borrow and clears the flag reversibly. -/
def contigReduceGateFullRev (accBase addBase flagPos tPos cmpBase cadBase n trunc : Nat) : Gate :=
  Gate.seq
    (Gate.seq (Gate.CX (accBase + n) flagPos)
      (Gate.seq (prepMasked flagPos addBase trunc (n + 1))
        (Gate.seq (relocatedAdderCircuit accBase addBase (n + 1))
          (prepMasked flagPos addBase trunc (n + 1)))))
    (Gate.seq (borrowCompare accBase tPos cmpBase cadBase n trunc)
      (Gate.seq (Gate.CX (cmpBase + (n + 1)) flagPos)
        (Gate.reverse (borrowCompare accBase tPos cmpBase cadBase n trunc))))

/-- **The layout side-conditions** for `contigReduceGateFullRev` (all regions disjoint,
    flag in the reduce gap, comparator scratch below the accumulator). -/
structure FullRevLayout (accBase addBase flagPos tPos cmpBase cadBase n : Nat) : Prop where
  gap_cmp_acc : cmpBase + (n + 2) ≤ accBase
  gap_acc_t   : accBase + (n + 2) < tPos
  gap_t_cad   : tPos + (n + 2) < cadBase
  flag_lo     : cadBase + (n + 2) < flagPos
  flag_gap_hi : flagPos < addBase
  reduce_gap  : accBase + (n + 1) ≤ addBase

/-- **The reduce part's `Q_result` value** (4-layer reduce, flag in the gap
    `accBase+n < flagPos < addBase`).  Same as `contigReduceGate_val`: the copy-borrow,
    masked-prep, adder and unprep land `(x1 + [x1.testBit n]*trunc) % 2^(n+1)`. -/
theorem reducePart_Qval (accBase addBase flagPos n trunc x1 : Nat) (f : Nat → Bool)
    (hgap : accBase + (n + 1) ≤ addBase)
    (hflag_gap_lo : accBase + n < flagPos) (hflag_gap_hi : flagPos < addBase)
    (hflag_clean : f flagPos = false)
    (htrunc_le : trunc < 2 ^ (n + 1))
    (haddend : ∀ i, i < n + 1 → f (addBase + i) = false)
    (hcarry : f (addBase + (n + 1)) = false)
    (hx1 : decodeReg (fun i => accBase + i) (n + 1) f = x1) :
    decodeReg (fun i => accBase + i) (n + 1)
        (Gate.applyNat
          (Gate.seq (Gate.CX (accBase + n) flagPos)
            (Gate.seq (prepMasked flagPos addBase trunc (n + 1))
              (Gate.seq (relocatedAdderCircuit accBase addBase (n + 1))
                (prepMasked flagPos addBase trunc (n + 1))))) f)
      = (x1 + (if f (accBase + n) then trunc else 0)) % 2 ^ (n + 1) := by
  have hctrl_ne : ∀ i, flagPos ≠ addBase + i := fun i => by omega
  set s0 := Gate.applyNat (Gate.CX (accBase + n) flagPos) f with hs0
  have hs0_off : ∀ q, q ≠ flagPos → s0 q = f q := fun q hq => by
    rw [hs0, Gate.applyNat_CX, update_neq _ _ _ _ hq]
  have hs0_flag : s0 flagPos = f (accBase + n) := by
    rw [hs0, Gate.applyNat_CX, update_eq, hflag_clean, Bool.false_xor]
  have hs0_addend : ∀ i, i < n + 1 → s0 (addBase + i) = false := fun i hi => by
    rw [hs0_off _ (by omega)]; exact haddend i hi
  have hs0_carry : s0 (addBase + (n + 1)) = false := by
    rw [hs0_off _ (by omega)]; exact hcarry
  have hs0_dlog : decodeReg (fun i => accBase + i) (n + 1) s0 = x1 := by
    rw [← hx1]; exact decodeReg_ext _ _ _ _ (fun i hi => hs0_off _ (by omega))
  set s1 := Gate.applyNat (prepMasked flagPos addBase trunc (n + 1)) s0 with hs1
  have hs1_addend_dec : decodeReg (fun i => addBase + i) (n + 1) s1
      = (if s0 flagPos then trunc else 0) := by
    rw [decodeReg_eq_mod_of_testBit (fun i => addBase + i) (n + 1)
          (if s0 flagPos then trunc else 0) s1 (fun i hi => ?_)]
    · rw [Nat.mod_eq_of_lt (by split <;> [exact htrunc_le; positivity])]
    · rw [hs1, prepMasked_at flagPos addBase trunc s0 hctrl_ne (n + 1) hs0_addend i hi]
      by_cases hb : s0 flagPos
      · rw [if_pos hb]; simp [hb]
      · rw [if_neg hb]; simp [hb, Nat.zero_testBit]
  have hs1_carry : s1 (addBase + (n + 1)) = false := by
    rw [hs1, prepMasked_frame flagPos addBase trunc s0 (n + 1) (addBase + (n + 1))
          (fun i hi => by omega)]
    exact hs0_carry
  have hs1_dlog : decodeReg (fun i => accBase + i) (n + 1) s1 = x1 := by
    rw [← hs0_dlog]; refine decodeReg_ext _ _ _ _ (fun i hi => ?_)
    rw [hs1, prepMasked_frame flagPos addBase trunc s0 (n + 1) (accBase + i) (fun k hk => by omega)]
  set s2 := Gate.applyNat (relocatedAdderCircuit accBase addBase (n + 1)) s1 with hs2
  have hs2_dlog : decodeReg (fun i => accBase + i) (n + 1) s2
      = (x1 + (if s0 flagPos then trunc else 0)) % 2 ^ (n + 1) := by
    rw [hs2, relocated_sumCorrect (n + 1) accBase addBase s1 hgap hs1_carry, hs1_dlog,
        hs1_addend_dec]
  show decodeReg (fun i => accBase + i) (n + 1)
      (Gate.applyNat (prepMasked flagPos addBase trunc (n + 1)) s2) = _
  rw [← hs0_flag, ← hs2_dlog]
  refine decodeReg_ext _ _ _ _ (fun i hi => ?_)
  rw [prepMasked_frame flagPos addBase trunc s2 (n + 1) (accBase + i) (fun k hk => by omega)]

/-- **[STEP A -- VALUE] `contigReduceGateFullRev_val`.**  Same `Q_result` decode as the
    measured `contigReduceGate` (`contigReduceGate_val`): on the reduce's post-subtract
    input (`Q_result` decodes to `x1`, addend/carry clean, flag clean and in the gap, all
    layout gaps), the fully-reversible gate lands
      `(x1 + (if f (accBase+n) then trunc else 0)) % 2^(n+1)`.
    The comparator sandwich nets to IDENTITY on `Q_result`: the reversed `borrowCompare`
    cancels the forward one (`applyNat_reverse_cancel`), and the intervening `CX` only
    touches the flag (`flagPos >= dim`, `applyNat_commute_update_above_dim`). -/
theorem contigReduceGateFullRev_val (accBase addBase flagPos tPos cmpBase cadBase n trunc : Nat)
    (x1 : Nat) (f : Nat → Bool)
    (hL : FullRevLayout accBase addBase flagPos tPos cmpBase cadBase n)
    (hflag_clean : f flagPos = false)
    (htrunc_le : trunc < 2 ^ (n + 1))
    (haddend : ∀ i, i < n + 1 → f (addBase + i) = false)
    (hcarry : f (addBase + (n + 1)) = false)
    (hx1 : decodeReg (fun i => accBase + i) (n + 1) f = x1) :
    decodeReg (fun i => accBase + i) (n + 1)
        (Gate.applyNat (contigReduceGateFullRev accBase addBase flagPos tPos cmpBase cadBase n trunc) f)
      = (x1 + (if f (accBase + n) then trunc else 0)) % 2 ^ (n + 1) := by
  obtain ⟨hcma, hat, htc, hflo, hfhi, hrg⟩ := hL
  have hred : decodeReg (fun i => accBase + i) (n + 1)
      (Gate.applyNat
        (Gate.seq (Gate.CX (accBase + n) flagPos)
          (Gate.seq (prepMasked flagPos addBase trunc (n + 1))
            (Gate.seq (relocatedAdderCircuit accBase addBase (n + 1))
              (prepMasked flagPos addBase trunc (n + 1))))) f)
      = (x1 + (if f (accBase + n) then trunc else 0)) % 2 ^ (n + 1) :=
    reducePart_Qval accBase addBase flagPos n trunc x1 f hrg (by omega) hfhi hflag_clean htrunc_le
      haddend hcarry hx1
  set sRed := Gate.applyNat
      (Gate.seq (Gate.CX (accBase + n) flagPos)
        (Gate.seq (prepMasked flagPos addBase trunc (n + 1))
          (Gate.seq (relocatedAdderCircuit accBase addBase (n + 1))
            (prepMasked flagPos addBase trunc (n + 1))))) f with hsRed
  have hgate : Gate.applyNat (contigReduceGateFullRev accBase addBase flagPos tPos cmpBase cadBase n trunc) f
      = Gate.applyNat (Gate.reverse (borrowCompare accBase tPos cmpBase cadBase n trunc))
          (Gate.applyNat (Gate.CX (cmpBase + (n + 1)) flagPos)
            (Gate.applyNat (borrowCompare accBase tPos cmpBase cadBase n trunc) sRed)) := rfl
  rw [hgate]
  have hwt : Gate.WellTyped (cadBase + (n + 2) + 1) (borrowCompare accBase tPos cmpBase cadBase n trunc) :=
    borrowCompare_wellTyped accBase tPos cmpBase cadBase n trunc (cadBase + (n + 2) + 1) hcma hat htc (le_refl _)
  have hwtR : Gate.WellTyped (cadBase + (n + 2) + 1)
      (Gate.reverse (borrowCompare accBase tPos cmpBase cadBase n trunc)) :=
    reverse_wellTyped _ (cadBase + (n + 2) + 1) hwt
  set t1 := Gate.applyNat (borrowCompare accBase tPos cmpBase cadBase n trunc) sRed with ht1
  rw [Gate.applyNat_CX]
  have hdimle : cadBase + (n + 2) + 1 ≤ flagPos := hflo
  have hcomm := applyNat_commute_update_above_dim (cadBase + (n + 2) + 1)
      (Gate.reverse (borrowCompare accBase tPos cmpBase cadBase n trunc)) hwtR
      t1 flagPos (xor (t1 flagPos) (t1 (cmpBase + (n + 1)))) hdimle
  rw [hcomm]
  have hrc : Gate.applyNat (Gate.reverse (borrowCompare accBase tPos cmpBase cadBase n trunc)) t1 = sRed := by
    rw [ht1]; exact applyNat_reverse_cancel _ (cadBase + (n + 2) + 1) hwt sRed
  rw [hrc]
  refine Eq.trans (decodeReg_ext (fun i => accBase + i) (n + 1) _ sRed (fun i hi => ?_)) hred
  show update sRed flagPos _ (accBase + i) = sRed (accBase + i)
  rw [update_neq _ _ _ _ (by omega)]

/-- **The reduce part frames wires below the accumulator** (`p < accBase`, `p != flagPos`).
    Used to carry the comparator scratch `cmp` (below `accBase`) clean into the comparator. -/
theorem reducePart_frame_low (accBase addBase flagPos n trunc : Nat) (f : Nat → Bool)
    (hgap : accBase + (n + 1) ≤ addBase) (p : Nat) (hp : p < accBase) (hpf : p ≠ flagPos) :
    Gate.applyNat
        (Gate.seq (Gate.CX (accBase + n) flagPos)
          (Gate.seq (prepMasked flagPos addBase trunc (n + 1))
            (Gate.seq (relocatedAdderCircuit accBase addBase (n + 1))
              (prepMasked flagPos addBase trunc (n + 1))))) f p = f p := by
  show Gate.applyNat (prepMasked flagPos addBase trunc (n + 1))
      (Gate.applyNat (relocatedAdderCircuit accBase addBase (n + 1))
        (Gate.applyNat (prepMasked flagPos addBase trunc (n + 1))
          (Gate.applyNat (Gate.CX (accBase + n) flagPos) f))) p = f p
  rw [prepMasked_frame flagPos addBase trunc _ (n + 1) p (fun k hk => by omega),
      relocated_frame (n + 1) accBase addBase _ p hgap (by unfold inBlock; omega),
      prepMasked_frame flagPos addBase trunc _ (n + 1) p (fun k hk => by omega),
      Gate.applyNat_CX, update_neq _ _ _ _ hpf]

/-- **The reduce part frames wires in the reduce GAP** (`accBase+(n+1) <= p < addBase`,
    `p != flagPos`).  Used to carry `t-reg`, `cad` (in the gap) into the comparator: the
    adder leaves the gap untouched (`relocated_gap_frame`); `CX`/`prep` are disjoint. -/
theorem reducePart_frame_gap (accBase addBase flagPos n trunc : Nat) (f : Nat → Bool)
    (hgap : accBase + (n + 1) ≤ addBase) (p : Nat)
    (hp1 : accBase + (n + 1) ≤ p) (hp2 : p < addBase) (hpf : p ≠ flagPos) :
    Gate.applyNat
        (Gate.seq (Gate.CX (accBase + n) flagPos)
          (Gate.seq (prepMasked flagPos addBase trunc (n + 1))
            (Gate.seq (relocatedAdderCircuit accBase addBase (n + 1))
              (prepMasked flagPos addBase trunc (n + 1))))) f p = f p := by
  show Gate.applyNat (prepMasked flagPos addBase trunc (n + 1))
      (Gate.applyNat (relocatedAdderCircuit accBase addBase (n + 1))
        (Gate.applyNat (prepMasked flagPos addBase trunc (n + 1))
          (Gate.applyNat (Gate.CX (accBase + n) flagPos) f))) p = f p
  rw [prepMasked_frame flagPos addBase trunc _ (n + 1) p (fun k hk => by omega),
      relocated_gap_frame (n + 1) accBase addBase _ p hgap hp1 hp2,
      prepMasked_frame flagPos addBase trunc _ (n + 1) p (fun k hk => by omega),
      Gate.applyNat_CX, update_neq _ _ _ _ hpf]

/-- **The reduce part sets the flag to the copied borrow** `f (accBase+n)`
    (`= x1.testBit n`).  The `CX` copies it; the two `prep`s and the adder frame `flagPos`
    (`flagPos != addBase+i`, `flagPos` in the adder gap `accBase+n < flagPos < addBase`). -/
theorem reducePart_flag (accBase addBase flagPos n trunc : Nat) (f : Nat → Bool)
    (hgap : accBase + (n + 1) ≤ addBase)
    (hflag_gap_lo : accBase + n < flagPos) (hflag_gap_hi : flagPos < addBase)
    (hflag_clean : f flagPos = false) :
    Gate.applyNat
        (Gate.seq (Gate.CX (accBase + n) flagPos)
          (Gate.seq (prepMasked flagPos addBase trunc (n + 1))
            (Gate.seq (relocatedAdderCircuit accBase addBase (n + 1))
              (prepMasked flagPos addBase trunc (n + 1))))) f flagPos = f (accBase + n) := by
  show Gate.applyNat (prepMasked flagPos addBase trunc (n + 1))
      (Gate.applyNat (relocatedAdderCircuit accBase addBase (n + 1))
        (Gate.applyNat (prepMasked flagPos addBase trunc (n + 1))
          (Gate.applyNat (Gate.CX (accBase + n) flagPos) f))) flagPos = f (accBase + n)
  rw [prepMasked_frame flagPos addBase trunc _ (n + 1) flagPos (fun k hk => by omega),
      relocated_gap_frame (n + 1) accBase addBase _ flagPos hgap (by omega) hflag_gap_hi,
      prepMasked_frame flagPos addBase trunc _ (n + 1) flagPos (fun k hk => by omega),
      Gate.applyNat_CX, update_eq, hflag_clean, Bool.false_xor]

/-============================================================================
  PART 5 -- THE LOAD-BEARING FLAG-CLEAN (no garbage).

  On the reduce's post-subtract input (`Q_result = x1`, `t-reg = t` LIVE, all scratch and
  flag clean, layout gaps), the fully-reversible reduce leaves the flag GENUINELY `false`.
  The flag holds `b0 = x1.testBit n` (the copied borrow) after the reduce; the comparator
  lands `b = (y+t+C).testBit(n+1)` in `cmp[n+1]`; the `CX` XORs `b` into the flag; and
  `borrow_rederive` gives `b = b0`, so the flag becomes `false`; the reversed comparator
  then FRAMES the flag (disjoint from the comparator footprint).  This evaluates to `false`
  through `borrow_rederive`/`fullRev_flag_clears` -- NOT by fiat.
============================================================================-/

/-- **[STEP B -- FLAG CLEAN] `contigReduceGateFullRev_flag_clean`.**  The fully-reversible
    reduce leaves `flagPos` GENUINELY `false` (no garbage).  Load-bearing: the re-derived
    borrow (`borrow_rederive`) equals the copied borrow, so the `CX` clears the flag, and
    the reversed comparator frames it.  Requires the LIVE `t`-register (`t-reg = t`) and the
    arithmetic regime `x0,t < trunc <= 2^n` under which `borrow_rederive` holds. -/
theorem contigReduceGateFullRev_flag_clean
    (accBase addBase flagPos tPos cmpBase cadBase n trunc x0 t : Nat) (f : Nat → Bool)
    (hL : FullRevLayout accBase addBase flagPos tPos cmpBase cadBase n)
    (hx0 : x0 < trunc) (ht : t < trunc) (htrunc_pos : 0 < trunc) (htrunc_band : trunc ≤ 2 ^ n)
    (hflag_clean : f flagPos = false)
    (haddend : ∀ i, i < n + 1 → f (addBase + i) = false)
    (hcarry : f (addBase + (n + 1)) = false)
    -- comparator scratch clean and top-of-register wires clean, in the INPUT:
    (hcmp0 : ∀ i, i < n + 2 → f (cmpBase + i) = false)
    (hcad0 : ∀ i, i < n + 2 → f (cadBase + i) = false)
    (hcad_carry : f (cadBase + (n + 2)) = false)
    (hacc_top1 : f (accBase + (n + 1)) = false)
    (hacc_top2 : f (accBase + (n + 2)) = false)
    (htreg_top1 : f (tPos + (n + 1)) = false)
    (htreg_top2 : f (tPos + (n + 2)) = false)
    -- Q_result holds the runway rep x1; t-reg holds the live reduced table value t
    (hx1 : decodeReg (fun i => accBase + i) (n + 1) f
            = (x0 + (2 ^ (n + 1) - t)) % 2 ^ (n + 1))
    (htdec : decodeReg (fun i => tPos + i) (n + 1) f = t) :
    Gate.applyNat (contigReduceGateFullRev accBase addBase flagPos tPos cmpBase cadBase n trunc) f flagPos
      = false := by
  obtain ⟨hcma, hat, htc, hflo, hfhi, hrg⟩ := hL
  set x1 := (x0 + (2 ^ (n + 1) - t)) % 2 ^ (n + 1) with hx1def
  set y := cosetStepVal x0 t trunc with hydef
  set C := 2 ^ (n + 1) - trunc with hCdef
  have htrunc_lt : trunc < 2 ^ (n + 1) := by
    have : (2 : Nat) ^ n < 2 ^ (n + 1) := by
      have := Nat.pow_lt_pow_right (a := 2) (by omega) (Nat.lt_succ_self n); omega
    omega
  have hy_lt : y < trunc := cosetStepVal_lt x0 t trunc htrunc_pos
  -- === the reduce part output state sRed ===
  set sRed := Gate.applyNat
      (Gate.seq (Gate.CX (accBase + n) flagPos)
        (Gate.seq (prepMasked flagPos addBase trunc (n + 1))
          (Gate.seq (relocatedAdderCircuit accBase addBase (n + 1))
            (prepMasked flagPos addBase trunc (n + 1))))) f with hsRed
  -- (flag after reduce = copied borrow = x1.testBit n)
  have hf_accn : f (accBase + n) = x1.testBit n := by
    rw [← hx1]; exact (decodeReg_testBit (fun i => accBase + i) (n + 1) f n (by omega)).symm
  have hsRed_flag : sRed flagPos = x1.testBit n := by
    rw [hsRed, reducePart_flag accBase addBase flagPos n trunc f hrg (by omega) hfhi hflag_clean,
        hf_accn]
  -- (Q_result after reduce, width n+1, = y)
  have hsRed_Q1 : decodeReg (fun i => accBase + i) (n + 1) sRed = y := by
    rw [hsRed,
        reducePart_Qval accBase addBase flagPos n trunc x1 f hrg (by omega) hfhi hflag_clean
          htrunc_lt haddend hcarry hx1, hf_accn, hydef]
    have := reduce_step_eq x0 t trunc n hx0 (by omega) htrunc_pos htrunc_band
    simpa [hx1def] using this
  -- (top wire accBase+(n+1) clean in sRed, so width n+2 decode = y)
  have hsRed_acctop : sRed (accBase + (n + 1)) = false := by
    rw [hsRed, reducePart_frame_gap accBase addBase flagPos n trunc f hrg (accBase + (n + 1))
          (le_refl _) (by omega) (by omega)]; exact hacc_top1
  have hsRed_Q2 : decodeReg (fun i => accBase + i) (n + 2) sRed = y := by
    rw [show n + 2 = (n + 1) + 1 from rfl, decodeReg_succ_eq, hsRed_Q1, hsRed_acctop,
        if_neg (by simp)]; omega
  -- (t-reg preserved, width n+1 = t; top wire clean -> width n+2 = t)
  have hsRed_t1 : decodeReg (fun i => tPos + i) (n + 1) sRed = t := by
    rw [← htdec]; refine decodeReg_ext _ _ _ _ (fun i hi => ?_)
    rw [hsRed, reducePart_frame_gap accBase addBase flagPos n trunc f hrg (tPos + i)
          (by omega) (by omega) (by omega)]
  have hsRed_ttop : sRed (tPos + (n + 1)) = false := by
    rw [hsRed, reducePart_frame_gap accBase addBase flagPos n trunc f hrg (tPos + (n + 1))
          (by omega) (by omega) (by omega)]; exact htreg_top1
  have hsRed_t2 : decodeReg (fun i => tPos + i) (n + 2) sRed = t := by
    rw [show n + 2 = (n + 1) + 1 from rfl, decodeReg_succ_eq, hsRed_t1, hsRed_ttop,
        if_neg (by simp)]; omega
  -- (comparator scratch clean in sRed)
  have hsRed_cmp0 : decodeReg (fun i => cmpBase + i) (n + 2) sRed = 0 := by
    rw [decodeReg_eq_mod_of_testBit (fun i => cmpBase + i) (n + 2) 0 sRed (fun i hi => ?_)]
    · simp
    · rw [hsRed, reducePart_frame_low accBase addBase flagPos n trunc f hrg (cmpBase + i)
            (by omega) (by omega)]; rw [hcmp0 i hi]; simp
  have hsRed_cad0 : ∀ i, i < n + 2 → sRed (cadBase + i) = false := fun i hi => by
    rw [hsRed, reducePart_frame_gap accBase addBase flagPos n trunc f hrg (cadBase + i)
          (by omega) (by omega) (by omega)]; exact hcad0 i hi
  have hsRed_acccarry : sRed (accBase + (n + 2)) = false := by
    rw [hsRed, reducePart_frame_gap accBase addBase flagPos n trunc f hrg (accBase + (n + 2))
          (by omega) (by omega) (by omega)]; exact hacc_top2
  have hsRed_tcarry : sRed (tPos + (n + 2)) = false := by
    rw [hsRed, reducePart_frame_gap accBase addBase flagPos n trunc f hrg (tPos + (n + 2))
          (by omega) (by omega) (by omega)]; exact htreg_top2
  have hsRed_cadcarry : sRed (cadBase + (n + 2)) = false := by
    rw [hsRed, reducePart_frame_gap accBase addBase flagPos n trunc f hrg (cadBase + (n + 2))
          (by omega) (by omega) (by omega)]; exact hcad_carry
  -- === the comparator on sRed: cmp lands y + t + C ===
  have hsum_lt : y + t + C < 2 ^ (n + 2) := comparator_sum_lt x0 t trunc n hx0 (by omega) htrunc_pos htrunc_band
  set t1 := Gate.applyNat (borrowCompare accBase tPos cmpBase cadBase n trunc) sRed with ht1
  have ht1_cmp : decodeReg (fun i => cmpBase + i) (n + 2) t1 = y + t + C := by
    rw [ht1]
    exact borrowCompare_cmp accBase tPos cmpBase cadBase n trunc y t sRed hcma hat htc
      hsRed_acccarry hsRed_tcarry hsRed_cadcarry hsRed_cmp0 hsRed_Q2 hsRed_t2 hsRed_cad0
      (by omega) (by omega) hsum_lt
  -- cmp bit n+1 = b = re-derived borrow
  have ht1_bit : t1 (cmpBase + (n + 1)) = (y + t + C).testBit (n + 1) := by
    rw [← decodeReg_testBit (fun i => cmpBase + i) (n + 2) t1 (n + 1) (by omega), ht1_cmp]
  -- flag intact through the forward comparator (flagPos disjoint from comparator footprint)
  have hwt : Gate.WellTyped (cadBase + (n + 2) + 1) (borrowCompare accBase tPos cmpBase cadBase n trunc) :=
    borrowCompare_wellTyped accBase tPos cmpBase cadBase n trunc (cadBase + (n + 2) + 1) hcma hat htc (le_refl _)
  have hwtR : Gate.WellTyped (cadBase + (n + 2) + 1)
      (Gate.reverse (borrowCompare accBase tPos cmpBase cadBase n trunc)) :=
    reverse_wellTyped _ (cadBase + (n + 2) + 1) hwt
  -- forward comparator frames flagPos (flagPos >= dim): applyNat bc (update ...) commute
  -- but we need: t1 flagPos = sRed flagPos.  Use commute with a DUMMY? Simpler: flagPos above
  -- dim implies applyNat bc frames flagPos, via commute_update from the constant part.
  have ht1_flag : t1 flagPos = sRed flagPos := by
    rw [ht1]
    exact FormalRV.Shor.GidneyInPlace.GatePerm.applyNat_frame
      (borrowCompare accBase tPos cmpBase cadBase n trunc) (cadBase + (n + 2) + 1) hwt sRed flagPos hflo
  -- === the CX at cmp bit -> flag ===
  have hgate : Gate.applyNat (contigReduceGateFullRev accBase addBase flagPos tPos cmpBase cadBase n trunc) f flagPos
      = Gate.applyNat (Gate.reverse (borrowCompare accBase tPos cmpBase cadBase n trunc))
          (Gate.applyNat (Gate.CX (cmpBase + (n + 1)) flagPos) t1) flagPos := rfl
  rw [hgate, Gate.applyNat_CX]
  -- reverse comparator frames flagPos (flagPos >= dim): commute update
  have hcomm := applyNat_commute_update_above_dim (cadBase + (n + 2) + 1)
      (Gate.reverse (borrowCompare accBase tPos cmpBase cadBase n trunc)) hwtR
      t1 flagPos (xor (t1 flagPos) (t1 (cmpBase + (n + 1)))) hflo
  rw [hcomm, update_eq]
  -- now goal: xor (t1 flagPos) (t1 (cmpBase+(n+1))) = false
  rw [ht1_flag, hsRed_flag, ht1_bit, hCdef]
  exact fullRev_flag_clears x0 t trunc n hx0 (by omega) htrunc_pos htrunc_band

/-============================================================================
  PART 6 -- SCRATCH-CLEAN + RESTORATION + THE PACKAGED AGREEMENT.

  The reduce-part (`CX ; prep ; adder ; prep`) returns the addend block/carry clean
  (adder restores addend, un-prep clears it); the comparator sandwich FRAMES everything at
  and above `addBase` (its footprint is `[cmpBase, cadBase+(n+2)] < addBase`, and the
  intervening `CX` is on `flagPos`).  The comparator sandwich also RESTORES its own scratch
  (`cmp`, `cad`) and its addend registers (`Q_result`, `t-reg`) via reverse-cancel + the
  flag commute.  We package: same `Q_result` decode as the measured `contigReduceGate`,
  addend/carry clean, flag clean, `t-reg` restored, and `cmp`/`cad` restored clean -- NO
  garbage wire (unlike `contigReduceGateRev`'s persistent `gPos`).
============================================================================-/

/-- **The reduce part returns the addend block clean** (mirror of the measured gate). -/
theorem reducePart_addend_clean (accBase addBase flagPos n trunc : Nat) (f : Nat → Bool)
    (hgap : accBase + (n + 1) ≤ addBase)
    (hflag_gap_lo : accBase + n < flagPos) (hflag_gap_hi : flagPos < addBase)
    (haddend : ∀ i, i < n + 1 → f (addBase + i) = false)
    (i : Nat) (hi : i < n + 1) :
    Gate.applyNat
        (Gate.seq (Gate.CX (accBase + n) flagPos)
          (Gate.seq (prepMasked flagPos addBase trunc (n + 1))
            (Gate.seq (relocatedAdderCircuit accBase addBase (n + 1))
              (prepMasked flagPos addBase trunc (n + 1))))) f (addBase + i) = false := by
  have hctrl_ne : ∀ k, flagPos ≠ addBase + k := fun k => by omega
  show Gate.applyNat (prepMasked flagPos addBase trunc (n + 1))
      (Gate.applyNat (relocatedAdderCircuit accBase addBase (n + 1))
        (Gate.applyNat (prepMasked flagPos addBase trunc (n + 1))
          (Gate.applyNat (Gate.CX (accBase + n) flagPos) f))) (addBase + i) = false
  set s0 := Gate.applyNat (Gate.CX (accBase + n) flagPos) f with hs0
  have hs0_add : ∀ k, k < n + 1 → s0 (addBase + k) = false := fun k hk => by
    rw [hs0, Gate.applyNat_CX, update_neq _ _ _ _ (by omega)]; exact haddend k hk
  set s1 := Gate.applyNat (prepMasked flagPos addBase trunc (n + 1)) s0 with hs1
  have hs1_add : ∀ k, k < n + 1 → s1 (addBase + k) = (trunc.testBit k && s0 flagPos) := fun k hk => by
    rw [hs1]; exact prepMasked_at flagPos addBase trunc s0 hctrl_ne (n + 1) hs0_add k hk
  have hs1_flag : s1 flagPos = s0 flagPos := by
    rw [hs1, prepMasked_frame flagPos addBase trunc s0 (n + 1) flagPos (fun k _ => hctrl_ne k)]
  set s2 := Gate.applyNat (relocatedAdderCircuit accBase addBase (n + 1)) s1 with hs2
  have hs2_add : s2 (addBase + i) = (trunc.testBit i && s0 flagPos) := by
    rw [hs2, relocated_addendRestored (n + 1) accBase addBase s1 hgap i hi, hs1_add i hi]
  have hs2_flag : s2 flagPos = s0 flagPos := by
    rw [hs2, relocated_gap_frame (n + 1) accBase addBase s1 flagPos hgap (by omega) hflag_gap_hi,
        hs1_flag]
  rw [prepMasked_at_gen flagPos addBase trunc s2 hctrl_ne (n + 1) i hi, hs2_flag, hs2_add]
  cases s0 flagPos <;> cases trunc.testBit i <;> rfl

/-- **The reduce part returns the addend carry clean** (mirror of the measured gate). -/
theorem reducePart_carry_clean (accBase addBase flagPos n trunc : Nat) (f : Nat → Bool)
    (hgap : accBase + (n + 1) ≤ addBase)
    (hflag_gap_lo : accBase + n < flagPos) (hflag_gap_hi : flagPos < addBase)
    (hcarry : f (addBase + (n + 1)) = false) :
    Gate.applyNat
        (Gate.seq (Gate.CX (accBase + n) flagPos)
          (Gate.seq (prepMasked flagPos addBase trunc (n + 1))
            (Gate.seq (relocatedAdderCircuit accBase addBase (n + 1))
              (prepMasked flagPos addBase trunc (n + 1))))) f (addBase + (n + 1)) = false := by
  have hctrl_ne : ∀ k, flagPos ≠ addBase + k := fun k => by omega
  show Gate.applyNat (prepMasked flagPos addBase trunc (n + 1))
      (Gate.applyNat (relocatedAdderCircuit accBase addBase (n + 1))
        (Gate.applyNat (prepMasked flagPos addBase trunc (n + 1))
          (Gate.applyNat (Gate.CX (accBase + n) flagPos) f))) (addBase + (n + 1)) = false
  set s0 := Gate.applyNat (Gate.CX (accBase + n) flagPos) f with hs0
  have hs0_carry : s0 (addBase + (n + 1)) = false := by
    rw [hs0, Gate.applyNat_CX, update_neq _ _ _ _ (by omega)]; exact hcarry
  set s1 := Gate.applyNat (prepMasked flagPos addBase trunc (n + 1)) s0 with hs1
  have hs1_carry : s1 (addBase + (n + 1)) = false := by
    rw [hs1, prepMasked_frame flagPos addBase trunc s0 (n + 1) (addBase + (n + 1))
          (fun k hk => by omega)]; exact hs0_carry
  set s2 := Gate.applyNat (relocatedAdderCircuit accBase addBase (n + 1)) s1 with hs2
  have hs2_carry : s2 (addBase + (n + 1)) = false := by
    rw [hs2]; exact relocated_ancRestored (n + 1) accBase addBase s1 hgap hs1_carry
  rw [prepMasked_frame flagPos addBase trunc s2 (n + 1) (addBase + (n + 1)) (fun k hk => by omega)]
  exact hs2_carry

/-- **The comparator sandwich FRAMES wires at/above `addBase`** (`p >= addBase`, since the
    comparator footprint is `[cmpBase, cadBase+(n+2)] < addBase` and the `CX` is on
    `flagPos < addBase`).  So the full gate's action at such `p` equals the reduce part's. -/
theorem contigReduceGateFullRev_high_eq_reduce
    (accBase addBase flagPos tPos cmpBase cadBase n trunc : Nat) (f : Nat → Bool)
    (hL : FullRevLayout accBase addBase flagPos tPos cmpBase cadBase n) (p : Nat)
    (hp : addBase ≤ p) :
    Gate.applyNat (contigReduceGateFullRev accBase addBase flagPos tPos cmpBase cadBase n trunc) f p
      = Gate.applyNat
          (Gate.seq (Gate.CX (accBase + n) flagPos)
            (Gate.seq (prepMasked flagPos addBase trunc (n + 1))
              (Gate.seq (relocatedAdderCircuit accBase addBase (n + 1))
                (prepMasked flagPos addBase trunc (n + 1))))) f p := by
  obtain ⟨hcma, hat, htc, hflo, hfhi, hrg⟩ := hL
  set sRed := Gate.applyNat
      (Gate.seq (Gate.CX (accBase + n) flagPos)
        (Gate.seq (prepMasked flagPos addBase trunc (n + 1))
          (Gate.seq (relocatedAdderCircuit accBase addBase (n + 1))
            (prepMasked flagPos addBase trunc (n + 1))))) f with hsRed
  have hgate : Gate.applyNat (contigReduceGateFullRev accBase addBase flagPos tPos cmpBase cadBase n trunc) f p
      = Gate.applyNat (Gate.reverse (borrowCompare accBase tPos cmpBase cadBase n trunc))
          (Gate.applyNat (Gate.CX (cmpBase + (n + 1)) flagPos)
            (Gate.applyNat (borrowCompare accBase tPos cmpBase cadBase n trunc) sRed)) p := rfl
  rw [hgate]
  have hwt : Gate.WellTyped (cadBase + (n + 2) + 1) (borrowCompare accBase tPos cmpBase cadBase n trunc) :=
    borrowCompare_wellTyped accBase tPos cmpBase cadBase n trunc (cadBase + (n + 2) + 1) hcma hat htc (le_refl _)
  have hwtR : Gate.WellTyped (cadBase + (n + 2) + 1)
      (Gate.reverse (borrowCompare accBase tPos cmpBase cadBase n trunc)) :=
    reverse_wellTyped _ (cadBase + (n + 2) + 1) hwt
  rw [FormalRV.Shor.GidneyInPlace.GatePerm.applyNat_frame
        (Gate.reverse (borrowCompare accBase tPos cmpBase cadBase n trunc)) (cadBase + (n + 2) + 1) hwtR _ p (by omega),
      Gate.applyNat_CX, update_neq _ _ _ _ (by omega),
      FormalRV.Shor.GidneyInPlace.GatePerm.applyNat_frame
        (borrowCompare accBase tPos cmpBase cadBase n trunc) (cadBase + (n + 2) + 1) hwt _ p (by omega)]

/-- **The full gate acts as the identity off `flagPos`, relative to the reduce part.**  The
    comparator sandwich restores every non-flag wire to its reduce-part value: the reversed
    `borrowCompare` cancels the forward one (`applyNat_reverse_cancel`), and the intervening
    `CX` touches only `flagPos`; the flag update commutes out (`flagPos >= dim`).  Hence at
    every `p != flagPos`, the full gate equals the reduce part. -/
theorem contigReduceGateFullRev_off_flag
    (accBase addBase flagPos tPos cmpBase cadBase n trunc : Nat) (f : Nat → Bool)
    (hL : FullRevLayout accBase addBase flagPos tPos cmpBase cadBase n) (p : Nat) (hpf : p ≠ flagPos) :
    Gate.applyNat (contigReduceGateFullRev accBase addBase flagPos tPos cmpBase cadBase n trunc) f p
      = Gate.applyNat
          (Gate.seq (Gate.CX (accBase + n) flagPos)
            (Gate.seq (prepMasked flagPos addBase trunc (n + 1))
              (Gate.seq (relocatedAdderCircuit accBase addBase (n + 1))
                (prepMasked flagPos addBase trunc (n + 1))))) f p := by
  obtain ⟨hcma, hat, htc, hflo, hfhi, hrg⟩ := hL
  set sRed := Gate.applyNat
      (Gate.seq (Gate.CX (accBase + n) flagPos)
        (Gate.seq (prepMasked flagPos addBase trunc (n + 1))
          (Gate.seq (relocatedAdderCircuit accBase addBase (n + 1))
            (prepMasked flagPos addBase trunc (n + 1))))) f with hsRed
  have hgate : Gate.applyNat (contigReduceGateFullRev accBase addBase flagPos tPos cmpBase cadBase n trunc) f
      = Gate.applyNat (Gate.reverse (borrowCompare accBase tPos cmpBase cadBase n trunc))
          (Gate.applyNat (Gate.CX (cmpBase + (n + 1)) flagPos)
            (Gate.applyNat (borrowCompare accBase tPos cmpBase cadBase n trunc) sRed)) := rfl
  rw [hgate]
  have hwt : Gate.WellTyped (cadBase + (n + 2) + 1) (borrowCompare accBase tPos cmpBase cadBase n trunc) :=
    borrowCompare_wellTyped accBase tPos cmpBase cadBase n trunc (cadBase + (n + 2) + 1) hcma hat htc (le_refl _)
  have hwtR : Gate.WellTyped (cadBase + (n + 2) + 1)
      (Gate.reverse (borrowCompare accBase tPos cmpBase cadBase n trunc)) :=
    reverse_wellTyped _ (cadBase + (n + 2) + 1) hwt
  set t1 := Gate.applyNat (borrowCompare accBase tPos cmpBase cadBase n trunc) sRed with ht1
  rw [Gate.applyNat_CX]
  have hcomm := applyNat_commute_update_above_dim (cadBase + (n + 2) + 1)
      (Gate.reverse (borrowCompare accBase tPos cmpBase cadBase n trunc)) hwtR
      t1 flagPos (xor (t1 flagPos) (t1 (cmpBase + (n + 1)))) hflo
  rw [hcomm]
  have hrc : Gate.applyNat (Gate.reverse (borrowCompare accBase tPos cmpBase cadBase n trunc)) t1 = sRed := by
    rw [ht1]; exact applyNat_reverse_cancel _ (cadBase + (n + 2) + 1) hwt sRed
  rw [hrc, update_neq _ _ _ _ hpf]

/-- **[STEP C -- PACKAGED AGREEMENT] `contigReduceGateFullRev_agrees`.**  On the reduce's
    post-subtract input, the fully-reversible reduce (a pure `Gate`, no `EGate.mz`):
      * lands the SAME `Q_result` decode `(x1 + [x1.testBit n]*trunc) % 2^(n+1)` as the
        measured `contigReduceGate` (run at its below-`accBase` flag `mflagPos`);
      * returns the addend block and its carry CLEAN (as the measured gate does);
      * leaves the flag CLEAN (`= false`) -- the SAME value the measured `mz` forces;
      * RESTORES the live `t`-register (`= f` on `[tPos, tPos+(n+1))`);
      * RESTORES the comparator scratch `cmp`/`cad` clean.
    Differs from the measured gate on NO persistent garbage wire (unlike
    `contigReduceGateRev`, whose `gPos` retains the borrow).  The `Q_result`-value match
    quotes `_val` and `contigReduceGate_val`; the flag-clean quotes `_flag_clean` (genuine,
    through `borrow_rederive`). -/
theorem contigReduceGateFullRev_agrees
    (accBase addBase flagPos mflagPos tPos cmpBase cadBase n trunc x0 t : Nat) (f : Nat → Bool)
    (hL : FullRevLayout accBase addBase flagPos tPos cmpBase cadBase n)
    (hx0 : x0 < trunc) (ht : t < trunc) (htrunc_pos : 0 < trunc) (htrunc_band : trunc ≤ 2 ^ n)
    (hflag_clean : f flagPos = false)
    (haddend : ∀ i, i < n + 1 → f (addBase + i) = false)
    (hcarry : f (addBase + (n + 1)) = false)
    (hcmp0 : ∀ i, i < n + 2 → f (cmpBase + i) = false)
    (hcad0 : ∀ i, i < n + 2 → f (cadBase + i) = false)
    (hcad_carry : f (cadBase + (n + 2)) = false)
    (hacc_top1 : f (accBase + (n + 1)) = false) (hacc_top2 : f (accBase + (n + 2)) = false)
    (htreg_top1 : f (tPos + (n + 1)) = false) (htreg_top2 : f (tPos + (n + 2)) = false)
    (hx1 : decodeReg (fun i => accBase + i) (n + 1) f = (x0 + (2 ^ (n + 1) - t)) % 2 ^ (n + 1))
    (htdec : decodeReg (fun i => tPos + i) (n + 1) f = t)
    -- the measured gate's below-accBase flag (its native layout)
    (hmflag_lo : mflagPos < accBase) (hmflag_clean : f mflagPos = false) :
    -- (value) SAME Q_result decode as the measured reduce
    (decodeReg (fun i => accBase + i) (n + 1)
        (Gate.applyNat (contigReduceGateFullRev accBase addBase flagPos tPos cmpBase cadBase n trunc) f)
      = decodeReg (fun i => accBase + i) (n + 1)
          (EGate.applyNat (contigReduceGate accBase addBase mflagPos n trunc) f))
    -- (addend clean)
    ∧ (∀ i, i < n + 1 →
        Gate.applyNat (contigReduceGateFullRev accBase addBase flagPos tPos cmpBase cadBase n trunc) f (addBase + i) = false)
    -- (carry clean)
    ∧ Gate.applyNat (contigReduceGateFullRev accBase addBase flagPos tPos cmpBase cadBase n trunc) f (addBase + (n + 1)) = false
    -- (flag clean) = the measured mz value
    ∧ Gate.applyNat (contigReduceGateFullRev accBase addBase flagPos tPos cmpBase cadBase n trunc) f flagPos = false
    -- (t-reg restored)
    ∧ (∀ i, i < n + 1 →
        Gate.applyNat (contigReduceGateFullRev accBase addBase flagPos tPos cmpBase cadBase n trunc) f (tPos + i) = f (tPos + i))
    -- (cmp restored clean)
    ∧ (∀ i, i < n + 2 →
        Gate.applyNat (contigReduceGateFullRev accBase addBase flagPos tPos cmpBase cadBase n trunc) f (cmpBase + i) = false)
    -- (cad restored clean)
    ∧ (∀ i, i < n + 2 →
        Gate.applyNat (contigReduceGateFullRev accBase addBase flagPos tPos cmpBase cadBase n trunc) f (cadBase + i) = false) := by
  have hLc := hL
  obtain ⟨hcma, hat, htc, hflo, hfhi, hrg⟩ := hL
  have htrunc_lt : trunc < 2 ^ (n + 1) := by
    have : (2 : Nat) ^ n < 2 ^ (n + 1) := by
      have := Nat.pow_lt_pow_right (a := 2) (by omega) (Nat.lt_succ_self n); omega
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (value) both = (x1 + [f(accBase+n)]*trunc) % 2^(n+1)
    rw [contigReduceGateFullRev_val accBase addBase flagPos tPos cmpBase cadBase n trunc _ f hLc
          hflag_clean htrunc_lt haddend hcarry rfl,
        contigReduceGate_val accBase addBase mflagPos n trunc _ f hrg hmflag_lo hmflag_clean
          htrunc_lt haddend hcarry rfl]
  · -- (addend clean) high_eq_reduce + reducePart_addend_clean
    intro i hi
    rw [contigReduceGateFullRev_high_eq_reduce accBase addBase flagPos tPos cmpBase cadBase n trunc f hLc
          (addBase + i) (by omega)]
    exact reducePart_addend_clean accBase addBase flagPos n trunc f hrg (by omega) hfhi haddend i hi
  · -- (carry clean)
    rw [contigReduceGateFullRev_high_eq_reduce accBase addBase flagPos tPos cmpBase cadBase n trunc f hLc
          (addBase + (n + 1)) (by omega)]
    exact reducePart_carry_clean accBase addBase flagPos n trunc f hrg (by omega) hfhi hcarry
  · -- (flag clean) the load-bearing theorem
    exact contigReduceGateFullRev_flag_clean accBase addBase flagPos tPos cmpBase cadBase n trunc x0 t f
      hLc hx0 ht htrunc_pos htrunc_band hflag_clean haddend hcarry hcmp0 hcad0 hcad_carry hacc_top1 hacc_top2
      htreg_top1 htreg_top2 hx1 htdec
  · -- (t-reg restored) off_flag + reducePart frames the gap
    intro i hi
    rw [contigReduceGateFullRev_off_flag accBase addBase flagPos tPos cmpBase cadBase n trunc f hLc
          (tPos + i) (by omega)]
    exact reducePart_frame_gap accBase addBase flagPos n trunc f hrg (tPos + i) (by omega) (by omega) (by omega)
  · -- (cmp restored clean) off_flag + reducePart frames below
    intro i hi
    rw [contigReduceGateFullRev_off_flag accBase addBase flagPos tPos cmpBase cadBase n trunc f hLc
          (cmpBase + i) (by omega),
        reducePart_frame_low accBase addBase flagPos n trunc f hrg (cmpBase + i) (by omega) (by omega)]
    exact hcmp0 i hi
  · -- (cad restored clean) off_flag + reducePart frames the gap
    intro i hi
    rw [contigReduceGateFullRev_off_flag accBase addBase flagPos tPos cmpBase cadBase n trunc f hLc
          (cadBase + i) (by omega),
        reducePart_frame_gap accBase addBase flagPos n trunc f hrg (cadBase + i) (by omega) (by omega) (by omega)]
    exact hcad0 i hi

/-============================================================================
  PART 7 -- NON-VACUITY: a concrete layout + clean input satisfying ALL hypotheses.

  Turns "non-vacuous by construction" into a THEOREM: the `FullRevLayout` gaps and the
  arithmetic regime `x0,t < trunc <= 2^n` are jointly satisfiable, and the load-bearing
  flag-clean FIRES on a literal clean input (borrow case `x0 < t`).  Params (n=2,
  trunc=3, x0=1, t=2 so borrow=1): cmp[0,4) acc[5,8) t-reg[10,13) cad[15,19) flag 20
  addend[21,24) -- every gap holds by `omega`.
============================================================================-/

/-- A concrete clean input on the witness layout: `Q_result` (at `accBase=5`, width 3)
    holds `x1 = (x0 + 2^(n+1) - t) % 2^(n+1)`, the `t`-register (at `tPos=10`, width 3)
    holds `t`, and EVERY other relevant wire (flag, addend/carry, cmp, cad, top wires) is
    clean.  `x0=1, t=2, trunc=3, n=2` (so `x1 = 7`, borrow bit set). -/
def fullRevWitnessInput : Nat → Bool := fun q =>
  if 5 ≤ q ∧ q < 8 then (7 : Nat).testBit (q - 5)        -- Q_result = x1 = 7
  else if 10 ≤ q ∧ q < 13 then (2 : Nat).testBit (q - 10) -- t-reg = t = 2
  else false                                              -- everything else clean

/-- **NON-VACUITY.**  The witness layout satisfies `FullRevLayout`, the arithmetic regime
    holds (`x0=1 < trunc=3`, `t=2 < 3`, `3 <= 2^2`), and on the literal clean input
    `fullRevWitnessInput` (`Q_result = x1 = 7`, `t-reg = t = 2`, all scratch/flag clean)
    the fully-reversible reduce leaves the flag GENUINELY `false` -- so
    `contigReduceGateFullRev_flag_clean` is non-vacuously satisfiable.  (Borrow case:
    `x0=1 < t=2`, so the borrow fires and is re-derived + cleared.) -/
theorem fullRev_flag_clean_witness :
    Gate.applyNat (contigReduceGateFullRev 5 21 20 10 0 15 2 3) fullRevWitnessInput 20 = false := by
  have hL : FullRevLayout 5 21 20 10 0 15 2 :=
    { gap_cmp_acc := by omega, gap_acc_t := by omega, gap_t_cad := by omega,
      flag_lo := by omega, flag_gap_hi := by omega, reduce_gap := by omega }
  -- clean-input facts (each region reads from `fullRevWitnessInput`)
  have hflag : fullRevWitnessInput 20 = false := by unfold fullRevWitnessInput; decide
  have haddend : ∀ i, i < 2 + 1 → fullRevWitnessInput (21 + i) = false := by
    intro i hi; interval_cases i <;> (unfold fullRevWitnessInput; decide)
  have hcarry : fullRevWitnessInput (21 + (2 + 1)) = false := by unfold fullRevWitnessInput; decide
  have hcmp0 : ∀ i, i < 2 + 2 → fullRevWitnessInput (0 + i) = false := by
    intro i hi; interval_cases i <;> (unfold fullRevWitnessInput; decide)
  have hcad0 : ∀ i, i < 2 + 2 → fullRevWitnessInput (15 + i) = false := by
    intro i hi; interval_cases i <;> (unfold fullRevWitnessInput; decide)
  have hcad_carry : fullRevWitnessInput (15 + (2 + 2)) = false := by unfold fullRevWitnessInput; decide
  have hacc_top1 : fullRevWitnessInput (5 + (2 + 1)) = false := by unfold fullRevWitnessInput; decide
  have hacc_top2 : fullRevWitnessInput (5 + (2 + 2)) = false := by unfold fullRevWitnessInput; decide
  have htreg_top1 : fullRevWitnessInput (10 + (2 + 1)) = false := by unfold fullRevWitnessInput; decide
  have htreg_top2 : fullRevWitnessInput (10 + (2 + 2)) = false := by unfold fullRevWitnessInput; decide
  -- Q_result decodes to x1 = 7 = (1 + 2^3 - 2) % 2^3
  have hx1 : decodeReg (fun i => 5 + i) (2 + 1) fullRevWitnessInput
      = (1 + (2 ^ (2 + 1) - 2)) % 2 ^ (2 + 1) := by
    rw [decodeReg_eq_mod_of_testBit (fun i => 5 + i) (2 + 1) 7 fullRevWitnessInput (fun i hi => ?_)]
    · decide
    · show fullRevWitnessInput (5 + i) = (7 : Nat).testBit i
      unfold fullRevWitnessInput; rw [if_pos (by omega)]; congr 1; omega
  -- t-reg decodes to t = 2
  have htdec : decodeReg (fun i => 10 + i) (2 + 1) fullRevWitnessInput = 2 := by
    rw [decodeReg_eq_mod_of_testBit (fun i => 10 + i) (2 + 1) 2 fullRevWitnessInput (fun i hi => ?_)]
    · decide
    · show fullRevWitnessInput (10 + i) = (2 : Nat).testBit i
      unfold fullRevWitnessInput; rw [if_neg (by omega), if_pos (by omega)]; congr 1; omega
  exact contigReduceGateFullRev_flag_clean 5 21 20 10 0 15 2 3 1 2 fullRevWitnessInput hL
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hflag haddend hcarry hcmp0 hcad0
    hcad_carry hacc_top1 hacc_top2 htreg_top1 htreg_top2 hx1 htdec

/-! ## Verification gate -- the borrow re-derivation crux + flag-clear, axiom-clean. -/

#verify_clean FormalRV.Audit.Gidney2025.ContigReduceFullRev.borrow_from_x1
#verify_clean FormalRV.Audit.Gidney2025.ContigReduceFullRev.borrow_rederive
#verify_clean FormalRV.Audit.Gidney2025.ContigReduceFullRev.comparator_sum_lt
#verify_clean FormalRV.Audit.Gidney2025.ContigReduceFullRev.fullRev_Qresult_eq_measured
#verify_clean FormalRV.Audit.Gidney2025.ContigReduceFullRev.fullRev_flag_clears
#verify_clean FormalRV.Audit.Gidney2025.ContigReduceFullRev.borrowCompare_cmp
#verify_clean FormalRV.Audit.Gidney2025.ContigReduceFullRev.borrowCompare_wellTyped
#verify_clean FormalRV.Audit.Gidney2025.ContigReduceFullRev.reducePart_Qval
#verify_clean FormalRV.Audit.Gidney2025.ContigReduceFullRev.contigReduceGateFullRev_val
#verify_clean FormalRV.Audit.Gidney2025.ContigReduceFullRev.contigReduceGateFullRev_flag_clean
#verify_clean FormalRV.Audit.Gidney2025.ContigReduceFullRev.contigReduceGateFullRev_off_flag
#verify_clean FormalRV.Audit.Gidney2025.ContigReduceFullRev.contigReduceGateFullRev_agrees
#verify_clean FormalRV.Audit.Gidney2025.ContigReduceFullRev.fullRev_flag_clean_witness

end FormalRV.Audit.Gidney2025.ContigReduceFullRev
