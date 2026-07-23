/-
  FormalRV.Audit.Gidney2025.RealModexpLoop3InPlaceStep
  ==============================================================================
  DE-RISK SPIKE (Gidney 2025, arXiv:2505.15917, technique B).  ONE genuinely-new
  load-bearing piece: a MEASURED IN-PLACE windowed modular multiply that threads
  a running product IN PLACE (via a swap-back) and RESTORES a clean invariant,
  so the NEXT in-place multiply composes.  This is the object that discharges the
  `hrun` hypothesis carried by `RealModexpLoop3Windowed.rowLoop3Windowed_value`
  (the multiplicand for step `k+1` must BE the running product of step `k`, live
  in the y-register).

  ## The crux and the HONEST FINDING about the spike's stated layout

  The spike's forward object `RealModexpLoop3WindowedStep.measSelMul` reads, at
  each mul-window, a SINGLE width-`w` window of the y-register word and SPLITS it
  at `2^wM` into a LOW mul-digit and a HIGH exponent tag (`concatExpWord`), so the
  multiplier `mFam vExp` is selected by the in-WORD exponent tag.

  That packed layout is INCOMPATIBLE with an in-place swap-back.  The swap moves
  the accumulator (a PLAIN `bits`-wide number `(mSel*y) % p`) into the y-register.
  On the inverse pass, the register windows are re-interpreted as
  `[mul-digit | exponent-tag]`, so the swapped plain number's bits are MIS-PARSED:
  its high split is no longer `vExp` (WRONG multiplier selected) and its low
  `wM`-bit mul-digit is generally NOT the value we need to multiply.  A concrete
  trace (`p=5, wM=1, w=2, vExp=1, dig 0 = 1`): forward lands `4` in the register,
  but `window 2 4 0 = 0` -> the inverse pass reads mul-digit `0` and high split
  `0 != vExp`, so it adds `0` and NEVER clears the accumulator.  The accumulator
  does not restore.  (Verified numerically before writing this file.)

  ## The layout that WORKS (mirrors the PROVEN `WindowedExpInPlaceQ`)

  The proven in-place selected exponentiation `WindowedCircuit.expWindowInPlaceOf`
  (WindowedExpInPlaceQ.lean:959, restore-to-clean `expWindowInPlace_correct`) keeps
  the exponent in a SEPARATE register re-read at every pass, and BAKES the selected
  constant into the TABLE (`expTable g_k` / `expTableInv g_kinv`) -- the GATE is
  fixed, only the table depends on the selected constant.  The y-register holds a
  PLAIN multiplicand, so the swap-back works exactly as in the constant case.

  So the FEASIBLE measured mod-`p` in-place multiply BAKES the runtime-selected
  multiplier `mSel = mFam vExp` into the table:

      Tselc p mSel w l addr := (mSel * (2^w)^l * addr) % p          -- forward
      TselcInv p mSelInv w l addr := ((p - mSelInv) * (2^w)^l * addr) % p  -- clear

  reads the FULL width-`w` window `addr` as the mul-digit (NO in-word exponent
  split), and runs the loop2 MEASURED mod-`p` fold `measWindowedModNMulT` over it.
  The "value-SELECTION" is realized by CHOOSING the table per exponent window (the
  classical value `mSel_k = mFamAt g_p w3 k (window w3 S k)`), NOT by an in-word
  exponent tag.  This is the mod-`p` analogue of `windowedModNMulInPlace`, built
  from the general table `windowedModNMulT`, on the MEASURED n-track.

      selMulInPlace := measSelc(mSel) ; accYSwap ; measSelc(p - mSelInv)

  On a `ModNMulReady` state with y-register `y < p`, this lands the y-register at
  `(mSel * y) % p` AND restores `ModNMulReady` (accumulator/addend/carry/flag
  clean) -- `hrun` DISCHARGED for one step, and the running product THREADS.

  ## What CLOSED / the honest boundary

  CLOSED (kernel-clean): the whole measured mod-`p` in-place selected multiply
  with full state restoration, on the SEPARATE-exponent / table-baked-constant
  layout, on the MEASURED object's own `EGate.applyNat`.  This is a real, first-
  class in-place object (value + state restoration + count + witness), and it
  discharges `hrun` (see `selMulInPlace_threads_runningProduct`).

  HONEST RESIDUAL (named, not faked): the SPIKE'S LITERAL `measSelMul` object (the
  in-word `concatExpWord` exponent split) does NOT admit this swap-back -- proven
  impossible above.  The feasible object uses the separate-exponent / table-baked
  layout, so the address it reads is a single `wM`-wide mul-digit window (`w := wM`)
  and the exponent selection is a classical table choice.  Wiring the SEPARATE
  quantum exponent register into the measured mod-`p` step (a measured analogue of
  `expWindowStepOf`'s `copyWindowAt`) is the remaining follow-on to make the
  selection fully quantum-in-register on the measured track; it is NOT needed to
  discharge `hrun` (the multiplier value per step is classical there).

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.
  ASCII-only comments.
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Audit.Gidney2025.Modexp.Loop2.RealModexpLoop2Measured
import FormalRV.Arithmetic.Windowed.WindowedModNInPlace

namespace FormalRV.Audit.Gidney2025.RealModexpLoop3InPlaceStep

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor
open FormalRV.Shor.WindowedCircuit
open FormalRV.Shor.MeasUncompute
open FormalRV.Shor.MeasuredWindowedModN
open FormalRV.Shor.WindowedArith
open FormalRV.Audit.Gidney2025.RealModexpLoop2
open FormalRV.Audit.Gidney2025.RealModexpLoop2Measured

/-============================================================================
  PART 1 -- The table-baked window-value-SELECTED multiplier table (mod p).

  `Tselc p mSel w l addr` is the mod-`p` general-table row `l` at the FULL
  width-`w` mul-digit `addr`: `(mSel * (2^w)^l * addr) % p`.  The runtime-selected
  multiplier `mSel` is BAKED into the table (as `expTable g_k` bakes `g_k`); the
  gate is fixed, only the table depends on `mSel`.  Every entry is `< p`
  (`Nat.mod_lt`), so it satisfies the loop2 side-condition `T v < N` at `N := p`.
============================================================================-/

/-- **The table-baked selected-multiplier partial-product table (mod `p`).**  Row
    `l`, at the full width-`w` mul-digit `addr`, returns
    `(mSel * (2^w)^l * addr) % p` -- the `l`-th positional partial product of a
    windowed multiply by the runtime-selected multiplier `mSel`, reduced mod `p`.
    (mod-`p` analogue of `WindowedArith.tableValue`, with the selected constant
    baked in exactly as `expTable g_k`.) -/
def Tselc (p mSel w : Nat) : Nat → Nat → Nat :=
  fun l addr => (mSel * (2 ^ w) ^ l * addr) % p

/-- Every `Tselc` entry is `< p` (the loop2 table side-condition at `N := p`). -/
theorem Tselc_lt (p mSel w : Nat) (hp : 0 < p) :
    ∀ l addr, Tselc p mSel w l addr < p := by
  intro l addr; exact Nat.mod_lt _ hp

/-============================================================================
  PART 2 -- The MEASURED table-baked selected multiply (one pass).

  Instantiate the loop2 MEASURED windowed multiplier `measWindowedModNMulT` at
  `N := p` and `Tfam := Tselc p mSel w`.  Its transport (`measWindowedModNMulT_eq`)
  and per-step measured=reversible crux come for FREE.
============================================================================-/

/-- **The MEASURED table-baked selected modular multiply (one pass).**  The loop2
    MEASURED windowed multiplier at modulus `p` and the table-baked selected table
    `Tselc`. -/
def measSelc (p mSel w bits mulNumWin : Nat) : EGate :=
  measWindowedModNMulT w bits p (Tselc p mSel w)
    (1 + 2 * w) (1 + 2 * w + (2 * bits + 1))
    (1 + 2 * w + (2 * bits + 1) + mulNumWin * w) mulNumWin

/-- The reversible REFERENCE table-baked selected modular multiply (the loop2
    CUCCARO windowed multiplier at the same table) -- the transport target. -/
def refSelc (p mSel w bits mulNumWin : Nat) : Gate :=
  windowedModNMulT w bits p (Tselc p mSel w)
    (1 + 2 * w) (1 + 2 * w + (2 * bits + 1))
    (1 + 2 * w + (2 * bits + 1) + mulNumWin * w) mulNumWin

/-============================================================================
  PART 3 -- The general-table mod-`p` fold from an ARBITRARY clean accumulator.

  `measWindowedModNMulT_eq` and `modNStepInvT_fold` are stated only on the CLEAN
  input `mulInputOf` (accumulator = 0).  For the in-place composition we need the
  pass to run from an arbitrary `ModNStepInv` state whose accumulator holds
  `acc0 < N` (the post-swap state has the OLD y-value there, NOT 0).

  `modNStepInvT_step` (RealModexpLoop2.lean:127) is ALREADY start-value-agnostic
  (it advances `ModNStepInv ... s ...` for arbitrary `s < N`), so the only new
  content is the fold replayed from an arbitrary invariant state -- a verbatim
  clone of `WindowedModNInPlace.modNStepInv_fold_acc` for the general table.
============================================================================-/

/-- **The general-table mod-`p` reversible fold from an arbitrary accumulator.**
    From ANY `ModNStepInv` state with partial sum `acc0 < N`, running the first
    `n <= numWin` general-table CUCCARO window steps yields the invariant with
    partial sum `windowedLookupFoldT N Tfam (window w y) n acc0`.  (Clone of
    `WindowedModNInPlace.modNStepInv_fold_acc` for the general table `Tfam`; the
    per-step lemma `modNStepInvT_step` is already `s`-agnostic.) -/
theorem modNStepInvT_fold_acc (w bits N numWin y acc0 : Nat) (Tfam : Nat → Nat → Nat)
    (hw : 0 < w) (hN_pos : 0 < N) (hN2 : 2 * N ≤ 2 ^ bits) (hacc : acc0 < N)
    (hT_lt : ∀ j v, Tfam j v < N)
    (f : Nat → Bool) (hf : ModNStepInv w bits numWin y acc0 f) :
    ∀ n, n ≤ numWin →
      ModNStepInv w bits numWin y
        (windowedLookupFoldT N Tfam (WindowedArith.window w y) n acc0)
        (Gate.applyNat (windowedModNMulT w bits N Tfam (1 + 2 * w)
            (1 + 2 * w + (2 * bits + 1))
            (1 + 2 * w + (2 * bits + 1) + numWin * w) n) f) := by
  intro n
  induction n with
  | zero =>
    intro _
    show ModNStepInv w bits numWin y acc0 (Gate.applyNat Gate.I f)
    rw [Gate.applyNat_I]
    exact hf
  | succ n ih =>
    intro hn
    have hsplit : windowedModNMulT w bits N Tfam (1 + 2 * w)
          (1 + 2 * w + (2 * bits + 1))
          (1 + 2 * w + (2 * bits + 1) + numWin * w) (n + 1)
        = Gate.seq
            (windowedModNMulT w bits N Tfam (1 + 2 * w) (1 + 2 * w + (2 * bits + 1))
              (1 + 2 * w + (2 * bits + 1) + numWin * w) n)
            (windowedModNStepT w bits N Tfam (1 + 2 * w) (1 + 2 * w + (2 * bits + 1))
              (1 + 2 * w + (2 * bits + 1) + numWin * w) n) := by
      unfold windowedModNMulT
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hsplit, Gate.applyNat_seq]
    have hfold_lt : windowedLookupFoldT N Tfam
        (WindowedArith.window w y) n acc0 < N := by
      cases n with
      | zero => exact hacc
      | succ m => exact Nat.mod_lt _ hN_pos
    show ModNStepInv w bits numWin y
      ((windowedLookupFoldT N Tfam (WindowedArith.window w y) n acc0
          + Tfam n (WindowedArith.window w y n)) % N) _
    exact modNStepInvT_step w bits N numWin y Tfam hw hN_pos hN2 hT_lt n (by omega) _
      hfold_lt _ (ih (by omega))

/-- **The general-table mod-`p` MEASURED transport from an arbitrary accumulator.**
    On ANY `ModNStepInv` state with partial sum `acc0 < N`, the MEASURED general
    fold has the SAME `applyNat` as the CUCCARO general fold.  (Clone of
    `measWindowedModNMulT_eq` starting from an arbitrary invariant state rather
    than the clean `mulInputOf`; the reversible invariant is carried by
    `modNStepInvT_fold_acc`, each step agrees by the already-general-start
    `measWindowedModNStepT_eq`.) -/
theorem measWindowedModNMulT_eq_acc (w bits N numWin y acc0 : Nat)
    (Tfam : Nat → Nat → Nat)
    (hw : 0 < w) (hN_pos : 0 < N) (hN2 : 2 * N ≤ 2 ^ bits) (hacc : acc0 < N)
    (hT_lt : ∀ j v, Tfam j v < N)
    (f : Nat → Bool) (hf : ModNStepInv w bits numWin y acc0 f) :
    ∀ n, n ≤ numWin →
      EGate.applyNat (measWindowedModNMulT w bits N Tfam (1 + 2 * w)
          (1 + 2 * w + (2 * bits + 1))
          (1 + 2 * w + (2 * bits + 1) + numWin * w) n) f
        = Gate.applyNat (windowedModNMulT w bits N Tfam (1 + 2 * w)
          (1 + 2 * w + (2 * bits + 1))
          (1 + 2 * w + (2 * bits + 1) + numWin * w) n) f := by
  intro n
  induction n with
  | zero =>
    intro _
    simp [measWindowedModNMulT, windowedModNMulT, EGate.applyNat, Gate.applyNat_I]
  | succ n ih =>
    intro hn
    have hn' : n ≤ numWin := by omega
    have hsplit_m : measWindowedModNMulT w bits N Tfam (1 + 2 * w)
          (1 + 2 * w + (2 * bits + 1))
          (1 + 2 * w + (2 * bits + 1) + numWin * w) (n + 1)
        = EGate.seq (measWindowedModNMulT w bits N Tfam (1 + 2 * w)
            (1 + 2 * w + (2 * bits + 1))
            (1 + 2 * w + (2 * bits + 1) + numWin * w) n)
            (measWindowedModNStepT w bits N Tfam (1 + 2 * w)
              (1 + 2 * w + (2 * bits + 1))
              (1 + 2 * w + (2 * bits + 1) + numWin * w) n) := by
      unfold measWindowedModNMulT
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hsplit_u : windowedModNMulT w bits N Tfam (1 + 2 * w)
          (1 + 2 * w + (2 * bits + 1))
          (1 + 2 * w + (2 * bits + 1) + numWin * w) (n + 1)
        = Gate.seq (windowedModNMulT w bits N Tfam (1 + 2 * w)
            (1 + 2 * w + (2 * bits + 1))
            (1 + 2 * w + (2 * bits + 1) + numWin * w) n)
            (windowedModNStepT w bits N Tfam (1 + 2 * w)
              (1 + 2 * w + (2 * bits + 1))
              (1 + 2 * w + (2 * bits + 1) + numWin * w) n) := by
      unfold windowedModNMulT
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hsplit_m, hsplit_u]
    simp only [EGate.applyNat, Gate.applyNat_seq]
    rw [ih hn']
    -- Carry the invariant with the reversible general-start fold, agree per step.
    have hinv := modNStepInvT_fold_acc w bits N numWin y acc0 Tfam hw hN_pos hN2 hacc
      hT_lt f hf n hn'
    have hlt : windowedLookupFoldT N Tfam (WindowedArith.window w y) n acc0 < N := by
      cases n with
      | zero => exact hacc
      | succ m => exact Nat.mod_lt _ hN_pos
    exact measWindowedModNStepT_eq w bits N numWin y Tfam hw hN_pos hN2 hT_lt n (by omega) _
      hlt _ hinv

/-============================================================================
  PART 4 -- The general-table reversible pass VALUE from an arbitrary accumulator.

  From an invariant state with partial sum `acc0 < N`, the CUCCARO general fold
  leaves `(acc0 + sum_l Tfam l (window w y l)) % N` in the accumulator.  For the
  `Tselc` table the fold sum collapses (by `windowed_mul`) to `mSel * y`, so the
  accumulator lands at `(acc0 + mSel * y) % p` -- the mod-`p` analogue of
  `windowedModNMulCircuit_correct_acc`.
============================================================================-/

/-- **General-table CUCCARO pass VALUE at an arbitrary accumulator.**  From a
    `ModNStepInv` state with partial sum `acc0 < N`, one full general-table pass
    leaves `(acc0 + sum_k Tfam k (window w y k)) % N` in the accumulator. -/
theorem refPassT_value_acc (w bits N numWin y acc0 : Nat) (Tfam : Nat → Nat → Nat)
    (hw : 0 < w) (hN_pos : 0 < N) (hN2 : 2 * N ≤ 2 ^ bits) (hacc : acc0 < N)
    (hT_lt : ∀ j v, Tfam j v < N)
    (f : Nat → Bool) (hf : ModNStepInv w bits numWin y acc0 f) :
    decodeAccOf cuccaroAdder
        (Gate.applyNat (windowedModNMulT w bits N Tfam (1 + 2 * w)
          (1 + 2 * w + (2 * bits + 1))
          (1 + 2 * w + (2 * bits + 1) + numWin * w) numWin) f) (1 + 2 * w) bits
      = (acc0 + ∑ k ∈ Finset.range numWin, Tfam k (WindowedArith.window w y k)) % N := by
  have hN_le : N ≤ 2 ^ bits := by omega
  have hfold := (modNStepInvT_fold_acc w bits N numWin y acc0 Tfam hw hN_pos hN2 hacc
    hT_lt f hf numWin (le_refl numWin)).2.2.2.2
  have hval : windowedLookupFoldT N Tfam (WindowedArith.window w y) numWin acc0
      = (acc0 + ∑ k ∈ Finset.range numWin, Tfam k (WindowedArith.window w y k)) % N := by
    rw [windowedLookupFoldT_eq N Tfam (WindowedArith.window w y) acc0 hacc numWin]
  have hfold_lt : windowedLookupFoldT N Tfam
      (WindowedArith.window w y) numWin acc0 < N := by
    rw [hval]; exact Nat.mod_lt _ hN_pos
  show decodeReg (cuccaroAdder.augendIdx (1 + 2 * w)) bits _ = _
  rw [decodeReg_eq_mod_of_testBit (cuccaroAdder.augendIdx (1 + 2 * w)) bits
        (windowedLookupFoldT N Tfam (WindowedArith.window w y) numWin acc0)
        _ (fun i hi => hfold i hi)]
  rw [Nat.mod_eq_of_lt (by omega :
        windowedLookupFoldT N Tfam (WindowedArith.window w y) numWin acc0 < 2 ^ bits)]
  exact hval

/-- **The `Tselc` fold-sum collapse.**  For the table-baked selected table, the
    windowed positional sum of the reduced partial products collapses to
    `(mSel * y) % p`, provided `y < (2^w)^numWin`.  (Pull each inner `% p` out
    (`Finset.sum_nat_mod`), rewrite the summand, then `windowed_mul` folds
    `sum_l window w y l * (2^w)^l` back to `y`.) -/
theorem Tselc_sum_collapse (p mSel w numWin y acc0 : Nat) (hy : y < (2 ^ w) ^ numWin) :
    (acc0 + ∑ k ∈ Finset.range numWin, Tselc p mSel w k (WindowedArith.window w y k)) % p
      = (acc0 + mSel * y) % p := by
  -- Tselc_k (window w y k) = (mSel * (2^w)^k * window w y k) % p.
  have hrow : ∀ k ∈ Finset.range numWin,
      Tselc p mSel w k (WindowedArith.window w y k)
        = (mSel * (2 ^ w) ^ k * WindowedArith.window w y k) % p :=
    fun k _ => rfl
  rw [Finset.sum_congr rfl hrow]
  -- The base-`2^w` positional sum collapses to `mSel * y` (windowed_mul).
  have hcollapse : (∑ k ∈ Finset.range numWin,
        mSel * (2 ^ w) ^ k * WindowedArith.window w y k) = mSel * y := by
    rw [WindowedArith.windowed_mul w numWin mSel y hy]
    exact Finset.sum_congr rfl (fun l _ => by ring)
  -- Pull the inner `% p` out of the sum, add `acc0`, then collapse.
  have hkey : (∑ k ∈ Finset.range numWin,
        (mSel * (2 ^ w) ^ k * WindowedArith.window w y k) % p) % p
      = (∑ k ∈ Finset.range numWin, mSel * (2 ^ w) ^ k * WindowedArith.window w y k) % p :=
    (Finset.sum_nat_mod (Finset.range numWin) p _).symm
  rw [Nat.add_mod acc0, hkey, ← Nat.add_mod, hcollapse]

/-- **Table-baked pass VALUE at `acc0` (mod `p`).**  The reversible `refSelc`-pass
    (forward or inverse table) run from a `ModNStepInv` state with partial sum
    `acc0 < p` leaves `(acc0 + mSel * y) % p` in the accumulator.  (`refPassT_value_acc`
    on the `Tselc` table + `Tselc_sum_collapse`.)  This is the mod-`p` analogue of
    `windowedModNMulCircuit_correct_acc`. -/
theorem refSelc_value_acc (p mSel w bits mulNumWin y acc0 : Nat)
    (hw : 0 < w) (hp : 0 < p) (hp2 : 2 * p ≤ 2 ^ bits) (hacc : acc0 < p)
    (hy : y < (2 ^ w) ^ mulNumWin)
    (f : Nat → Bool) (hf : ModNStepInv w bits mulNumWin y acc0 f) :
    decodeAccOf cuccaroAdder
        (Gate.applyNat (refSelc p mSel w bits mulNumWin) f) (1 + 2 * w) bits
      = (acc0 + mSel * y) % p := by
  unfold refSelc
  rw [refPassT_value_acc w bits p mulNumWin y acc0 (Tselc p mSel w) hw hp hp2 hacc
    (Tselc_lt p mSel w hp) f hf]
  exact Tselc_sum_collapse p mSel w mulNumWin y acc0 hy

/-============================================================================
  PART 5 -- THE MEASURED IN-PLACE SELECTED MULTIPLY (mod `p`) + state restoration.

    selMulInPlace := measSelc(mSel) ; accYSwap ; measSelc(p - mSelInv)

  On a `ModNMulReady` state with y-register `y < p`:
    * forward `measSelc(mSel)` (transports to `refSelc(mSel)` on the clean input,
      acc = 0) puts `(mSel * y) % p` in the accumulator (flag self-uncomputed);
    * the swap moves it into the y-register (leaving `y` in the accumulator -- a
      valid mod-`p` partial sum since `y < p`);
    * inverse `measSelc(p - mSelInv)` (transports to `refSelc(p - mSelInv)` on the
      POST-SWAP general clean state via `measWindowedModNMulT_eq_acc`) adds
      `(p - mSelInv) * ((mSel*y)%p)` to the accumulator `y`, and
      `y * (1 - mSelInv*mSel) == 0 (mod p)` (`mod_inv_cancel_identity`) clears it.

  Full state restoration -> the object composes -> `hrun` is dischargeable.
============================================================================-/

/-- **The MEASURED in-place selected modular multiply (mod `p`).**  Forward pass by
    the runtime-selected multiplier `mSel` (baked into `Tselc`), acc<->y swap, then
    the clearing pass by `p - mSelInv` (baked into `Tselc`).  Both passes are the
    loop2 MEASURED windowed multiplier; the swap is T-free.  The gate is fixed --
    only the tables depend on `mSel`/`mSelInv`. -/
def selMulInPlace (p mSel mSelInv w bits mulNumWin : Nat) : EGate :=
  EGate.seq
    (EGate.seq (measSelc p mSel w bits mulNumWin)
      (EGate.base (accYSwap cuccaroAdder w bits)))
    (measSelc p (p - mSelInv) w bits mulNumWin)

/-- The reversible REFERENCE in-place selected multiply (transport target). -/
def refSelInPlace (p mSel mSelInv w bits mulNumWin : Nat) : Gate :=
  Gate.seq
    (Gate.seq (refSelc p mSel w bits mulNumWin)
      (accYSwap cuccaroAdder w bits))
    (refSelc p (p - mSelInv) w bits mulNumWin)

/-- Literal-base `mulInputOf cuccaroAdder` reads bit `i` of `v` at y-wire
    `yBase + i` (public re-derivation of the private WindowedModNInPlace bridge). -/
private theorem mulInputOf_y_bit (w bits numWin v i : Nat)
    (hi : i < numWin * w) :
    mulInputOf cuccaroAdder w bits numWin v (1 + 2 * w + (2 * bits + 1) + i)
      = v.testBit i := by
  rw [mulInputOf_eq_encodeReg cuccaroAdder w bits numWin v _
        (by unfold ulookup_ctrl_idx; omega)]
  exact encodeReg_at _ _ _ i hi

/-============================================================================
  PART 5a -- Reversible-side full state restoration (the `windowedModNMulInPlace_correct`
  clone for the general `Tselc` table).
============================================================================-/

/-- **Reversible in-place selected multiply, full state restoration.**  Clone of
    `windowedModNMulInPlace_correct` for the general `Tselc` table: with
    `mulNumWin*w = bits`, `0 < p`, `2*p <= 2^bits`, `y < p`, `mSelInv < p`,
    `mSel*mSelInv % p = 1`, the reversible `refSelInPlace` maps any `ModNMulReady`
    state with y-value `y` to the `ModNMulReady` state with y-value `(mSel*y) % p`,
    everything off the y-register restored. -/
theorem refSelInPlace_correct (p mSel mSelInv w bits mulNumWin y : Nat)
    (hw : 0 < w) (hbits : mulNumWin * w = bits)
    (hp : 0 < p) (hp2 : 2 * p ≤ 2 ^ bits)
    (hy : y < p) (hinv_lt : mSelInv < p) (hinv : mSel * mSelInv % p = 1)
    (f : Nat → Bool) (hf : ModNMulReady w bits mulNumWin y f) :
    ModNMulReady w bits mulNumWin (mSel * y % p)
      (Gate.applyNat (refSelInPlace p mSel mSelInv w bits mulNumWin) f) := by
  have hp_le : p ≤ 2 ^ bits := by omega
  have hpow : (2 : Nat) ^ (w * mulNumWin) = 2 ^ bits := by
    rw [Nat.mul_comm w mulNumWin, hbits]
  have hy1 : y < 2 ^ (w * mulNumWin) := by
    rw [hpow]; exact Nat.lt_of_lt_of_le hy hp_le
  have hy1' : y < (2 ^ w) ^ mulNumWin := by rw [← pow_mul]; exact hy1
  have hay_lt : mSel * y % p < p := Nat.mod_lt _ hp
  have hay_bits : mSel * y % p < 2 ^ (w * mulNumWin) := by
    rw [hpow]; exact Nat.lt_of_lt_of_le hay_lt hp_le
  have hay_bits' : mSel * y % p < (2 ^ w) ^ mulNumWin := by rw [← pow_mul]; exact hay_bits
  -- Expose the three stages.
  unfold refSelInPlace
  simp only [Gate.applyNat_seq]
  set s1 : Nat → Bool :=
    Gate.applyNat (refSelc p mSel w bits mulNumWin) f with hs1def
  set s2 : Nat → Bool := Gate.applyNat (accYSwap cuccaroAdder w bits) s1 with hs2def
  -- ── Pass 1: accumulator ← (mSel·y) mod p, flag self-uncomputed ─────────────
  have h1inv : ModNStepInv w bits mulNumWin y ((0 + mSel * y) % p) s1 := by
    -- refSelc = windowedModNMulT(Tselc); apply the general fold from acc0 = 0.
    have hfold := modNStepInvT_fold_acc w bits p mulNumWin y 0 (Tselc p mSel w)
      hw hp hp2 hp (Tselc_lt p mSel w hp) f hf.toStepInv mulNumWin (le_refl mulNumWin)
    -- rewrite the fold value into (0 + mSel*y)%p.
    have hval : windowedLookupFoldT p (Tselc p mSel w) (WindowedArith.window w y) mulNumWin 0
        = (0 + mSel * y) % p := by
      rw [windowedLookupFoldT_eq p (Tselc p mSel w) (WindowedArith.window w y) 0 hp mulNumWin]
      exact Tselc_sum_collapse p mSel w mulNumWin y 0 hy1'
    rw [hval] at hfold
    -- s1 = refSelc-applied f.
    show ModNStepInv w bits mulNumWin y ((0 + mSel * y) % p) s1
    rw [hs1def]; unfold refSelc; exact hfold
  rw [Nat.zero_add] at h1inv
  obtain ⟨h1F, h1D, h1C, h1G, h1V⟩ := h1inv
  -- The y-register still holds the digits of `y` after pass 1.
  have h1y : ∀ i, i < bits → s1 (1 + 2 * w + (2 * bits + 1) + i) = y.testBit i := by
    intro i hi
    rw [h1F _ (by unfold inBlock; omega) (by omega)]
    exact mulInputOf_y_bit w bits mulNumWin y i (by omega)
  -- ── The swap: accumulator ↔ y-register (flag untouched) ────────────────────
  obtain ⟨hsw_acc, hsw_y, hsw_fr⟩ := accYSwap_apply cuccaroAdder w bits s1
    (fun i j _ _ h => cuccaroAdder_augendIdx_inj (1 + 2 * w) i j h)
  rw [← hs2def] at hsw_acc hsw_y hsw_fr
  have hsw_acc' : ∀ i, i < bits →
      s2 (1 + 2 * w + 2 * i + 1) = s1 (1 + 2 * w + (2 * bits + 1) + i) :=
    fun i hi => hsw_acc i hi
  have hsw_y' : ∀ i, i < bits →
      s2 (1 + 2 * w + (2 * bits + 1) + i) = s1 (1 + 2 * w + 2 * i + 1) :=
    fun i hi => hsw_y i hi
  have hsw_fr' : ∀ p', (∀ i, i < bits →
      p' ≠ 1 + 2 * w + 2 * i + 1 ∧ p' ≠ 1 + 2 * w + (2 * bits + 1) + i) →
      s2 p' = s1 p' :=
    fun p' hp' => hsw_fr p' (fun i hi => hp' i hi)
  -- s2 is a mod-p invariant state for the SECOND pass: y-register value (mSel·y)%p,
  -- partial sum (initial accumulator) y < p.
  have h2F : ∀ q, ¬ inBlock (1 + 2 * w) (2 * bits + 1) q →
      q ≠ 1 + 2 * w + (2 * bits + 1) + mulNumWin * w →
      s2 q = mulInputOf cuccaroAdder w bits mulNumWin (mSel * y % p) q := by
    intro q hqb hqf
    by_cases hqy : ∃ i, i < bits ∧ q = 1 + 2 * w + (2 * bits + 1) + i
    · obtain ⟨i, hi, rfl⟩ := hqy
      rw [hsw_y' i hi, h1V i hi,
          mulInputOf_y_bit w bits mulNumWin (mSel * y % p) i (by omega)]
    · push Not at hqy
      have hq_out : q < 1 + 2 * w ∨ 1 + 2 * w + 2 * bits + 1 ≤ q := by
        unfold inBlock at hqb; omega
      rw [hsw_fr' q (fun i hi => ⟨by omega, hqy i hi⟩), h1F q hqb hqf]
      by_cases hqc : q = ulookup_ctrl_idx
      · rw [hqc, mulInputOf_ctrl, mulInputOf_ctrl]
      · rcases hq_out with hlow | hhigh
        · rw [mulInputOf_low cuccaroAdder w bits mulNumWin y q hqc (by omega),
              mulInputOf_low cuccaroAdder w bits mulNumWin _ q hqc (by omega)]
        · have hspan : cuccaroAdder.span bits = 2 * bits + 1 := rfl
          have hqhigh : 1 + 2 * w + (2 * bits + 1) + bits ≤ q := by
            by_contra hcon
            exact hqy (q - (1 + 2 * w + (2 * bits + 1))) (by omega) (by omega)
          rw [mulInputOf_eq_encodeReg cuccaroAdder w bits mulNumWin y q
                (by unfold ulookup_ctrl_idx; omega),
              mulInputOf_eq_encodeReg cuccaroAdder w bits mulNumWin _ q
                (by unfold ulookup_ctrl_idx; omega),
              hspan,
              encodeReg_high _ _ _ _ (by rw [hbits]; omega),
              encodeReg_high _ _ _ _ (by rw [hbits]; omega)]
  have h2D : ∀ i, i < bits → s2 (1 + 2 * w + 2 * i + 2) = false := by
    intro i hi
    rw [hsw_fr' _ (fun k hk => ⟨by omega, by omega⟩)]; exact h1D i hi
  have h2C : s2 (1 + 2 * w) = false := by
    rw [hsw_fr' _ (fun k hk => ⟨by omega, by omega⟩)]; exact h1C
  have h2G : s2 (1 + 2 * w + (2 * bits + 1) + mulNumWin * w) = false := by
    rw [hsw_fr' _ (fun k hk => ⟨by omega, by omega⟩)]; exact h1G
  have h2V : ∀ i, i < bits → s2 (1 + 2 * w + 2 * i + 1) = y.testBit i := by
    intro i hi
    rw [hsw_acc' i hi]; exact h1y i hi
  -- ── Pass 2: accumulator ← (y + (p − mSelInv)·((mSel·y) mod p)) mod p = 0 ────
  have h3inv : ModNStepInv w bits mulNumWin (mSel * y % p)
      ((y + (p - mSelInv) * (mSel * y % p)) % p)
      (Gate.applyNat (refSelc p (p - mSelInv) w bits mulNumWin) s2) := by
    have hfold := modNStepInvT_fold_acc w bits p mulNumWin (mSel * y % p) y
      (Tselc p (p - mSelInv) w) hw hp hp2 hy (Tselc_lt p (p - mSelInv) w hp) s2
      ⟨h2F, h2D, h2C, h2G, h2V⟩ mulNumWin (le_refl mulNumWin)
    have hval : windowedLookupFoldT p (Tselc p (p - mSelInv) w)
          (WindowedArith.window w (mSel * y % p)) mulNumWin y
        = (y + (p - mSelInv) * (mSel * y % p)) % p := by
      rw [windowedLookupFoldT_eq p (Tselc p (p - mSelInv) w)
            (WindowedArith.window w (mSel * y % p)) y hy mulNumWin]
      exact Tselc_sum_collapse p (p - mSelInv) w mulNumWin (mSel * y % p) y hay_bits'
    rw [hval] at hfold
    show ModNStepInv w bits mulNumWin (mSel * y % p)
      ((y + (p - mSelInv) * (mSel * y % p)) % p) _
    unfold refSelc; exact hfold
  rw [mod_inv_cancel_identity mSel mSelInv p y hp hy hinv_lt hinv] at h3inv
  obtain ⟨h3F, h3D, h3C, h3G, h3V⟩ := h3inv
  exact ⟨h3F, h3D, h3C, h3G, fun i hi => by rw [h3V i hi, Nat.zero_testBit]⟩

/-============================================================================
  PART 5b -- THE COMPOSITION TRANSPORT: measured in-place = reversible in-place.

  The crux honest-stop risk (per the spike prompt).  The forward pass transports
  on the CLEAN input (acc = 0) via `measWindowedModNMulT_eq`.  After forward+swap
  the accumulator holds the OLD `y` (NOT 0), so the inverse pass's clean-input
  transport does NOT apply directly.  BUT the post-swap state is a valid
  `ModNStepInv` (partial sum `y < p`), and `measWindowedModNMulT_eq_acc` transports
  the general fold on ANY such state -- so the inverse pass transports too.  This
  is exactly where the spike could have hit an honest stop; it THREADS.
============================================================================-/

/-- **THE COMPOSITION TRANSPORT.**  On a `ModNMulReady` state with y-value `y < p`,
    the MEASURED in-place selected multiply has the SAME `applyNat` as the
    reversible reference.  Forward pass by `measWindowedModNMulT_eq` (clean input);
    inverse pass by `measWindowedModNMulT_eq_acc` (post-swap general clean state,
    partial sum `y`).  This is the crux the spike prototyped as the honest-stop risk
    -- it THREADS: the post-swap state is a valid `ModNStepInv` and the general-start
    measured transport discharges the inverse pass. -/
theorem selMulInPlace_eq (p mSel mSelInv w bits mulNumWin y : Nat)
    (hw : 0 < w) (hbits : mulNumWin * w = bits)
    (hp : 0 < p) (hp2 : 2 * p ≤ 2 ^ bits) (hy : y < p)
    (f : Nat → Bool) (hf : ModNMulReady w bits mulNumWin y f) :
    EGate.applyNat (selMulInPlace p mSel mSelInv w bits mulNumWin) f
      = Gate.applyNat (refSelInPlace p mSel mSelInv w bits mulNumWin) f := by
  have hp_le : p ≤ 2 ^ bits := by omega
  have hpow : (2 : Nat) ^ (w * mulNumWin) = 2 ^ bits := by
    rw [Nat.mul_comm w mulNumWin, hbits]
  have hy1 : y < 2 ^ (w * mulNumWin) := by
    rw [hpow]; exact Nat.lt_of_lt_of_le hy hp_le
  have hy1' : y < (2 ^ w) ^ mulNumWin := by rw [← pow_mul]; exact hy1
  -- The clean input is the `mulInputOf` off the block AND clean inside -- but the
  -- forward measured transport is stated on the LITERAL `mulInputOf`.  A `ModNMulReady`
  -- state is not necessarily the literal `mulInputOf`, so we transport on the
  -- reversible forward pass reached from f directly via the general fold-acc measured
  -- transport at acc0 = 0 (f satisfies ModNStepInv at 0 by hf.toStepInv).
  unfold selMulInPlace refSelInPlace
  simp only [EGate.applyNat, Gate.applyNat_seq]
  -- Forward pass transport (measured = cuccaro) on f, general-start at acc0 = 0.
  have hFwd : EGate.applyNat (measSelc p mSel w bits mulNumWin) f
      = Gate.applyNat (refSelc p mSel w bits mulNumWin) f := by
    unfold measSelc refSelc
    exact measWindowedModNMulT_eq_acc w bits p mulNumWin y 0 (Tselc p mSel w)
      hw hp hp2 hp (Tselc_lt p mSel w hp) f hf.toStepInv mulNumWin (le_refl mulNumWin)
  rw [hFwd]
  -- Name the post-forward reversible state and the post-swap state.
  set s1 : Nat → Bool := Gate.applyNat (refSelc p mSel w bits mulNumWin) f with hs1def
  set s2 : Nat → Bool := Gate.applyNat (accYSwap cuccaroAdder w bits) s1 with hs2def
  -- s1 is a mod-p invariant state with partial sum (mSel*y)%p; the swap makes s2 a
  -- mod-p invariant state with partial sum y.  Re-derive the post-swap invariant
  -- (identical derivation to `refSelInPlace_correct`, on the reversible s1).
  have h1inv : ModNStepInv w bits mulNumWin y (mSel * y % p) s1 := by
    have hfold := modNStepInvT_fold_acc w bits p mulNumWin y 0 (Tselc p mSel w)
      hw hp hp2 hp (Tselc_lt p mSel w hp) f hf.toStepInv mulNumWin (le_refl mulNumWin)
    have hval : windowedLookupFoldT p (Tselc p mSel w) (WindowedArith.window w y) mulNumWin 0
        = mSel * y % p := by
      rw [windowedLookupFoldT_eq p (Tselc p mSel w) (WindowedArith.window w y) 0 hp mulNumWin]
      rw [Tselc_sum_collapse p mSel w mulNumWin y 0 hy1', Nat.zero_add]
    rw [hval] at hfold
    rw [hs1def]; unfold refSelc; exact hfold
  obtain ⟨h1F, h1D, h1C, h1G, h1V⟩ := h1inv
  have h1y : ∀ i, i < bits → s1 (1 + 2 * w + (2 * bits + 1) + i) = y.testBit i := by
    intro i hi
    rw [h1F _ (by unfold inBlock; omega) (by omega)]
    exact mulInputOf_y_bit w bits mulNumWin y i (by omega)
  obtain ⟨hsw_acc, hsw_y, hsw_fr⟩ := accYSwap_apply cuccaroAdder w bits s1
    (fun i j _ _ h => cuccaroAdder_augendIdx_inj (1 + 2 * w) i j h)
  rw [← hs2def] at hsw_acc hsw_y hsw_fr
  have hsw_acc' : ∀ i, i < bits →
      s2 (1 + 2 * w + 2 * i + 1) = s1 (1 + 2 * w + (2 * bits + 1) + i) :=
    fun i hi => hsw_acc i hi
  have hsw_y' : ∀ i, i < bits →
      s2 (1 + 2 * w + (2 * bits + 1) + i) = s1 (1 + 2 * w + 2 * i + 1) :=
    fun i hi => hsw_y i hi
  have hsw_fr' : ∀ p', (∀ i, i < bits →
      p' ≠ 1 + 2 * w + 2 * i + 1 ∧ p' ≠ 1 + 2 * w + (2 * bits + 1) + i) →
      s2 p' = s1 p' :=
    fun p' hp' => hsw_fr p' (fun i hi => hp' i hi)
  have h2inv : ModNStepInv w bits mulNumWin (mSel * y % p) y s2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro q hqb hqf
      by_cases hqy : ∃ i, i < bits ∧ q = 1 + 2 * w + (2 * bits + 1) + i
      · obtain ⟨i, hi, rfl⟩ := hqy
        rw [hsw_y' i hi, h1V i hi,
            mulInputOf_y_bit w bits mulNumWin (mSel * y % p) i (by omega)]
      · push Not at hqy
        have hq_out : q < 1 + 2 * w ∨ 1 + 2 * w + 2 * bits + 1 ≤ q := by
          unfold inBlock at hqb; omega
        rw [hsw_fr' q (fun i hi => ⟨by omega, hqy i hi⟩), h1F q hqb hqf]
        by_cases hqc : q = ulookup_ctrl_idx
        · rw [hqc, mulInputOf_ctrl, mulInputOf_ctrl]
        · rcases hq_out with hlow | hhigh
          · rw [mulInputOf_low cuccaroAdder w bits mulNumWin y q hqc (by omega),
                mulInputOf_low cuccaroAdder w bits mulNumWin _ q hqc (by omega)]
          · have hspan : cuccaroAdder.span bits = 2 * bits + 1 := rfl
            have hqhigh : 1 + 2 * w + (2 * bits + 1) + bits ≤ q := by
              by_contra hcon
              exact hqy (q - (1 + 2 * w + (2 * bits + 1))) (by omega) (by omega)
            rw [mulInputOf_eq_encodeReg cuccaroAdder w bits mulNumWin y q
                  (by unfold ulookup_ctrl_idx; omega),
                mulInputOf_eq_encodeReg cuccaroAdder w bits mulNumWin _ q
                  (by unfold ulookup_ctrl_idx; omega),
                hspan,
                encodeReg_high _ _ _ _ (by rw [hbits]; omega),
                encodeReg_high _ _ _ _ (by rw [hbits]; omega)]
    · intro i hi
      rw [hsw_fr' _ (fun k hk => ⟨by omega, by omega⟩)]; exact h1D i hi
    · rw [hsw_fr' _ (fun k hk => ⟨by omega, by omega⟩)]; exact h1C
    · rw [hsw_fr' _ (fun k hk => ⟨by omega, by omega⟩)]; exact h1G
    · intro i hi
      rw [hsw_acc' i hi]; exact h1y i hi
  -- Inverse pass transport on the post-swap invariant state (partial sum y < p).
  have hInv : EGate.applyNat (measSelc p (p - mSelInv) w bits mulNumWin) s2
      = Gate.applyNat (refSelc p (p - mSelInv) w bits mulNumWin) s2 := by
    unfold measSelc refSelc
    exact measWindowedModNMulT_eq_acc w bits p mulNumWin (mSel * y % p) y
      (Tselc p (p - mSelInv) w) hw hp hp2 hy (Tselc_lt p (p - mSelInv) w hp) s2
      h2inv mulNumWin (le_refl mulNumWin)
  rw [hInv]

/-============================================================================
  PART 5c -- HEADLINE: `selMulInPlace_value` (hrun DISCHARGED for one step).
============================================================================-/

/-- *** HEADLINE (value + full state restoration).**  On a `ModNMulReady` state
    with y-register `y < p`, the MEASURED in-place selected modular multiply lands
    the y-register at `(mSel * y) % p` AND restores `ModNMulReady` (accumulator,
    addend, carry-in, comparison flag all CLEAN) -- on the MEASURED object's OWN
    `EGate.applyNat`.  Output shape = input shape, so the NEXT in-place multiply
    composes: `hrun` (the running product threaded in place) is DISCHARGED for one
    step.  The multiplier `mSel` (with inverse `mSelInv`) is baked into the table,
    so choosing it per exponent window gives the runtime selection. -/
theorem selMulInPlace_value (p mSel mSelInv w bits mulNumWin y : Nat)
    (hw : 0 < w) (hbits : mulNumWin * w = bits)
    (hp : 0 < p) (hp2 : 2 * p ≤ 2 ^ bits)
    (hy : y < p) (hinv_lt : mSelInv < p) (hinv : mSel * mSelInv % p = 1)
    (f : Nat → Bool) (hf : ModNMulReady w bits mulNumWin y f) :
    ModNMulReady w bits mulNumWin (mSel * y % p)
      (EGate.applyNat (selMulInPlace p mSel mSelInv w bits mulNumWin) f) := by
  rw [selMulInPlace_eq p mSel mSelInv w bits mulNumWin y hw hbits hp hp2 hy f hf]
  exact refSelInPlace_correct p mSel mSelInv w bits mulNumWin y hw hbits hp hp2 hy
    hinv_lt hinv f hf

/-- **The y-register decode form.**  After the measured in-place selected multiply,
    the y-register itself decodes to `(mSel * y) % p`. -/
theorem selMulInPlace_decode (p mSel mSelInv w bits mulNumWin y : Nat)
    (hw : 0 < w) (hbits : mulNumWin * w = bits)
    (hp : 0 < p) (hp2 : 2 * p ≤ 2 ^ bits)
    (hy : y < p) (hinv_lt : mSelInv < p) (hinv : mSel * mSelInv % p = 1)
    (f : Nat → Bool) (hf : ModNMulReady w bits mulNumWin y f) :
    decodeReg (fun i => 1 + 2 * w + (2 * bits + 1) + i) bits
        (EGate.applyNat (selMulInPlace p mSel mSelInv w bits mulNumWin) f)
      = mSel * y % p := by
  have hp_le : p ≤ 2 ^ bits := by omega
  obtain ⟨hF, -, -, -, -⟩ := selMulInPlace_value p mSel mSelInv w bits mulNumWin y
    hw hbits hp hp2 hy hinv_lt hinv f hf
  have hbit : ∀ i, i < bits →
      EGate.applyNat (selMulInPlace p mSel mSelInv w bits mulNumWin) f
          (1 + 2 * w + (2 * bits + 1) + i)
        = (mSel * y % p).testBit i := by
    intro i hi
    rw [hF _ (by unfold inBlock; omega) (by omega)]
    exact mulInputOf_y_bit w bits mulNumWin (mSel * y % p) i (by omega)
  rw [decodeReg_eq_mod_of_testBit _ bits (mSel * y % p) _ (fun i hi => hbit i hi)]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ hp) hp_le)

/-============================================================================
  PART 6 -- hrun DISCHARGED: the running product THREADS in place (composition).

  Two in-place selected multiplies compose: the second consumes the first's output
  y-register `(mSel_0 * y) % p` as its multiplicand, landing at
  `(mSel_1 * ((mSel_0 * y) % p)) % p`.  This is exactly `hrun` for
  `rowLoop3Windowed_value`: after step `k` the running product lives cleanly in the
  y-register, ready to be multiplied by `mSel_{k+1}` in step `k+1`.  (The full
  `numExpWin`-fold chain is `windowedModNMulInPlaceSeq`'s template applied to
  `selMulInPlace`; we deliver the two-step threading as the load-bearing
  composition witness.)
============================================================================-/

/-- **hrun DISCHARGED (two-step threading).**  Composing two measured in-place
    selected multiplies threads the running product IN PLACE: on a `ModNMulReady`
    state with y-value `y < p`, the first multiplies by `mSel0` and the second
    consumes THAT output as its multiplicand, landing the y-register at
    `(mSel1 * (mSel0 * y % p)) % p` with `ModNMulReady` restored.  This is the
    multi-step in-place fold `hrun` needed (each step's multiplicand IS the previous
    running product), on the MEASURED object's own `EGate.applyNat`. -/
theorem selMulInPlace_threads_runningProduct
    (p mSel0 mSelInv0 mSel1 mSelInv1 w bits mulNumWin y : Nat)
    (hw : 0 < w) (hbits : mulNumWin * w = bits)
    (hp : 0 < p) (hp2 : 2 * p ≤ 2 ^ bits) (hy : y < p)
    (hinv0_lt : mSelInv0 < p) (hinv0 : mSel0 * mSelInv0 % p = 1)
    (hinv1_lt : mSelInv1 < p) (hinv1 : mSel1 * mSelInv1 % p = 1)
    (f : Nat → Bool) (hf : ModNMulReady w bits mulNumWin y f) :
    ModNMulReady w bits mulNumWin (mSel1 * (mSel0 * y % p) % p)
      (EGate.applyNat (selMulInPlace p mSel1 mSelInv1 w bits mulNumWin)
        (EGate.applyNat (selMulInPlace p mSel0 mSelInv0 w bits mulNumWin) f)) := by
  -- Step 0: y -> (mSel0 * y) % p, ModNMulReady restored.
  have hstep0 := selMulInPlace_value p mSel0 mSelInv0 w bits mulNumWin y
    hw hbits hp hp2 hy hinv0_lt hinv0 f hf
  -- Step 1: consumes the running product (mSel0*y)%p as its multiplicand.
  exact selMulInPlace_value p mSel1 mSelInv1 w bits mulNumWin (mSel0 * y % p)
    hw hbits hp hp2 (Nat.mod_lt _ hp) hinv1_lt hinv1 _ hstep0

/-============================================================================
  PART 7 -- THE COUNT (on the in-place object's OWN `EGate.toffoli`).

  `selMulInPlace = measSelc(mSel) ; accYSwap ; measSelc(p - mSelInv)`.  Each
  measured pass costs `mulNumWin * (4*w*2^w + 8*bits)` Toffoli (the loop2 measured
  n-track, `toffoli_measSelMul`-style), and the swap is Toffoli-free
  (`tcount_accYSwap = 0`).  So the in-place multiply costs exactly

      2 * (mulNumWin * (4*w*2^w + 8*bits)).
============================================================================-/

/-- Per-pass MEASURED table-baked selected multiply T-count (closed form):
    `mulNumWin * (7 * (4*w*2^w + 8*bits))`.  Each measured step is
    `7 * (4*w*2^w + 8*bits)` T (two LOAD reads + adder + mod-N reduce +
    register-compare; the two uncompute reads are `mz`-clears, the copies T-free). -/
theorem tcount_measSelc (p mSel w bits mulNumWin : Nat) :
    EGate.tcount (measSelc p mSel w bits mulNumWin)
      = mulNumWin * (7 * (4 * w * 2 ^ w + 8 * bits)) := by
  unfold measSelc measWindowedModNMulT
  -- Generalize the FOLD COUNT `n` away from the layout `flagPos = ... + mulNumWin*w`
  -- (the step tcount is flag/position-agnostic, so the fold telescopes cleanly).
  have htc : ∀ n, EGate.tcount
      ((List.range n).foldl (fun g j =>
          EGate.seq g (measWindowedModNStepT w bits p (Tselc p mSel w)
            (1 + 2 * w) (1 + 2 * w + (2 * bits + 1))
            (1 + 2 * w + (2 * bits + 1) + mulNumWin * w) j)) (EGate.base Gate.I))
        = n * (7 * (4 * w * 2 ^ w + 8 * bits)) := by
    intro n
    induction n with
    | zero => simp [EGate.tcount, Gate.tcount]
    | succ m ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        show EGate.tcount ((List.range m).foldl _ (EGate.base Gate.I))
            + EGate.tcount (measWindowedModNStepT w bits p (Tselc p mSel w) _ _ _ m)
          = (m + 1) * (7 * (4 * w * 2 ^ w + 8 * bits))
        have hstep : EGate.tcount
            (measWindowedModNStepT w bits p (Tselc p mSel w) (1 + 2 * w)
              (1 + 2 * w + (2 * bits + 1))
              (1 + 2 * w + (2 * bits + 1) + mulNumWin * w) m)
            = 7 * (4 * w * 2 ^ w + 8 * bits) := by
          unfold measWindowedModNStepT
          simp only [EGate.tcount]
          rw [FormalRV.Shor.WindowedCircuit.tcount_copyWindow,
              FormalRV.Shor.MeasuredWindowedModN.tcount_measModNLookupAddStep]
          ring
        rw [ih, hstep]; ring
  exact htc mulNumWin

/-- Per-pass MEASURED table-baked selected multiply Toffoli count (the loop2
    measured n-track): `mulNumWin * (4*w*2^w + 8*bits)`. -/
theorem toffoli_measSelc (p mSel w bits mulNumWin : Nat) :
    EGate.toffoli (measSelc p mSel w bits mulNumWin)
      = mulNumWin * (4 * w * 2 ^ w + 8 * bits) := by
  unfold EGate.toffoli
  rw [tcount_measSelc,
      show mulNumWin * (7 * (4 * w * 2 ^ w + 8 * bits))
        = (mulNumWin * (4 * w * 2 ^ w + 8 * bits)) * 7 by ring,
      Nat.mul_div_cancel _ (by norm_num)]

/-- **HEADLINE (COUNT).**  The MEASURED in-place selected multiply costs exactly
    `2 * (mulNumWin * (4*w*2^w + 8*bits))` Toffoli -- two measured passes (each a
    width-`w` lookup family), plus the Toffoli-free swap.  (Mirrors
    `tcount_windowedModNMulInPlace`'s two-pass structure on the measured n-track.) -/
theorem toffoli_selMulInPlace (p mSel mSelInv w bits mulNumWin : Nat) :
    EGate.toffoli (selMulInPlace p mSel mSelInv w bits mulNumWin)
      = 2 * (mulNumWin * (4 * w * 2 ^ w + 8 * bits)) := by
  -- Whole-object T-count: two measured passes + a T-free swap, all multiples of 7.
  have htc : EGate.tcount (selMulInPlace p mSel mSelInv w bits mulNumWin)
      = (2 * (mulNumWin * (4 * w * 2 ^ w + 8 * bits))) * 7 := by
    unfold selMulInPlace
    simp only [EGate.tcount]
    rw [tcount_measSelc, tcount_measSelc,
        show Gate.tcount (accYSwap cuccaroAdder w bits) = 0 from
          FormalRV.Shor.WindowedCircuit.tcount_accYSwap cuccaroAdder w bits]
    ring
  unfold EGate.toffoli
  rw [htc, Nat.mul_div_cancel _ (by norm_num)]

/-============================================================================
  PART 8 -- NON-VACUITY witness.
============================================================================-/

/-- **NON-VACUITY.**  A concrete instance discharges all hypotheses of
    `selMulInPlace_value` at `p = 5, w = 2, bits = 4, mulNumWin = 2, mSel = 4,
    mSelInv = 4` (`4*4 = 16 = 1 mod 5`; `2*p = 10 <= 16 = 2^bits`; `mulNumWin*w =
    4 = bits`), `y = 3` (mixed bits, `0b11`): the measured in-place selected multiply
    lands the y-register at `(4*3) % 5 = 2` and restores `ModNMulReady`
    (accumulator/addend/carry/flag clean), on the LITERAL clean input. -/
theorem selMulInPlace_value_witness :
    ModNMulReady 2 4 2 (4 * 3 % 5)
      (EGate.applyNat (selMulInPlace 5 4 4 2 4 2)
        (mulInputOf cuccaroAdder 2 4 2 3)) :=
  selMulInPlace_value 5 4 4 2 4 2 3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) _
    (modNMulReady_mulInputOf 2 4 2 3)

/-- The witnessed y-register decodes to `(4*3) % 5 = 2` (`= mSel*y % p`): the step
    genuinely MULTIPLIES by the selected `mSel = 4` in place. -/
theorem selMulInPlace_decode_witness :
    decodeReg (fun i => 1 + 2 * 2 + (2 * 4 + 1) + i) 4
        (EGate.applyNat (selMulInPlace 5 4 4 2 4 2)
          (mulInputOf cuccaroAdder 2 4 2 3))
      = 2 := by
  rw [selMulInPlace_decode 5 4 4 2 4 2 3
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) _
        (modNMulReady_mulInputOf 2 4 2 3)]

/-- The in-place Toffoli count at the witness params pins to a concrete number:
    `2 * (2 * (4*2*2^2 + 8*4)) = 2 * (2 * (32 + 32)) = 256`. -/
theorem toffoli_selMulInPlace_witness :
    EGate.toffoli (selMulInPlace 5 4 4 2 4 2) = 256 := by
  rw [toffoli_selMulInPlace]; norm_num

/-! ## Verification gate -- every headline axiom-clean {propext, Classical.choice,
    Quot.sound}.  Enforced (build-failing) via #verify_clean. -/

#verify_clean modNStepInvT_fold_acc
#verify_clean measWindowedModNMulT_eq_acc
#verify_clean refPassT_value_acc
#verify_clean Tselc_sum_collapse
#verify_clean refSelc_value_acc
#verify_clean refSelInPlace_correct
#verify_clean selMulInPlace_eq
#verify_clean selMulInPlace_value
#verify_clean selMulInPlace_decode
#verify_clean selMulInPlace_threads_runningProduct
#verify_clean tcount_measSelc
#verify_clean toffoli_measSelc
#verify_clean toffoli_selMulInPlace
#verify_clean selMulInPlace_value_witness
#verify_clean selMulInPlace_decode_witness
#verify_clean toffoli_selMulInPlace_witness

end FormalRV.Audit.Gidney2025.RealModexpLoop3InPlaceStep
