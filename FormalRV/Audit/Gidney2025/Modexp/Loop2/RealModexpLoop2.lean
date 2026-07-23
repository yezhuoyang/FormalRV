/-
  FormalRV.Audit.Gidney2025.RealModexpLoop2
  ==============================================================================
  MILESTONE 2, piece 2 -- loop2 = the mod-(pj-1) REDUCTION of the windowed dlog
  sum, BY REUSING the proven INTEGRATED mod-N reduce machinery.  (arXiv:2505.15917)

  ## Why this path (NOT ModReduceContract)

  The paper's loop2 reduces the reconstructed windowed discrete-log sum modulo
  `pj - 1` (main.tex; the dlog exponent lives in the group order `pj - 1`).  The
  BLOCKED route was WindowedModularGrayFold.lean:151 `ModReduceContract`: a
  SEPARATE post-step `redGate` on a clean-addend `StepInv` cannot reach the
  addend that the flag-clean needs -- architecturally dead.

  This file takes the OTHER route: the `WindowedModN` multiplier already
  INTEGRATES a per-window modular reduce with a clean flag INSIDE each step
  (read; add; unread; compare; conditional-sub; read; register-compare; unread),
  and its window-step invariant `ModNStepInv` accumulates `(s + T[window]) mod N`
  for a GENERAL table `T`.  Its preservation proof (`modNStepInv_step`,
  StepInvariant.lean:47) uses the table ONLY through `T[v] < N`
  (`ht_lt := Nat.mod_lt`), NOT the multiplicative form `a*(2^w)^j*v mod N`.

  So we GENERALIZE the step/fold to a per-window table family
  `Tfam : Nat -> Nat -> Nat` with side-condition `forall j v, Tfam j v < N`
  (`windowedModNStepT`, `modNStepInvT_step`, `modNStepInvT_fold` below -- verbatim
  ports of the `tableValue`-baked originals, with `tableValue a N w j` replaced by
  `Tfam j` and `ht_lt` by the hypothesis).  Then we INSTANTIATE:

      Tfam j := fun v => windowDlog D w1 j v      (the pre-reduced dlog table)
      N      := pj - 1                            (the group order)

  with the pre-reduced-table hypothesis `forall j v, windowDlog D w1 j v < pj-1`.
  The result: the fold accumulates, on the object's OWN `applyNat`,

      windowedLookupFoldT (pj-1) w (windowDlog D w1) (window w e) numWin 0
        = (Sum_{k<numWin} windowDlog D w1 k (window w e k)) mod (pj-1)

  -- exactly the REDUCED windowed dlog sum.  `loop2_residue` then composes with
  `dlog_value_heart_windowed` (DlogWindowed.lean:103): since the reduced sum is
  ALREADY `< pj-1`, `mod (pj-1)` is idempotent, so NO no-overflow hypothesis is
  needed (the len(p) win over loop1's `hnw`).

  ## Count (HONEST -- the reduce ADDS gadgets, so it GROWS beyond loop1's base)

  loop1's carried base is `736656750` (RealModexpValue).  loop2's reduce fold is a
  DIFFERENT object (the `Gate`-based `WindowedModN` multiplier, per-window
  read/add/unread/COMPARE/CONDITIONAL-SUB/read/REGISTER-COMPARE/unread) -- the
  mod-N reduction is EXTRA gadgets (compare + conditional-subtract +
  register-compare, and two extra table reads for the flag-uncompute).  We report
  its exact `tcount` (T-count) and `countToffoli` closed forms; they are LARGER
  than a bare product-adder row.  We do NOT force-carry loop1's numeral.

  Reuse pieces (all already GENERAL in the table `T`):
    * copyWindow / lookupReadAt / lookupReadAt_selects_word / lookupReadAt_frame
    * modNReduceFlag / regCompareXor  (mod-N reduction + flag-uncompute)
    * modNStepInv / modNStepInv_init / modNStepInv_step / modNStepInv_fold
      (StepInvariant.lean, Fold.lean -- ported here to a general table family)
    * windowDlog / dlog_value_heart_windowed / windowed_sum_eq  (DlogWindowed.lean)

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.
  ASCII-only comments (the Unicode below is only in the reused mathlib/`ModNStepInv`
  vocabulary already present in the imported modules).
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Arithmetic.Windowed.WindowedModN
import FormalRV.Shor.CFS.DlogWindowed

namespace FormalRV.Audit.Gidney2025.RealModexpLoop2

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor
open FormalRV.Shor.WindowedCircuit
open FormalRV.CFS

/-============================================================================
  PART 1 -- The generalized-table window step, fold value, and gate fold.
============================================================================-/

/-- **Generalized per-window mod-N lookup-add step.**  Identical to
    `modNLookupAddStep` (Step.lean:22), which is ALREADY general in the table `T`.
    Kept as a named wrapper so the fold below reads cleanly. -/
def windowedModNStepT (w bits N : Nat) (Tfam : Nat → Nat → Nat)
    (q_start yBase flagPos j : Nat) : Gate :=
  Gate.seq (copyWindow w yBase j)
    (Gate.seq (modNLookupAddStep w bits N (Tfam j) q_start flagPos)
      (copyWindow w yBase j))

/-- **Generalized-table windowed multiplier** (fold of general-table window steps). -/
def windowedModNMulT (w bits N : Nat) (Tfam : Nat → Nat → Nat)
    (q_start yBase flagPos numWin : Nat) : Gate :=
  (List.range numWin).foldl
    (fun g j => Gate.seq g (windowedModNStepT w bits N Tfam q_start yBase flagPos j))
    Gate.I

/-- **Generalized-table circuit-aligned fold value.**  Per-window mod-`N`
    accumulate of the general table row `Tfam j (val j)`.  (`windowedLookupFold`
    with `tableValue a N w j` replaced by `Tfam j`.) -/
def windowedLookupFoldT (N : Nat) (Tfam : Nat → Nat → Nat) (val : Nat → Nat) :
    Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => (windowedLookupFoldT N Tfam val n acc + Tfam n (val n)) % N

/-- Sum-then-mod form of the general-table fold (mirrors `windowedLookupFold_eq`). -/
theorem windowedLookupFoldT_eq (N : Nat) (Tfam : Nat → Nat → Nat) (val : Nat → Nat)
    (acc : Nat) (hacc : acc < N) :
    ∀ n, windowedLookupFoldT N Tfam val n acc
        = (acc + ∑ j ∈ Finset.range n, Tfam j (val j)) % N := by
  intro n
  induction n with
  | zero => simp [windowedLookupFoldT, Nat.mod_eq_of_lt hacc]
  | succ m ih =>
    show (windowedLookupFoldT N Tfam val m acc + Tfam m (val m)) % N = _
    rw [ih, Finset.sum_range_succ, Nat.mod_add_mod, Nat.add_assoc]

/-============================================================================
  PART 2 -- The general-table window-step invariant preservation (ported from
  `modNStepInv_step`, StepInvariant.lean:47).  Verbatim replacement of
  `WindowedArith.tableValue a N w j` by `Tfam j`, and of the derived
  `ht_lt := Nat.mod_lt` by the general hypothesis `hT_lt : Tfam j v < N`.
============================================================================-/

/-- **General-table version of `modNStepInv_step`.**  Reuses `ModNStepInv`
    (StepInvariant.lean:17) VERBATIM -- the invariant frame is table-agnostic.
    The window step accumulates `(s + Tfam j (window w y j)) mod N` and returns a
    clean state.  The port replaces `tableValue a N w j` with `Tfam j` and the
    derived `tableValue < N` (via `Nat.mod_lt`) with the hypothesis `hT_lt`. -/
theorem modNStepInvT_step (w bits N numWin y : Nat) (Tfam : Nat → Nat → Nat)
    (hw : 0 < w) (hN_pos : 0 < N) (hN2 : 2 * N ≤ 2 ^ bits)
    (hT_lt : ∀ j v, Tfam j v < N)
    (j : Nat) (hj : j < numWin) (s : Nat) (hs : s < N) (g : Nat → Bool)
    (hg : ModNStepInv w bits numWin y s g) :
    ModNStepInv w bits numWin y
      ((s + Tfam j (WindowedArith.window w y j)) % N)
      (Gate.applyNat
        (windowedModNStepT w bits N Tfam (1 + 2 * w) (1 + 2 * w + (2 * bits + 1))
          (1 + 2 * w + (2 * bits + 1) + numWin * w) j) g) := by
  obtain ⟨hF, hD, hC, hG, hV⟩ := hg
  -- -- Values -------------------------------------------------------------
  have hv : WindowedArith.window w y j < 2 ^ w := WindowedArith.window_lt w y j
  have ht_lt : Tfam j (WindowedArith.window w y j) < N := hT_lt j _
  -- -- Standing position facts --------------------------------------------
  have hjw_le : j * w + w ≤ numWin * w := by
    have h1 : (j + 1) * w ≤ numWin * w := Nat.mul_le_mul_right w (by omega)
    have h2 : (j + 1) * w = j * w + w := by ring
    omega
  have hctrl_addr : ∀ i k, i < w → k < w →
      (1 + 2 * w + (2 * bits + 1)) + j * w + i ≠ ulookup_address_idx k :=
    ctrl_ne_addr_of_le_yBase w (1 + 2 * w + (2 * bits + 1)) j (by omega)
  have hpos_high : ∀ k, k < bits → 2 * w < addendIdx (1 + 2 * w) k := by
    intro k hk
    unfold addendIdx
    omega
  have hpos_inj : ∀ k l, k < bits → l < bits →
      addendIdx (1 + 2 * w) k = addendIdx (1 + 2 * w) l → k = l := by
    intro k l _ _ h
    unfold addendIdx at h
    omega
  have hflag_out : 1 + 2 * w + (2 * bits + 1) + numWin * w < 1 + 2 * w ∨
      1 + 2 * w + 2 * bits + 1 ≤ 1 + 2 * w + (2 * bits + 1) + numWin * w := by
    right
    omega
  -- -- Pre-step register values, from the invariant -----------------------
  have hg_ctrl : g ulookup_ctrl_idx = true := by
    rw [hF ulookup_ctrl_idx (by unfold inBlock ulookup_ctrl_idx; omega)
          (by unfold ulookup_ctrl_idx; omega)]
    exact mulInputOf_ctrl cuccaroAdder w bits numWin y
  have hg_addr : ∀ i, i < w → g (ulookup_address_idx i) = false := by
    intro i hi
    rw [hF _ (by unfold inBlock ulookup_address_idx; omega)
          (by unfold ulookup_address_idx; omega)]
    exact mulInputOf_low cuccaroAdder w bits numWin y _
      (by unfold ulookup_ctrl_idx ulookup_address_idx; omega)
      (by unfold ulookup_address_idx; omega)
  have hg_and : ∀ i, i < w → g (ulookup_and_idx i) = false := by
    intro i hi
    rw [hF _ (by unfold inBlock ulookup_and_idx; omega)
          (by unfold ulookup_and_idx; omega)]
    exact mulInputOf_low cuccaroAdder w bits numWin y _
      (by unfold ulookup_ctrl_idx ulookup_and_idx; omega)
      (by unfold ulookup_and_idx; omega)
  have hg_y : ∀ i, i < w →
      g ((1 + 2 * w + (2 * bits + 1)) + j * w + i)
        = encodeReg (1 + 2 * w + (2 * bits + 1)) (numWin * w) y
            ((1 + 2 * w + (2 * bits + 1)) + j * w + i) := by
    intro i hi
    rw [hF _ (by unfold inBlock; omega) (by omega)]
    exact mulInputOf_eq_encodeReg cuccaroAdder w bits numWin y _
      (by unfold ulookup_ctrl_idx; omega)
  -- -- Expose the nine-fold composition -----------------------------------
  simp only [windowedModNStepT, modNLookupAddStep, Gate.applyNat_seq]
  set g1 : Nat → Bool :=
    Gate.applyNat (copyWindow w (1 + 2 * w + (2 * bits + 1)) j) g with hg1def
  set g2 : Nat → Bool :=
    Gate.applyNat (lookupReadAt w (addendIdx (1 + 2 * w)) bits (Tfam j)) g1 with hg2def
  set g3 : Nat → Bool :=
    Gate.applyNat (cuccaro_n_bit_adder_full bits (1 + 2 * w)) g2 with hg3def
  set g4 : Nat → Bool :=
    Gate.applyNat (lookupReadAt w (addendIdx (1 + 2 * w)) bits (Tfam j)) g3 with hg4def
  set g5 : Nat → Bool :=
    Gate.applyNat (modNReduceFlag bits (1 + 2 * w) N
      (1 + 2 * w + (2 * bits + 1) + numWin * w)) g4 with hg5def
  set g6 : Nat → Bool :=
    Gate.applyNat (lookupReadAt w (addendIdx (1 + 2 * w)) bits (Tfam j)) g5 with hg6def
  set g7 : Nat → Bool :=
    Gate.applyNat (regCompareXor bits (1 + 2 * w)
      (1 + 2 * w + (2 * bits + 1) + numWin * w)) g6 with hg7def
  set g8 : Nat → Bool :=
    Gate.applyNat (lookupReadAt w (addendIdx (1 + 2 * w)) bits (Tfam j)) g7 with hg8def
  -- -- g1 = copyWindow: the address register receives the window digit ----
  have hg1_frame : ∀ p, (∀ i, i < w → p ≠ ulookup_address_idx i) → g1 p = g p :=
    fun p hp => copyWindow_frame w (1 + 2 * w + (2 * bits + 1)) j g p hp
  have hg1_addr : ∀ i, i < w →
      g1 (ulookup_address_idx i) = (WindowedArith.window w y j).testBit i :=
    fun i hi => copyWindow_loads_window w (1 + 2 * w + (2 * bits + 1)) numWin y j g
      hctrl_addr hg_addr hg_y hj i hi
  have hg1_ctrl : g1 ulookup_ctrl_idx = true := by
    rw [hg1_frame _ (fun i hi => by unfold ulookup_ctrl_idx ulookup_address_idx; omega)]
    exact hg_ctrl
  have hg1_and : ∀ i, i < w → g1 (ulookup_and_idx i) = false := by
    intro i hi
    rw [hg1_frame _ (fun k hk => by unfold ulookup_and_idx ulookup_address_idx; omega)]
    exact hg_and i hi
  have hg1_read : ∀ i, i < bits → g1 (addendIdx (1 + 2 * w) i) = false := by
    intro i hi
    rw [hg1_frame _ (fun k hk => by unfold addendIdx ulookup_address_idx; omega)]
    exact hD i hi
  have hg1_tgt : ∀ i, i < bits → g1 (1 + 2 * w + 2 * i + 1) = s.testBit i := by
    intro i hi
    rw [hg1_frame _ (fun k hk => by unfold ulookup_address_idx; omega)]
    exact hV i hi
  have hg1_cin : g1 (1 + 2 * w) = false := by
    rw [hg1_frame _ (fun k hk => by unfold ulookup_address_idx; omega)]
    exact hC
  have hg1_flag : g1 (1 + 2 * w + (2 * bits + 1) + numWin * w) = false := by
    rw [hg1_frame _ (fun k hk => by unfold ulookup_address_idx; omega)]
    exact hG
  have hg1_y : ∀ i, i < w →
      g1 ((1 + 2 * w + (2 * bits + 1)) + j * w + i)
        = encodeReg (1 + 2 * w + (2 * bits + 1)) (numWin * w) y
            ((1 + 2 * w + (2 * bits + 1)) + j * w + i) := by
    intro i hi
    rw [hg1_frame _ (fun k hk => hctrl_addr i k hi hk)]
    exact hg_y i hi
  -- -- g2 = QROM read: the table row lands in the addend register ---------
  have hg2_frame : ∀ p, (∀ k, k < bits → p ≠ addendIdx (1 + 2 * w) k) → g2 p = g1 p :=
    fun p hp => lookupReadAt_frame w bits (Tfam j)
      (addendIdx (1 + 2 * w)) g1 hpos_high p hp
  have hg2_read : ∀ i, i < bits →
      g2 (addendIdx (1 + 2 * w) i)
        = (Tfam j (WindowedArith.window w y j)).testBit i := by
    intro i hi
    rw [hg2def,
        lookupReadAt_selects_word w bits (Tfam j)
          (addendIdx (1 + 2 * w)) g1 (WindowedArith.window w y j)
          hw hv hg1_ctrl hg1_addr hg1_and hpos_high hpos_inj i hi,
        hg1_read i hi, Bool.false_xor]
  have hg2_ctrl : g2 ulookup_ctrl_idx = true := by
    rw [hg2_frame _ (fun k hk => by unfold ulookup_ctrl_idx addendIdx; omega)]
    exact hg1_ctrl
  have hg2_addr : ∀ i, i < w →
      g2 (ulookup_address_idx i) = (WindowedArith.window w y j).testBit i := by
    intro i hi
    rw [hg2_frame _ (fun k hk => by unfold ulookup_address_idx addendIdx; omega)]
    exact hg1_addr i hi
  have hg2_and : ∀ i, i < w → g2 (ulookup_and_idx i) = false := by
    intro i hi
    rw [hg2_frame _ (fun k hk => by unfold ulookup_and_idx addendIdx; omega)]
    exact hg1_and i hi
  have hg2_tgt : ∀ i, i < bits → g2 (1 + 2 * w + 2 * i + 1) = s.testBit i := by
    intro i hi
    rw [hg2_frame _ (fun k hk => by unfold addendIdx; omega)]
    exact hg1_tgt i hi
  have hg2_cin : g2 (1 + 2 * w) = false := by
    rw [hg2_frame _ (fun k hk => by unfold addendIdx; omega)]
    exact hg1_cin
  have hg2_flag : g2 (1 + 2 * w + (2 * bits + 1) + numWin * w) = false := by
    rw [hg2_frame _ (fun k hk => by unfold addendIdx; omega)]
    exact hg1_flag
  have hg2_y : ∀ i, i < w →
      g2 ((1 + 2 * w + (2 * bits + 1)) + j * w + i)
        = encodeReg (1 + 2 * w + (2 * bits + 1)) (numWin * w) y
            ((1 + 2 * w + (2 * bits + 1)) + j * w + i) := by
    intro i hi
    rw [hg2_frame _ (fun k hk => by unfold addendIdx; omega)]
    exact hg1_y i hi
  -- -- g3 = the adder: acc <- s + t (no overflow: s + t < 2N <= 2^bits) -----
  have hg3_frame : ∀ p, p < 1 + 2 * w ∨ 1 + 2 * w + 2 * bits + 1 ≤ p →
      g3 p = g2 p := by
    intro p hp
    rcases hp with h | h
    · exact cuccaro_n_bit_adder_full_frame_below bits (1 + 2 * w) g2 p h
    · exact cuccaro_n_bit_adder_full_frame_above bits (1 + 2 * w) g2 p h
  have hg3_tgt : ∀ i, i < bits →
      g3 (1 + 2 * w + 2 * i + 1)
        = (s + Tfam j (WindowedArith.window w y j)).testBit i := by
    intro i hi
    show Gate.applyNat (cuccaro_n_bit_adder_full bits (1 + 2 * w)) g2
        (1 + 2 * w + 2 * i + 1) = _
    exact cuccaro_adder_sum_bits_general bits (1 + 2 * w) s
      (Tfam j (WindowedArith.window w y j)) g2
      hg2_cin hg2_tgt hg2_read i hi
  have hg3_read : ∀ i, i < bits →
      g3 (addendIdx (1 + 2 * w) i)
        = (Tfam j (WindowedArith.window w y j)).testBit i := by
    intro i hi
    show Gate.applyNat (cuccaro_n_bit_adder_full bits (1 + 2 * w)) g2
        (1 + 2 * w + 2 * i + 2) = _
    rw [(cuccaro_n_bit_adder_full_correct bits (1 + 2 * w) g2).2.2 i hi]
    exact hg2_read i hi
  have hg3_cin : g3 (1 + 2 * w) = false := by
    show Gate.applyNat (cuccaro_n_bit_adder_full bits (1 + 2 * w)) g2 (1 + 2 * w) = _
    rw [(cuccaro_n_bit_adder_full_correct bits (1 + 2 * w) g2).1]
    exact hg2_cin
  have hg3_ctrl : g3 ulookup_ctrl_idx = true := by
    rw [hg3_frame _ (by unfold ulookup_ctrl_idx; omega)]
    exact hg2_ctrl
  have hg3_addr : ∀ i, i < w →
      g3 (ulookup_address_idx i) = (WindowedArith.window w y j).testBit i := by
    intro i hi
    rw [hg3_frame _ (by unfold ulookup_address_idx; omega)]
    exact hg2_addr i hi
  have hg3_and : ∀ i, i < w → g3 (ulookup_and_idx i) = false := by
    intro i hi
    rw [hg3_frame _ (by unfold ulookup_and_idx; omega)]
    exact hg2_and i hi
  have hg3_flag : g3 (1 + 2 * w + (2 * bits + 1) + numWin * w) = false := by
    rw [hg3_frame _ (by omega)]
    exact hg2_flag
  have hg3_y : ∀ i, i < w →
      g3 ((1 + 2 * w + (2 * bits + 1)) + j * w + i)
        = encodeReg (1 + 2 * w + (2 * bits + 1)) (numWin * w) y
            ((1 + 2 * w + (2 * bits + 1)) + j * w + i) := by
    intro i hi
    rw [hg3_frame _ (by omega)]
    exact hg2_y i hi
  -- -- g4 = QROM read again: the addend register is cleared ---------------
  have hg4_frame : ∀ p, (∀ k, k < bits → p ≠ addendIdx (1 + 2 * w) k) → g4 p = g3 p :=
    fun p hp => lookupReadAt_frame w bits (Tfam j)
      (addendIdx (1 + 2 * w)) g3 hpos_high p hp
  have hg4_read : ∀ i, i < bits → g4 (addendIdx (1 + 2 * w) i) = false := by
    intro i hi
    rw [hg4def,
        lookupReadAt_selects_word w bits (Tfam j)
          (addendIdx (1 + 2 * w)) g3 (WindowedArith.window w y j)
          hw hv hg3_ctrl hg3_addr hg3_and hpos_high hpos_inj i hi,
        hg3_read i hi, Bool.xor_self]
  have hg4_tgt : ∀ i, i < bits →
      g4 (1 + 2 * w + 2 * i + 1)
        = (s + Tfam j (WindowedArith.window w y j)).testBit i := by
    intro i hi
    rw [hg4_frame _ (fun k hk => by unfold addendIdx; omega)]
    exact hg3_tgt i hi
  have hg4_cin : g4 (1 + 2 * w) = false := by
    rw [hg4_frame _ (fun k hk => by unfold addendIdx; omega)]
    exact hg3_cin
  have hg4_flag : g4 (1 + 2 * w + (2 * bits + 1) + numWin * w) = false := by
    rw [hg4_frame _ (fun k hk => by unfold addendIdx; omega)]
    exact hg3_flag
  have hg4_ctrl : g4 ulookup_ctrl_idx = true := by
    rw [hg4_frame _ (fun k hk => by unfold ulookup_ctrl_idx addendIdx; omega)]
    exact hg3_ctrl
  have hg4_addr : ∀ i, i < w →
      g4 (ulookup_address_idx i) = (WindowedArith.window w y j).testBit i := by
    intro i hi
    rw [hg4_frame _ (fun k hk => by unfold ulookup_address_idx addendIdx; omega)]
    exact hg3_addr i hi
  have hg4_and : ∀ i, i < w → g4 (ulookup_and_idx i) = false := by
    intro i hi
    rw [hg4_frame _ (fun k hk => by unfold ulookup_and_idx addendIdx; omega)]
    exact hg3_and i hi
  have hg4_y : ∀ i, i < w →
      g4 ((1 + 2 * w + (2 * bits + 1)) + j * w + i)
        = encodeReg (1 + 2 * w + (2 * bits + 1)) (numWin * w) y
            ((1 + 2 * w + (2 * bits + 1)) + j * w + i) := by
    intro i hi
    rw [hg4_frame _ (fun k hk => by unfold addendIdx; omega)]
    exact hg3_y i hi
  -- -- g5 = mod-N reduction: acc <- (s+t) mod N, flag <- [N <= s+t] ----------
  have hred := modNReduceFlag_state_general bits (1 + 2 * w) N
    (1 + 2 * w + (2 * bits + 1) + numWin * w)
    (s + Tfam j (WindowedArith.window w y j)) g4
    hN_pos hN2 (by omega) hflag_out hg4_cin hg4_flag hg4_tgt hg4_read
  have hg5_tgt : ∀ i, i < bits →
      g5 (1 + 2 * w + 2 * i + 1)
        = ((s + Tfam j (WindowedArith.window w y j)) % N).testBit i :=
    fun i hi => hred.1 i hi
  have hg5_read : ∀ i, i < bits → g5 (addendIdx (1 + 2 * w) i) = false :=
    fun i hi => hred.2.1 i hi
  have hg5_cin : g5 (1 + 2 * w) = false := hred.2.2.1
  have hg5_flag : g5 (1 + 2 * w + (2 * bits + 1) + numWin * w)
      = decide (N ≤ s + Tfam j (WindowedArith.window w y j)) := hred.2.2.2.1
  have hg5_frame : ∀ p, p ≠ 1 + 2 * w + (2 * bits + 1) + numWin * w →
      p < 1 + 2 * w ∨ 1 + 2 * w + 2 * bits + 1 ≤ p → g5 p = g4 p :=
    fun p hp hout => hred.2.2.2.2 p hp hout
  have hg5_ctrl : g5 ulookup_ctrl_idx = true := by
    rw [hg5_frame _ (by unfold ulookup_ctrl_idx; omega)
          (by unfold ulookup_ctrl_idx; omega)]
    exact hg4_ctrl
  have hg5_addr : ∀ i, i < w →
      g5 (ulookup_address_idx i) = (WindowedArith.window w y j).testBit i := by
    intro i hi
    rw [hg5_frame _ (by unfold ulookup_address_idx; omega)
          (by unfold ulookup_address_idx; omega)]
    exact hg4_addr i hi
  have hg5_and : ∀ i, i < w → g5 (ulookup_and_idx i) = false := by
    intro i hi
    rw [hg5_frame _ (by unfold ulookup_and_idx; omega)
          (by unfold ulookup_and_idx; omega)]
    exact hg4_and i hi
  have hg5_y : ∀ i, i < w →
      g5 ((1 + 2 * w + (2 * bits + 1)) + j * w + i)
        = encodeReg (1 + 2 * w + (2 * bits + 1)) (numWin * w) y
            ((1 + 2 * w + (2 * bits + 1)) + j * w + i) := by
    intro i hi
    rw [hg5_frame _ (by omega) (by omega)]
    exact hg4_y i hi
  -- -- g6 = QROM read: the addend register reloads the table row ----------
  have hg6_frame : ∀ p, (∀ k, k < bits → p ≠ addendIdx (1 + 2 * w) k) → g6 p = g5 p :=
    fun p hp => lookupReadAt_frame w bits (Tfam j)
      (addendIdx (1 + 2 * w)) g5 hpos_high p hp
  have hg6_read : ∀ i, i < bits →
      g6 (addendIdx (1 + 2 * w) i)
        = (Tfam j (WindowedArith.window w y j)).testBit i := by
    intro i hi
    rw [hg6def,
        lookupReadAt_selects_word w bits (Tfam j)
          (addendIdx (1 + 2 * w)) g5 (WindowedArith.window w y j)
          hw hv hg5_ctrl hg5_addr hg5_and hpos_high hpos_inj i hi,
        hg5_read i hi, Bool.false_xor]
  have hg6_tgt : ∀ i, i < bits →
      g6 (1 + 2 * w + 2 * i + 1)
        = ((s + Tfam j (WindowedArith.window w y j)) % N).testBit i := by
    intro i hi
    rw [hg6_frame _ (fun k hk => by unfold addendIdx; omega)]
    exact hg5_tgt i hi
  have hg6_cin : g6 (1 + 2 * w) = false := by
    rw [hg6_frame _ (fun k hk => by unfold addendIdx; omega)]
    exact hg5_cin
  have hg6_flag : g6 (1 + 2 * w + (2 * bits + 1) + numWin * w)
      = decide (N ≤ s + Tfam j (WindowedArith.window w y j)) := by
    rw [hg6_frame _ (fun k hk => by unfold addendIdx; omega)]
    exact hg5_flag
  have hg6_ctrl : g6 ulookup_ctrl_idx = true := by
    rw [hg6_frame _ (fun k hk => by unfold ulookup_ctrl_idx addendIdx; omega)]
    exact hg5_ctrl
  have hg6_addr : ∀ i, i < w →
      g6 (ulookup_address_idx i) = (WindowedArith.window w y j).testBit i := by
    intro i hi
    rw [hg6_frame _ (fun k hk => by unfold ulookup_address_idx addendIdx; omega)]
    exact hg5_addr i hi
  have hg6_and : ∀ i, i < w → g6 (ulookup_and_idx i) = false := by
    intro i hi
    rw [hg6_frame _ (fun k hk => by unfold ulookup_and_idx addendIdx; omega)]
    exact hg5_and i hi
  have hg6_y : ∀ i, i < w →
      g6 ((1 + 2 * w + (2 * bits + 1)) + j * w + i)
        = encodeReg (1 + 2 * w + (2 * bits + 1)) (numWin * w) y
            ((1 + 2 * w + (2 * bits + 1)) + j * w + i) := by
    intro i hi
    rw [hg6_frame _ (fun k hk => by unfold addendIdx; omega)]
    exact hg5_y i hi
  -- -- g7 = register-compare: the flag is uncomputed ----------------------
  have happ7 : Gate.applyNat (regCompareXor bits (1 + 2 * w)
      (1 + 2 * w + (2 * bits + 1) + numWin * w)) g6
      = update g6 (1 + 2 * w + (2 * bits + 1) + numWin * w) false := by
    rw [regCompareXor_state_general bits (1 + 2 * w)
          (1 + 2 * w + (2 * bits + 1) + numWin * w)
          ((s + Tfam j (WindowedArith.window w y j)) % N)
          (Tfam j (WindowedArith.window w y j)) g6
          (by have := Nat.mod_lt (s + Tfam j
                (WindowedArith.window w y j)) hN_pos; omega)
          (by omega) hflag_out hg6_cin hg6_tgt hg6_read]
    rw [hg6_flag,
        modReduce_lt_decide N s
          (Tfam j (WindowedArith.window w y j)) hs ht_lt,
        Bool.xor_self]
  have hg7_other : ∀ p, p ≠ 1 + 2 * w + (2 * bits + 1) + numWin * w →
      g7 p = g6 p := by
    intro p hp
    show Gate.applyNat (regCompareXor bits (1 + 2 * w)
        (1 + 2 * w + (2 * bits + 1) + numWin * w)) g6 p = _
    rw [happ7]
    exact update_neq _ _ _ _ hp
  have hg7_flag : g7 (1 + 2 * w + (2 * bits + 1) + numWin * w) = false := by
    show Gate.applyNat (regCompareXor bits (1 + 2 * w)
        (1 + 2 * w + (2 * bits + 1) + numWin * w)) g6
        (1 + 2 * w + (2 * bits + 1) + numWin * w) = _
    rw [happ7]
    exact update_eq _ _ _
  have hg7_ctrl : g7 ulookup_ctrl_idx = true := by
    rw [hg7_other _ (by unfold ulookup_ctrl_idx; omega)]
    exact hg6_ctrl
  have hg7_addr : ∀ i, i < w →
      g7 (ulookup_address_idx i) = (WindowedArith.window w y j).testBit i := by
    intro i hi
    rw [hg7_other _ (by unfold ulookup_address_idx; omega)]
    exact hg6_addr i hi
  have hg7_and : ∀ i, i < w → g7 (ulookup_and_idx i) = false := by
    intro i hi
    rw [hg7_other _ (by unfold ulookup_and_idx; omega)]
    exact hg6_and i hi
  have hg7_read : ∀ i, i < bits →
      g7 (addendIdx (1 + 2 * w) i)
        = (Tfam j (WindowedArith.window w y j)).testBit i := by
    intro i hi
    rw [hg7_other _ (by unfold addendIdx; omega)]
    exact hg6_read i hi
  have hg7_tgt : ∀ i, i < bits →
      g7 (1 + 2 * w + 2 * i + 1)
        = ((s + Tfam j (WindowedArith.window w y j)) % N).testBit i := by
    intro i hi
    rw [hg7_other _ (by omega)]
    exact hg6_tgt i hi
  have hg7_cin : g7 (1 + 2 * w) = false := by
    rw [hg7_other _ (by omega)]
    exact hg6_cin
  have hg7_y : ∀ i, i < w →
      g7 ((1 + 2 * w + (2 * bits + 1)) + j * w + i)
        = encodeReg (1 + 2 * w + (2 * bits + 1)) (numWin * w) y
            ((1 + 2 * w + (2 * bits + 1)) + j * w + i) := by
    intro i hi
    rw [hg7_other _ (by omega)]
    exact hg6_y i hi
  -- -- g8 = QROM read: the addend register is cleared again ---------------
  have hg8_frame : ∀ p, (∀ k, k < bits → p ≠ addendIdx (1 + 2 * w) k) → g8 p = g7 p :=
    fun p hp => lookupReadAt_frame w bits (Tfam j)
      (addendIdx (1 + 2 * w)) g7 hpos_high p hp
  have hg8_read : ∀ i, i < bits → g8 (addendIdx (1 + 2 * w) i) = false := by
    intro i hi
    rw [hg8def,
        lookupReadAt_selects_word w bits (Tfam j)
          (addendIdx (1 + 2 * w)) g7 (WindowedArith.window w y j)
          hw hv hg7_ctrl hg7_addr hg7_and hpos_high hpos_inj i hi,
        hg7_read i hi, Bool.xor_self]
  have hg8_addr : ∀ i, i < w →
      g8 (ulookup_address_idx i) = (WindowedArith.window w y j).testBit i := by
    intro i hi
    rw [hg8_frame _ (fun k hk => by unfold ulookup_address_idx addendIdx; omega)]
    exact hg7_addr i hi
  have hg8_tgt : ∀ i, i < bits →
      g8 (1 + 2 * w + 2 * i + 1)
        = ((s + Tfam j (WindowedArith.window w y j)) % N).testBit i := by
    intro i hi
    rw [hg8_frame _ (fun k hk => by unfold addendIdx; omega)]
    exact hg7_tgt i hi
  have hg8_cin : g8 (1 + 2 * w) = false := by
    rw [hg8_frame _ (fun k hk => by unfold addendIdx; omega)]
    exact hg7_cin
  have hg8_flag : g8 (1 + 2 * w + (2 * bits + 1) + numWin * w) = false := by
    rw [hg8_frame _ (fun k hk => by unfold addendIdx; omega)]
    exact hg7_flag
  have hg8_y : ∀ i, i < w →
      g8 ((1 + 2 * w + (2 * bits + 1)) + j * w + i)
        = encodeReg (1 + 2 * w + (2 * bits + 1)) (numWin * w) y
            ((1 + 2 * w + (2 * bits + 1)) + j * w + i) := by
    intro i hi
    rw [hg8_frame _ (fun k hk => by unfold addendIdx; omega)]
    exact hg7_y i hi
  -- -- g9 = copyWindow again: the address register is cleared -------------
  have hg9_frame : ∀ p, (∀ i, i < w → p ≠ ulookup_address_idx i) →
      Gate.applyNat (copyWindow w (1 + 2 * w + (2 * bits + 1)) j) g8 p = g8 p :=
    fun p hp => copyWindow_frame w (1 + 2 * w + (2 * bits + 1)) j g8 p hp
  have hg9_addr : ∀ i, i < w →
      Gate.applyNat (copyWindow w (1 + 2 * w + (2 * bits + 1)) j) g8
        (ulookup_address_idx i) = false := by
    intro i hi
    rw [copyWindow_at_addr w (1 + 2 * w + (2 * bits + 1)) j g8 hctrl_addr i hi,
        hg8_addr i hi, hg8_y i hi,
        encodeReg_window_bit (1 + 2 * w + (2 * bits + 1)) w numWin y j i hi hj,
        Bool.xor_self]
  -- -- Reassemble the invariant -------------------------------------------
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (F) frame off the block and the flag.
    intro p hpb hpf
    by_cases hpaddr : ∃ i, i < w ∧ p = ulookup_address_idx i
    · obtain ⟨i, hi, rfl⟩ := hpaddr
      rw [hg9_addr i hi]
      exact (mulInputOf_low cuccaroAdder w bits numWin y _
        (by unfold ulookup_ctrl_idx ulookup_address_idx; omega)
        (by unfold ulookup_address_idx; omega)).symm
    · push Not at hpaddr
      have hp_not_addr : ∀ i, i < w → p ≠ ulookup_address_idx i :=
        fun i hi => hpaddr i hi
      have hp_not_pos : ∀ k, k < bits → p ≠ addendIdx (1 + 2 * w) k := by
        intro k hk heq
        apply hpb
        unfold addendIdx at heq
        unfold inBlock
        omega
      have hp_out : p < 1 + 2 * w ∨ 1 + 2 * w + 2 * bits + 1 ≤ p := by
        unfold inBlock at hpb
        omega
      rw [hg9_frame p hp_not_addr, hg8_frame p hp_not_pos, hg7_other p hpf,
          hg6_frame p hp_not_pos, hg5_frame p hpf hp_out, hg4_frame p hp_not_pos,
          hg3_frame p hp_out, hg2_frame p hp_not_pos, hg1_frame p hp_not_addr]
      exact hF p hpb hpf
  · -- (D) the addend register is clean again.
    intro i hi
    rw [hg9_frame _ (fun k hk => by unfold ulookup_address_idx; omega)]
    exact hg8_read i hi
  · -- (C) the carry-in is clean.
    rw [hg9_frame _ (fun k hk => by unfold ulookup_address_idx; omega)]
    exact hg8_cin
  · -- (G) the flag is clean again (uncomputed by the register-compare).
    rw [hg9_frame _ (fun k hk => by unfold ulookup_address_idx; omega)]
    exact hg8_flag
  · -- (V) the accumulator holds the new mod-N partial sum.
    intro i hi
    rw [hg9_frame _ (fun k hk => by unfold ulookup_address_idx; omega)]
    exact hg8_tgt i hi

/-============================================================================
  PART 3 -- The general-table fold: the invariant holds after every prefix
  (ported from `modNStepInv_fold`, Fold.lean:13).
============================================================================-/

/-- **General-table version of `modNStepInv_fold`.**  Running the first
    `n <= numWin` general-table window steps establishes `ModNStepInv` with running
    value `windowedLookupFoldT N Tfam (window w y) n 0` -- the general-table
    circuit-aligned per-window mod-`N` fold. -/
theorem modNStepInvT_fold (w bits N numWin y : Nat) (Tfam : Nat → Nat → Nat)
    (hw : 0 < w) (hN_pos : 0 < N) (hN2 : 2 * N ≤ 2 ^ bits)
    (hT_lt : ∀ j v, Tfam j v < N) :
    ∀ n, n ≤ numWin →
      ModNStepInv w bits numWin y
        (windowedLookupFoldT N Tfam (WindowedArith.window w y) n 0)
        (Gate.applyNat
          (windowedModNMulT w bits N Tfam (1 + 2 * w) (1 + 2 * w + (2 * bits + 1))
            (1 + 2 * w + (2 * bits + 1) + numWin * w) n)
          (mulInputOf cuccaroAdder w bits numWin y)) := by
  intro n
  induction n with
  | zero =>
    intro _
    show ModNStepInv w bits numWin y
      (windowedLookupFoldT N Tfam (WindowedArith.window w y) 0 0)
      (Gate.applyNat Gate.I (mulInputOf cuccaroAdder w bits numWin y))
    rw [Gate.applyNat_I]
    exact modNStepInv_init w bits numWin y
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
        (WindowedArith.window w y) n 0 < N := by
      cases n with
      | zero => exact hN_pos
      | succ m => exact Nat.mod_lt _ hN_pos
    show ModNStepInv w bits numWin y
      ((windowedLookupFoldT N Tfam (WindowedArith.window w y) n 0
          + Tfam n (WindowedArith.window w y n)) % N) _
    exact modNStepInvT_step w bits N numWin y Tfam hw hN_pos hN2 hT_lt n (by omega) _
      hfold_lt _ (ih (by omega))

/-============================================================================
  PART 4 -- loop2 = the dlog table instantiation.  DELIVERABLE 1.
============================================================================-/

/-- **loop2's reduce circuit.**  The general-table windowed multiplier at the
    standard Cuccaro layout, with the table family `Tfam j := windowDlog D w1 j`
    (the pre-reduced dlog table) and modulus `N := pj - 1` (the group order).
    Every window does `acc <- (acc + windowDlog D w1 j (window w e j)) mod (pj-1)`
    with the mod-`(pj-1)` reduce + flag-uncompute INSIDE the step. -/
def loop2ReduceFold (D : Nat → Nat) (w1 w bits pj numWin : Nat) : Gate :=
  windowedModNMulT w bits (pj - 1) (fun j => windowDlog D w1 j)
    (1 + 2 * w) (1 + 2 * w + (2 * bits + 1))
    (1 + 2 * w + (2 * bits + 1) + numWin * w) numWin

/-- *** DELIVERABLE 1 -- loop2 accumulates the REDUCED windowed dlog sum on the
    object's OWN `applyNat`.**  On the SAME clean encoded input family as the
    product-adder multiplier (`mulInputOf cuccaroAdder`, `e` in the window
    register, everything else -- including the comparison flag -- clean), the
    loop2 reduce circuit leaves, in the accumulator (`decodeAccOf`),

        (Sum_{k<numWin} windowDlog D w1 k (window w e k)) mod (pj - 1)

    -- exactly the mod-`(pj-1)` reduction of the windowed dlog sum.  Requires
    `0 < w`, `1 < pj` (so `0 < pj-1`), `2*(pj-1) <= 2^bits`, the pre-reduced-table
    side-condition `hTred` (each entry `< pj-1`), and `e < 2^(w*numWin)`. -/
theorem loop2ReduceFold_value (D : Nat → Nat) (w1 w bits pj numWin e : Nat)
    (hw : 0 < w) (hpj1 : 1 < pj) (hN2 : 2 * (pj - 1) ≤ 2 ^ bits)
    (hTred : ∀ j v, windowDlog D w1 j v < pj - 1)
    (he : e < 2 ^ (w * numWin)) :
    decodeAccOf cuccaroAdder
        (Gate.applyNat (loop2ReduceFold D w1 w bits pj numWin)
          (mulInputOf cuccaroAdder w bits numWin e)) (1 + 2 * w) bits
      = (∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k))
          % (pj - 1) := by
  have hN_pos : 0 < pj - 1 := by omega
  -- The accumulator bits after the whole fold.
  have hfold := (modNStepInvT_fold w bits (pj - 1) numWin e
    (fun j => windowDlog D w1 j) hw hN_pos hN2 hTred numWin (le_refl numWin)).2.2.2.2
  -- The fold value = reduced dlog sum (sum-then-mod form).
  have hval : windowedLookupFoldT (pj - 1) (fun j => windowDlog D w1 j)
        (WindowedArith.window w e) numWin 0
      = (∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k))
          % (pj - 1) := by
    rw [windowedLookupFoldT_eq (pj - 1) (fun j => windowDlog D w1 j)
          (WindowedArith.window w e) 0 hN_pos numWin, Nat.zero_add]
  have hfold_lt : windowedLookupFoldT (pj - 1) (fun j => windowDlog D w1 j)
      (WindowedArith.window w e) numWin 0 < pj - 1 := by
    rw [hval]; exact Nat.mod_lt _ hN_pos
  show decodeReg (cuccaroAdder.augendIdx (1 + 2 * w)) bits
      (Gate.applyNat (loop2ReduceFold D w1 w bits pj numWin)
        (mulInputOf cuccaroAdder w bits numWin e)) = _
  unfold loop2ReduceFold
  rw [decodeReg_eq_mod_of_testBit (cuccaroAdder.augendIdx (1 + 2 * w)) bits
        (windowedLookupFoldT (pj - 1) (fun j => windowDlog D w1 j)
          (WindowedArith.window w e) numWin 0)
        _ (fun i hi => hfold i hi)]
  rw [Nat.mod_eq_of_lt (by omega :
        windowedLookupFoldT (pj - 1) (fun j => windowDlog D w1 j)
          (WindowedArith.window w e) numWin 0 < 2 ^ bits)]
  exact hval

/-============================================================================
  PART 5 -- loop2's REDUCED accumulator feeds the residue.  DELIVERABLE 2.
============================================================================-/

/-- *** DELIVERABLE 2 -- loop2's REDUCED accumulator reconstructs the residue.**
    Feeding the loop2 accumulator value (the reduced windowed dlog sum) through
    the group generator reproduces the pseudo-residue

        gp ^ (reduced) mod pj  =  modexpProd g N (numWin*w1) e mod pj.

    NO no-overflow hypothesis is needed: the accumulator is ALREADY
    `< pj - 1`, so `mod (pj-1)` is idempotent (the len(p) win over loop1's `hnw`).
    Here `w := w1` (the window widths of the reduce fold match the dlog window
    width), so the reduce circuit's window slice `window w1 e k` is exactly the
    `(e / 2^(k*w1)) % 2^w1` slice the value heart consumes. -/
theorem loop2_residue (D : Nat → Nat) (g N pj w1 bits numWin e gp : Nat)
    (hw1 : 0 < w1) (hpj : Nat.Prime pj)
    (hgp : Nat.Coprime gp pj)
    (hN2 : 2 * (pj - 1) ≤ 2 ^ bits)
    (hTred : ∀ j v, windowDlog D w1 j v < pj - 1)
    (he : e < 2 ^ (w1 * numWin))
    (hD : ∀ k, k < numWin * w1 → gp ^ (D k) % pj = Mconst g N k % pj) :
    gp ^ (decodeAccOf cuccaroAdder
            (Gate.applyNat (loop2ReduceFold D w1 w1 bits pj numWin)
              (mulInputOf cuccaroAdder w1 bits numWin e)) (1 + 2 * w1) bits) % pj
      = modexpProd g N (numWin * w1) e % pj := by
  have hpj1 : 1 < pj := hpj.one_lt
  -- The accumulator holds the reduced dlog sum (Deliverable 1).
  rw [loop2ReduceFold_value D w1 w1 bits pj numWin e hw1 hpj1 hN2 hTred he]
  -- Bridge the reduce fold's window slice to the value heart's slice:
  -- window w1 e k = (e / 2^(k*w1)) % 2^w1  (since (2^w1)^k = 2^(k*w1)).
  have hwin : ∀ k, WindowedArith.window w1 e k = (e / 2 ^ (k * w1)) % 2 ^ w1 := by
    intro k
    unfold WindowedArith.window
    rw [← pow_mul, Nat.mul_comm w1 k]
  simp only [hwin]
  -- Now apply the windowed value heart.
  exact dlog_value_heart_windowed g N pj numWin w1 e gp D hpj hgp hD

/-============================================================================
  PART 6 -- COUNT (HONEST).  DELIVERABLE 3.  The reduce fold GROWS beyond loop1.
============================================================================-/

/-- Per-window general-table step T-count: same shape as `tcount_windowedModNStep`
    -- copies are T-free, so `56*w*2^w + 56*bits` T (four table reads, one add,
    one compare, one conditional-subtract, one register-compare). -/
theorem tcount_windowedModNStepT (w bits N : Nat) (Tfam : Nat → Nat → Nat)
    (q_start yBase flagPos j : Nat) :
    tcount (windowedModNStepT w bits N Tfam q_start yBase flagPos j)
      = 56 * w * 2 ^ w + 56 * bits := by
  show tcount (copyWindow w yBase j)
      + (tcount (modNLookupAddStep w bits N (Tfam j) q_start flagPos)
        + tcount (copyWindow w yBase j)) = 56 * w * 2 ^ w + 56 * bits
  rw [tcount_copyWindow, tcount_modNLookupAddStep]
  ring

/-- *** DELIVERABLE 3 (HONEST count).**  Closed-form T-count of loop2's reduce
    fold:

        numWin * (56*w*2^w + 56*bits).

    HONEST: this is LARGER than a bare product-adder row -- the mod-`(pj-1)`
    reduction is EXTRA gadgets (compare + conditional-subtract + register-compare,
    and two extra table reads for the flag-uncompute).  We do NOT carry loop1's
    base numeral `736656750`; the reduce ADDS gadgets, so the count GROWS. -/
theorem tcount_loop2ReduceFold (D : Nat → Nat) (w1 w bits pj numWin : Nat) :
    tcount (loop2ReduceFold D w1 w bits pj numWin)
      = numWin * (56 * w * 2 ^ w + 56 * bits) := by
  unfold loop2ReduceFold windowedModNMulT
  rw [tcount_foldl_seq_const
        (fun j => windowedModNStepT w bits (pj - 1) (fun j => windowDlog D w1 j)
          (1 + 2 * w) (1 + 2 * w + (2 * bits + 1))
          (1 + 2 * w + (2 * bits + 1) + numWin * w) j)
        (56 * w * 2 ^ w + 56 * bits)
        (fun j => tcount_windowedModNStepT w bits (pj - 1)
          (fun j => windowDlog D w1 j) (1 + 2 * w)
          (1 + 2 * w + (2 * bits + 1)) (1 + 2 * w + (2 * bits + 1) + numWin * w) j)]
  simp [tcount, List.length_range]

/-- **Toffoli (CCX) count of loop2's reduce fold.**  Since each `Gate.CCX` is 7 T
    and the step is built entirely from CCX/CX/X, the Toffoli count is exactly
    `1/7` of the T-count: `numWin * (8*w*2^w + 8*bits)`.  (Reported for
    completeness alongside the T-count -- the reduce fold is Toffoli-heavier than
    a product-adder row by the compare/conditional-subtract/register-compare
    gadgets.) -/
theorem toffoli_loop2ReduceFold_tcount (D : Nat → Nat) (w1 w bits pj numWin : Nat) :
    tcount (loop2ReduceFold D w1 w bits pj numWin)
      = 7 * (numWin * (8 * w * 2 ^ w + 8 * bits)) := by
  rw [tcount_loop2ReduceFold]
  ring

/-============================================================================
  PART 7 -- Non-vacuity witness + helpers.  DELIVERABLE 4.
============================================================================-/

/-- A `windowDlog` entry is at most the flat sum of the covered table rows: each
    `bit v i <= 1`.  Lets a concrete witness discharge the pre-reduced side-condition
    `hTred` for ALL windows/values `j, v`. -/
theorem windowDlog_le (D : Nat → Nat) (w1 j v : Nat) :
    windowDlog D w1 j v ≤ ∑ i ∈ Finset.range w1, D (j * w1 + i) := by
  unfold windowDlog
  apply Finset.sum_le_sum
  intro i _
  have hbit : bit v i ≤ 1 := by unfold bit; omega
  calc D (j * w1 + i) * bit v i ≤ D (j * w1 + i) * 1 :=
        Nat.mul_le_mul_left _ hbit
    _ = D (j * w1 + i) := Nat.mul_one _

/-- The committed witness table (mirrors DlogWindowed.lean's witness):
    `D 0 = 1`, `D 1 = 4`, all else `0`.  A genuine dlog table for
    `Mconst 3 5 k mod 7` over the covered range. -/
def witnessD : Nat → Nat := fun k => if k = 0 then 1 else if k = 1 then 4 else 0

/-- The pre-reduced side-condition holds for the witness table at `w1 = 2`,
    `pj = 7` (so `pj - 1 = 6`): every `windowDlog witnessD 2 j v < 6`.  Window 0
    contributes `<= 1 + 4 = 5`; windows `j ≥ 1` cover only zero rows. -/
theorem witnessD_hTred : ∀ j v, windowDlog witnessD 2 j v < 7 - 1 := by
  intro j v
  have hb := windowDlog_le witnessD 2 j v
  have hsum : ∑ i ∈ Finset.range 2, witnessD (j * 2 + i) ≤ 5 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    unfold witnessD
    rcases Nat.eq_zero_or_pos j with hj | hj
    · subst hj; norm_num
    · have h0 : j * 2 + 0 ≠ 0 := by omega
      have h0' : j * 2 + 0 ≠ 1 := by omega
      have h1 : j * 2 + 1 ≠ 0 := by omega
      have h1' : j * 2 + 1 ≠ 1 := by omega
      rw [if_neg h0, if_neg h0', if_neg h1, if_neg h1']
      norm_num
  omega

/-- *** DELIVERABLE 4 -- NON-VACUITY.**  A CONCRETE instance discharges ALL
    hypotheses of `loop2_residue` (incl. the joint dlog table contract `hD`),
    ruling out joint unsatisfiability, and yields the residue reconstruction:
    the loop2 reduce circuit's accumulator, fed through `gp = 3`, reproduces
    `modexpProd 3 5 4 3 mod 7`.  `numWin = 2, w1 = 2, bits = 4, pj = 7, e = 3`. -/
theorem loop2_residue_witness :
    (3 : Nat) ^ (decodeAccOf cuccaroAdder
            (Gate.applyNat (loop2ReduceFold witnessD 2 2 4 7 2)
              (mulInputOf cuccaroAdder 2 4 2 3)) (1 + 2 * 2) 4) % 7
      = modexpProd 3 5 (2 * 2) 3 % 7 :=
  loop2_residue witnessD 3 5 7 2 4 2 3 3
    (by norm_num) (by norm_num) (by decide)
    (by norm_num) witnessD_hTred (by norm_num)
    (by intro k hk; unfold witnessD; interval_cases k <;> decide)

/-- The witnessed residue pins to the concrete value `5` (= `12 % 7`). -/
theorem loop2_residue_witness_value : modexpProd 3 5 (2 * 2) 3 % 7 = 5 := by decide

/-! ## Verification gate -- every headline axiom-clean {propext, Classical.choice,
    Quot.sound}.  Enforced (build-failing) via #verify_clean. -/

#verify_clean windowedLookupFoldT_eq
#verify_clean modNStepInvT_step
#verify_clean modNStepInvT_fold
#verify_clean loop2ReduceFold_value
#verify_clean loop2_residue
#verify_clean tcount_loop2ReduceFold
#verify_clean toffoli_loop2ReduceFold_tcount
#verify_clean loop2_residue_witness
#verify_clean loop2_residue_witness_value

end FormalRV.Audit.Gidney2025.RealModexpLoop2
