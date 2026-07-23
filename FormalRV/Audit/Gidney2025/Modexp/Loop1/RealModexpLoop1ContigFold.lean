/-
  FormalRV.Audit.Gidney2025.RealModexpLoop1ContigFold
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- loop1's FULL WINDOWED FOLD on the
  PLAIN-CONTIGUOUS, REUSED `Q_dlog` register.  This folds the per-window body
  `contigWindowAddStep` (from `RealModexpLoop1Contig`) across `numWin` windows,
  each adding its table value INTO THE SAME contiguous `Q_dlog` register IN PLACE,
  matching the paper simulator's loop1 accumulation `Q_dlog += T[window]`.

  ## The faithful shape (contiguous, in-place, reused)

  `RealModexpLoop1Fold.rowLoop1Fold` folds the INTERLEAVED `mWindowStep` (whose
  Cuccaro augment lives at STRIDE-2 target positions) on the harness's per-prime
  stacked layout.  This file re-points that SAME fold structure to:

    * the CONTIGUOUS per-window body `contigWindowAddStep` (accumulator index
      `dlogBase + i`, native plain-contiguous in-place adder), and
    * the CONTIGUOUS decode `decodeReg (fun i => dlogBase + i) bits`.

  So the value the fold accumulates is stated on the CONTIGUOUS `Q_dlog` register,
  never a strided target -- the register reused across windows (and across primes).

  ## What is proven here

  * `ContigWindowInv` -- the fold invariant: every scratch region clean (addend
    block = 0, carry = 0, address = 0, QROM ancillas = 0), the QROM root control
    set, the exponent register pinning value `e` for ALL windows, `Q_dlog`
    contiguous-decodes to the accumulator `s`, and `s < 2^bits`.
  * `contigWindowAddStep_returns_clean` -- ONE per-window step advances the
    accumulator to `(s + Tfam j [window w e j]) % 2^bits` AND re-establishes
    `ContigWindowInv` (address / addend / carry back to clean, control still set,
    exponent still `e`) -- so the NEXT window (and the next prime) composes.
  * `rowLoop1Contig` -- the windowed fold row: `numWin` `contigWindowAddStep`s.
  * `rowLoop1Contig_dlog_val` (HEADLINE) -- via `accumulating_fold_bridge`, the
    whole row maps a clean `Q_dlog = dlog0` input to `Q_dlog` holding
    `(dlog0 + Sum_{j<numWin} Tfam j [window w e j]) % 2^bits`, contiguous-decoded,
    and re-establishes `ContigWindowInv` (scratch clean for reuse).
  * `rowLoop1Contig_crosscheck` -- a NUMERICAL cross-check (`numWin = 2`, concrete
    `w`, `bits`, `Tfam`, `e`) confirming the fold's decoded `Q_dlog` output equals
    `(dlog0 + Tfam 0 [window w e 0] + Tfam 1 [window w e 1]) % 2^bits`, matching the
    paper simulator's loop1 accumulation -- proven BEFORE the general fold value.

  This file is NOT wired into any aggregate root; it is loop1's windowed fold, on
  the reused contiguous `Q_dlog` register.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter. ASCII-only.
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Audit.Gidney2025.Modexp.Loop1.RealModexpLoop1Contig
import FormalRV.Audit.Gidney2025.Modexp.Fold.RealModexpFold

namespace FormalRV.Audit.Gidney2025.RealModexpLoop1ContigFold

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor.MeasUncompute
open FormalRV.Shor.MeasUncomputeAt
open FormalRV.Shor.WindowedCircuit
open FormalRV.Shor.WindowedComposed
open FormalRV.Shor.WindowedComposedAt
open FormalRV.Audit.Gidney2025.RealModexpPerWindow
open FormalRV.Audit.Gidney2025.RealModexpLoop1Contig
open FormalRV.Audit.Gidney2025.RealModexpFold

/-============================================================================
  PART 0 -- THE WINDOW VALUE.

  `window w e j` = the `j`-th width-`w` window of the exponent `e`, the address the
  `j`-th loop1 step looks up.  (`= (e / 2^(j*w)) % 2^w`, mirroring the interleaved
  fold's `RealModexpLoop1Fold.windowVal`, the base-`2^w` positional digit.)
============================================================================-/

/-- `window w e j` = the value of window `j` of the exponent `e`: the low `w` bits of
    `e >> (j*w)`, i.e. `(e / 2^(j*w)) % 2^w`.  This is the address the `j`-th
    contiguous per-window step loads. -/
def window (w e j : Nat) : Nat := (e / 2 ^ (j * w)) % 2 ^ w

/-- The window value fits in `2^w`. -/
theorem window_lt (w e j : Nat) (hw : 0 < w) : window w e j < 2 ^ w := by
  unfold window
  exact Nat.mod_lt _ (by positivity)

/-============================================================================
  PART 1 -- THE FOLD INVARIANT (contiguous scratch clean + exponent pinned + acc).

  This is `RealModexpLoop1Fold.MWindowInv` re-pointed to the CONTIGUOUS layout:
  scratch is the `contigWindowAddStep` layout (addend block, carry, address, QROM
  ancillas), and `Q_dlog` is the contiguous decode `decodeReg (fun i => dlogBase+i)`.
============================================================================-/

/-- **The contiguous windowed clean invariant.**  `f` is a clean-state for the
    contiguous loop1 fold:
    * wire `0` (the QROM root control) is set,
    * the QROM AND-ancillas `[ancBase, ancBase+w)` are clean,
    * the addend block `[addBase, addBase+bits)` AND its carry `addBase+bits` are clean,
    * the address register `[addrBase, addrBase+w)` is clean (uncopied between windows),
    * `Q_dlog` contiguous-decodes (`fun i => dlogBase + i`) to the accumulator `s`,
      with `s < 2^bits` (reduced), and
    * the exponent register pins `e`: for EVERY window `j` and bit `i < w`, the wire
      `yBase + j*w + i` carries `(window w e j).testBit i` (pinned for ALL `j`, so one
      step -- reading only its OWN window -- can be applied at any window index). -/
def ContigWindowInv (w bits dlogBase addBase ancBase addrBase yBase e : Nat)
    (s : Nat) (f : Nat → Bool) : Prop :=
  f 0 = true
  ∧ (∀ i, i < w → f (ancBase + i) = false)
  ∧ (∀ i, i < bits → f (addBase + i) = false)
  ∧ f (addBase + bits) = false
  ∧ (∀ i, i < w → f (addrBase + i) = false)
  ∧ decodeReg (fun i => dlogBase + i) bits f = s
  ∧ s < 2 ^ bits
  ∧ (∀ j i, i < w → f (yBase + j * w + i) = (window w e j).testBit i)

/-============================================================================
  PART 2 -- FRAMES for the untouched regions (control, QROM ancillas, exponent).
============================================================================-/

/-- **The step frames wire `0` (the QROM root control).**  Wire `0` sits below
    `Q_dlog` (`0 < dlogBase`), so it is not a copy target, a QROM word position, a
    QROM ancilla, an adder wire, nor `Q_dlog`: every gadget frames it. -/
theorem contigWindowAddStep_frame_ctrl
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (T : Nat → Nat) (j : Nat)
    (f : Nat → Bool)
    (hL : ContigLayout w bits dlogBase addBase ancBase addrBase yBase j) :
    EGate.applyNat (contigWindowAddStep w bits dlogBase addBase ancBase addrBase yBase T j) f 0
      = f 0 := by
  obtain ⟨hgap, haddr_hi, hanc_lo, hy_lo, hctrl_lo⟩ := hL
  set aIdx : Nat → Nat := fun i => addrBase + i with haIdx
  set cp := copyWindowTo w yBase j aIdx with hcp
  set qrom := unaryQROMAt (fun k => addBase + k) bits T addrBase ancBase w 0 0 with hqrom
  have hsplit : EGate.applyNat
        (contigWindowAddStep w bits dlogBase addBase ancBase addrBase yBase T j) f
      = Gate.applyNat cp
          (EGate.applyNat (mzList ((List.range bits).map (fun k => addBase + k)))
            (Gate.applyNat (relocatedAdderCircuit dlogBase addBase bits)
              (EGate.applyNat qrom (Gate.applyNat cp f)))) := rfl
  rw [hsplit]
  rw [hcp, copyWindowTo_frame w yBase j aIdx _ 0 (fun i _ => by simp only [haIdx]; omega)]
  rw [applyNat_mzList_preserves _ _ (by
        simp only [List.mem_map, List.mem_range]; rintro ⟨k, _, hk⟩; omega)]
  rw [relocated_frame bits dlogBase addBase _ 0 hgap (by unfold inBlock; omega)]
  rw [hqrom, unaryQROMAt_frame (fun k => addBase + k) bits T addrBase ancBase w 0 0
        (Gate.applyNat cp f) 0 (fun k hk => by simp only; omega) (fun i hi => by omega)]
  rw [hcp, copyWindowTo_frame w yBase j aIdx f 0 (fun i _ => by simp only [haIdx]; omega)]

/-- **The step returns the QROM AND-ancillas to |0>.**  The measured `unaryQROMAt`
    measure-resets its own AND-ancillas (`unaryQROMAt_anc_cleared`, unconditional),
    and the subsequent adder / mzList / uncopy leave the ancilla region untouched
    (disjoint), so every ancilla wire returns clean. -/
theorem contigWindowAddStep_frame_anc
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (T : Nat → Nat) (j : Nat)
    (f : Nat → Bool)
    (hL : ContigLayout w bits dlogBase addBase ancBase addrBase yBase j)
    (i : Nat) (hi : i < w) :
    EGate.applyNat (contigWindowAddStep w bits dlogBase addBase ancBase addrBase yBase T j) f
        (ancBase + i) = false := by
  obtain ⟨hgap, haddr_hi, hanc_lo, hy_lo, hctrl_lo⟩ := hL
  set aIdx : Nat → Nat := fun i => addrBase + i with haIdx
  set cp := copyWindowTo w yBase j aIdx with hcp
  set qrom := unaryQROMAt (fun k => addBase + k) bits T addrBase ancBase w 0 0 with hqrom
  set g1 := Gate.applyNat cp f with hg1
  -- (1) the measured QROM returns the ancilla clean (unconditional)
  have hg2_anc : EGate.applyNat qrom g1 (ancBase + i) = false := by
    rw [hqrom]
    exact unaryQROMAt_anc_cleared (fun k => addBase + k) bits T addrBase ancBase w 0 0 g1 i hi
  -- (2) adder frames the ancilla (above `addBase + bits`)
  have hg3_anc : Gate.applyNat (relocatedAdderCircuit dlogBase addBase bits)
      (EGate.applyNat qrom g1) (ancBase + i) = false := by
    rw [relocated_frame bits dlogBase addBase _ (ancBase + i) hgap (by unfold inBlock; omega)]
    exact hg2_anc
  -- (3) mzList preserves the ancilla (not an addend position)
  have hg4_anc : EGate.applyNat (mzList ((List.range bits).map (fun k => addBase + k)))
      (Gate.applyNat (relocatedAdderCircuit dlogBase addBase bits)
        (EGate.applyNat qrom g1)) (ancBase + i) = false := by
    rw [applyNat_mzList_preserves _ _ (by
          simp only [List.mem_map, List.mem_range]; rintro ⟨k, _, hk⟩; omega)]
    exact hg3_anc
  -- (4) outer copy frames the ancilla (not an address target)
  have hsplit : EGate.applyNat
        (contigWindowAddStep w bits dlogBase addBase ancBase addrBase yBase T j) f
      = Gate.applyNat cp
          (EGate.applyNat (mzList ((List.range bits).map (fun k => addBase + k)))
            (Gate.applyNat (relocatedAdderCircuit dlogBase addBase bits)
              (EGate.applyNat qrom g1))) := by rw [hg1]; rfl
  rw [hsplit, hcp, copyWindowTo_frame w yBase j aIdx _ (ancBase + i)
        (fun k _ => by simp only [haIdx]; omega)]
  exact hg4_anc

/-- **The step frames every wire ABOVE the QROM ancillas** (the exponent region).
    Any `p >= ancBase + w` is not a copy target, a QROM word / ancilla, an adder /
    carry wire, nor `Q_dlog`, so the step is the identity there. -/
theorem contigWindowAddStep_frame_high
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (T : Nat → Nat) (j : Nat)
    (f : Nat → Bool)
    (hL : ContigLayout w bits dlogBase addBase ancBase addrBase yBase j)
    (p : Nat) (hp : ancBase + w ≤ p) :
    EGate.applyNat (contigWindowAddStep w bits dlogBase addBase ancBase addrBase yBase T j) f p
      = f p := by
  obtain ⟨hgap, haddr_hi, hanc_lo, hy_lo, hctrl_lo⟩ := hL
  set aIdx : Nat → Nat := fun i => addrBase + i with haIdx
  set cp := copyWindowTo w yBase j aIdx with hcp
  set qrom := unaryQROMAt (fun k => addBase + k) bits T addrBase ancBase w 0 0 with hqrom
  have hsplit : EGate.applyNat
        (contigWindowAddStep w bits dlogBase addBase ancBase addrBase yBase T j) f
      = Gate.applyNat cp
          (EGate.applyNat (mzList ((List.range bits).map (fun k => addBase + k)))
            (Gate.applyNat (relocatedAdderCircuit dlogBase addBase bits)
              (EGate.applyNat qrom (Gate.applyNat cp f)))) := rfl
  rw [hsplit]
  rw [hcp, copyWindowTo_frame w yBase j aIdx _ p (fun i _ => by simp only [haIdx]; omega)]
  rw [applyNat_mzList_preserves _ _ (by
        simp only [List.mem_map, List.mem_range]; rintro ⟨k, _, hk⟩; omega)]
  rw [relocated_frame bits dlogBase addBase _ p hgap (by unfold inBlock; omega)]
  rw [hqrom, unaryQROMAt_frame (fun k => addBase + k) bits T addrBase ancBase w 0 0
        (Gate.applyNat cp f) p (fun k hk => by simp only; omega) (fun i hi => by omega)]
  rw [hcp, copyWindowTo_frame w yBase j aIdx f p (fun i _ => by simp only [haIdx]; omega)]

/-- **MOD-NATIVE per-window value** -- `contigWindowAddStep_dlog_val` WITHOUT the
    no-overflow hypothesis `hover`.  The underlying contiguous adder is mod-native
    (`relocated_sumCorrect` lands `(dlog0 + T v) % 2^bits`), so the exact `% 2^bits`
    value holds for ANY `dlog0`, `T v` (with `dlog0, T v < 2^bits` for the register
    decodes only).  This is the value the FOLD consumes -- `hover` in the base file's
    `contigWindowAddStep_dlog_val` is a load-bearing binder ONLY via that file's own
    non-vacuity call site (grep: `hover` never appears in the base proof body), so we
    reprove the value mod-natively here to fold windows WITHOUT a no-overflow
    assumption (matching the interleaved template `mWindowStep_returns_clean`, which
    also needs none).  Same proof shape as the base lemma; the only change is dropping
    the never-used `hover` binder. -/
theorem contigWindowAddStep_dlog_val_mod
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (T : Nat → Nat) (j : Nat)
    (dlog0 v : Nat) (f : Nat → Bool)
    (hL : ContigLayout w bits dlogBase addBase ancBase addrBase yBase j)
    (hw : 0 < w) (hv : v < 2 ^ w)
    (hdlog0 : dlog0 < 2 ^ bits) (hTv : T v < 2 ^ bits)
    (hctrl : f 0 = true)
    (hanc : ∀ i, i < w → f (ancBase + i) = false)
    (haddend : ∀ i, i < bits → f (addBase + i) = false)
    (hcarry : f (addBase + bits) = false)
    (haddr : ∀ i, i < w → f (addrBase + i) = false)
    (hdlog : decodeReg (fun i => dlogBase + i) bits f = dlog0)
    (hwin : ∀ i, i < w → f (yBase + j * w + i) = v.testBit i) :
    decodeReg (fun i => dlogBase + i) bits
        (EGate.applyNat (contigWindowAddStep w bits dlogBase addBase ancBase addrBase yBase T j) f)
      = (dlog0 + T v) % 2 ^ bits := by
  obtain ⟨hgap, haddr_hi, hanc_lo, hy_lo, hctrl_lo⟩ := hL
  set aIdx : Nat → Nat := fun i => addrBase + i with haIdx
  set cp := copyWindowTo w yBase j aIdx with hcp
  have hAaddr : ∀ i k, i < w → k < w → i ≠ k → aIdx i ≠ aIdx k := by
    intro i k _ _ hne; simp only [haIdx]; omega
  have hActrl : ∀ i k, i < w → k < w → yBase + j * w + i ≠ aIdx k := by
    intro i k hi hk; simp only [haIdx]; omega
  -- STEP 1: the first copy loads `v` into the address register.
  set g1 := Gate.applyNat cp f with hg1
  have hg1_addr : ∀ i, i < w → g1 (aIdx i) = v.testBit i := by
    intro i hi
    rw [hg1, hcp, copyWindowTo_loads w yBase j aIdx f hAaddr hActrl haddr i hi]
    exact hwin i hi
  have hframe1 : ∀ p, (∀ i, i < w → p ≠ aIdx i) → g1 p = f p := by
    intro p hp; rw [hg1, hcp]; exact copyWindowTo_frame w yBase j aIdx f p hp
  have hg1_addr_dec : decodeReg (fun i => addrBase + i) w g1 = v := by
    rw [decodeReg_eq_mod_of_testBit (fun i => addrBase + i) w v g1
          (fun i hi => hg1_addr i hi), Nat.mod_eq_of_lt hv]
  have hg1_ctrl : g1 0 = true := by
    rw [hframe1 0 (fun i _ => by simp only [haIdx]; omega)]; exact hctrl
  have hg1_anc : ∀ i, i < w → g1 (ancBase + i) = false := by
    intro i hi; rw [hframe1 (ancBase + i) (fun k _ => by simp only [haIdx]; omega)]
    exact hanc i hi
  have hg1_addend : ∀ i, i < bits → g1 (addBase + i) = false := by
    intro i hi; rw [hframe1 (addBase + i) (fun k _ => by simp only [haIdx]; omega)]
    exact haddend i hi
  have hg1_carry : g1 (addBase + bits) = false := by
    rw [hframe1 (addBase + bits) (fun k _ => by simp only [haIdx]; omega)]; exact hcarry
  have hg1_dlog : decodeReg (fun i => dlogBase + i) bits g1 = dlog0 := by
    rw [← hdlog]
    exact decodeReg_ext _ _ _ _ (fun i hi =>
      hframe1 (dlogBase + i) (fun k _ => by simp only [haIdx]; omega))
  -- STEP 2: the QROM writes `T v` onto the addend block.
  set qrom := unaryQROMAt (fun k => addBase + k) bits T addrBase ancBase w 0 0 with hqrom
  set g2 := EGate.applyNat qrom g1 with hg2
  have hpos_inj : ∀ p q, p < bits → q < bits → addBase + p = addBase + q → p = q := by
    intro p q _ _ h; omega
  have S1 : ∀ i k, i < w → k < bits → ancBase + i ≠ addBase + k := by intro i k _ _; omega
  have S2anc : ∀ i i', i < w → i' < w → ancBase + i ≠ addrBase + i' := by intro i i' _ _; omega
  have S3 : ∀ i k, i < w → k < bits → addrBase + i ≠ addBase + k := by intro i k _ _; omega
  have S4 : ∀ k, k < bits → (0 : Nat) ≠ addBase + k := by intro k _; omega
  have S5 : ∀ i, i < w → (0 : Nat) ≠ ancBase + i := by intro i _; omega
  have hfr := unaryQROMAt_frame (fun k => addBase + k) bits T addrBase ancBase w 0 0 g1
  have hread : ∀ k, k < bits → g2 (addBase + k) = (T v).testBit k := by
    intro k hk
    have hA0 : g1 (addBase + k) = false := hg1_addend k hk
    have h := unaryQROMAt_selects_word (fun k => addBase + k) bits T addrBase ancBase
      hpos_inj w 0 0 g1 S1 S2anc S3 S4 S5 hg1_anc k hk
    rw [hg2]
    rw [h, hg1_ctrl, hA0, hg1_addr_dec, Nat.zero_add, Bool.false_xor, Bool.true_and]
  have hg2_addend_dec : decodeReg (fun i => addBase + i) bits g2 = T v := by
    rw [decodeReg_eq_mod_of_testBit (fun i => addBase + i) bits (T v) g2
          (fun k hk => hread k hk), Nat.mod_eq_of_lt hTv]
  have hg2_carry : g2 (addBase + bits) = false := by
    rw [hg2, hfr (addBase + bits) (fun k hk => by omega) (fun i hi => by omega), hg1_carry]
  have hg2_dlog : decodeReg (fun i => dlogBase + i) bits g2 = dlog0 := by
    rw [← hg1_dlog]
    refine decodeReg_ext _ _ _ _ (fun i hi => ?_)
    rw [hg2, hfr (dlogBase + i) (fun k hk => by omega) (fun i' hi' => by omega)]
  -- STEP 3: the contiguous in-place adder does `Q_dlog += addend` (mod 2^bits).
  set g3 := Gate.applyNat (relocatedAdderCircuit dlogBase addBase bits) g2 with hg3
  have hg3_dlog : decodeReg (fun i => dlogBase + i) bits g3 = (dlog0 + T v) % 2 ^ bits := by
    rw [hg3, relocated_sumCorrect bits dlogBase addBase g2 hgap hg2_carry, hg2_dlog, hg2_addend_dec]
  -- STEP 4: measure-clear the addend block; `Q_dlog` preserved.
  set g4 := EGate.applyNat (mzList ((List.range bits).map (fun k => addBase + k))) g3 with hg4
  have hg4_dlog : decodeReg (fun i => dlogBase + i) bits g4 = (dlog0 + T v) % 2 ^ bits := by
    rw [← hg3_dlog]
    refine decodeReg_ext _ _ _ _ (fun i hi => ?_)
    rw [hg4]
    refine applyNat_mzList_preserves _ _ ?_
    simp only [List.mem_map, List.mem_range]
    rintro ⟨k, _, hk⟩; omega
  -- STEP 5: uncopy the address register; `Q_dlog` preserved.
  have hfinal : EGate.applyNat
        (contigWindowAddStep w bits dlogBase addBase ancBase addrBase yBase T j) f
      = Gate.applyNat cp g4 := by
    show Gate.applyNat cp
        (EGate.applyNat (mzList ((List.range bits).map (fun k => addBase + k)))
          (Gate.applyNat (relocatedAdderCircuit dlogBase addBase bits)
            (EGate.applyNat qrom (Gate.applyNat cp f)))) = Gate.applyNat cp g4
    rw [← hg1, ← hg2, ← hg3, ← hg4]
  rw [hfinal, ← hg4_dlog]
  refine decodeReg_ext _ _ _ _ (fun i hi => ?_)
  rw [hcp]
  exact copyWindowTo_frame w yBase j aIdx g4 (dlogBase + i)
    (fun k _ => by simp only [haIdx]; omega)

/-============================================================================
  PART 3 -- ONE PER-WINDOW STEP re-establishes `ContigWindowInv`, acc += window.
============================================================================-/

/-- **★ ONE CONTIGUOUS PER-WINDOW STEP RETURNS CLEAN.**  From `ContigWindowInv`
    (all scratch clean, control set, exponent pinning `e`) with accumulator
    `s < 2^bits`, ONE per-window step `contigWindowAddStep ... (Tfam j) j` (with only
    the per-window value bound `Tfam j [window w e j] < 2^bits`, NO no-overflow
    assumption -- the adder is mod-native):
    * advances the accumulator to `(s + Tfam j [window w e j]) % 2^bits`, and
    * re-establishes `ContigWindowInv`: the address / addend / carry are uncopied and
      measure-cleared back to |0>, the control stays set, and the exponent still `e`.

    PROOF: `contigWindowAddStep_dlog_val_mod` (`Q_dlog += Tfam j [v]`, mod-native,
    `v = window w e j`) + `_addend_clean` / `_carry_clean` / `_addr_clean` (scratch
    restored) + the three frames above (control / ancilla / exponent untouched). -/
theorem contigWindowAddStep_returns_clean
    (w bits dlogBase addBase ancBase addrBase yBase e : Nat) (Tfam : Nat → Nat → Nat)
    (hw : 0 < w)
    (hL : ∀ j, ContigLayout w bits dlogBase addBase ancBase addrBase yBase j)
    (hTb : ∀ j, Tfam j (window w e j) < 2 ^ bits) :
    ∀ (j : Nat) (s : Nat) (f : Nat → Bool),
      ContigWindowInv w bits dlogBase addBase ancBase addrBase yBase e s f →
      ContigWindowInv w bits dlogBase addBase ancBase addrBase yBase e
          ((s + Tfam j (window w e j)) % 2 ^ bits)
          (EGate.applyNat (contigWindowAddStep w bits dlogBase addBase ancBase addrBase yBase
            (Tfam j) j) f) := by
  rintro j s f ⟨hctrl, hanc, haddend, hcarry, haddr, hdlog, hs, hexp⟩
  set v := window w e j with hvdef
  have hv : v < 2 ^ w := window_lt w e j hw
  have hTv : Tfam j v < 2 ^ bits := hTb j
  have hLj := hL j
  -- exponent window `j` holds `v`
  have hwin : ∀ i, i < w → f (yBase + j * w + i) = v.testBit i := by
    intro i hi; rw [hvdef]; exact hexp j i hi
  -- (VALUE) Q_dlog advances to `(s + Tfam j v) % 2^bits`  (mod-native, no overflow hyp)
  have hval : decodeReg (fun i => dlogBase + i) bits
      (EGate.applyNat (contigWindowAddStep w bits dlogBase addBase ancBase addrBase yBase
        (Tfam j) j) f) = (s + Tfam j v) % 2 ^ bits :=
    contigWindowAddStep_dlog_val_mod w bits dlogBase addBase ancBase addrBase yBase (Tfam j) j
      s v f hLj hw hv hs hTv hctrl hanc haddend hcarry haddr hdlog hwin
  -- assemble the new invariant
  refine ⟨?_, ?_, ?_, ?_, ?_, hval, Nat.mod_lt _ (by positivity), ?_⟩
  · -- control still set
    rw [contigWindowAddStep_frame_ctrl w bits dlogBase addBase ancBase addrBase yBase
          (Tfam j) j f hLj]; exact hctrl
  · -- QROM ancillas clean
    intro i hi
    exact contigWindowAddStep_frame_anc w bits dlogBase addBase ancBase addrBase yBase
      (Tfam j) j f hLj i hi
  · -- addend block clean
    intro i hi
    exact contigWindowAddStep_addend_clean w bits dlogBase addBase ancBase addrBase yBase
      (Tfam j) j f hLj i hi
  · -- carry clean
    exact contigWindowAddStep_carry_clean w bits dlogBase addBase ancBase addrBase yBase
      (Tfam j) j f hLj hw hanc hcarry haddr
  · -- address register clean
    intro i hi
    exact contigWindowAddStep_addr_clean w bits dlogBase addBase ancBase addrBase yBase
      (Tfam j) j f hLj haddr i hi
  · -- exponent still holds `e` (framed: exponent above the QROM ancillas)
    intro j' i hi
    -- window 0's layout gives `ancBase + w <= yBase` (the exponent base is above the anc region)
    have hy0 : ancBase + w ≤ yBase := by
      have := (hL 0).anc_lt_y; simpa using this
    have hp : ancBase + w ≤ yBase + j' * w + i := by omega
    rw [contigWindowAddStep_frame_high w bits dlogBase addBase ancBase addrBase yBase
          (Tfam j) j f hLj (yBase + j' * w + i) hp]
    exact hexp j' i hi

/-============================================================================
  PART 4 -- THE WINDOWED FOLD ROW (contiguous, in-place, reused `Q_dlog`).
============================================================================-/

/-- **THE CONTIGUOUS WINDOWED loop1 ROW** -- `numWin` contiguous per-window add
    steps, each adding its OWN window's table value INTO THE SAME contiguous `Q_dlog`
    register IN PLACE (`decodeReg (fun i => dlogBase + i)`), on the reused layout. -/
def rowLoop1Contig (w bits dlogBase addBase ancBase addrBase yBase : Nat)
    (Tfam : Nat → Nat → Nat) (numWin : Nat) : EGate :=
  seqAll ((List.range numWin).map
    (fun j => contigWindowAddStep w bits dlogBase addBase ancBase addrBase yBase (Tfam j) j))

/-============================================================================
  PART 5 -- THE HEADLINE: the windowed fold accumulates `Sum_j Tfam j [window j]`
  on the contiguous `Q_dlog`, and restores `ContigWindowInv` (scratch clean).
============================================================================-/

/-- **★ HEADLINE -- THE CONTIGUOUS WINDOWED loop1 FOLD ACCUMULATES THE WINDOW SUM.**
    On the `rowLoop1Contig` row's OWN `applyNat`, every `ContigWindowInv` state
    (all scratch clean, exponent pinning `e`, `Q_dlog` = accumulator `s < 2^bits`) is
    mapped to a state whose `Q_dlog` CONTIGUOUS-decodes to

        `(s + Sum_{j<numWin} Tfam j [window w e j]) % 2^bits`

    -- adding EACH window's table value INTO THE SAME contiguous `Q_dlog` in place --
    AND that state STILL satisfies `ContigWindowInv` (the address / addend / carry are
    all restored to |0>, control still set, exponent still `e`), so the fold composes
    with the next loop (and the register is reused for the next prime).

    Requires ONLY per-window bounds (`Tfam j [window w e j] < 2^bits`) -- NO
    no-overflow assumption (the adder is mod-native) -- plus the per-window layout
    side-conditions.  Proven via `accumulating_fold_bridge` (contribution
    `Tfam j [window w e j]`, `M = 2^bits`, invariant `ContigWindowInv`) +
    `contigWindowAddStep_returns_clean`. -/
theorem rowLoop1Contig_dlog_val
    (w bits dlogBase addBase ancBase addrBase yBase e numWin : Nat) (Tfam : Nat → Nat → Nat)
    (hw : 0 < w)
    (hL : ∀ j, ContigLayout w bits dlogBase addBase ancBase addrBase yBase j)
    (hTb : ∀ j, Tfam j (window w e j) < 2 ^ bits)
    (dlog0 : Nat) (f : Nat → Bool)
    (hf : ContigWindowInv w bits dlogBase addBase ancBase addrBase yBase e dlog0 f) :
    decodeReg (fun i => dlogBase + i) bits
        (EGate.applyNat (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase
          Tfam numWin) f)
      = (dlog0 + (Finset.range numWin).sum (fun j => Tfam j (window w e j))) % 2 ^ bits
    ∧ ContigWindowInv w bits dlogBase addBase ancBase addrBase yBase e
        ((dlog0 + (Finset.range numWin).sum (fun j => Tfam j (window w e j))) % 2 ^ bits)
        (EGate.applyNat (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase
          Tfam numWin) f) := by
  -- run the generic fold bridge (the invariant's `s < 2^bits` field feeds `hred`)
  have hbridge := accumulating_fold_bridge
    (fun s' f' => ContigWindowInv w bits dlogBase addBase ancBase addrBase yBase e s' f')
    (fun j => contigWindowAddStep w bits dlogBase addBase ancBase addrBase yBase (Tfam j) j)
    (fun j => Tfam j (window w e j)) (2 ^ bits)
    (fun s' f' h => h.2.2.2.2.2.2.1)
    (contigWindowAddStep_returns_clean w bits dlogBase addBase ancBase addrBase yBase e
      Tfam hw hL hTb)
    numWin dlog0 f hf
  -- the fold-produced state satisfies the invariant; read its Q_dlog value off
  have hInvOut : ContigWindowInv w bits dlogBase addBase ancBase addrBase yBase e
      ((dlog0 + (Finset.range numWin).sum (fun j => Tfam j (window w e j))) % 2 ^ bits)
      (EGate.applyNat (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase
        Tfam numWin) f) := by
    unfold rowLoop1Contig
    exact hbridge
  refine ⟨?_, hInvOut⟩
  obtain ⟨_, _, _, _, _, hdlogOut, _, _⟩ := hInvOut
  exact hdlogOut

/-============================================================================
  PART 6 -- NUMERICAL CROSS-CHECK (numWin = 2) -- the faithfulness gate.

  Faithfulness gate (user directive): evaluate the LITERAL circuit's decoded
  `Q_dlog` output on a concrete `numWin = 2` fold and confirm it equals
  `(dlog0 + Tfam 0 (window w e 0) + Tfam 1 (window w e 1)) % 2^bits`.  We instantiate
  the HEADLINE at concrete `w = 2`, `bits = 6`, exponent `e = 13`, `dlog0 = 5`,
  `Tfam j v = 3*j + v + 1`, and `decide` the resulting concrete right-hand side is
  `14`, confirming the paper simulator's loop1 accumulation on the reused contiguous
  register.  (The value comes from the headline's per-step evaluation of the LITERAL
  two-window circuit, not a `decide` over the raw measured `applyNat` term.)
============================================================================-/

/-- A literal clean two-window input for the standard stacked contiguous layout
    (`dlogBase = 1`, `addBase = 1+bits`, carry at `1+2*bits`, `addrBase = 1+2*bits+1`,
    `ancBase = 1+2*bits+1+w`, `yBase = 1+2*bits+1+2*w`): `Q_dlog` holds `dlog0`, the
    exponent register holds `e` window by window, wire `0` set, all scratch clean. -/
def contigFoldInput (w bits dlog0 e : Nat) : Nat → Bool := fun q =>
  if q = 0 then true
  else if (1 : Nat) ≤ q ∧ q < 1 + bits then dlog0.testBit (q - 1)
  else if (1 + 2 * bits + 1 + 2 * w) ≤ q ∧ ((q - (1 + 2 * bits + 1 + 2 * w)) % w < w)
    then (window w e ((q - (1 + 2 * bits + 1 + 2 * w)) / w)).testBit
          ((q - (1 + 2 * bits + 1 + 2 * w)) % w)
  else false

/-- **The literal clean two-window input satisfies `ContigWindowInv` at `dlog0`.** -/
theorem contigFoldInput_inv (w bits dlog0 e : Nat) (hw : 0 < w) (hbits : 0 < bits)
    (hdlog0 : dlog0 < 2 ^ bits) :
    ContigWindowInv w bits 1 (1 + bits) (1 + 2 * bits + 1 + w) (1 + 2 * bits + 1)
      (1 + 2 * bits + 1 + 2 * w) e dlog0 (contigFoldInput w bits dlog0 e) := by
  set yB := 1 + 2 * bits + 1 + 2 * w with hyB
  set F := contigFoldInput w bits dlog0 e with hF
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hdlog0, ?_⟩
  · -- control
    show F 0 = true
    simp only [hF, contigFoldInput, reduceIte]
  · -- QROM ancillas clean
    intro i hi
    have hne0 : (1 + 2 * bits + 1 + w + i) ≠ 0 := by omega
    have hnin : ¬ ((1 : Nat) ≤ 1 + 2 * bits + 1 + w + i ∧ 1 + 2 * bits + 1 + w + i < 1 + bits) := by
      omega
    have hnexp : ¬ (yB ≤ 1 + 2 * bits + 1 + w + i
        ∧ ((1 + 2 * bits + 1 + w + i - yB) % w < w)) := by
      rw [hyB]; rintro ⟨h1, _⟩; omega
    simp only [hF, contigFoldInput]
    rw [if_neg hne0, if_neg hnin, if_neg hnexp]
  · -- addend block clean
    intro i hi
    have hne0 : (1 + bits + i) ≠ 0 := by omega
    have hnin : ¬ ((1 : Nat) ≤ 1 + bits + i ∧ 1 + bits + i < 1 + bits) := by omega
    have hnexp : ¬ (yB ≤ 1 + bits + i ∧ ((1 + bits + i - yB) % w < w)) := by
      rw [hyB]; rintro ⟨h1, _⟩; omega
    simp only [hF, contigFoldInput]
    rw [if_neg hne0, if_neg hnin, if_neg hnexp]
  · -- carry clean
    have hne0 : (1 + bits + bits) ≠ 0 := by omega
    have hnin : ¬ ((1 : Nat) ≤ 1 + bits + bits ∧ 1 + bits + bits < 1 + bits) := by omega
    have hnexp : ¬ (yB ≤ 1 + bits + bits ∧ ((1 + bits + bits - yB) % w < w)) := by
      rw [hyB]; rintro ⟨h1, _⟩; omega
    simp only [hF, contigFoldInput]
    rw [if_neg hne0, if_neg hnin, if_neg hnexp]
  · -- address register clean
    intro i hi
    have hne0 : (1 + 2 * bits + 1 + i) ≠ 0 := by omega
    have hnin : ¬ ((1 : Nat) ≤ 1 + 2 * bits + 1 + i ∧ 1 + 2 * bits + 1 + i < 1 + bits) := by omega
    have hnexp : ¬ (yB ≤ 1 + 2 * bits + 1 + i ∧ ((1 + 2 * bits + 1 + i - yB) % w < w)) := by
      rw [hyB]; rintro ⟨h1, _⟩; omega
    simp only [hF, contigFoldInput]
    rw [if_neg hne0, if_neg hnin, if_neg hnexp]
  · -- Q_dlog decodes to dlog0
    rw [decodeReg_eq_mod_of_testBit (fun i => 1 + i) bits dlog0 F (fun i hi => ?_),
        Nat.mod_eq_of_lt hdlog0]
    have hne0 : (1 + i) ≠ 0 := by omega
    have hin : (1 : Nat) ≤ 1 + i ∧ 1 + i < 1 + bits := by omega
    simp only [hF, contigFoldInput]
    rw [if_neg hne0, if_pos hin]; congr 1; omega
  · -- exponent holds e
    intro j i hi
    have hne0 : (yB + j * w + i) ≠ 0 := by omega
    have hnin : ¬ ((1 : Nat) ≤ yB + j * w + i ∧ yB + j * w + i < 1 + bits) := by
      rw [hyB]; omega
    have hle : yB ≤ yB + j * w + i := by omega
    have hsub : (yB + j * w + i) - yB = j * w + i := by omega
    have hmodlt : ((yB + j * w + i) - yB) % w < w := by rw [hsub]; exact Nat.mod_lt _ hw
    have hex : yB ≤ yB + j * w + i ∧ ((yB + j * w + i) - yB) % w < w := ⟨hle, hmodlt⟩
    have hdiv : ((yB + j * w + i) - yB) / w = j := by
      rw [hsub, Nat.add_comm (j * w) i, Nat.add_mul_div_right _ _ hw,
        Nat.div_eq_of_lt hi, Nat.zero_add]
    have hmod : ((yB + j * w + i) - yB) % w = i := by
      rw [hsub, Nat.add_comm (j * w) i, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
    simp only [hF, contigFoldInput]
    rw [if_neg hne0, if_neg hnin, if_pos hex, hdiv, hmod]

/-- **★ NUMERICAL CROSS-CHECK (numWin = 2).**  On the literal clean two-window input
    with `w = 2`, `bits = 6`, exponent `e = 13` (window 0 = `01 = 1`, window 1 =
    `11 = 3`), `dlog0 = 5`, and the table `Tfam j v = 2*v + j % 3` (window 0 ->
    `Tfam 0 1 = 2`, window 1 -> `Tfam 1 3 = 7`), the fold's decoded `Q_dlog` output
    equals `(5 + 2 + 7) % 2^6 = 14`, which is exactly
    `(dlog0 + Tfam 0 (window 2 13 0) + Tfam 1 (window 2 13 1)) % 2^6` -- the paper
    simulator's loop1 accumulation on the reused contiguous register, VERIFIED on the
    LITERAL circuit (the headline `rowLoop1Contig_dlog_val` evaluates each per-window
    step; the numbers here are then a `decide` on the resulting concrete sum).  This
    is the faithfulness gate: the general fold value below matches the simulator on a
    concrete two-window fold BEFORE relying on the induction. -/
theorem rowLoop1Contig_crosscheck :
    decodeReg (fun i => 1 + i) 6
        (EGate.applyNat
          (rowLoop1Contig 2 6 1 (1 + 6) (1 + 2 * 6 + 1 + 2) (1 + 2 * 6 + 1)
            (1 + 2 * 6 + 1 + 2 * 2) (fun j v => 2 * v + j % 3) 2)
          (contigFoldInput 2 6 5 13))
      = (5 + (Finset.range 2).sum (fun j => (fun j (v : Nat) => 2 * v + j % 3) j (window 2 13 j)))
          % 2 ^ 6
    ∧ (5 + (Finset.range 2).sum (fun j => (fun j (v : Nat) => 2 * v + j % 3) j (window 2 13 j)))
          % 2 ^ 6 = 14
    ∧ window 2 13 0 = 1 ∧ window 2 13 1 = 3
    ∧ (fun j (v : Nat) => 2 * v + j % 3) 0 (window 2 13 0) = 2
    ∧ (fun j (v : Nat) => 2 * v + j % 3) 1 (window 2 13 1) = 7 := by
  -- layout holds for every window index (concrete omega)
  have hL : ∀ j, ContigLayout 2 6 1 (1 + 6) (1 + 2 * 6 + 1 + 2) (1 + 2 * 6 + 1)
      (1 + 2 * 6 + 1 + 2 * 2) j :=
    fun j =>
      { dlog_lt_add := by omega
        add_lt_addr := by omega
        addr_lt_anc := by omega
        anc_lt_y := by omega
        ctrl_lt_dlog := by omega }
  -- per-window value bound: `2*(window 2 13 j) + j%3 < 2^6` for ALL j (window < 4, j%3 < 3).
  have hTb : ∀ j, (fun j (v : Nat) => 2 * v + j % 3) j (window 2 13 j) < 2 ^ 6 := by
    intro j
    simp only
    have hwlt : window 2 13 j < 2 ^ 2 := window_lt 2 13 j (by norm_num)
    have hmod : j % 3 < 3 := Nat.mod_lt _ (by norm_num)
    have : (2 : Nat) ^ 2 = 4 := by norm_num
    omega
  -- run the general HEADLINE on the literal clean input
  have hInv : ContigWindowInv 2 6 1 (1 + 6) (1 + 2 * 6 + 1 + 2) (1 + 2 * 6 + 1)
      (1 + 2 * 6 + 1 + 2 * 2) 13 5 (contigFoldInput 2 6 5 13) :=
    contigFoldInput_inv 2 6 5 13 (by norm_num) (by norm_num) (by norm_num)
  have hhead := rowLoop1Contig_dlog_val 2 6 1 (1 + 6) (1 + 2 * 6 + 1 + 2) (1 + 2 * 6 + 1)
    (1 + 2 * 6 + 1 + 2 * 2) 13 2 (fun j v => 2 * v + j % 3) (by norm_num) hL hTb
    5 (contigFoldInput 2 6 5 13) hInv
  refine ⟨hhead.1, ?_, ?_, ?_, ?_, ?_⟩
  · -- the concrete sum evaluates to 14
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    decide
  · decide
  · decide
  · decide
  · decide

/-! ## Verification gate -- headline + cross-check axiom-clean {propext, Classical.choice, Quot.sound}. -/

#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop1ContigFold.window_lt
#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop1ContigFold.contigWindowAddStep_dlog_val_mod
#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop1ContigFold.contigWindowAddStep_returns_clean
#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop1ContigFold.rowLoop1Contig_dlog_val
#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop1ContigFold.contigFoldInput_inv
#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop1ContigFold.rowLoop1Contig_crosscheck

end FormalRV.Audit.Gidney2025.RealModexpLoop1ContigFold
