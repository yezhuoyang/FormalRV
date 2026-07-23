/-
  FormalRV.Audit.Gidney2025.RealModexpPerWindow
  ==============================================================================
  MILESTONE 2, piece 2 -- the PER-WINDOW measured lookup-add step at n-cost
  (the "b3" resolution of S2 from `RealModexpFold`).  (arXiv:2505.15917)

  ## What this file closes

  `RealModexpLoop1` proved the FULL returns-clean of the value-correct measured
  lookup-add step `gidneyLookupAddStep` -- but that step reads a FIXED address
  register `gLookAddr n`, so the loop1 fold accumulates `Sum_k Tfam_k[v]` at a
  SINGLE fixed address `v`.  This is NOT yet the windowed dlog sum, which needs a
  DIFFERENT window of the exponent register `y` addressing each step (S2).

  This file builds the PER-WINDOW step -- copy-window-into-address ; measured
  lookup-add ; uncopy -- and shows:

    * (A) COUNT.  `toffoli_mWindowStep`: the per-window step costs the SAME Toffoli
      count as the fixed-address step, `(2^w - 1) + (n+2)`.  The window copy/uncopy
      are CX cascades -- Toffoli-free -- so the addressing is FREE (n-cost).  This
      is the whole point of the "b3" resolution: per-window addressing at NO extra
      Toffoli cost.

    * (B) VALUE.  `mWindowStep_value`: on a clean input where the exponent window
      `j` (bits `yBase + j*w + i`, `i < w`) holds the window value `v`, and the
      address register `gLookAddr n` is clean, the accumulator advances by
      `T[window_j] = T[v]`, i.e. the target register decodes to `(s + T v) % 2^(n+2)`
      -- with the address loaded PER-WINDOW from `y`, not fixed.

  The crux is `copyWindowTo` -- `copyWindow` retargeted to an ARBITRARY address-index
  function (`copyWindow` copies into the WRONG register `ulookup_address_idx`; the
  Gidney measured step reads `gLookAddr n`).  Its semantics are re-derived from the
  generic parallel-CX cascade lemmas `applyNat_cx_cascade_frame / _at` (already
  general in `ctrl`/`addr`), so `copyWindowTo` is just an instance.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Audit.Gidney2025.Modexp.Loop1.RealModexpLoop1
import FormalRV.Shor.GidneyMeasuredLookupAdd
import FormalRV.Arithmetic.Windowed.WindowedCopySemantics

namespace FormalRV.Audit.Gidney2025.RealModexpPerWindow

open FormalRV.Framework
open FormalRV.Framework.Gate
open FormalRV.BQAlgo
open FormalRV.Shor.MeasUncompute
open FormalRV.Shor.MeasuredBabbushRead
open FormalRV.Shor.WindowedCircuit
open FormalRV.Arithmetic.MeasuredAdder
open FormalRV.Shor.GidneyMeasuredLookupAdd
open FormalRV.Audit.Gidney2025.RealModexpLoop1

/-============================================================================
  PART 1 -- `copyWindowTo`: the window-copy retargeted to an ARBITRARY address.
  (`copyWindow` from `WindowedCircuit` copies into `ulookup_address_idx`; we need
  it to copy into `gLookAddr n`, the register the Gidney measured step reads.)
============================================================================-/

/-- CX-copy window `j` of the `y`-register (`yBase`-based) into the target register
    `addrIdx 0 .. addrIdx (w-1)`.  A generalization of `copyWindow` to an arbitrary
    target-index function.  Every gate is a CX (Toffoli-free), and it is self-inverse
    (each address wire XORs the same control twice), so re-applying it uncopies. -/
def copyWindowTo (w yBase j : Nat) (addrIdx : Nat → Nat) : Gate :=
  (List.range w).foldl
    (fun g i => Gate.seq g (Gate.CX (yBase + j * w + i) (addrIdx i))) Gate.I

/-- **T-count = 0.**  `copyWindowTo` is a cascade of CX gates -- all Toffoli-free.
    (Same shape as `WindowedCircuit.tcount_copyWindow`.) -/
theorem tcount_copyWindowTo (w yBase j : Nat) (addrIdx : Nat → Nat) :
    Gate.tcount (copyWindowTo w yBase j addrIdx) = 0 := by
  rw [copyWindowTo, tcount_foldl_seq_const
        (fun i => Gate.CX (yBase + j * w + i) (addrIdx i)) 0 (fun _ => rfl)]
  simp [Gate.tcount]

/-- **`copyWindowTo` frame.**  Any wire that is not a target wire `addrIdx i`
    (`i < w`) is untouched -- no disjointness hypothesis needed. -/
theorem copyWindowTo_frame (w yBase j : Nat) (addrIdx : Nat → Nat) (f : Nat → Bool)
    (p : Nat) (hp : ∀ i, i < w → p ≠ addrIdx i) :
    Gate.applyNat (copyWindowTo w yBase j addrIdx) f p = f p := by
  unfold copyWindowTo
  exact applyNat_cx_cascade_frame (fun i => yBase + j * w + i) addrIdx f w p hp

/-- **`copyWindowTo` post-state at a target wire.**  With pairwise-distinct targets
    (`haddr`) and controls disjoint from targets (`hctrl`), target wire `i` ends as
    the XOR of its original value with source bit `f (yBase + j*w + i)`. -/
theorem copyWindowTo_at (w yBase j : Nat) (addrIdx : Nat → Nat) (f : Nat → Bool)
    (haddr : ∀ i k, i < w → k < w → i ≠ k → addrIdx i ≠ addrIdx k)
    (hctrl : ∀ i k, i < w → k < w → yBase + j * w + i ≠ addrIdx k)
    (i : Nat) (hi : i < w) :
    Gate.applyNat (copyWindowTo w yBase j addrIdx) f (addrIdx i)
      = xor (f (addrIdx i)) (f (yBase + j * w + i)) := by
  unfold copyWindowTo
  exact applyNat_cx_cascade_at (fun i => yBase + j * w + i) addrIdx f w haddr hctrl i hi

/-- **`copyWindowTo` loads.**  On a CLEAN target register (all target wires `false`),
    the copy writes the source bits verbatim: target wire `i` ends as
    `f (yBase + j*w + i)`. -/
theorem copyWindowTo_loads (w yBase j : Nat) (addrIdx : Nat → Nat) (f : Nat → Bool)
    (haddr : ∀ i k, i < w → k < w → i ≠ k → addrIdx i ≠ addrIdx k)
    (hctrl : ∀ i k, i < w → k < w → yBase + j * w + i ≠ addrIdx k)
    (hclean : ∀ i, i < w → f (addrIdx i) = false)
    (i : Nat) (hi : i < w) :
    Gate.applyNat (copyWindowTo w yBase j addrIdx) f (addrIdx i)
      = f (yBase + j * w + i) := by
  rw [copyWindowTo_at w yBase j addrIdx f haddr hctrl i hi, hclean i hi, Bool.false_xor]

/-- **`copyWindowTo` is self-inverse (pointwise).**  Re-applying the copy uncopies:
    each target wire XORs the SAME control bit twice (the controls are outside the
    target region, so the first pass leaves them intact), all other wires framed. -/
theorem copyWindowTo_involutive_apply (w yBase j : Nat) (addrIdx : Nat → Nat) (f : Nat → Bool)
    (haddr : ∀ i k, i < w → k < w → i ≠ k → addrIdx i ≠ addrIdx k)
    (hctrl : ∀ i k, i < w → k < w → yBase + j * w + i ≠ addrIdx k)
    (p : Nat) :
    Gate.applyNat (copyWindowTo w yBase j addrIdx)
        (Gate.applyNat (copyWindowTo w yBase j addrIdx) f) p = f p := by
  by_cases hp : ∃ i, i < w ∧ p = addrIdx i
  · obtain ⟨i, hi, rfl⟩ := hp
    rw [copyWindowTo_at w yBase j addrIdx _ haddr hctrl i hi,
        copyWindowTo_at w yBase j addrIdx f haddr hctrl i hi,
        copyWindowTo_frame w yBase j addrIdx f (yBase + j * w + i)
          (fun k hk => hctrl i k hi hk)]
    cases f (addrIdx i) <;> cases f (yBase + j * w + i) <;> rfl
  · push Not at hp
    rw [copyWindowTo_frame w yBase j addrIdx _ p hp,
        copyWindowTo_frame w yBase j addrIdx f p hp]

/-- **`copyWindowTo` is self-inverse (function form).** -/
theorem copyWindowTo_involutive (w yBase j : Nat) (addrIdx : Nat → Nat) (f : Nat → Bool)
    (haddr : ∀ i k, i < w → k < w → i ≠ k → addrIdx i ≠ addrIdx k)
    (hctrl : ∀ i k, i < w → k < w → yBase + j * w + i ≠ addrIdx k) :
    Gate.applyNat (copyWindowTo w yBase j addrIdx)
        (Gate.applyNat (copyWindowTo w yBase j addrIdx) f) = f :=
  funext (copyWindowTo_involutive_apply w yBase j addrIdx f haddr hctrl)

/-============================================================================
  PART 2 -- disjointness of the `gLookAddr` target from the adder block, control
  and ancilla registers (so the window copy does not disturb the Gidney step).
============================================================================-/

/-- `gLookAddr n` indices are pairwise distinct (`adder_n_qubits(n+2) + i` injective). -/
theorem gLookAddr_inj (n : Nat) : ∀ i k, i < 999 → k < 999 → i ≠ k →
    gLookAddr n i ≠ gLookAddr n k := by
  intro i k _ _ hne; simp only [gLookAddr]; omega

/-- Every `gLookAddr n i` (`i < w`) is at or above the adder block. -/
theorem gLookAddr_ge (n i : Nat) : adder_n_qubits (n + 2) ≤ gLookAddr n i := by
  simp only [gLookAddr]; omega

/-- Every `gLookAddr n i` (`i < w`) is NOT a lookup AND-ancilla `gLookAnc w n i'`. -/
theorem gLookAddr_ne_anc (w n : Nat) (i i' : Nat) (hi : i < w) :
    gLookAddr n i ≠ gLookAnc w n i' := by
  simp only [gLookAddr, gLookAnc]; omega

/-- Local congruence for `gidney_target_val`: two states agreeing on every target
    position `target_idx i` (`i < n`) have equal `gidney_target_val`.  (Local copy of
    `FormalRV.CFS.gidney_target_val_congr` to avoid importing the heavy CFS layer.) -/
theorem gidney_target_val_congr_local (n : Nat) (F F' : Nat → Bool)
    (h : ∀ i, i < n → F (target_idx i) = F' (target_idx i)) :
    gidney_target_val n F = gidney_target_val n F' := by
  induction n with
  | zero => rfl
  | succ m ih =>
      unfold gidney_target_val
      rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

/-============================================================================
  PART 3 -- THE PER-WINDOW STEP.
============================================================================-/

/-- **THE PER-WINDOW MEASURED LOOKUP-ADD STEP** -- copy window `j` of the `y`-register
    into the Gidney measured step's address register, run the value-correct measured
    lookup-add, then uncopy.  The copy/uncopy are Toffoli-free CX cascades, so the step
    costs the same as the fixed-address step -- per-window addressing at n-cost. -/
def mWindowStep (w n : Nat) (T : Nat → Nat) (yBase j : Nat) : EGate :=
  EGate.seq (EGate.base (copyWindowTo w yBase j (gLookAddr n)))
    (EGate.seq (gidneyLookupAddStep w n T)
               (EGate.base (copyWindowTo w yBase j (gLookAddr n))))

/-============================================================================
  PART 4 -- (A) COUNT: n-cost, the copy is Toffoli-free.
============================================================================-/

/-- **(A) PER-WINDOW STEP TOFFOLI COUNT = FIXED-ADDRESS COST.**  The per-window
    step has EGate.toffoli `(2^w - 1) + (n+2)` -- identical to the fixed-address
    `gidneyLookupAddStep`.  The window copy and uncopy are Toffoli-free CX cascades
    (`tcount_copyWindowTo = 0`), so the per-window addressing adds ZERO Toffoli cost.
    This is the "b3" resolution: per-window addressing at the carried n-cost. -/
theorem toffoli_mWindowStep (w n : Nat) (T : Nat → Nat) (yBase j : Nat) :
    EGate.toffoli (mWindowStep w n T yBase j) = (2 ^ w - 1) + (n + 2) := by
  have hmid : EGate.tcount (gidneyLookupAddStep w n T) = 7 * ((2 ^ w - 1) + (n + 2)) :=
    tcount_gidneyLookupAddStep w n T
  have htc : EGate.tcount (mWindowStep w n T yBase j) = 7 * ((2 ^ w - 1) + (n + 2)) := by
    show Gate.tcount (copyWindowTo w yBase j (gLookAddr n))
        + (EGate.tcount (gidneyLookupAddStep w n T)
            + Gate.tcount (copyWindowTo w yBase j (gLookAddr n)))
      = 7 * ((2 ^ w - 1) + (n + 2))
    rw [tcount_copyWindowTo, hmid]; omega
  unfold EGate.toffoli
  rw [htc, Nat.mul_div_cancel_left _ (by norm_num)]

/-============================================================================
  PART 5 -- (B) VALUE: the accumulator advances by `T[window_j] = T v`.
============================================================================-/

/-- **(B) PER-WINDOW STEP VALUE.**  On a clean input where the exponent window `j`
    (bits `yBase + j*w + i`, `i < w`) holds the window value `v`, the address register
    `gLookAddr n` is clean, and the rest of the clean Gidney invariant holds (adder block
    encodes accumulator `s`, root control set, ancillas clean), the per-window step leaves
    the accumulator holding `(s + T v) % 2^(n+2)` -- with the address loaded PER-WINDOW
    from `y`, not fixed.

    The first copy loads window `j` (= `v`) into `gLookAddr` (`copyWindowTo_loads`), which
    is DISJOINT from the adder block / control / ancilla (framed), so the resulting state
    satisfies the hypotheses of `gidneyLookupAddStep_target_val` with address `v`, giving
    the accumulator `(s + T v) % 2^(n+2)`.  The trailing uncopy touches only `gLookAddr`
    (frame), which is disjoint from the accumulator's target register, so the value is
    preserved. -/
theorem mWindowStep_value (w n v s : Nat) (T : Nat → Nat) (yBase j : Nat) (f : Nat → Bool)
    (hw : 0 < w) (hv : v < 2 ^ w) (hs : s < 2 ^ (n + 2)) (hTv : T v < 2 ^ (n + 2))
    -- disjointness: the window source wires are above `gLookAddr` (`gLookAddr < yBase`).
    (hsrc : adder_n_qubits (n + 2) + w ≤ yBase)
    -- clean Gidney adder block, control set, ancillas clean:
    (hblock : ∀ q, q < adder_n_qubits (n + 2) → f q = adder_input_F (n + 2) 0 s q)
    (hctrl : f (gLookCtrl w n) = true)
    (hanc : ∀ i, i < w → f (gLookAnc w n i) = false)
    -- address register clean:
    (haddrClean : ∀ i, i < w → f (gLookAddr n i) = false)
    -- exponent window `j` holds `v`:
    (hwin : ∀ i, i < w → f (yBase + j * w + i) = v.testBit i) :
    gidney_target_val (n + 2)
        (EGate.applyNat (mWindowStep w n T yBase j) f)
      = (s + T v) % 2 ^ (n + 2) := by
  -- Abbreviations.
  set cp := copyWindowTo w yBase j (gLookAddr n) with hcp
  -- disjointness facts for `copyWindowTo` on the `gLookAddr` target:
  have hAaddr : ∀ i k, i < w → k < w → i ≠ k → gLookAddr n i ≠ gLookAddr n k := by
    intro i k _ _ hne; simp only [gLookAddr]; omega
  have hActrl : ∀ i k, i < w → k < w → yBase + j * w + i ≠ gLookAddr n k := by
    intro i k _ hk; simp only [gLookAddr]; omega
  -- STEP 1: after the first copy, the address register holds `v` and the rest is framed.
  -- Let `g1 := applyNat cp f`.
  set g1 := Gate.applyNat cp f with hg1
  -- (1a) address holds `v`:
  have hg1_addr : ∀ i, i < w → g1 (gLookAddr n i) = v.testBit i := by
    intro i hi
    rw [hg1, hcp,
        copyWindowTo_loads w yBase j (gLookAddr n) f hAaddr hActrl haddrClean i hi]
    exact hwin i hi
  -- (1b) frame: any position not a `gLookAddr n i` (`i<w`) is preserved.
  have hframe : ∀ p, (∀ i, i < w → p ≠ gLookAddr n i) → g1 p = f p := by
    intro p hp
    rw [hg1, hcp]
    exact copyWindowTo_frame w yBase j (gLookAddr n) f p hp
  -- The adder block is disjoint from `gLookAddr` (block below `adder_n_qubits`):
  have hg1_block : ∀ q, q < adder_n_qubits (n + 2) → g1 q = adder_input_F (n + 2) 0 s q := by
    intro q hq
    rw [hframe q (fun i _ => by rw [gLookAddr]; omega)]
    exact hblock q hq
  -- The control is disjoint from `gLookAddr` (`gLookCtrl = adder_n_qubits + 2w`):
  have hg1_ctrl : g1 (gLookCtrl w n) = true := by
    rw [hframe (gLookCtrl w n) (fun i _ => by simp only [gLookCtrl, gLookAddr]; omega)]
    exact hctrl
  -- The ancillas are disjoint from `gLookAddr` (`gLookAnc = adder_n_qubits + w + i`):
  have hg1_anc : ∀ i, i < w → g1 (gLookAnc w n i) = false := by
    intro i hi
    rw [hframe (gLookAnc w n i) (fun i' _ => by simp only [gLookAnc, gLookAddr]; omega)]
    exact hanc i hi
  -- STEP 2: the Gidney measured step advances the accumulator (address = `v`).
  -- Let `g2 := applyNat (gidneyLookupAddStep w n T) g1`.
  set g2 := EGate.applyNat (gidneyLookupAddStep w n T) g1 with hg2
  have hstepval : gidney_target_val (n + 2) g2 = (s + T v) % 2 ^ (n + 2) := by
    rw [hg2]
    exact gidneyLookupAddStep_target_val w n v s T g1 hw hv hs hTv
      hg1_block hg1_ctrl hg1_addr hg1_anc
  -- STEP 3: the trailing uncopy touches only `gLookAddr`, disjoint from the target
  -- register, so `gidney_target_val` (read off `target_idx`) is preserved.
  -- The final state is `applyNat cp g2`.
  have hfinal : EGate.applyNat (mWindowStep w n T yBase j) f = Gate.applyNat cp g2 := by
    show Gate.applyNat cp
        (EGate.applyNat (gidneyLookupAddStep w n T) (Gate.applyNat cp f)) = Gate.applyNat cp g2
    rw [← hg1, ← hg2]
  rw [hfinal]
  -- The trailing copy agrees with `g2` on every target position `target_idx i` (`i < n+2`),
  -- since `target_idx i < adder_n_qubits(n+2) <= gLookAddr n i'` for any `i'` -- disjoint.
  rw [gidney_target_val_congr_local (n + 2) (Gate.applyNat cp g2) g2
        (fun i hi => by
          rw [hcp]
          exact copyWindowTo_frame w yBase j (gLookAddr n) g2 (target_idx i)
            (fun i' _ => by simp only [target_idx, gLookAddr, adder_n_qubits]; omega))]
  exact hstepval

/-============================================================================
  PART 6 -- Non-vacuity: the per-window hypotheses are satisfiable.
============================================================================-/

/-- The literal clean per-window input: the adder block encodes accumulator `s`, the
    root control is set, the exponent window `j` (at `yBase`) holds `v`, and everything
    else (address, ancillas) is clean.  (`yBase = adder_n_qubits(n+2) + w` places the
    window source region just above the address register.) -/
def mWindowInput (w n v s j : Nat) : Nat → Bool := fun q =>
  if q < adder_n_qubits (n + 2) then adder_input_F (n + 2) 0 s q
  else if q = gLookCtrl w n then true
  else if ∃ i, i < w ∧ q = (adder_n_qubits (n + 2) + 2 * w + 1) + j * w + i
       then v.testBit (q - ((adder_n_qubits (n + 2) + 2 * w + 1) + j * w))
  else false

/-- **NON-VACUITY.**  For any window value `v < 2^w` (`0 < w`) and accumulator
    `s < 2^(n+2)`, with `yBase = adder_n_qubits(n+2) + w` and a table `T` with
    `T v < 2^(n+2)`, the literal clean input `mWindowInput` satisfies EVERY hypothesis
    of `mWindowStep_value` -- so the per-window step's value theorem is not vacuous, and
    the step advances the accumulator to `(s + T v) % 2^(n+2)` on a real state. -/
theorem mWindowStep_value_nonvacuous (w n v s j : Nat) (T : Nat → Nat)
    (hw : 0 < w) (hv : v < 2 ^ w) (hs : s < 2 ^ (n + 2)) (hTv : T v < 2 ^ (n + 2)) :
    gidney_target_val (n + 2)
        (EGate.applyNat (mWindowStep w n T (adder_n_qubits (n + 2) + 2 * w + 1) j)
          (mWindowInput w n v s j))
      = (s + T v) % 2 ^ (n + 2) := by
  apply mWindowStep_value w n v s T (adder_n_qubits (n + 2) + 2 * w + 1) j
    (mWindowInput w n v s j) hw hv hs hTv
  · -- hsrc : adder_n_qubits(n+2) + w <= yBase = adder_n_qubits(n+2) + 2w + 1
    omega
  · -- hblock : adder block = adder_input_F (n+2) 0 s
    intro q hq; simp only [mWindowInput]; rw [if_pos hq]
  · -- hctrl : control set
    have hnb : ¬ gLookCtrl w n < adder_n_qubits (n + 2) := by simp only [gLookCtrl]; omega
    show (if gLookCtrl w n < adder_n_qubits (n + 2) then _
          else if gLookCtrl w n = gLookCtrl w n then true else _) = true
    rw [if_neg hnb, if_pos rfl]
  · -- hanc : ancillas clean
    intro i hi
    have hnb : ¬ gLookAnc w n i < adder_n_qubits (n + 2) := by simp only [gLookAnc]; omega
    have hnc : gLookAnc w n i ≠ gLookCtrl w n := by simp only [gLookAnc, gLookCtrl]; omega
    have hnw : ¬ ∃ i', i' < w ∧
        gLookAnc w n i = adder_n_qubits (n + 2) + 2 * w + 1 + j * w + i' := by
      push Not; intro i' hi'; simp only [gLookAnc]; omega
    simp only [mWindowInput]
    rw [if_neg hnb, if_neg hnc, if_neg hnw]
  · -- haddrClean : address clean
    intro i hi
    have hnb : ¬ gLookAddr n i < adder_n_qubits (n + 2) := by simp only [gLookAddr]; omega
    have hnc : gLookAddr n i ≠ gLookCtrl w n := by simp only [gLookAddr, gLookCtrl]; omega
    have hnw : ¬ ∃ i', i' < w ∧
        gLookAddr n i = adder_n_qubits (n + 2) + 2 * w + 1 + j * w + i' := by
      push Not; intro i' hi'; simp only [gLookAddr]; omega
    simp only [mWindowInput]
    rw [if_neg hnb, if_neg hnc, if_neg hnw]
  · -- hwin : window j holds v
    intro i hi
    have hnb : ¬ adder_n_qubits (n + 2) + 2 * w + 1 + j * w + i < adder_n_qubits (n + 2) := by
      omega
    have hnc : adder_n_qubits (n + 2) + 2 * w + 1 + j * w + i ≠ gLookCtrl w n := by
      simp only [gLookCtrl]; omega
    have hex : ∃ i', i' < w ∧
        adder_n_qubits (n + 2) + 2 * w + 1 + j * w + i
          = adder_n_qubits (n + 2) + 2 * w + 1 + j * w + i' :=
      ⟨i, hi, rfl⟩
    simp only [mWindowInput]
    rw [if_neg hnb, if_neg hnc, if_pos hex]
    congr 1
    omega

/-! ## Verification gate -- every headline axiom-clean {propext, Classical.choice, Quot.sound}. -/

#verify_clean FormalRV.Audit.Gidney2025.RealModexpPerWindow.tcount_copyWindowTo
#verify_clean FormalRV.Audit.Gidney2025.RealModexpPerWindow.copyWindowTo_frame
#verify_clean FormalRV.Audit.Gidney2025.RealModexpPerWindow.copyWindowTo_loads
#verify_clean FormalRV.Audit.Gidney2025.RealModexpPerWindow.copyWindowTo_involutive
#verify_clean FormalRV.Audit.Gidney2025.RealModexpPerWindow.toffoli_mWindowStep
#verify_clean FormalRV.Audit.Gidney2025.RealModexpPerWindow.mWindowStep_value
#verify_clean FormalRV.Audit.Gidney2025.RealModexpPerWindow.mWindowStep_value_nonvacuous

end FormalRV.Audit.Gidney2025.RealModexpPerWindow
