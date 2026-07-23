/-
  FormalRV.Audit.Gidney2025.RealModexpLoop1Fold
  ==============================================================================
  MILESTONE 2, piece 3 -- the WINDOWED loop1 fold on the PER-WINDOW measured step,
  and its connection to the loop1 dlog residue.  (arXiv:2505.15917)

  ## What this file closes (the S2 honest stop of `RealModexpFold`)

  `RealModexpLoop1` closed S1 (the full returns-clean of `gidneyLookupAddStep`) and
  proved the UNCONDITIONAL loop1 fold `rowLoop1V_accumulates_uncond` -- but that fold
  reads a FIXED address `v` (`gidneyLookupAddStep` uses the fixed `gLookAddr n`), so it
  accumulates `Sum_k Tfam_k[v]` at ONE address, NOT the windowed dlog sum.  This is the
  S2 structural obstacle: reaching the dlog sum needs PER-WINDOW exponent addressing.

  `RealModexpPerWindow` built the PER-WINDOW step `mWindowStep` -- copy window `k` of
  the exponent register into `gLookAddr`, run the value-correct measured lookup-add,
  then uncopy -- and proved its VALUE (`mWindowStep_value`) and its COUNT
  (`toffoli_mWindowStep = (2^w-1)+(n+2)`, the copies being Toffoli-free CX cascades).

  This file FOLDS `mWindowStep` across windows.  It shows:

    * `MWindowInv` -- the clean Gidney invariant (`LoopStepInv` with the ADDRESS clean,
      `v = 0`) PLUS "the exponent register holds `e`" (each window's bits pinned to `e`,
      for ALL windows).  The address is clean BETWEEN windows (each step copies then
      uncopies), so the fold threads a clean-address invariant; the exponent register is
      disjoint from the whole step footprint (`yBase >= adder_n_qubits(n+2) + 2w + 1`),
      so it is untouched -- it is the CX SOURCE, never modified.

    * `mWindowStep_returns_clean` -- one per-window step advances the accumulator by
      `Tfam k [window_k(e)]` (mod `2^(n+2)`) AND re-establishes `MWindowInv` (address
      back to clean, exponent still `e`).  This is `RealModexpLoop1.LoopStepInv_step`
      (the S1 returns-clean) sandwiched between the two window copies (framed).

    * `rowLoop1Fold_accumulates` -- via `accumulating_fold_bridge`, the whole windowed
      row accumulates `Sum_{k<numWin} Tfam_k[window_k(e)]` (mod `2^(n+2)`) on the row's
      OWN `applyNat` -- PER-WINDOW addresses, not a fixed `v`.  This IS the S2 fold.

    * `toffoli_rowLoop1Fold` -- the row costs `numWin * ((2^w-1)+(n+2))` Toffoli: the
      per-window addressing is FREE (`toffoli_mWindowStep`), so the count carries.

    * `rowLoop1Fold_residue` -- with `Tfam k := windowDlog D w` and the no-overflow
      hypothesis `hnw` (the accumulated dlog sum stays `< 2^(n+2)`), the register holds
      the TRUE windowed dlog sum, and `CFS.dlog_value_heart_windowed` reconstructs the
      loop1 residue `modexpProd g N (numWin*w) e % pj`.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Audit.Gidney2025.Modexp.Assembly.RealModexpPerWindow
import FormalRV.Audit.Gidney2025.Modexp.Loop1.RealModexpLoop1
import FormalRV.Audit.Gidney2025.Modexp.Fold.RealModexpFold
import FormalRV.Shor.CFS.DlogWindowed

namespace FormalRV.Audit.Gidney2025.RealModexpLoop1Fold

open FormalRV.Framework
open FormalRV.Framework.Gate
open FormalRV.BQAlgo
open FormalRV.Shor.MeasUncompute
open FormalRV.Shor.MeasuredBabbushRead
open FormalRV.Shor.WindowedCircuit
open FormalRV.Shor.WindowedComposed
open FormalRV.Shor.WindowedComposedAt
open FormalRV.Arithmetic.MeasuredAdder
open FormalRV.Shor.GidneyMeasuredLookupAdd
open FormalRV.Audit.Gidney2025.RealModexpLoop1
open FormalRV.Audit.Gidney2025.RealModexpPerWindow
open FormalRV.Audit.Gidney2025.RealModexpFold

/-============================================================================
  PART 1 -- THE EXTENDED INVARIANT: clean Gidney layout with CLEAN address
  (`v = 0`), plus the exponent register holding `e`.
============================================================================-/

/-- `windowVal w e k` = the value of window `k` of the exponent `e`: the low `w` bits of
    `e >> (k*w)`, i.e. `(e / 2^(k*w)) % 2^w`.  This is the address the `k`-th per-window
    step loads into `gLookAddr`. -/
def windowVal (w e k : Nat) : Nat := (e / 2 ^ (k * w)) % 2 ^ w

/-- **The windowed clean invariant.**  `f` is a clean Gidney-layout state with:
    * the ADDRESS register CLEAN (`LoopStepInv w n 0 s f` -- address bits all
      `0.testBit i = false`, since between windows the address is uncopied back to
      clean);  the adder block encodes accumulator `s`, control set, ancillas clean;
    * the EXPONENT register holds `e`: for every window `k` and bit `i < w`, the wire
      `yBase + k*w + i` carries `(windowVal w e k).testBit i` (pinned for ALL `k`, so
      one step -- which only reads its OWN window -- can be applied for any window index).
    The exponent region starts at `yBase >= adder_n_qubits(n+2) + 2w + 1`, ABOVE the
    whole `gidneyLookupAddStep` footprint (adder block / address / ancilla / control),
    so it is disjoint from every wire the step touches. -/
def MWindowInv (w n yBase e : Nat) (s : Nat) (f : Nat → Bool) : Prop :=
  LoopStepInv w n 0 s f
  ∧ (∀ k i, i < w → f (yBase + k * w + i) = (windowVal w e k).testBit i)

/-============================================================================
  PART 2 -- ONE PER-WINDOW STEP re-establishes `MWindowInv`, accumulator += window.
============================================================================-/

/-- The window value fits in `2^w`: `(e/2^(k*w)) % 2^w < 2^w`. -/
theorem windowVal_lt (w e k : Nat) (hw : 0 < w) : windowVal w e k < 2 ^ w := by
  unfold windowVal
  exact Nat.mod_lt _ (by positivity)

/-- **★ ONE PER-WINDOW STEP RETURNS CLEAN.**  From `MWindowInv` (clean address, exponent
    holds `e`) with reduced accumulator `s < 2^(n+2)` and a table `T` bounded on the
    window value, ONE per-window step `mWindowStep w n T yBase k`:
    * advances the accumulator to `(s + T [windowVal w e k]) % 2^(n+2)`, and
    * re-establishes `MWindowInv`: the ADDRESS is uncopied back to CLEAN, the exponent
      register still holds `e`, and the clean Gidney invariant is preserved.

    PROOF STRUCTURE (as `mWindowStep = copy ; step ; copy`):
      (a) the first copy loads window `k` (`= windowVal w e k`) into `gLookAddr` and frames
          the adder block / control / ancilla / exponent register (`copyWindowTo_loads` +
          `copyWindowTo_frame`), giving a `LoopStepInv w n (windowVal w e k) s`-state;
      (b) `LoopStepInv_step` (S1 returns-clean) advances the accumulator by `T v` and
          keeps the address `= v`, ancillas clean, exponent untouched (bounded step);
      (c) the trailing copy XORs window `k` back into `gLookAddr` (which holds `v`), so the
          address returns to CLEAN; adder block / control / ancilla / exponent framed. -/
theorem mWindowStep_returns_clean (w n yBase e : Nat) (T : Nat → Nat)
    (hw : 0 < w) (hsrc : adder_n_qubits (n + 2) + 2 * w + 1 ≤ yBase)
    (hbound : ∀ v, T v < 2 ^ (n + 2)) :
    ∀ (k : Nat) (s : Nat) (f : Nat → Bool), s < 2 ^ (n + 2) → MWindowInv w n yBase e s f →
      MWindowInv w n yBase e
          ((s + T (windowVal w e k)) % 2 ^ (n + 2))
          (EGate.applyNat (mWindowStep w n T yBase k) f)
        ∧ ((s + T (windowVal w e k)) % 2 ^ (n + 2)) < 2 ^ (n + 2) := by
  intro k s f hs hInv
  obtain ⟨hLoop, hexp⟩ := hInv
  obtain ⟨hblock, hctrl, haddrClean0, hanc⟩ := hLoop
  set v := windowVal w e k with hvdef
  have hv : v < 2 ^ w := windowVal_lt w e k hw
  have hTv : T v < 2 ^ (n + 2) := hbound v
  have hpow : 0 < 2 ^ (n + 2) := by positivity
  have hmod : (s + T v) % 2 ^ (n + 2) < 2 ^ (n + 2) := Nat.mod_lt _ hpow
  -- The clean address as testBit-of-0 = false.
  have haddrClean : ∀ i, i < w → f (gLookAddr n i) = false := by
    intro i hi
    have := haddrClean0 i hi
    simpa [Nat.zero_testBit] using this
  -- The exponent window `k` holds `v = windowVal w e k`.
  have hwin : ∀ i, i < w → f (yBase + k * w + i) = v.testBit i := by
    intro i hi; exact hexp k i hi
  -- The copy gate at index `k`.
  set cpk := copyWindowTo w yBase k (gLookAddr n) with hcpk
  -- disjointness facts for `copyWindowTo` on the `gLookAddr` target
  have hAaddr : ∀ i k', i < w → k' < w → i ≠ k' → gLookAddr n i ≠ gLookAddr n k' := by
    intro i k' _ _ hne; simp only [gLookAddr]; omega
  have hActrl : ∀ i k', i < w → k' < w → yBase + k * w + i ≠ gLookAddr n k' := by
    intro i k' _ hk'; simp only [gLookAddr]; omega
  -- ============================================================
  -- STEP 1: g1 := applyNat cpk f -- address holds `v`, rest framed.
  -- ============================================================
  set g1 := Gate.applyNat cpk f with hg1
  -- (1a) address holds `v`
  have hg1_addr : ∀ i, i < w → g1 (gLookAddr n i) = v.testBit i := by
    intro i hi
    rw [hg1, hcpk,
        copyWindowTo_loads w yBase k (gLookAddr n) f hAaddr hActrl haddrClean i hi]
    exact hwin i hi
  -- (1b) frame: any non-`gLookAddr n i` position preserved.
  have hframe1 : ∀ p, (∀ i, i < w → p ≠ gLookAddr n i) → g1 p = f p := by
    intro p hp
    rw [hg1, hcpk]
    exact copyWindowTo_frame w yBase k (gLookAddr n) f p hp
  -- adder block disjoint from address (block below adder_n_qubits)
  have hg1_block : ∀ q, q < adder_n_qubits (n + 2) → g1 q = adder_input_F (n + 2) 0 s q := by
    intro q hq
    rw [hframe1 q (fun i _ => by rw [gLookAddr]; omega)]
    exact hblock q hq
  -- control disjoint from address (`gLookCtrl = adder_n_qubits + 2w`)
  have hg1_ctrl : g1 (gLookCtrl w n) = true := by
    rw [hframe1 (gLookCtrl w n) (fun i _ => by simp only [gLookCtrl, gLookAddr]; omega)]
    exact hctrl
  -- ancillas disjoint from address (`gLookAnc = adder_n_qubits + w + i`)
  have hg1_anc : ∀ i, i < w → g1 (gLookAnc w n i) = false := by
    intro i hi
    rw [hframe1 (gLookAnc w n i) (fun i' _ => by simp only [gLookAnc, gLookAddr]; omega)]
    exact hanc i hi
  -- exponent register disjoint from address (address < adder_n_qubits + w <= yBase)
  have hg1_exp : ∀ k' i, i < w → g1 (yBase + k' * w + i) = (windowVal w e k').testBit i := by
    intro k' i hi
    rw [hframe1 (yBase + k' * w + i) (fun i' _ => by simp only [gLookAddr]; omega)]
    exact hexp k' i hi
  -- `g1` satisfies `LoopStepInv w n v s`
  have hg1_inv : LoopStepInv w n v s g1 := ⟨hg1_block, hg1_ctrl, hg1_addr, hg1_anc⟩
  -- ============================================================
  -- STEP 2: g2 := applyNat (gidneyLookupAddStep w n T) g1 -- S1 returns-clean.
  -- ============================================================
  set g2 := EGate.applyNat (gidneyLookupAddStep w n T) g1 with hg2def
  have hstep := LoopStepInv_step w n v T hw hv hTv s g1 hs hg1_inv
  obtain ⟨hg2_inv, _⟩ := hstep
  obtain ⟨hg2_block, hg2_ctrl, hg2_addr, hg2_anc⟩ := hg2_inv
  -- The exponent register is untouched by the step (bounded above the step footprint,
  -- and NOT a lookup ancilla).
  have hg2_exp : ∀ k' i, i < w → g2 (yBase + k' * w + i) = (windowVal w e k').testBit i := by
    intro k' i hi
    have hge : adder_n_qubits (n + 2) ≤ yBase + k' * w + i := by omega
    have hnanc : ∀ i', i' < w → yBase + k' * w + i ≠ gLookAnc w n i' := by
      intro i' _; simp only [gLookAnc]; omega
    rw [hg2def, gidneyLookupAddStep_frame_high w n T g1 (yBase + k' * w + i) hge hnanc]
    exact hg1_exp k' i hi
  -- ============================================================
  -- STEP 3: g3 := applyNat cpk g2 -- uncopy the address back to CLEAN.
  -- ============================================================
  have hfinal : EGate.applyNat (mWindowStep w n T yBase k) f = Gate.applyNat cpk g2 := by
    show Gate.applyNat cpk
        (EGate.applyNat (gidneyLookupAddStep w n T) (Gate.applyNat cpk f)) = Gate.applyNat cpk g2
    rw [← hg1, ← hg2def]
  -- Now establish the invariant on `Gate.applyNat cpk g2`.
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩, hmod⟩
  -- (block) adder block: framed by cpk (below address), = adder_input_F 0 (s+T v)
  · intro q hq
    rw [hfinal, hcpk, copyWindowTo_frame w yBase k (gLookAddr n) g2 q
          (fun i _ => by rw [gLookAddr]; omega)]
    exact hg2_block q hq
  -- (control) framed by cpk (control disjoint from address)
  · rw [hfinal, hcpk, copyWindowTo_frame w yBase k (gLookAddr n) g2 (gLookCtrl w n)
          (fun i _ => by simp only [gLookCtrl, gLookAddr]; omega)]
    exact hg2_ctrl
  -- (address CLEAN) uncopy: XOR window `k` into `gLookAddr` (holding `v`) -> false = 0.testBit
  · intro i hi
    rw [hfinal, hcpk,
        copyWindowTo_at w yBase k (gLookAddr n) g2 hAaddr hActrl i hi]
    -- `g2 (gLookAddr n i) = v.testBit i` (address after the step) and
    -- `g2 (yBase + k*w + i) = v.testBit i` (exponent unchanged); XOR = false = 0.testBit.
    have haddr_eq : g2 (gLookAddr n i) = v.testBit i := hg2_addr i hi
    have hsrc_eq : g2 (yBase + k * w + i) = v.testBit i := by
      rw [hg2_exp k i hi, hvdef]
    rw [haddr_eq, hsrc_eq]
    cases (v.testBit i) <;> simp [Nat.zero_testBit]
  -- (ancillas clean) framed by cpk (anc disjoint from address)
  · intro i hi
    rw [hfinal, hcpk, copyWindowTo_frame w yBase k (gLookAddr n) g2 (gLookAnc w n i)
          (fun i' _ => by simp only [gLookAnc, gLookAddr]; omega)]
    exact hg2_anc i hi
  -- (exponent holds e) framed by cpk (exponent disjoint from address)
  · intro k' i hi
    rw [hfinal, hcpk, copyWindowTo_frame w yBase k (gLookAddr n) g2 (yBase + k' * w + i)
          (fun i' _ => by simp only [gLookAddr]; omega)]
    exact hg2_exp k' i hi

/-============================================================================
  PART 3 -- THE WINDOWED FOLD ROW.
============================================================================-/

/-- **THE WINDOWED loop1 ROW** -- `numWin` per-window measured lookup-add steps, each
    addressing its OWN window of the exponent register (not a fixed address).  This is the
    S2-resolving object: per-window addressing at the carried n-cost. -/
def rowLoop1Fold (w n : Nat) (Tfam : Nat → Nat → Nat) (yBase numWin : Nat) : EGate :=
  seqAll ((List.range numWin).map (fun k => mWindowStep w n (Tfam k) yBase k))

/-============================================================================
  PART 4 -- (A) COUNT: the windowed fold costs `numWin * ((2^w-1)+(n+2))` Toffoli.
============================================================================-/

/-- The per-window step's raw `EGate.tcount` = `7 * ((2^w-1)+(n+2))`.  (Standalone
    `EGate.tcount` counterpart of `toffoli_mWindowStep`, used by the fold count carry.) -/
theorem tcount_mWindowStep (w n : Nat) (T : Nat → Nat) (yBase j : Nat) :
    EGate.tcount (mWindowStep w n T yBase j) = 7 * ((2 ^ w - 1) + (n + 2)) := by
  show Gate.tcount (copyWindowTo w yBase j (gLookAddr n))
      + (EGate.tcount (gidneyLookupAddStep w n T)
          + Gate.tcount (copyWindowTo w yBase j (gLookAddr n)))
    = 7 * ((2 ^ w - 1) + (n + 2))
  rw [tcount_copyWindowTo, tcount_gidneyLookupAddStep]; omega

/-- **★ (A) WINDOWED FOLD TOFFOLI COUNT.**  The whole windowed row costs
    `numWin * ((2^w-1)+(n+2))` Toffoli -- i.e. `numWin` times the SAME per-window step cost
    as the fixed-address step.  The window copies/uncopies are Toffoli-free CX cascades, so
    the PER-WINDOW ADDRESSING adds ZERO Toffoli: the count carries verbatim from
    `toffoli_mWindowStep`. -/
theorem toffoli_rowLoop1Fold (w n : Nat) (Tfam : Nat → Nat → Nat) (yBase numWin : Nat) :
    EGate.toffoli (rowLoop1Fold w n Tfam yBase numWin)
      = numWin * ((2 ^ w - 1) + (n + 2)) := by
  have htc : EGate.tcount (rowLoop1Fold w n Tfam yBase numWin)
      = numWin * (7 * ((2 ^ w - 1) + (n + 2))) := by
    unfold rowLoop1Fold
    rw [tcount_seqAll_const _ (7 * ((2 ^ w - 1) + (n + 2)))]
    · simp [List.length_map, List.length_range]
    · intro g hg
      simp only [List.mem_map, List.mem_range] at hg
      obtain ⟨k, _, rfl⟩ := hg
      exact tcount_mWindowStep w n (Tfam k) yBase k
  unfold EGate.toffoli
  rw [htc]
  have hcomm : numWin * (7 * ((2 ^ w - 1) + (n + 2)))
      = 7 * (numWin * ((2 ^ w - 1) + (n + 2))) := by ring
  rw [hcomm, Nat.mul_div_cancel_left _ (by norm_num : 0 < 7)]

/-============================================================================
  PART 5 -- (B) THE WINDOWED FOLD ACCUMULATES `Sum_k Tfam_k[window_k(e)]`.
============================================================================-/

/-- **★ (B) WINDOWED loop1 ROW ACCUMULATION (on `rowLoop1Fold`'s own `applyNat`).**  With
    ONLY the per-window table bound (`Tfam k v < 2^(n+2)`), the whole windowed row maps every
    `MWindowInv` state (clean address, exponent holding `e`, accumulator `s < 2^(n+2)`) to a
    state whose accumulator holds

        `(s + Sum_{k<numWin} Tfam_k[windowVal w e k]) % 2^(n+2)`

    -- with PER-WINDOW addresses `windowVal w e k = (e/2^(k*w)) % 2^w`, NOT a fixed `v`.  The
    address is clean between windows and the exponent register still holds `e`.  This IS the
    S2-resolving fold: per-window addressing, value-correct, at the carried n-cost. -/
theorem rowLoop1Fold_accumulates (w n yBase e numWin : Nat) (Tfam : Nat → Nat → Nat)
    (hw : 0 < w) (hsrc : adder_n_qubits (n + 2) + 2 * w + 1 ≤ yBase)
    (hbound : ∀ k v, Tfam k v < 2 ^ (n + 2)) :
    ∀ s f, s < 2 ^ (n + 2) → MWindowInv w n yBase e s f →
      MWindowInv w n yBase e
          ((s + (Finset.range numWin).sum (fun k => Tfam k (windowVal w e k))) % 2 ^ (n + 2))
          (EGate.applyNat (rowLoop1Fold w n Tfam yBase numWin) f) := by
  intro s f hs hInv
  have hbridge := accumulating_fold_bridge
    (fun s' f' => MWindowInv w n yBase e s' f' ∧ s' < 2 ^ (n + 2))
    (fun k => mWindowStep w n (Tfam k) yBase k)
    (fun k => Tfam k (windowVal w e k)) (2 ^ (n + 2))
    (fun _ _ h => h.2)
    (by
      intro k s' f' h
      exact mWindowStep_returns_clean w n yBase e (Tfam k) hw hsrc (fun v => hbound k v)
        k s' f' h.2 h.1)
    numWin s f ⟨hInv, hs⟩
  unfold rowLoop1Fold
  exact hbridge.1

/-============================================================================
  PART 6 -- RESIDUE CONNECTION: with `Tfam k := windowDlog D w`, the fold sum equals
  the windowed dlog sum, and `dlog_value_heart_windowed` reconstructs the loop1 residue.
============================================================================-/

/-- `windowDlog D w k v` fits in `2^(n+2)` under the no-overflow envelope needed for the
    table bound of the fold: we require it directly as a hypothesis (`hTb`).  This is the
    per-entry table bound that `rowLoop1Fold_accumulates` consumes. -/
theorem rowLoop1Fold_dlog_accumulates
    (w n yBase e numWin : Nat) (D : Nat → Nat)
    (hw : 0 < w) (hsrc : adder_n_qubits (n + 2) + 2 * w + 1 ≤ yBase)
    (hTb : ∀ k v, FormalRV.CFS.windowDlog D w k v < 2 ^ (n + 2)) :
    ∀ s f, s < 2 ^ (n + 2) → MWindowInv w n yBase e s f →
      MWindowInv w n yBase e
          ((s + (Finset.range numWin).sum
              (fun k => FormalRV.CFS.windowDlog D w k (windowVal w e k))) % 2 ^ (n + 2))
          (EGate.applyNat
            (rowLoop1Fold w n (fun k => FormalRV.CFS.windowDlog D w k) yBase numWin) f) :=
  rowLoop1Fold_accumulates w n yBase e numWin (fun k => FormalRV.CFS.windowDlog D w k) hw hsrc hTb

/-- **★ (C) THE loop1 RESIDUE ON THE WINDOWED FOLD OBJECT.**  Instantiating the fold table
    with `windowDlog D w` and assuming the accumulated windowed dlog sum does NOT overflow
    `2^(n+2)` (`hnw`), the accumulator of the windowed row (started from a clean `s = 0`
    input) holds the TRUE windowed dlog sum

        `Sum_{k<numWin} windowDlog D w k (windowVal w e k)`,

    which `CFS.dlog_value_heart_windowed` maps (raised through `gp` mod `pj`) to the loop1
    residue `modexpProd g N (numWin*w) e % pj`.

    Concretely: on the `MWindowInv`-clean `s = 0` input, the accumulator equals the sum
    (mod `2^(n+2)`); the no-overflow `hnw` drops the mod; and the dlog value-heart
    reconstructs the residue.  So the SAME windowed-fold circuit object realizes the loop1
    residue `gp^(dlogSum % (pj-1)) % pj = modexpProd g N (numWin*w) e % pj`. -/
theorem rowLoop1Fold_residue
    (w n yBase e numWin : Nat) (D : Nat → Nat)
    (g N pj gp : Nat)
    (hw : 0 < w) (hsrc : adder_n_qubits (n + 2) + 2 * w + 1 ≤ yBase)
    (hTb : ∀ k v, FormalRV.CFS.windowDlog D w k v < 2 ^ (n + 2))
    (hpj : Nat.Prime pj) (hgp : Nat.Coprime gp pj)
    (hD : ∀ k, k < numWin * w → gp ^ (D k) % pj = FormalRV.CFS.Mconst g N k % pj)
    -- NO-OVERFLOW: the accumulated windowed dlog sum stays below `2^(n+2)`.
    (hnw : (Finset.range numWin).sum
            (fun k => FormalRV.CFS.windowDlog D w k (windowVal w e k)) < 2 ^ (n + 2))
    -- The clean `s = 0` input.
    (f : Nat → Bool) (hf : MWindowInv w n yBase e 0 f) :
    -- (i) the register decodes to the TRUE windowed dlog sum:
    (∀ q, q < adder_n_qubits (n + 2) →
        EGate.applyNat (rowLoop1Fold w n (fun k => FormalRV.CFS.windowDlog D w k) yBase numWin) f q
          = adder_input_F (n + 2) 0
              ((Finset.range numWin).sum
                (fun k => FormalRV.CFS.windowDlog D w k (windowVal w e k))) q)
    -- (ii) that sum reconstructs the loop1 residue:
    ∧ gp ^ ((Finset.range numWin).sum
          (fun k => FormalRV.CFS.windowDlog D w k ((e / 2 ^ (k * w)) % 2 ^ w)) % (pj - 1)) % pj
        = FormalRV.CFS.modexpProd g N (numWin * w) e % pj := by
  have hpow : 0 < 2 ^ (n + 2) := by positivity
  -- Run the fold from `s = 0`.
  have hacc := rowLoop1Fold_dlog_accumulates w n yBase e numWin D hw hsrc hTb 0 f hpow hf
  obtain ⟨hLoop, _⟩ := hacc
  obtain ⟨hblock, _, _, _⟩ := hLoop
  -- The accumulated `(0 + sum) % 2^(n+2)` = sum (no overflow).
  have hsumeq : (0 + (Finset.range numWin).sum
      (fun k => FormalRV.CFS.windowDlog D w k (windowVal w e k))) % 2 ^ (n + 2)
      = (Finset.range numWin).sum
          (fun k => FormalRV.CFS.windowDlog D w k (windowVal w e k)) := by
    rw [Nat.zero_add, Nat.mod_eq_of_lt hnw]
  refine ⟨?_, ?_⟩
  · -- (i) register decodes to the true sum
    intro q hq
    have := hblock q hq
    rwa [hsumeq] at this
  · -- (ii) residue reconstruction (windowVal unfolds to the dlog_value_heart form)
    have hres := FormalRV.CFS.dlog_value_heart_windowed g N pj numWin w e gp D hpj hgp hD
    -- `windowVal w e k = (e / 2^(k*w)) % 2^w` definitionally.
    simpa only [windowVal] using hres

/-============================================================================
  PART 7 -- NON-VACUITY: the windowed invariant is satisfiable (tiny concrete params).
============================================================================-/

/-- The literal clean windowed input: adder block encodes accumulator `s`, control set,
    ADDRESS CLEAN (`v = 0`), ancillas clean, and the exponent register (at `yBase`) holds
    `e` window by window.  (`yBase = adder_n_qubits(n+2) + 2w + 1`, just above the whole
    Gidney step footprint.) -/
def mWindowFoldInput (w n yBase e s : Nat) : Nat → Bool := fun q =>
  if q < adder_n_qubits (n + 2) then adder_input_F (n + 2) 0 s q
  else if q = gLookCtrl w n then true
  else if yBase ≤ q ∧ (q - yBase) % w < w then (windowVal w e ((q - yBase) / w)).testBit ((q - yBase) % w)
  else false

/-- **NON-VACUITY.**  With `yBase = adder_n_qubits(n+2) + 2w + 1` (`0 < w`), the literal
    clean windowed input `mWindowFoldInput` satisfies `MWindowInv` for accumulator `s`.  So
    the windowed-fold hypotheses are not vacuous. -/
theorem MWindowInv_witness (w n e s : Nat) (hw : 0 < w) :
    MWindowInv w n (adder_n_qubits (n + 2) + 2 * w + 1) e s
      (mWindowFoldInput w n (adder_n_qubits (n + 2) + 2 * w + 1) e s) := by
  set yBase := adder_n_qubits (n + 2) + 2 * w + 1 with hyb
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · -- adder block
    intro q hq; simp only [mWindowFoldInput]; rw [if_pos hq]
  · -- control
    have hge : ¬ gLookCtrl w n < adder_n_qubits (n + 2) := by simp only [gLookCtrl]; omega
    simp only [mWindowFoldInput]; rw [if_neg hge]; simp
  · -- address CLEAN = 0.testBit i = false
    intro i hi
    have hge : ¬ gLookAddr n i < adder_n_qubits (n + 2) := by simp only [gLookAddr]; omega
    have hnc : gLookAddr n i ≠ gLookCtrl w n := by simp only [gLookAddr, gLookCtrl]; omega
    -- gLookAddr n i = adder_n_qubits(n+2) + i < yBase, so the exponent branch is false
    have hnexp : ¬ (yBase ≤ gLookAddr n i ∧ (gLookAddr n i - yBase) % w < w) := by
      intro ⟨h1, _⟩; simp only [gLookAddr] at h1; omega
    simp only [mWindowFoldInput]
    rw [if_neg hge, if_neg hnc, if_neg hnexp, Nat.zero_testBit]
  · -- ancillas clean
    intro i hi
    have hge : ¬ gLookAnc w n i < adder_n_qubits (n + 2) := by simp only [gLookAnc]; omega
    have hnc : gLookAnc w n i ≠ gLookCtrl w n := by simp only [gLookAnc, gLookCtrl]; omega
    have hnexp : ¬ (yBase ≤ gLookAnc w n i ∧ (gLookAnc w n i - yBase) % w < w) := by
      intro ⟨h1, _⟩; simp only [gLookAnc] at h1; omega
    simp only [mWindowFoldInput]
    rw [if_neg hge, if_neg hnc, if_neg hnexp]
  · -- exponent holds e
    intro k i hi
    have hnb : ¬ yBase + k * w + i < adder_n_qubits (n + 2) := by omega
    have hnc : yBase + k * w + i ≠ gLookCtrl w n := by simp only [gLookCtrl]; omega
    have hle : yBase ≤ yBase + k * w + i := by omega
    have hsub : (yBase + k * w + i) - yBase = k * w + i := by omega
    have hmodlt : ((yBase + k * w + i) - yBase) % w < w := by rw [hsub]; exact Nat.mod_lt _ hw
    have hex : yBase ≤ yBase + k * w + i ∧ ((yBase + k * w + i) - yBase) % w < w := ⟨hle, hmodlt⟩
    simp only [mWindowFoldInput]
    rw [if_neg hnb, if_neg hnc, if_pos hex]
    -- index arithmetic: (k*w+i)/w = k, (k*w+i)%w = i
    have hdiv : ((yBase + k * w + i) - yBase) / w = k := by
      rw [hsub]; rw [Nat.add_comm (k * w) i, Nat.add_mul_div_right _ _ hw,
        Nat.div_eq_of_lt hi, Nat.zero_add]
    have hmod : ((yBase + k * w + i) - yBase) % w = i := by
      rw [hsub, Nat.add_comm (k * w) i, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
    rw [hdiv, hmod]

/-! ## Verification gate -- every headline axiom-clean {propext, Classical.choice, Quot.sound}. -/

#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop1Fold.windowVal_lt
#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop1Fold.mWindowStep_returns_clean
#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop1Fold.toffoli_rowLoop1Fold
#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop1Fold.rowLoop1Fold_accumulates
#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop1Fold.rowLoop1Fold_dlog_accumulates
#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop1Fold.rowLoop1Fold_residue
#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop1Fold.MWindowInv_witness

end FormalRV.Audit.Gidney2025.RealModexpLoop1Fold
