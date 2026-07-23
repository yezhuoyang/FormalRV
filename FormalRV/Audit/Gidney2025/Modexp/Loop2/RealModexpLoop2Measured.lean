/-
  FormalRV.Audit.Gidney2025.RealModexpLoop2Measured
  ==============================================================================
  MILESTONE 2, piece 2 (MEASURED n-track) -- port loop2 (the mod-(pj-1) dlog
  REDUCTION) to the MEASURED / EGate.toffoli count track, UNIFYING it with loop1's
  measured track.  (arXiv:2505.15917)

  ## The approach -- TRANSPORT-REUSE (do NOT re-prove the value from scratch)

  The MEASURED mod-N lookup-add step `measModNLookupAddStep` (the unitary
  `modNLookupAddStep` with its two uncompute reads replaced by measurement-clears
  `mz`) is ALREADY proven EQUAL to the unitary step on any clean loaded-addend
  input by `measModNLookupAddStep_applyNat_eq` (MeasuredWindowedModN.lean:243) --
  and that transport is GENERAL in the table `T`: it needs ONLY `T v < N`, NOT the
  multiplicative form.  So we:

    1. define the general-table MEASURED window step `measWindowedModNStepT`
       (copy ; measured-mod-N-lookup-add(Tfam j) ; copy) -- the `EGate` analogue of
       `RealModexpLoop2.windowedModNStepT`;
    2. fold it into `measWindowedModNMulT` and instantiate `rowLoop2Measured` at the
       loop2 dlog table (`Tfam j := windowDlog D w1 j`, `N := pj - 1`);
    3. prove the per-window step transport `measWindowedModNStepT_eq` (the copies are
       identical; the middle steps agree by `measModNLookupAddStep_applyNat_eq` after
       `copyWindow` loads the address = window digit, the clean-entry hyps coming from
       `ModNStepInv`);  requires `hTred : forall j v, Tfam j v < N` for the `T v < N`
       side-condition;
    4. fold-transport `rowLoop2Measured_eq_cuccaro` (measured fold = cuccaro fold on
       the clean input, by induction using the unitary `modNStepInvT_fold` to carry
       the invariant -- mirrors `measWindowedModNMul_eq`);
    5. REUSE the cuccaro value `loop2ReduceFold_value` / `loop2_residue` VERBATIM
       through that equality:  `rowLoop2Measured_value` (reduced dlog sum) and
       `rowLoop2Measured_residue` (gp^acc mod pj = modexpProd mod pj, UNCONDITIONAL);
    6. COUNT -- `toffoli_rowLoop2Measured = numWin * (4*w*2^w + 8*bits)` (HONEST
       measured n-track), via `toffoli_measModNLookupAddStep` + T-free copies.

  ## Count (HONEST -- the MEASURED n-track)

  The measured step saves the two uncompute reads (`4*w*2^w` Toffoli / window) versus
  the cuccaro loop2 step's `8*w*2^w + 8*bits`: the measured per-window Toffoli cost is
  `4*w*2^w + 8*bits`.  It STILL GROWS beyond loop1's per-window cost (a reduction adds
  the compare + conditional-subtract + register-compare gadgets); we do NOT force-carry
  loop1's `736656750`.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.
  ASCII-only comments (the Unicode below is only in the reused vocabulary already
  present in the imported modules).
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Audit.Gidney2025.Modexp.Loop2.RealModexpLoop2
import FormalRV.Shor.MeasuredWindowedModN
import FormalRV.Shor.CFS.DlogWindowed

namespace FormalRV.Audit.Gidney2025.RealModexpLoop2Measured

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor
open FormalRV.Shor.WindowedCircuit
open FormalRV.Shor.MeasUncompute
open FormalRV.Shor.MeasuredWindowedModN
open FormalRV.CFS
open FormalRV.Audit.Gidney2025.RealModexpLoop2

/-============================================================================
  PART 1 -- The general-table MEASURED window step and its fold.
============================================================================-/

/-- **General-table MEASURED per-window mod-N lookup-add step.**  The `EGate`
    analogue of `RealModexpLoop2.windowedModNStepT`: copy window `j` in, MEASURED
    mod-N lookup-add of the row `Tfam j`, copy window `j` out.  (`measWindowedModNStep`
    with the baked `WindowedArith.tableValue a N w j` replaced by the family `Tfam j`.)
    The two `copyWindow`s are T-free; the measured step's two uncompute reads are
    `mz`-clears (cost 0 Toffoli). -/
def measWindowedModNStepT (w bits N : Nat) (Tfam : Nat → Nat → Nat)
    (q_start yBase flagPos j : Nat) : EGate :=
  EGate.seq (EGate.base (copyWindow w yBase j))
    (EGate.seq (measModNLookupAddStep w bits N (Tfam j) q_start flagPos)
      (EGate.base (copyWindow w yBase j)))

/-- **General-table MEASURED windowed multiplier** (fold of the general-table measured
    window steps).  The `EGate` analogue of `RealModexpLoop2.windowedModNMulT`. -/
def measWindowedModNMulT (w bits N : Nat) (Tfam : Nat → Nat → Nat)
    (q_start yBase flagPos numWin : Nat) : EGate :=
  (List.range numWin).foldl
    (fun g j => EGate.seq g (measWindowedModNStepT w bits N Tfam q_start yBase flagPos j))
    (EGate.base Gate.I)

/-- **loop2's MEASURED reduce circuit.**  The general-table measured windowed
    multiplier at the standard Cuccaro layout, with the loop2 dlog table family
    `Tfam j := windowDlog D w1 j` and modulus `N := pj - 1`.  Same layout as
    `RealModexpLoop2.loop2ReduceFold` -- so the value transports verbatim -- but on
    the measured `EGate` (the measurement-uncompute n-track). -/
def rowLoop2Measured (D : Nat → Nat) (w1 w bits pj numWin : Nat) : EGate :=
  measWindowedModNMulT w bits (pj - 1) (fun j => windowDlog D w1 j)
    (1 + 2 * w) (1 + 2 * w + (2 * bits + 1))
    (1 + 2 * w + (2 * bits + 1) + numWin * w) numWin

/-- **loop2's MEASURED reduce circuit at an ARBITRARY base `q_start yBase flagPos`**
    (the PLACEABLE loop2).  The general-table measured windowed multiplier with the
    loop2 dlog family `Tfam j := windowDlog D w1 j` and modulus `N := pj - 1`, folded
    over `numWin` windows -- but with the adder block / y-register / flag placed at the
    base parameters `q_start / yBase / flagPos` instead of the hard-coded loop2 layout.
    `rowLoop2Measured D w1 w bits pj numWin`
      `= rowLoop2MeasuredAt D w1 w bits pj numWin (1+2*w) (1+2*w+(2*bits+1))
           (1+2*w+(2*bits+1)+numWin*w)`
    (defeq -- both unfold to the same `measWindowedModNMulT`), so the `At`-variant simply
    passes the base through.  This makes loop2 placeable at a base disjoint from loop3. -/
def rowLoop2MeasuredAt (D : Nat → Nat) (w1 w bits pj numWin : Nat)
    (q_start yBase flagPos : Nat) : EGate :=
  measWindowedModNMulT w bits (pj - 1) (fun j => windowDlog D w1 j)
    q_start yBase flagPos numWin

/-- `rowLoop2MeasuredAt` at the loop2 layout is definitionally `rowLoop2Measured`. -/
theorem rowLoop2MeasuredAt_at_default (D : Nat → Nat) (w1 w bits pj numWin : Nat) :
    rowLoop2MeasuredAt D w1 w bits pj numWin (1 + 2 * w) (1 + 2 * w + (2 * bits + 1))
        (1 + 2 * w + (2 * bits + 1) + numWin * w)
      = rowLoop2Measured D w1 w bits pj numWin := rfl

/-============================================================================
  PART 2 -- Per-window step transport (measured = cuccaro on a clean state).

  Mirrors `MeasuredWindowedModN.measWindowedModNStep_eq` (line 401), with the baked
  table `WindowedArith.tableValue a N w j` replaced by the family `Tfam j`, the
  unitary side being `RealModexpLoop2.windowedModNStepT`, and the `T v < N`
  side-condition supplied by `hTred` (not by `Nat.mod_lt`).
============================================================================-/

/-- **Step-level transport.**  On any `ModNStepInv` state (accumulator `s < N`), the
    general-table MEASURED window step equals the general-table CUCCARO window step,
    provided every table entry is `< N` (`hTred`). -/
theorem measWindowedModNStepT_eq (w bits N numWin y : Nat) (Tfam : Nat → Nat → Nat)
    (hw : 0 < w) (hN_pos : 0 < N) (hN2 : 2 * N ≤ 2 ^ bits)
    (hTred : ∀ j v, Tfam j v < N)
    (j : Nat) (hj : j < numWin) (s : Nat) (hs : s < N) (g : Nat → Bool)
    (hg : ModNStepInv w bits numWin y s g) :
    EGate.applyNat (measWindowedModNStepT w bits N Tfam (1 + 2 * w)
        (1 + 2 * w + (2 * bits + 1))
        (1 + 2 * w + (2 * bits + 1) + numWin * w) j) g
      = Gate.applyNat (windowedModNStepT w bits N Tfam (1 + 2 * w)
        (1 + 2 * w + (2 * bits + 1))
        (1 + 2 * w + (2 * bits + 1) + numWin * w) j) g := by
  obtain ⟨hF, hD, hC, hG, hV⟩ := hg
  have hjw_le : j * w + w ≤ numWin * w := by
    have h1 : (j + 1) * w ≤ numWin * w := Nat.mul_le_mul_right w (by omega)
    have h2 : (j + 1) * w = j * w + w := by ring
    omega
  -- pre-copyWindow facts (from the invariant frame + the clean input)
  have hg_ctrl : g ulookup_ctrl_idx = true := by
    rw [hF ulookup_ctrl_idx (by unfold inBlock ulookup_ctrl_idx; omega)
          (by unfold ulookup_ctrl_idx; omega)]
    exact mulInputOf_ctrl cuccaroAdder w bits numWin y
  have hg_addr : ∀ i, i < w → g (ulookup_address_idx i) = false := fun i hi => by
    rw [hF _ (by unfold inBlock ulookup_address_idx; omega) (by unfold ulookup_address_idx; omega)]
    exact mulInputOf_low cuccaroAdder w bits numWin y _
      (by unfold ulookup_ctrl_idx ulookup_address_idx; omega) (by unfold ulookup_address_idx; omega)
  have hg_and : ∀ i, i < w → g (ulookup_and_idx i) = false := fun i hi => by
    rw [hF _ (by unfold inBlock ulookup_and_idx; omega) (by unfold ulookup_and_idx; omega)]
    exact mulInputOf_low cuccaroAdder w bits numWin y _
      (by unfold ulookup_ctrl_idx ulookup_and_idx; omega) (by unfold ulookup_and_idx; omega)
  have hg_y : ∀ i, i < w →
      g ((1 + 2 * w + (2 * bits + 1)) + j * w + i)
        = encodeReg (1 + 2 * w + (2 * bits + 1)) (numWin * w) y
            ((1 + 2 * w + (2 * bits + 1)) + j * w + i) := fun i hi => by
    rw [hF _ (by unfold inBlock; omega) (by omega)]
    exact mulInputOf_eq_encodeReg cuccaroAdder w bits numWin y _ (by unfold ulookup_ctrl_idx; omega)
  have hctrl_addr : ∀ i k, i < w → k < w →
      (1 + 2 * w + (2 * bits + 1)) + j * w + i ≠ ulookup_address_idx k :=
    ctrl_ne_addr_of_le_yBase w (1 + 2 * w + (2 * bits + 1)) j (by omega)
  -- copyWindow g = the inner step's clean input (`cw`)
  set cw := Gate.applyNat (copyWindow w (1 + 2 * w + (2 * bits + 1)) j) g with hcw
  have hcw_frame : ∀ p, (∀ i, i < w → p ≠ ulookup_address_idx i) → cw p = g p :=
    fun p hp => copyWindow_frame w (1 + 2 * w + (2 * bits + 1)) j g p hp
  have hcw_addr : ∀ i, i < w → cw (ulookup_address_idx i) = (WindowedArith.window w y j).testBit i :=
    fun i hi => copyWindow_loads_window w (1 + 2 * w + (2 * bits + 1)) numWin y j g
      hctrl_addr hg_addr hg_y hj i hi
  have hcw_ctrl : cw ulookup_ctrl_idx = true := by
    rw [hcw_frame _ (fun i hi => by unfold ulookup_ctrl_idx ulookup_address_idx; omega)]; exact hg_ctrl
  have hcw_and : ∀ i, i < w → cw (ulookup_and_idx i) = false := fun i hi => by
    rw [hcw_frame _ (fun k hk => by unfold ulookup_and_idx ulookup_address_idx; omega)]; exact hg_and i hi
  have hcw_addend : ∀ k, k < bits → cw (addendIdx (1 + 2 * w) k) = false := fun k hk => by
    rw [hcw_frame _ (fun i hi => by unfold addendIdx ulookup_address_idx; omega)]; exact hD k hk
  have hcw_acc : ∀ i, i < bits → cw (1 + 2 * w + 2 * i + 1) = s.testBit i := fun i hi => by
    rw [hcw_frame _ (fun k hk => by unfold ulookup_address_idx; omega)]; exact hV i hi
  have hcw_cin : cw (1 + 2 * w) = false := by
    rw [hcw_frame _ (fun k hk => by unfold ulookup_address_idx; omega)]; exact hC
  have hcw_flag : cw (1 + 2 * w + (2 * bits + 1) + numWin * w) = false := by
    rw [hcw_frame _ (fun k hk => by unfold ulookup_address_idx; omega)]; exact hG
  -- the measured=cuccaro step transport on `cw` (general table `Tfam j`), the T v < N
  -- side-condition supplied by `hTred` (NOT by `Nat.mod_lt`).
  have hinner := measModNLookupAddStep_applyNat_eq w bits N (Tfam j)
    (1 + 2 * w) (1 + 2 * w + (2 * bits + 1) + numWin * w) (WindowedArith.window w y j) s cw
    hw (WindowedArith.window_lt w y j) (by omega) hN_pos hN2 hs
    (hTred j _) (by omega)
    hcw_ctrl hcw_addr hcw_and hcw_addend hcw_acc hcw_cin hcw_flag
  unfold measWindowedModNStepT windowedModNStepT
  simp only [EGate.applyNat, Gate.applyNat_seq]
  rw [← hcw, hinner]

/-============================================================================
  PART 3 -- Fold transport (measured fold = cuccaro fold on the clean input).

  Mirrors `MeasuredWindowedModN.measWindowedModNMul_eq` (line 468); the invariant is
  carried by the general-table unitary `RealModexpLoop2.modNStepInvT_fold`, and each
  step agrees by `measWindowedModNStepT_eq`.
============================================================================-/

/-- **Fold transport.**  The general-table MEASURED windowed multiplier equals the
    general-table CUCCARO one (on the clean encoded input) for every prefix of
    `n ≤ numWin` windows. -/
theorem measWindowedModNMulT_eq (w bits N numWin y : Nat) (Tfam : Nat → Nat → Nat)
    (hw : 0 < w) (hN_pos : 0 < N) (hN2 : 2 * N ≤ 2 ^ bits)
    (hTred : ∀ j v, Tfam j v < N) :
    ∀ n, n ≤ numWin →
      EGate.applyNat (measWindowedModNMulT w bits N Tfam (1 + 2 * w)
          (1 + 2 * w + (2 * bits + 1))
          (1 + 2 * w + (2 * bits + 1) + numWin * w) n)
          (mulInputOf cuccaroAdder w bits numWin y)
        = Gate.applyNat (windowedModNMulT w bits N Tfam (1 + 2 * w)
          (1 + 2 * w + (2 * bits + 1))
          (1 + 2 * w + (2 * bits + 1) + numWin * w) n)
          (mulInputOf cuccaroAdder w bits numWin y) := by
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
    -- carry the invariant with the unitary general-table fold, then agree per step.
    have hinv := modNStepInvT_fold w bits N numWin y Tfam hw hN_pos hN2 hTred n hn'
    have hlt : windowedLookupFoldT N Tfam (WindowedArith.window w y) n 0 < N := by
      cases n with
      | zero => exact hN_pos
      | succ m => exact Nat.mod_lt _ hN_pos
    exact measWindowedModNStepT_eq w bits N numWin y Tfam hw hN_pos hN2 hTred n (by omega) _
      hlt _ hinv

/-============================================================================
  PART 3b -- q_start-GENERIC measured=cuccaro bridge (the ASSEMBLY ENABLER).

  `measWindowedModNStepT_eq` / `measWindowedModNMulT_eq` (PART 2/3) hard-code the
  loop2 base `q_start = 1 + 2*w`.  The composed assembly needs the loop objects at
  DISJOINT bases, so we generalize the bridge to an ARBITRARY `q_start` (with the
  layout constraints the step transport `measModNLookupAddStep_applyNat_eq` needs:
  the lookup ctrl/address/AND registers stay at absolute `0 / 1+2i / 1+2i+1`, so the
  adder block at `q_start` must sit ABOVE them, `2*w < q_start`; the y-register at
  `yBase` and the flag at `flagPos` above the block).

  The step-transport primitive `measModNLookupAddStep_applyNat_eq`
  (MeasuredWindowedModN.lean:243) is ALREADY `q_start`-parameterized, and the
  `copyWindow` lemmas are `yBase`-parameterized -- so the per-step transport
  generalizes by threading `q_start / yBase / flagPos` through them.  The ONLY object
  that hard-codes `1 + 2*w` is the CUCCARO-side fold invariant `ModNStepInv` /
  `mulInputOf` / `RealModexpLoop2.modNStepInvT_fold` (whose `~480`-line preservation
  proof pins every internal register at `1 + 2*w`).  So the FOLD bridge
  `measWindowedModNMulT_eq_at` is proven at arbitrary `q_start` MODULO the ONE named
  `q_start`-generic invariant provider `hinvfold` -- the `q_start`-generalization of
  `RealModexpLoop2.modNStepInvT_fold`.  `modNStepInvAt_of_default` discharges that
  provider at `q_start = 1 + 2*w` (so the original 1+2*w bridge is RE-DERIVABLE,
  `measWindowedModNMulT_eq_reAt`, confirming the generalization subsumes it).

  ADDITIVE: the existing PART-2/3 `1+2*w` theorems are UNCHANGED and still hold.
============================================================================-/

/-- **q_start-generic bundle of the register facts the step transport consumes.**
    The `1 + 2*w`-agnostic analogue of `ModNStepInv`: lookup ctrl/address/AND at
    absolute `0 / 1+2i / 1+2i+1`; adder block at `q_start` (with `2*w < q_start`);
    y-register at `yBase`; flag at `flagPos`.  Every field is exactly one of the
    `hcw_*`-derivation inputs of `measWindowedModNStepT_eq`, lifted off the base. -/
structure ModNStepInvAt (w bits N numWin y q_start yBase flagPos s : Nat)
    (g : Nat → Bool) : Prop where
  ctrl  : g ulookup_ctrl_idx = true
  addr  : ∀ i, i < w → g (ulookup_address_idx i) = false
  andc  : ∀ i, i < w → g (ulookup_and_idx i) = false
  yenc  : ∀ j i, j < numWin → i < w →
            g (yBase + j * w + i) = encodeReg yBase (numWin * w) y (yBase + j * w + i)
  addend : ∀ k, k < bits → g (addendIdx q_start k) = false
  acc   : ∀ i, i < bits → g (q_start + 2 * i + 1) = s.testBit i
  cin   : g q_start = false
  flag  : g flagPos = false

/-- **Step-level transport at ARBITRARY q_start.**  The `q_start`-generalization of
    `measWindowedModNStepT_eq`: on any `ModNStepInvAt` state the general-table MEASURED
    window step equals the CUCCARO window step, provided every table entry is `< N`
    (`hTred`) and the layout constraints hold (`2*w < q_start`, block/flag ordering).
    Threads `q_start / yBase / flagPos` through the already-`q_start`-parameterized
    `measModNLookupAddStep_applyNat_eq` and the `yBase`-parameterized `copyWindow`. -/
theorem measWindowedModNStepT_eq_at (w bits N numWin y : Nat) (Tfam : Nat → Nat → Nat)
    (q_start yBase flagPos : Nat)
    (hw : 0 < w) (hN_pos : 0 < N) (hN2 : 2 * N ≤ 2 ^ bits)
    (hTred : ∀ j v, Tfam j v < N)
    (hq : 2 * w < q_start) (hyBase : q_start + (2 * bits + 1) ≤ yBase)
    (hflag_hi : q_start + 2 * bits + 1 ≤ flagPos)
    (j : Nat) (hj : j < numWin) (s : Nat) (hs : s < N) (g : Nat → Bool)
    (hg : ModNStepInvAt w bits N numWin y q_start yBase flagPos s g) :
    EGate.applyNat (measWindowedModNStepT w bits N Tfam q_start yBase flagPos j) g
      = Gate.applyNat (windowedModNStepT w bits N Tfam q_start yBase flagPos j) g := by
  obtain ⟨hctrl, haddr, hand, hyenc, haddend, hacc, hcin, hflag⟩ := hg
  have hyBase2w : 2 * w ≤ yBase := by omega
  have hctrl_addr : ∀ i k, i < w → k < w → yBase + j * w + i ≠ ulookup_address_idx k :=
    ctrl_ne_addr_of_le_yBase w yBase j hyBase2w
  -- copyWindow g = the inner step's clean input (`cw`)
  set cw := Gate.applyNat (copyWindow w yBase j) g with hcw
  have hcw_frame : ∀ p, (∀ i, i < w → p ≠ ulookup_address_idx i) → cw p = g p :=
    fun p hp => copyWindow_frame w yBase j g p hp
  have hcw_addr : ∀ i, i < w → cw (ulookup_address_idx i) = (WindowedArith.window w y j).testBit i :=
    fun i hi => copyWindow_loads_window w yBase numWin y j g
      hctrl_addr haddr (fun i hi => hyenc j i hj hi) hj i hi
  have hcw_ctrl : cw ulookup_ctrl_idx = true := by
    rw [hcw_frame _ (fun i hi => by unfold ulookup_ctrl_idx ulookup_address_idx; omega)]; exact hctrl
  have hcw_and : ∀ i, i < w → cw (ulookup_and_idx i) = false := fun i hi => by
    rw [hcw_frame _ (fun k hk => by unfold ulookup_and_idx ulookup_address_idx; omega)]; exact hand i hi
  have hcw_addend : ∀ k, k < bits → cw (addendIdx q_start k) = false := fun k hk => by
    rw [hcw_frame _ (fun i hi => by unfold addendIdx ulookup_address_idx; omega)]; exact haddend k hk
  have hcw_acc : ∀ i, i < bits → cw (q_start + 2 * i + 1) = s.testBit i := fun i hi => by
    rw [hcw_frame _ (fun k hk => by unfold ulookup_address_idx; omega)]; exact hacc i hi
  have hcw_cin : cw q_start = false := by
    rw [hcw_frame _ (fun k hk => by unfold ulookup_address_idx; omega)]; exact hcin
  have hcw_flag : cw flagPos = false := by
    rw [hcw_frame _ (fun k hk => by unfold ulookup_address_idx; omega)]; exact hflag
  have hinner := measModNLookupAddStep_applyNat_eq w bits N (Tfam j)
    q_start flagPos (WindowedArith.window w y j) s cw
    hw (WindowedArith.window_lt w y j) hq hN_pos hN2 hs
    (hTred j _) hflag_hi
    hcw_ctrl hcw_addr hcw_and hcw_addend hcw_acc hcw_cin hcw_flag
  unfold measWindowedModNStepT windowedModNStepT
  simp only [EGate.applyNat, Gate.applyNat_seq]
  rw [← hcw, hinner]

/-- **Fold transport at ARBITRARY q_start** (the assembly enabler), on an arbitrary
    input `f`, MODULO the ONE named `q_start`-generic cuccaro invariant provider
    `hinvfold` -- the `q_start`-generalization of `RealModexpLoop2.modNStepInvT_fold`
    (whose default-base proof hard-codes `1+2*w`).  The `q_start`-generic residual is
     isolated to exactly this provider; everything else (step transport + fold splice)
    is `q_start`-generic here.  `modNStepInvAt_of_default` discharges `hinvfold` at the
    default base. -/
theorem measWindowedModNMulT_eq_at (w bits N numWin y : Nat) (Tfam : Nat → Nat → Nat)
    (q_start yBase flagPos : Nat) (f : Nat → Bool)
    (hw : 0 < w) (hN_pos : 0 < N) (hN2 : 2 * N ≤ 2 ^ bits)
    (hTred : ∀ j v, Tfam j v < N)
    (hq : 2 * w < q_start) (hyBase : q_start + (2 * bits + 1) ≤ yBase)
    (hflag_hi : q_start + 2 * bits + 1 ≤ flagPos)
    (hinvfold : ∀ n, n ≤ numWin →
      ModNStepInvAt w bits N numWin y q_start yBase flagPos
        (windowedLookupFoldT N Tfam (WindowedArith.window w y) n 0)
        (Gate.applyNat (windowedModNMulT w bits N Tfam q_start yBase flagPos n) f)) :
    ∀ n, n ≤ numWin →
      EGate.applyNat (measWindowedModNMulT w bits N Tfam q_start yBase flagPos n) f
        = Gate.applyNat (windowedModNMulT w bits N Tfam q_start yBase flagPos n) f := by
  intro n
  induction n with
  | zero =>
    intro _
    simp [measWindowedModNMulT, windowedModNMulT, EGate.applyNat, Gate.applyNat_I]
  | succ n ih =>
    intro hn
    have hn' : n ≤ numWin := by omega
    have hsplit_m : measWindowedModNMulT w bits N Tfam q_start yBase flagPos (n + 1)
        = EGate.seq (measWindowedModNMulT w bits N Tfam q_start yBase flagPos n)
            (measWindowedModNStepT w bits N Tfam q_start yBase flagPos n) := by
      unfold measWindowedModNMulT
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hsplit_u : windowedModNMulT w bits N Tfam q_start yBase flagPos (n + 1)
        = Gate.seq (windowedModNMulT w bits N Tfam q_start yBase flagPos n)
            (windowedModNStepT w bits N Tfam q_start yBase flagPos n) := by
      unfold windowedModNMulT
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hsplit_m, hsplit_u]
    simp only [EGate.applyNat, Gate.applyNat_seq]
    rw [ih hn']
    have hinv := hinvfold n hn'
    have hlt : windowedLookupFoldT N Tfam (WindowedArith.window w y) n 0 < N := by
      cases n with
      | zero => exact hN_pos
      | succ m => exact Nat.mod_lt _ hN_pos
    exact measWindowedModNStepT_eq_at w bits N numWin y Tfam q_start yBase flagPos
      hw hN_pos hN2 hTred hq hyBase hflag_hi n (by omega) _ hlt _ hinv

/-- **q_start-generic single-window preservation (the ~480-line residual, DISCHARGED).**
    The `q_start`-generalization of `RealModexpLoop2.modNStepInvT_step` (which hard-codes
    the accumulator base `1 + 2*w`, y-register base `1 + 2*w + (2*bits+1)`, and flag
    `1 + 2*w + (2*bits+1) + numWin*w`).  Threads `q_start / yBase / flagPos` through the
    already-`q_start`-parameterized adder / QROM-read / reduce / register-compare pieces,
    consuming and producing the `q_start`-generic bundle `ModNStepInvAt` (whose eight
    explicit register facts stand in for the default `ModNStepInv`'s frame-against-
    `mulInputOf`).  The lookup ctrl/address/AND registers stay at absolute `0 / 1+2i /
    1+2i+1`; only the adder accumulator/addend/carry, the y-register, and the flag shift
    to `q_start`-based positions (the layout hyps `2*w < q_start`, `q_start + (2*bits+1) <=
    yBase`, `q_start + 2*bits+1 <= flagPos` give every internal omega fact). -/
theorem modNStepInvT_step_at (w bits N numWin y : Nat) (Tfam : Nat → Nat → Nat)
    (q_start yBase flagPos : Nat)
    (hw : 0 < w) (hN_pos : 0 < N) (hN2 : 2 * N ≤ 2 ^ bits)
    (hT_lt : ∀ j v, Tfam j v < N)
    (hq : 2 * w < q_start) (hyBase : q_start + (2 * bits + 1) ≤ yBase)
    (hflag_hi : q_start + 2 * bits + 1 ≤ flagPos)
    (hflag_y : yBase + numWin * w ≤ flagPos)
    (j : Nat) (hj : j < numWin) (s : Nat) (hs : s < N) (g : Nat → Bool)
    (hg : ModNStepInvAt w bits N numWin y q_start yBase flagPos s g) :
    ModNStepInvAt w bits N numWin y q_start yBase flagPos
      ((s + Tfam j (WindowedArith.window w y j)) % N)
      (Gate.applyNat
        (windowedModNStepT w bits N Tfam q_start yBase flagPos j) g) := by
  obtain ⟨hg_ctrl, hg_addr, hg_and, hg_yenc, hg_addend, hg_acc, hg_cin, hg_flag⟩ := hg
  -- The four inline register facts, taken directly off the `ModNStepInvAt` bundle.
  have hg_y : ∀ i, i < w →
      g (yBase + j * w + i)
        = encodeReg yBase (numWin * w) y (yBase + j * w + i) := fun i hi => hg_yenc j i hj hi
  -- -- Values -------------------------------------------------------------
  have hv : WindowedArith.window w y j < 2 ^ w := WindowedArith.window_lt w y j
  have ht_lt : Tfam j (WindowedArith.window w y j) < N := hT_lt j _
  -- -- Standing position facts --------------------------------------------
  have hjw_le : j * w + w ≤ numWin * w := by
    have h1 : (j + 1) * w ≤ numWin * w := Nat.mul_le_mul_right w (by omega)
    have h2 : (j + 1) * w = j * w + w := by ring
    omega
  have hyBase2w : 2 * w ≤ yBase := by omega
  have hctrl_addr : ∀ i k, i < w → k < w →
      yBase + j * w + i ≠ ulookup_address_idx k :=
    ctrl_ne_addr_of_le_yBase w yBase j hyBase2w
  have hpos_high : ∀ k, k < bits → 2 * w < addendIdx q_start k := by
    intro k hk
    unfold addendIdx
    omega
  have hpos_inj : ∀ k l, k < bits → l < bits →
      addendIdx q_start k = addendIdx q_start l → k = l := by
    intro k l _ _ h
    unfold addendIdx at h
    omega
  have hflag_out : flagPos < q_start ∨ q_start + 2 * bits + 1 ≤ flagPos := Or.inr hflag_hi
  -- -- Expose the nine-fold composition -----------------------------------
  simp only [windowedModNStepT, modNLookupAddStep, Gate.applyNat_seq]
  set g1 : Nat → Bool :=
    Gate.applyNat (copyWindow w yBase j) g with hg1def
  set g2 : Nat → Bool :=
    Gate.applyNat (lookupReadAt w (addendIdx q_start) bits (Tfam j)) g1 with hg2def
  set g3 : Nat → Bool :=
    Gate.applyNat (cuccaro_n_bit_adder_full bits q_start) g2 with hg3def
  set g4 : Nat → Bool :=
    Gate.applyNat (lookupReadAt w (addendIdx q_start) bits (Tfam j)) g3 with hg4def
  set g5 : Nat → Bool :=
    Gate.applyNat (modNReduceFlag bits q_start N flagPos) g4 with hg5def
  set g6 : Nat → Bool :=
    Gate.applyNat (lookupReadAt w (addendIdx q_start) bits (Tfam j)) g5 with hg6def
  set g7 : Nat → Bool :=
    Gate.applyNat (regCompareXor bits q_start flagPos) g6 with hg7def
  set g8 : Nat → Bool :=
    Gate.applyNat (lookupReadAt w (addendIdx q_start) bits (Tfam j)) g7 with hg8def
  -- -- g1 = copyWindow: the address register receives the window digit ----
  have hg1_frame : ∀ p, (∀ i, i < w → p ≠ ulookup_address_idx i) → g1 p = g p :=
    fun p hp => copyWindow_frame w yBase j g p hp
  have hg1_addr : ∀ i, i < w →
      g1 (ulookup_address_idx i) = (WindowedArith.window w y j).testBit i :=
    fun i hi => copyWindow_loads_window w yBase numWin y j g
      hctrl_addr hg_addr hg_y hj i hi
  have hg1_ctrl : g1 ulookup_ctrl_idx = true := by
    rw [hg1_frame _ (fun i hi => by unfold ulookup_ctrl_idx ulookup_address_idx; omega)]
    exact hg_ctrl
  have hg1_and : ∀ i, i < w → g1 (ulookup_and_idx i) = false := by
    intro i hi
    rw [hg1_frame _ (fun k hk => by unfold ulookup_and_idx ulookup_address_idx; omega)]
    exact hg_and i hi
  have hg1_read : ∀ i, i < bits → g1 (addendIdx q_start i) = false := by
    intro i hi
    rw [hg1_frame _ (fun k hk => by unfold addendIdx ulookup_address_idx; omega)]
    exact hg_addend i hi
  have hg1_tgt : ∀ i, i < bits → g1 (q_start + 2 * i + 1) = s.testBit i := by
    intro i hi
    rw [hg1_frame _ (fun k hk => by unfold ulookup_address_idx; omega)]
    exact hg_acc i hi
  have hg1_cin : g1 q_start = false := by
    rw [hg1_frame _ (fun k hk => by unfold ulookup_address_idx; omega)]
    exact hg_cin
  have hg1_flag : g1 flagPos = false := by
    rw [hg1_frame _ (fun k hk => by unfold ulookup_address_idx; omega)]
    exact hg_flag
  have hg1_y : ∀ i, i < w →
      g1 (yBase + j * w + i)
        = encodeReg yBase (numWin * w) y (yBase + j * w + i) := by
    intro i hi
    rw [hg1_frame _ (fun k hk => hctrl_addr i k hi hk)]
    exact hg_y i hi
  -- -- g2 = QROM read: the table row lands in the addend register ---------
  have hg2_frame : ∀ p, (∀ k, k < bits → p ≠ addendIdx q_start k) → g2 p = g1 p :=
    fun p hp => lookupReadAt_frame w bits (Tfam j)
      (addendIdx q_start) g1 hpos_high p hp
  have hg2_read : ∀ i, i < bits →
      g2 (addendIdx q_start i)
        = (Tfam j (WindowedArith.window w y j)).testBit i := by
    intro i hi
    rw [hg2def,
        lookupReadAt_selects_word w bits (Tfam j)
          (addendIdx q_start) g1 (WindowedArith.window w y j)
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
  have hg2_tgt : ∀ i, i < bits → g2 (q_start + 2 * i + 1) = s.testBit i := by
    intro i hi
    rw [hg2_frame _ (fun k hk => by unfold addendIdx; omega)]
    exact hg1_tgt i hi
  have hg2_cin : g2 q_start = false := by
    rw [hg2_frame _ (fun k hk => by unfold addendIdx; omega)]
    exact hg1_cin
  have hg2_flag : g2 flagPos = false := by
    rw [hg2_frame _ (fun k hk => by unfold addendIdx; omega)]
    exact hg1_flag
  have hg2_y : ∀ i, i < w →
      g2 (yBase + j * w + i)
        = encodeReg yBase (numWin * w) y (yBase + j * w + i) := by
    intro i hi
    rw [hg2_frame _ (fun k hk => by unfold addendIdx; omega)]
    exact hg1_y i hi
  -- -- g3 = the adder: acc <- s + t (no overflow: s + t < 2N <= 2^bits) -----
  have hg3_frame : ∀ p, p < q_start ∨ q_start + 2 * bits + 1 ≤ p →
      g3 p = g2 p := by
    intro p hp
    rcases hp with h | h
    · exact cuccaro_n_bit_adder_full_frame_below bits q_start g2 p h
    · exact cuccaro_n_bit_adder_full_frame_above bits q_start g2 p h
  have hg3_tgt : ∀ i, i < bits →
      g3 (q_start + 2 * i + 1)
        = (s + Tfam j (WindowedArith.window w y j)).testBit i := by
    intro i hi
    show Gate.applyNat (cuccaro_n_bit_adder_full bits q_start) g2
        (q_start + 2 * i + 1) = _
    exact cuccaro_adder_sum_bits_general bits q_start s
      (Tfam j (WindowedArith.window w y j)) g2
      hg2_cin hg2_tgt hg2_read i hi
  have hg3_read : ∀ i, i < bits →
      g3 (addendIdx q_start i)
        = (Tfam j (WindowedArith.window w y j)).testBit i := by
    intro i hi
    show Gate.applyNat (cuccaro_n_bit_adder_full bits q_start) g2
        (q_start + 2 * i + 2) = _
    rw [(cuccaro_n_bit_adder_full_correct bits q_start g2).2.2 i hi]
    exact hg2_read i hi
  have hg3_cin : g3 q_start = false := by
    show Gate.applyNat (cuccaro_n_bit_adder_full bits q_start) g2 q_start = _
    rw [(cuccaro_n_bit_adder_full_correct bits q_start g2).1]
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
  have hg3_flag : g3 flagPos = false := by
    rw [hg3_frame _ (by omega)]
    exact hg2_flag
  have hg3_y : ∀ i, i < w →
      g3 (yBase + j * w + i)
        = encodeReg yBase (numWin * w) y (yBase + j * w + i) := by
    intro i hi
    rw [hg3_frame _ (by omega)]
    exact hg2_y i hi
  -- -- g4 = QROM read again: the addend register is cleared ---------------
  have hg4_frame : ∀ p, (∀ k, k < bits → p ≠ addendIdx q_start k) → g4 p = g3 p :=
    fun p hp => lookupReadAt_frame w bits (Tfam j)
      (addendIdx q_start) g3 hpos_high p hp
  have hg4_read : ∀ i, i < bits → g4 (addendIdx q_start i) = false := by
    intro i hi
    rw [hg4def,
        lookupReadAt_selects_word w bits (Tfam j)
          (addendIdx q_start) g3 (WindowedArith.window w y j)
          hw hv hg3_ctrl hg3_addr hg3_and hpos_high hpos_inj i hi,
        hg3_read i hi, Bool.xor_self]
  have hg4_tgt : ∀ i, i < bits →
      g4 (q_start + 2 * i + 1)
        = (s + Tfam j (WindowedArith.window w y j)).testBit i := by
    intro i hi
    rw [hg4_frame _ (fun k hk => by unfold addendIdx; omega)]
    exact hg3_tgt i hi
  have hg4_cin : g4 q_start = false := by
    rw [hg4_frame _ (fun k hk => by unfold addendIdx; omega)]
    exact hg3_cin
  have hg4_flag : g4 flagPos = false := by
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
      g4 (yBase + j * w + i)
        = encodeReg yBase (numWin * w) y (yBase + j * w + i) := by
    intro i hi
    rw [hg4_frame _ (fun k hk => by unfold addendIdx; omega)]
    exact hg3_y i hi
  -- -- g5 = mod-N reduction: acc <- (s+t) mod N, flag <- [N <= s+t] ----------
  have hred := modNReduceFlag_state_general bits q_start N flagPos
    (s + Tfam j (WindowedArith.window w y j)) g4
    hN_pos hN2 (by omega) hflag_out hg4_cin hg4_flag hg4_tgt hg4_read
  have hg5_tgt : ∀ i, i < bits →
      g5 (q_start + 2 * i + 1)
        = ((s + Tfam j (WindowedArith.window w y j)) % N).testBit i :=
    fun i hi => hred.1 i hi
  have hg5_read : ∀ i, i < bits → g5 (addendIdx q_start i) = false :=
    fun i hi => hred.2.1 i hi
  have hg5_cin : g5 q_start = false := hred.2.2.1
  have hg5_flag : g5 flagPos
      = decide (N ≤ s + Tfam j (WindowedArith.window w y j)) := hred.2.2.2.1
  have hg5_frame : ∀ p, p ≠ flagPos →
      p < q_start ∨ q_start + 2 * bits + 1 ≤ p → g5 p = g4 p :=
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
      g5 (yBase + j * w + i)
        = encodeReg yBase (numWin * w) y (yBase + j * w + i) := by
    intro i hi
    rw [hg5_frame _ (by omega) (by omega)]
    exact hg4_y i hi
  -- -- g6 = QROM read: the addend register reloads the table row ----------
  have hg6_frame : ∀ p, (∀ k, k < bits → p ≠ addendIdx q_start k) → g6 p = g5 p :=
    fun p hp => lookupReadAt_frame w bits (Tfam j)
      (addendIdx q_start) g5 hpos_high p hp
  have hg6_read : ∀ i, i < bits →
      g6 (addendIdx q_start i)
        = (Tfam j (WindowedArith.window w y j)).testBit i := by
    intro i hi
    rw [hg6def,
        lookupReadAt_selects_word w bits (Tfam j)
          (addendIdx q_start) g5 (WindowedArith.window w y j)
          hw hv hg5_ctrl hg5_addr hg5_and hpos_high hpos_inj i hi,
        hg5_read i hi, Bool.false_xor]
  have hg6_tgt : ∀ i, i < bits →
      g6 (q_start + 2 * i + 1)
        = ((s + Tfam j (WindowedArith.window w y j)) % N).testBit i := by
    intro i hi
    rw [hg6_frame _ (fun k hk => by unfold addendIdx; omega)]
    exact hg5_tgt i hi
  have hg6_cin : g6 q_start = false := by
    rw [hg6_frame _ (fun k hk => by unfold addendIdx; omega)]
    exact hg5_cin
  have hg6_flag : g6 flagPos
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
      g6 (yBase + j * w + i)
        = encodeReg yBase (numWin * w) y (yBase + j * w + i) := by
    intro i hi
    rw [hg6_frame _ (fun k hk => by unfold addendIdx; omega)]
    exact hg5_y i hi
  -- -- g7 = register-compare: the flag is uncomputed ----------------------
  have happ7 : Gate.applyNat (regCompareXor bits q_start flagPos) g6
      = update g6 flagPos false := by
    rw [regCompareXor_state_general bits q_start flagPos
          ((s + Tfam j (WindowedArith.window w y j)) % N)
          (Tfam j (WindowedArith.window w y j)) g6
          (by have := Nat.mod_lt (s + Tfam j
                (WindowedArith.window w y j)) hN_pos; omega)
          (by omega) hflag_out hg6_cin hg6_tgt hg6_read]
    rw [hg6_flag,
        modReduce_lt_decide N s
          (Tfam j (WindowedArith.window w y j)) hs ht_lt,
        Bool.xor_self]
  have hg7_other : ∀ p, p ≠ flagPos →
      g7 p = g6 p := by
    intro p hp
    show Gate.applyNat (regCompareXor bits q_start flagPos) g6 p = _
    rw [happ7]
    exact update_neq _ _ _ _ hp
  have hg7_flag : g7 flagPos = false := by
    show Gate.applyNat (regCompareXor bits q_start flagPos) g6 flagPos = _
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
      g7 (addendIdx q_start i)
        = (Tfam j (WindowedArith.window w y j)).testBit i := by
    intro i hi
    rw [hg7_other _ (by unfold addendIdx; omega)]
    exact hg6_read i hi
  have hg7_tgt : ∀ i, i < bits →
      g7 (q_start + 2 * i + 1)
        = ((s + Tfam j (WindowedArith.window w y j)) % N).testBit i := by
    intro i hi
    rw [hg7_other _ (by omega)]
    exact hg6_tgt i hi
  have hg7_cin : g7 q_start = false := by
    rw [hg7_other _ (by omega)]
    exact hg6_cin
  have hg7_y : ∀ i, i < w →
      g7 (yBase + j * w + i)
        = encodeReg yBase (numWin * w) y (yBase + j * w + i) := by
    intro i hi
    rw [hg7_other _ (by omega)]
    exact hg6_y i hi
  -- -- g8 = QROM read: the addend register is cleared again ---------------
  have hg8_frame : ∀ p, (∀ k, k < bits → p ≠ addendIdx q_start k) → g8 p = g7 p :=
    fun p hp => lookupReadAt_frame w bits (Tfam j)
      (addendIdx q_start) g7 hpos_high p hp
  have hg8_read : ∀ i, i < bits → g8 (addendIdx q_start i) = false := by
    intro i hi
    rw [hg8def,
        lookupReadAt_selects_word w bits (Tfam j)
          (addendIdx q_start) g7 (WindowedArith.window w y j)
          hw hv hg7_ctrl hg7_addr hg7_and hpos_high hpos_inj i hi,
        hg7_read i hi, Bool.xor_self]
  have hg8_addr : ∀ i, i < w →
      g8 (ulookup_address_idx i) = (WindowedArith.window w y j).testBit i := by
    intro i hi
    rw [hg8_frame _ (fun k hk => by unfold ulookup_address_idx addendIdx; omega)]
    exact hg7_addr i hi
  have hg8_tgt : ∀ i, i < bits →
      g8 (q_start + 2 * i + 1)
        = ((s + Tfam j (WindowedArith.window w y j)) % N).testBit i := by
    intro i hi
    rw [hg8_frame _ (fun k hk => by unfold addendIdx; omega)]
    exact hg7_tgt i hi
  have hg8_cin : g8 q_start = false := by
    rw [hg8_frame _ (fun k hk => by unfold addendIdx; omega)]
    exact hg7_cin
  have hg8_flag : g8 flagPos = false := by
    rw [hg8_frame _ (fun k hk => by unfold addendIdx; omega)]
    exact hg7_flag
  have hg8_and : ∀ i, i < w → g8 (ulookup_and_idx i) = false := by
    intro i hi
    rw [hg8_frame _ (fun k hk => by unfold ulookup_and_idx addendIdx; omega)]
    exact hg7_and i hi
  have hg8_ctrl : g8 ulookup_ctrl_idx = true := by
    rw [hg8_frame _ (fun k hk => by unfold ulookup_ctrl_idx addendIdx; omega)]
    exact hg7_ctrl
  have hg8_y : ∀ i, i < w →
      g8 (yBase + j * w + i)
        = encodeReg yBase (numWin * w) y (yBase + j * w + i) := by
    intro i hi
    rw [hg8_frame _ (fun k hk => by unfold addendIdx; omega)]
    exact hg7_y i hi
  -- -- g9 = copyWindow again: the address register is cleared -------------
  have hg9_frame : ∀ p, (∀ i, i < w → p ≠ ulookup_address_idx i) →
      Gate.applyNat (copyWindow w yBase j) g8 p = g8 p :=
    fun p hp => copyWindow_frame w yBase j g8 p hp
  have hg9_addr : ∀ i, i < w →
      Gate.applyNat (copyWindow w yBase j) g8
        (ulookup_address_idx i) = false := by
    intro i hi
    rw [copyWindow_at_addr w yBase j g8 hctrl_addr i hi,
        hg8_addr i hi, hg8_y i hi,
        encodeReg_window_bit yBase w numWin y j i hi hj,
        Bool.xor_self]
  -- -- Reassemble the invariant (the eight `ModNStepInvAt` fields) ---------
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (ctrl) the lookup control stays set.
    rw [hg9_frame _ (fun k hk => by unfold ulookup_ctrl_idx ulookup_address_idx; omega)]
    exact hg8_ctrl
  · -- (addr) the address register is clean again.
    intro i hi
    exact hg9_addr i hi
  · -- (andc) the AND-ancillas stay clean.
    intro i hi
    rw [hg9_frame _ (fun k hk => by unfold ulookup_and_idx ulookup_address_idx; omega)]
    exact hg8_and i hi
  · -- (yenc) the y-register is untouched.
    intro j' i hj' hi
    by_cases hjj : j' = j
    · subst hjj
      rw [hg9_frame _ (fun k hk => hctrl_addr i k hi hk)]
      exact hg8_y i hi
    · -- window j' /= j: the address wires touched are disjoint from this y-region.
      have hctrl_addr' : ∀ k, k < w → yBase + j' * w + i ≠ ulookup_address_idx k :=
        fun k hk => ctrl_ne_addr_of_le_yBase w yBase j' hyBase2w i k hi hk
      have hj'w_le : j' * w + w ≤ numWin * w := by
        have h1 : (j' + 1) * w ≤ numWin * w := Nat.mul_le_mul_right w (by omega)
        have h2 : (j' + 1) * w = j' * w + w := by ring
        omega
      rw [hg9_frame _ (fun k hk => hctrl_addr' k hk)]
      -- g8 restores the whole y-register from the earlier frames.
      have hy8 : g8 (yBase + j' * w + i) = g (yBase + j' * w + i) := by
        rw [hg8_frame _ (fun k hk => by unfold addendIdx; omega),
            hg7_other _ (by omega),
            hg6_frame _ (fun k hk => by unfold addendIdx; omega),
            hg5_frame _ (by omega) (by omega),
            hg4_frame _ (fun k hk => by unfold addendIdx; omega),
            hg3_frame _ (by omega),
            hg2_frame _ (fun k hk => by unfold addendIdx; omega),
            hg1_frame _ (fun k hk => hctrl_addr' k hk)]
      rw [hy8]
      exact hg_yenc j' i hj' hi
  · -- (addend) the addend register is clean again.
    intro i hi
    rw [hg9_frame _ (fun k hk => by unfold addendIdx ulookup_address_idx; omega)]
    exact hg8_read i hi
  · -- (acc) the accumulator holds the new mod-N partial sum.
    intro i hi
    rw [hg9_frame _ (fun k hk => by unfold ulookup_address_idx; omega)]
    exact hg8_tgt i hi
  · -- (cin) the carry-in is clean.
    rw [hg9_frame _ (fun k hk => by unfold ulookup_address_idx; omega)]
    exact hg8_cin
  · -- (flag) the flag is clean again (uncomputed by the register-compare).
    rw [hg9_frame _ (fun k hk => by unfold ulookup_address_idx; omega)]
    exact hg8_flag

/-- **q_start-generic cuccaro fold invariant, GIVEN the q_start-generic single-window
    step.**  The `q_start`-generalization of `RealModexpLoop2.modNStepInvT_fold` (whose
    default-base proof HARD-CODES `1 + 2*w` throughout its ~480-line preservation).  From
    a base input `f` that already satisfies `ModNStepInvAt` at accumulator `0`, running
    the first `n <= numWin` general-table CUCCARO window steps at ARBITRARY base `q_start`
    establishes `ModNStepInvAt` with running value
    `windowedLookupFoldT N Tfam (window w y) n 0` -- exactly the `hinvfold` provider that
    `measWindowedModNMulT_eq_at` consumes.

    The heavy `q_start`-generic per-window preservation is taken here as the NAMED
    hypothesis `hstep_at` (= the yet-to-be-proven `modNStepInvT_step_at`, the ~480-line
    residual for task 5i).  This theorem discharges the FOLD MODULO that ONE step: it
    mirrors `modNStepInvT_fold`'s induction, threading `q_start / yBase / flagPos` (the
    fold splice and base case are `q_start`-generic; only the step pins the base).  So
    `hinvfold` reduces to exactly `hstep_at`. -/
theorem modNStepInvT_fold_at (w bits N numWin y q_start yBase flagPos : Nat)
    (Tfam : Nat → Nat → Nat) (f : Nat → Bool) (hN_pos : 0 < N)
    (hbase : ModNStepInvAt w bits N numWin y q_start yBase flagPos 0 f)
    (hstep_at : ∀ (j : Nat), j < numWin → ∀ (s : Nat), s < N → ∀ (g : Nat → Bool),
      ModNStepInvAt w bits N numWin y q_start yBase flagPos s g →
      ModNStepInvAt w bits N numWin y q_start yBase flagPos
        ((s + Tfam j (WindowedArith.window w y j)) % N)
        (Gate.applyNat
          (windowedModNStepT w bits N Tfam q_start yBase flagPos j) g)) :
    ∀ n, n ≤ numWin →
      ModNStepInvAt w bits N numWin y q_start yBase flagPos
        (windowedLookupFoldT N Tfam (WindowedArith.window w y) n 0)
        (Gate.applyNat
          (windowedModNMulT w bits N Tfam q_start yBase flagPos n) f) := by
  intro n
  induction n with
  | zero =>
    intro _
    show ModNStepInvAt w bits N numWin y q_start yBase flagPos
      (windowedLookupFoldT N Tfam (WindowedArith.window w y) 0 0)
      (Gate.applyNat Gate.I f)
    rw [Gate.applyNat_I]
    exact hbase
  | succ n ih =>
    intro hn
    have hsplit : windowedModNMulT w bits N Tfam q_start yBase flagPos (n + 1)
        = Gate.seq
            (windowedModNMulT w bits N Tfam q_start yBase flagPos n)
            (windowedModNStepT w bits N Tfam q_start yBase flagPos n) := by
      unfold windowedModNMulT
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hsplit, Gate.applyNat_seq]
    have hfold_lt : windowedLookupFoldT N Tfam
        (WindowedArith.window w y) n 0 < N := by
      cases n with
      | zero => exact hN_pos
      | succ m => exact Nat.mod_lt _ hN_pos
    show ModNStepInvAt w bits N numWin y q_start yBase flagPos
      ((windowedLookupFoldT N Tfam (WindowedArith.window w y) n 0
          + Tfam n (WindowedArith.window w y n)) % N) _
    exact hstep_at n (by omega) _ hfold_lt _ (ih (by omega))

/-- **q_start-generic cuccaro fold invariant, FULLY DISCHARGED.**  Combines
    `modNStepInvT_fold_at` with the now-proven `q_start`-generic single-window
    preservation `modNStepInvT_step_at`, so the `hstep_at` residual is gone: the fold
    invariant provider holds at ARBITRARY `q_start` given only the layout constraints
    (`2*w < q_start`, `q_start + (2*bits+1) <= yBase`, `q_start + 2*bits+1 <= flagPos`,
    `yBase + numWin*w <= flagPos`), the table-bound `hT_lt`, and the base state.  This is
    exactly the `hinvfold` provider that `measWindowedModNMulT_eq_at` consumes -- now at
    arbitrary base with NO carried step hypothesis. -/
theorem modNStepInvT_fold_at_full (w bits N numWin y q_start yBase flagPos : Nat)
    (Tfam : Nat → Nat → Nat) (f : Nat → Bool)
    (hw : 0 < w) (hN_pos : 0 < N) (hN2 : 2 * N ≤ 2 ^ bits)
    (hT_lt : ∀ j v, Tfam j v < N)
    (hq : 2 * w < q_start) (hyBase : q_start + (2 * bits + 1) ≤ yBase)
    (hflag_hi : q_start + 2 * bits + 1 ≤ flagPos)
    (hflag_y : yBase + numWin * w ≤ flagPos)
    (hbase : ModNStepInvAt w bits N numWin y q_start yBase flagPos 0 f) :
    ∀ n, n ≤ numWin →
      ModNStepInvAt w bits N numWin y q_start yBase flagPos
        (windowedLookupFoldT N Tfam (WindowedArith.window w y) n 0)
        (Gate.applyNat
          (windowedModNMulT w bits N Tfam q_start yBase flagPos n) f) :=
  modNStepInvT_fold_at w bits N numWin y q_start yBase flagPos Tfam f hN_pos hbase
    (fun j hj s hs g hg =>
      modNStepInvT_step_at w bits N numWin y Tfam q_start yBase flagPos
        hw hN_pos hN2 hT_lt hq hyBase hflag_hi hflag_y j hj s hs g hg)

/-- **Fold transport at ARBITRARY q_start, FULLY DISCHARGED (the assembly enabler,
    hstep-free).**  Specializes `measWindowedModNMulT_eq_at`'s `hinvfold` residual via the
    now-proven `modNStepInvT_fold_at_full`.  The measured general-table windowed multiplier
    equals the cuccaro one at ANY base `q_start` (with the layout constraints), given only
    that the input `f` satisfies `ModNStepInvAt` at accumulator `0` -- NO carried invariant
    hypothesis.  This is the `q_start`-generalization of `measWindowedModNMulT_eq`. -/
theorem measWindowedModNMulT_eq_at_full (w bits N numWin y : Nat) (Tfam : Nat → Nat → Nat)
    (q_start yBase flagPos : Nat) (f : Nat → Bool)
    (hw : 0 < w) (hN_pos : 0 < N) (hN2 : 2 * N ≤ 2 ^ bits)
    (hTred : ∀ j v, Tfam j v < N)
    (hq : 2 * w < q_start) (hyBase : q_start + (2 * bits + 1) ≤ yBase)
    (hflag_hi : q_start + 2 * bits + 1 ≤ flagPos)
    (hflag_y : yBase + numWin * w ≤ flagPos)
    (hbase : ModNStepInvAt w bits N numWin y q_start yBase flagPos 0 f) :
    ∀ n, n ≤ numWin →
      EGate.applyNat (measWindowedModNMulT w bits N Tfam q_start yBase flagPos n) f
        = Gate.applyNat (windowedModNMulT w bits N Tfam q_start yBase flagPos n) f :=
  measWindowedModNMulT_eq_at w bits N numWin y Tfam q_start yBase flagPos f
    hw hN_pos hN2 hTred hq hyBase hflag_hi
    (modNStepInvT_fold_at_full w bits N numWin y q_start yBase flagPos Tfam f
      hw hN_pos hN2 hTred hq hyBase hflag_hi hflag_y hbase)

/-============================================================================
  PART 3c -- PLACEABLE loop2 OUTPUT-STATE + VALUE at ARBITRARY q_start (task 5j).

  The `At`-variant of `RealModexpAssembly.rowLoop2Measured_output_state` /
  `rowLoop2Measured_value`.  The default versions are welded on the loop2 layout
  (`q_start = 1+2*w`, cuccaro input `mulInputOf ... e`).  Here we lift both to an
  ARBITRARY base `q_start / yBase / flagPos` on an ABSTRACT input `f` that satisfies
  the `q_start`-generic clean base bundle `ModNStepInvAt ... 0 f` -- the exact input
  shape the placed loop2 needs (no bespoke `mulInputOfAt` variant is required; the
  base predicate IS the named base-input hypothesis).  PROVEN by the fully-discharged
  `q_start`-generic bridges `measWindowedModNMulT_eq_at_full` (measured=cuccaro at
  `q_start`) + `modNStepInvT_fold_at_full` (cuccaro fold invariant at `q_start`).
============================================================================-/

/-- **★ PLACEABLE loop2 FULL OUTPUT-STATE at ARBITRARY q_start.**  On any clean base
    input `f` (`ModNStepInvAt w bits (pj-1) numWin e q_start yBase flagPos 0 f`), the
    MEASURED loop2 reduce circuit placed at `q_start / yBase / flagPos` produces the
    clean output state `ModNStepInvAt ... S_pj`, where the accumulator holds the reduced
    windowed dlog sum
      `S_pj = (Sum_k windowDlog D w1 k (window w e k)) mod (pj-1)`.
    The `At`-generalization of `RealModexpAssembly.rowLoop2Measured_output_state`:
    the measured object equals the cuccaro one at `q_start`
    (`measWindowedModNMulT_eq_at_full`) whose output satisfies the `q_start`-generic
    fold invariant (`modNStepInvT_fold_at_full`), with the value simplified by
    `windowedLookupFoldT_eq`.  Layout constraints: `2*w < q_start`,
    `q_start+(2*bits+1) <= yBase`, `q_start+2*bits+1 <= flagPos`,
    `yBase+numWin*w <= flagPos`.  This is the placeable loop2 output-state that the
    disjoint-base assembly needs. -/
theorem rowLoop2MeasuredAt_output_state
    (D : Nat → Nat) (w1 w bits pj numWin e : Nat)
    (q_start yBase flagPos : Nat) (f : Nat → Bool)
    (hw : 0 < w) (hpj1 : 1 < pj) (hN2 : 2 * (pj - 1) ≤ 2 ^ bits)
    (hTred : ∀ j v, windowDlog D w1 j v < pj - 1)
    (hq : 2 * w < q_start) (hyBase : q_start + (2 * bits + 1) ≤ yBase)
    (hflag_hi : q_start + 2 * bits + 1 ≤ flagPos)
    (hflag_y : yBase + numWin * w ≤ flagPos)
    (hbase : ModNStepInvAt w bits (pj - 1) numWin e q_start yBase flagPos 0 f) :
    ModNStepInvAt w bits (pj - 1) numWin e q_start yBase flagPos
      ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1))
      (EGate.applyNat (rowLoop2MeasuredAt D w1 w bits pj numWin q_start yBase flagPos) f) := by
  have hN_pos : 0 < pj - 1 := by omega
  -- the measured object placed at q_start equals the cuccaro one on this clean input.
  have heq := measWindowedModNMulT_eq_at_full w bits (pj - 1) numWin e
    (fun j => windowDlog D w1 j) q_start yBase flagPos f
    hw hN_pos hN2 hTred hq hyBase hflag_hi hflag_y hbase numWin (le_refl numWin)
  -- the cuccaro fold invariant at q_start, with the accumulator value simplified.
  have hfold := modNStepInvT_fold_at_full w bits (pj - 1) numWin e q_start yBase flagPos
    (fun j => windowDlog D w1 j) f
    hw hN_pos hN2 hTred hq hyBase hflag_hi hflag_y hbase numWin (le_refl numWin)
  have hval : windowedLookupFoldT (pj - 1) (fun j => windowDlog D w1 j)
        (WindowedArith.window w e) numWin 0
      = (∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1) := by
    rw [windowedLookupFoldT_eq (pj - 1) (fun j => windowDlog D w1 j)
          (WindowedArith.window w e) 0 hN_pos numWin, Nat.zero_add]
  rw [hval] at hfold
  unfold rowLoop2MeasuredAt
  rw [heq]
  exact hfold

/-- **★ PLACEABLE loop2 VALUE at ARBITRARY q_start.**  The accumulator of the placed
    measured loop2, decoded at the `q_start`-based augend indices
    (`decodeAccOf cuccaroAdder ... q_start bits`), equals the reduced windowed dlog sum
    `S_pj`.  Direct corollary of `rowLoop2MeasuredAt_output_state`: its `acc` field gives
    the augend bits, and since `S_pj < pj-1 <= 2^bits/2 <= 2^bits` the decode is exact
    (`decodeReg_eq_mod_of_testBit` + `Nat.mod_eq_of_lt`).  The `At`-generalization of
    `rowLoop2Measured_value`. -/
theorem rowLoop2MeasuredAt_value
    (D : Nat → Nat) (w1 w bits pj numWin e : Nat)
    (q_start yBase flagPos : Nat) (f : Nat → Bool)
    (hw : 0 < w) (hpj1 : 1 < pj) (hN2 : 2 * (pj - 1) ≤ 2 ^ bits)
    (hTred : ∀ j v, windowDlog D w1 j v < pj - 1)
    (hq : 2 * w < q_start) (hyBase : q_start + (2 * bits + 1) ≤ yBase)
    (hflag_hi : q_start + 2 * bits + 1 ≤ flagPos)
    (hflag_y : yBase + numWin * w ≤ flagPos)
    (hbase : ModNStepInvAt w bits (pj - 1) numWin e q_start yBase flagPos 0 f) :
    decodeAccOf cuccaroAdder
        (EGate.applyNat (rowLoop2MeasuredAt D w1 w bits pj numWin q_start yBase flagPos) f)
        q_start bits
      = (∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1) := by
  have hN_pos : 0 < pj - 1 := by omega
  set S_pj := (∑ k ∈ Finset.range numWin,
    windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1) with hS
  have hout := rowLoop2MeasuredAt_output_state D w1 w bits pj numWin e q_start yBase flagPos f
    hw hpj1 hN2 hTred hq hyBase hflag_hi hflag_y hbase
  -- the accumulator wires hold the bits of S_pj (the `acc` field of ModNStepInvAt).
  have hacc := hout.acc
  -- S_pj < pj - 1 <= 2^bits, so the register decode is exact.
  have hSlt : S_pj < 2 ^ bits := by
    have : S_pj < pj - 1 := Nat.mod_lt _ hN_pos
    omega
  -- decodeAccOf at q_start reads the augend indices q_start + 2*i + 1.
  have hdecode : decodeAccOf cuccaroAdder
      (EGate.applyNat (rowLoop2MeasuredAt D w1 w bits pj numWin q_start yBase flagPos) f)
      q_start bits
      = S_pj % 2 ^ bits := by
    unfold decodeAccOf
    exact decodeReg_eq_mod_of_testBit (cuccaroAdder.augendIdx q_start) bits S_pj _
      (fun i hi => by
        rw [show cuccaroAdder.augendIdx q_start i = q_start + 2 * i + 1 from rfl]
        exact hacc i hi)
  rw [hdecode, Nat.mod_eq_of_lt hSlt]

/-- **`ModNStepInv` (default base) implies `ModNStepInvAt` at `q_start = 1+2*w`.**  The
    default-layout cuccaro invariant supplies the `q_start`-generic bundle at the loop2
    base -- the derivation is exactly the `hg_*` register-fact extraction that the
    original `measWindowedModNStepT_eq` performs inline.  Discharges the `hinvfold`
    provider of `measWindowedModNMulT_eq_at` from `RealModexpLoop2.modNStepInvT_fold`. -/
theorem modNStepInvAt_of_default (w bits N numWin y s : Nat) (g : Nat → Bool)
    (hg : ModNStepInv w bits numWin y s g) :
    ModNStepInvAt w bits N numWin y (1 + 2 * w) (1 + 2 * w + (2 * bits + 1))
      (1 + 2 * w + (2 * bits + 1) + numWin * w) s g := by
  obtain ⟨hF, hD, hC, hG, hV⟩ := hg
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hF ulookup_ctrl_idx (by unfold inBlock ulookup_ctrl_idx; omega)
          (by unfold ulookup_ctrl_idx; omega)]
    exact mulInputOf_ctrl cuccaroAdder w bits numWin y
  · intro i hi
    rw [hF _ (by unfold inBlock ulookup_address_idx; omega) (by unfold ulookup_address_idx; omega)]
    exact mulInputOf_low cuccaroAdder w bits numWin y _
      (by unfold ulookup_ctrl_idx ulookup_address_idx; omega) (by unfold ulookup_address_idx; omega)
  · intro i hi
    rw [hF _ (by unfold inBlock ulookup_and_idx; omega) (by unfold ulookup_and_idx; omega)]
    exact mulInputOf_low cuccaroAdder w bits numWin y _
      (by unfold ulookup_ctrl_idx ulookup_and_idx; omega) (by unfold ulookup_and_idx; omega)
  · intro j i hj hi
    have hjw_le : j * w + w ≤ numWin * w := by
      have h1 : (j + 1) * w ≤ numWin * w := Nat.mul_le_mul_right w (by omega)
      have h2 : (j + 1) * w = j * w + w := by ring
      omega
    rw [hF _ (by unfold inBlock; omega) (by omega)]
    exact mulInputOf_eq_encodeReg cuccaroAdder w bits numWin y _ (by unfold ulookup_ctrl_idx; omega)
  · intro k hk
    have := hD k hk
    unfold addendIdx
    simpa using this
  · exact hV
  · exact hC
  · exact hG

/-- **The original `1+2*w` bridge, RE-DERIVED from the generalized one.**  Specializes
    `measWindowedModNMulT_eq_at` at `q_start := 1+2*w` and discharges `hinvfold` via
    `modNStepInvAt_of_default` + `RealModexpLoop2.modNStepInvT_fold`.  Proves the
    generalization SUBSUMES the original `measWindowedModNMulT_eq` (same statement). -/
theorem measWindowedModNMulT_eq_reAt (w bits N numWin y : Nat) (Tfam : Nat → Nat → Nat)
    (hw : 0 < w) (hN_pos : 0 < N) (hN2 : 2 * N ≤ 2 ^ bits)
    (hTred : ∀ j v, Tfam j v < N) :
    ∀ n, n ≤ numWin →
      EGate.applyNat (measWindowedModNMulT w bits N Tfam (1 + 2 * w)
          (1 + 2 * w + (2 * bits + 1))
          (1 + 2 * w + (2 * bits + 1) + numWin * w) n)
          (mulInputOf cuccaroAdder w bits numWin y)
        = Gate.applyNat (windowedModNMulT w bits N Tfam (1 + 2 * w)
          (1 + 2 * w + (2 * bits + 1))
          (1 + 2 * w + (2 * bits + 1) + numWin * w) n)
          (mulInputOf cuccaroAdder w bits numWin y) := by
  apply measWindowedModNMulT_eq_at w bits N numWin y Tfam (1 + 2 * w)
    (1 + 2 * w + (2 * bits + 1)) (1 + 2 * w + (2 * bits + 1) + numWin * w)
    (mulInputOf cuccaroAdder w bits numWin y)
    hw hN_pos hN2 hTred (by omega) (by omega) (by omega)
  intro n hn
  exact modNStepInvAt_of_default w bits N numWin y _ _
    (modNStepInvT_fold w bits N numWin y Tfam hw hN_pos hN2 hTred n hn)

/-- **The whole-circuit fold transport at the loop2 dlog instantiation.**  The
    measured loop2 reduce circuit has the SAME `applyNat` as the cuccaro
    `loop2ReduceFold` on the clean encoded input. -/
theorem rowLoop2Measured_eq_cuccaro (D : Nat → Nat) (w1 w bits pj numWin e : Nat)
    (hw : 0 < w) (hpj1 : 1 < pj) (hN2 : 2 * (pj - 1) ≤ 2 ^ bits)
    (hTred : ∀ j v, windowDlog D w1 j v < pj - 1) :
    EGate.applyNat (rowLoop2Measured D w1 w bits pj numWin)
        (mulInputOf cuccaroAdder w bits numWin e)
      = Gate.applyNat (loop2ReduceFold D w1 w bits pj numWin)
        (mulInputOf cuccaroAdder w bits numWin e) := by
  have hN_pos : 0 < pj - 1 := by omega
  unfold rowLoop2Measured loop2ReduceFold
  exact measWindowedModNMulT_eq w bits (pj - 1) numWin e (fun j => windowDlog D w1 j)
    hw hN_pos hN2 hTred numWin (le_refl numWin)

/-============================================================================
  PART 4 -- VALUE + RESIDUE by transport.  HEADLINES.
============================================================================-/

/-- *** HEADLINE (VALUE) -- the MEASURED loop2 reduce circuit accumulates the REDUCED
    windowed dlog sum on the MEASURED object's OWN `applyNat`.**  Proven by rewriting
    the measured circuit to the cuccaro one (`rowLoop2Measured_eq_cuccaro`) and reusing
    `loop2ReduceFold_value` VERBATIM -- the value logic transfers, only the count moves
    to the measured n-track. -/
theorem rowLoop2Measured_value (D : Nat → Nat) (w1 w bits pj numWin e : Nat)
    (hw : 0 < w) (hpj1 : 1 < pj) (hN2 : 2 * (pj - 1) ≤ 2 ^ bits)
    (hTred : ∀ j v, windowDlog D w1 j v < pj - 1)
    (he : e < 2 ^ (w * numWin)) :
    decodeAccOf cuccaroAdder
        (EGate.applyNat (rowLoop2Measured D w1 w bits pj numWin)
          (mulInputOf cuccaroAdder w bits numWin e)) (1 + 2 * w) bits
      = (∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k))
          % (pj - 1) := by
  rw [rowLoop2Measured_eq_cuccaro D w1 w bits pj numWin e hw hpj1 hN2 hTred]
  exact loop2ReduceFold_value D w1 w bits pj numWin e hw hpj1 hN2 hTred he

/-- *** HEADLINE (RESIDUE) -- the MEASURED loop2's REDUCED accumulator reconstructs the
    residue.**  Feeding the measured loop2 accumulator through the group generator
    reproduces `gp ^ (reduced) mod pj = modexpProd g N (numWin*w1) e mod pj`.
    UNCONDITIONAL -- NO no-overflow (`hnw`) hypothesis is needed (the accumulator is
    already `< pj - 1`, so `mod (pj-1)` is idempotent -- the len(p) win over loop1).
    Reuses `loop2_residue` verbatim through the measured=cuccaro equality. -/
theorem rowLoop2Measured_residue (D : Nat → Nat) (g N pj w1 bits numWin e gp : Nat)
    (hw1 : 0 < w1) (hpj : Nat.Prime pj)
    (hgp : Nat.Coprime gp pj)
    (hN2 : 2 * (pj - 1) ≤ 2 ^ bits)
    (hTred : ∀ j v, windowDlog D w1 j v < pj - 1)
    (he : e < 2 ^ (w1 * numWin))
    (hD : ∀ k, k < numWin * w1 → gp ^ (D k) % pj = Mconst g N k % pj) :
    gp ^ (decodeAccOf cuccaroAdder
            (EGate.applyNat (rowLoop2Measured D w1 w1 bits pj numWin)
              (mulInputOf cuccaroAdder w1 bits numWin e)) (1 + 2 * w1) bits) % pj
      = modexpProd g N (numWin * w1) e % pj := by
  have hpj1 : 1 < pj := hpj.one_lt
  rw [rowLoop2Measured_eq_cuccaro D w1 w1 bits pj numWin e hw1 hpj1 hN2 hTred]
  exact loop2_residue D g N pj w1 bits numWin e gp hw1 hpj hgp hN2 hTred he hD

/-============================================================================
  PART 5 -- COUNT (HONEST -- the MEASURED n-track).  HEADLINE.
============================================================================-/

/-- Per-window general-table MEASURED step Toffoli count: `4*w*2^w + 8*bits` (the two
    LOAD reads + adder + mod-N reduce + register-compare; the two uncompute reads are
    now `mz`-clears, Toffoli-free; the two `copyWindow`s are T-free). -/
theorem toffoli_measWindowedModNStepT (w bits N : Nat) (Tfam : Nat → Nat → Nat)
    (q_start yBase flagPos j : Nat) :
    EGate.toffoli (measWindowedModNStepT w bits N Tfam q_start yBase flagPos j)
      = 4 * w * 2 ^ w + 8 * bits := by
  unfold EGate.toffoli measWindowedModNStepT
  simp only [EGate.tcount]
  rw [tcount_copyWindow, tcount_measModNLookupAddStep,
      show 0 + (28 * w * 2 ^ w + 56 * bits + 0) = (4 * w * 2 ^ w + 8 * bits) * 7 by ring,
      Nat.mul_div_cancel _ (by norm_num)]

/-- Toffoli count of a left-fold of measured window steps, each of constant Toffoli
    count `c`: `n*c`.  (`EGate.toffoli` distributes across `EGate.seq` -- each of the
    constant steps is a multiple of 7 T so no rounding is lost across the fold, exactly
    as the T-count fold in the source module.) -/
private theorem toffoli_foldl_measStepT (step : Nat → EGate) (c : Nat)
    (hc : ∀ j, EGate.tcount (step j) = 7 * c) :
    ∀ n, EGate.toffoli
        ((List.range n).foldl (fun g j => EGate.seq g (step j)) (EGate.base Gate.I)) = n * c := by
  have htc : ∀ n, EGate.tcount
      ((List.range n).foldl (fun g j => EGate.seq g (step j)) (EGate.base Gate.I)) = n * (7 * c) := by
    intro n
    induction n with
    | zero => simp [EGate.tcount, Gate.tcount]
    | succ k ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        show EGate.tcount ((List.range k).foldl (fun g j => EGate.seq g (step j)) (EGate.base Gate.I))
            + EGate.tcount (step k) = (k + 1) * (7 * c)
        rw [ih, hc k]; ring
  intro n
  unfold EGate.toffoli
  rw [htc n, show n * (7 * c) = (n * c) * 7 by ring, Nat.mul_div_cancel _ (by norm_num)]

/-- *** HEADLINE (COUNT, HONEST MEASURED n-track).**  Closed-form Toffoli count of the
    MEASURED loop2 reduce fold:

        numWin * (4*w*2^w + 8*bits).

    HONEST: this is the MEASURED n-track (vs cuccaro loop2's per-window
    `8*w*2^w + 8*bits` -- the measurement-uncompute saves `4*w*2^w` per window, the two
    uncompute reads).  It STILL GROWS beyond loop1's per-window cost: the mod-`(pj-1)`
    reduction adds the compare + conditional-subtract + register-compare gadgets.  We do
    NOT force-carry loop1's base numeral `736656750`. -/
theorem toffoli_rowLoop2Measured (D : Nat → Nat) (w1 w bits pj numWin : Nat) :
    EGate.toffoli (rowLoop2Measured D w1 w bits pj numWin)
      = numWin * (4 * w * 2 ^ w + 8 * bits) := by
  unfold rowLoop2Measured measWindowedModNMulT
  exact toffoli_foldl_measStepT
    (fun j => measWindowedModNStepT w bits (pj - 1) (fun j => windowDlog D w1 j)
      (1 + 2 * w) (1 + 2 * w + (2 * bits + 1))
      (1 + 2 * w + (2 * bits + 1) + numWin * w) j)
    (4 * w * 2 ^ w + 8 * bits)
    (fun j => by
      unfold measWindowedModNStepT
      simp only [EGate.tcount]
      rw [tcount_copyWindow, tcount_measModNLookupAddStep]; ring)
    numWin

/-============================================================================
  PART 5f -- GENERIC FRAME of the placed measured loop2 (the assembly enabler).

  The placed measured loop2 (`rowLoop2MeasuredAt` at base `q_start / yBase / flagPos`)
  touches ONLY: the shared low lookup ADDRESS wires (`ulookup_address_idx i = 1+2i`,
  `i < w`), the adder BLOCK wires (`[q_start, q_start+2*bits+1)`), and the `flagPos`.
  Every OTHER wire it leaves UNCHANGED.  This is the frame-off fact the disjoint-base
  assembly needs (loop2At at a HIGH base leaves loop3's low footprint clean), built
  GENERIC (base/table/modulus-parameterized) by composing the per-leaf frame lemmas
  (`copyWindow_frame`, `lookupReadAt_frame`, `cuccaro_n_bit_adder_full_frame_*`,
  `applyNat_mzList_preserves`, `modNReduceFlag_frame_outside`, `regCompareXor_frame_outside`).
  REUSABLE across loop2/3/4 seams.
============================================================================-/

/-- **`modNReduceFlag` frame outside workspace ∪ {flag} (state-independent).**  The
    mod-N reduction (compare-const then conditional-subtract) is the identity at any
    wire `q != flagPos` outside the adder block `[q_start, q_start+2*bits+1)`.  Built
    from the two leaf frames `sqir_style_compareConst_candidate_frame_outside` and
    `sqir_conditionalSubConstGate_preserves_outside`.  GENERIC. -/
theorem modNReduceFlag_frame_outside (bits q_start N flagPos : Nat) (f : Nat → Bool)
    (q : Nat) (h_q_ne : q ≠ flagPos)
    (h_q_outside : q < q_start ∨ q_start + 2 * bits + 1 ≤ q) :
    Gate.applyNat (modNReduceFlag bits q_start N flagPos) f q = f q := by
  have h_q_not_read : ∀ i, i < bits → q ≠ q_start + 2 * i + 2 := by
    intro i hi; rcases h_q_outside with h | h <;> omega
  unfold modNReduceFlag
  rw [Gate.applyNat_seq,
      sqir_conditionalSubConstGate_preserves_outside bits q_start N flagPos q _ h_q_not_read h_q_outside]
  exact sqir_style_compareConst_candidate_frame_outside bits q_start N flagPos f q h_q_ne h_q_outside

/-- **GENERIC frame of the MEASURED mod-N lookup-add leaf.**  On any input, at any wire
    `p` that is NOT an addend wire (`p != addendIdx q_start k`, `k < bits`), NOT the
    `flagPos`, and OUTSIDE the adder block (`p < q_start ∨ q_start+2*bits+1 ≤ p`), the
    measured leaf `measModNLookupAddStep` is the identity.  Composes the six sub-gate
    frames (2 reads via `lookupReadAt_frame`, adder via `cuccaro_..._frame_*`, 2 clears
    via `applyNat_mzList_preserves`, reduce via `modNReduceFlag_frame_outside`, compare
    via `regCompareXor_frame_outside`).  Layout: `2*w < q_start` (reads sit above the
    shared low wires).  GENERIC in `w bits N T q_start flagPos`. -/
theorem measModNLookupAddStep_frame (w bits N : Nat) (T : Nat → Nat)
    (q_start flagPos : Nat) (f : Nat → Bool) (hq : 2 * w < q_start)
    (p : Nat) (h_addend : ∀ k, k < bits → p ≠ addendIdx q_start k)
    (h_flag : p ≠ flagPos)
    (h_out : p < q_start ∨ q_start + 2 * bits + 1 ≤ p) :
    EGate.applyNat (measModNLookupAddStep w bits N T q_start flagPos) f p = f p := by
  have hpos_high : ∀ j, j < bits → 2 * w < addendIdx q_start j := by
    intro j _; unfold addendIdx; omega
  have h_notin : p ∉ (List.range bits).map (addendIdx q_start) := by
    intro hmem
    obtain ⟨k, hk, heq⟩ := List.mem_map.mp hmem
    exact h_addend k (List.mem_range.mp hk) heq.symm
  have hcuc : ∀ (g : Nat → Bool),
      Gate.applyNat (cuccaro_n_bit_adder_full bits q_start) g p = g p := by
    intro g; rcases h_out with h | h
    · exact cuccaro_n_bit_adder_full_frame_below bits q_start g p h
    · exact cuccaro_n_bit_adder_full_frame_above bits q_start g p h
  unfold measModNLookupAddStep
  simp only [EGate.applyNat, Gate.applyNat_seq]
  rw [applyNat_mzList_preserves _ _ h_notin,
      regCompareXor_frame_outside bits q_start flagPos _ p h_flag h_out,
      lookupReadAt_frame w bits T (addendIdx q_start) _ hpos_high p h_addend,
      modNReduceFlag_frame_outside bits q_start N flagPos _ p h_flag h_out,
      applyNat_mzList_preserves _ _ h_notin,
      hcuc,
      lookupReadAt_frame w bits T (addendIdx q_start) _ hpos_high p h_addend]

/-- **GENERIC frame of one placed MEASURED window step.**  At any wire `p` that is NOT a
    shared low address wire (`p != ulookup_address_idx i`, `i < w`), NOT an addend wire
    (`p != addendIdx q_start k`, `k < bits`), NOT the `flagPos`, and OUTSIDE the adder
    block (`p < q_start ∨ q_start+2*bits+1 ≤ p`), the measured window step
    `measWindowedModNStepT` is the identity.  The two `copyWindow`s frame off the
    non-address wire; the middle leaf frames off via `measModNLookupAddStep_frame`.
    GENERIC in `w bits N Tfam q_start yBase flagPos j`. -/
theorem measWindowedModNStepT_frame (w bits N : Nat) (Tfam : Nat → Nat → Nat)
    (q_start yBase flagPos j : Nat) (f : Nat → Bool) (hq : 2 * w < q_start)
    (p : Nat)
    (h_addr : ∀ i, i < w → p ≠ ulookup_address_idx i)
    (h_addend : ∀ k, k < bits → p ≠ addendIdx q_start k)
    (h_flag : p ≠ flagPos)
    (h_out : p < q_start ∨ q_start + 2 * bits + 1 ≤ p) :
    EGate.applyNat (measWindowedModNStepT w bits N Tfam q_start yBase flagPos j) f p = f p := by
  unfold measWindowedModNStepT
  simp only [EGate.applyNat, Gate.applyNat_seq]
  rw [copyWindow_frame w yBase j _ p h_addr,
      measModNLookupAddStep_frame w bits N (Tfam j) q_start flagPos _ hq p h_addend h_flag h_out,
      copyWindow_frame w yBase j _ p h_addr]

/-- **★ GENERIC frame of the placed MEASURED windowed multiplier (fold).**  At any wire
    `p` outside the touched set (not a shared low address wire, not an addend wire, not
    the flag, outside the adder block), the folded measured multiplier
    `measWindowedModNMulT` over ANY number of windows `n` is the identity.  By induction
    on the fold, each step framing off via `measWindowedModNStepT_frame`.  This is the
    reusable frame the disjoint-base assembly consumes: loop2At (`rowLoop2MeasuredAt`)
    at a HIGH base leaves every loop3-footprint wire that is not a shared low lookup
    wire UNCHANGED.  GENERIC in `w bits N Tfam q_start yBase flagPos`. -/
theorem measWindowedModNMulT_frame (w bits N : Nat) (Tfam : Nat → Nat → Nat)
    (q_start yBase flagPos : Nat) (f : Nat → Bool) (hq : 2 * w < q_start)
    (p : Nat)
    (h_addr : ∀ i, i < w → p ≠ ulookup_address_idx i)
    (h_addend : ∀ k, k < bits → p ≠ addendIdx q_start k)
    (h_flag : p ≠ flagPos)
    (h_out : p < q_start ∨ q_start + 2 * bits + 1 ≤ p) :
    ∀ n, EGate.applyNat (measWindowedModNMulT w bits N Tfam q_start yBase flagPos n) f p = f p := by
  intro n
  induction n with
  | zero => simp [measWindowedModNMulT, EGate.applyNat, Gate.applyNat_I]
  | succ n ih =>
    have hsplit : measWindowedModNMulT w bits N Tfam q_start yBase flagPos (n + 1)
        = EGate.seq (measWindowedModNMulT w bits N Tfam q_start yBase flagPos n)
            (measWindowedModNStepT w bits N Tfam q_start yBase flagPos n) := by
      unfold measWindowedModNMulT
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hsplit]
    simp only [EGate.applyNat, Gate.applyNat_seq]
    rw [measWindowedModNStepT_frame w bits N Tfam q_start yBase flagPos n _ hq p
          h_addr h_addend h_flag h_out, ih]

/-- **★ GENERIC frame of the placed measured loop2 (`rowLoop2MeasuredAt`).**  The
    disjoint-base packaging of `measWindowedModNMulT_frame` at loop2's table family and
    modulus: at any wire `p` outside loop2At's touched set (not a shared low address wire
    `1+2i`, not an addend wire `addendIdx q_start k`, not the flag, outside the block),
    the placed measured loop2 leaves `p` UNCHANGED.  This is the loop2At-FRAME the seam
    residual `RouteInClean` needs.  GENERIC in `D w1 w bits pj numWin q_start yBase flagPos`. -/
theorem rowLoop2MeasuredAt_frame (D : Nat → Nat) (w1 w bits pj numWin : Nat)
    (q_start yBase flagPos : Nat) (f : Nat → Bool) (hq : 2 * w < q_start)
    (p : Nat)
    (h_addr : ∀ i, i < w → p ≠ ulookup_address_idx i)
    (h_addend : ∀ k, k < bits → p ≠ addendIdx q_start k)
    (h_flag : p ≠ flagPos)
    (h_out : p < q_start ∨ q_start + 2 * bits + 1 ≤ p) :
    EGate.applyNat (rowLoop2MeasuredAt D w1 w bits pj numWin q_start yBase flagPos) f p = f p := by
  unfold rowLoop2MeasuredAt
  exact measWindowedModNMulT_frame w bits (pj - 1) (fun j => windowDlog D w1 j)
    q_start yBase flagPos f hq p h_addr h_addend h_flag h_out numWin

/-============================================================================
  PART 6 -- Non-vacuity witness.  Mirrors `loop2_residue_witness`.
============================================================================-/

/-- *** NON-VACUITY.**  A CONCRETE instance discharges ALL hypotheses of
    `rowLoop2Measured_residue` (incl. the joint dlog table contract `hD`), ruling out
    joint unsatisfiability, and yields the residue reconstruction on the MEASURED
    object: the measured loop2 reduce circuit's accumulator, fed through `gp = 3`,
    reproduces `modexpProd 3 5 4 3 mod 7`.  `numWin = 2, w1 = 2, bits = 4, pj = 7,
    e = 3` (the same witness table `witnessD` as the cuccaro loop2). -/
theorem rowLoop2Measured_residue_witness :
    (3 : Nat) ^ (decodeAccOf cuccaroAdder
            (EGate.applyNat (rowLoop2Measured witnessD 2 2 4 7 2)
              (mulInputOf cuccaroAdder 2 4 2 3)) (1 + 2 * 2) 4) % 7
      = modexpProd 3 5 (2 * 2) 3 % 7 :=
  rowLoop2Measured_residue witnessD 3 5 7 2 4 2 3 3
    (by norm_num) (by norm_num) (by decide)
    (by norm_num) witnessD_hTred (by norm_num)
    (by intro k hk; unfold witnessD; interval_cases k <;> decide)

/-- The measured Toffoli count at the witness params pins to the concrete value:
    `numWin=2, w=2, bits=4` gives `2 * (4*2*2^2 + 8*4) = 2 * (32 + 32) = 128`. -/
theorem toffoli_rowLoop2Measured_witness_value :
    EGate.toffoli (rowLoop2Measured witnessD 2 2 4 7 2) = 128 := by
  rw [toffoli_rowLoop2Measured]; norm_num

/-! ## Verification gate -- every headline axiom-clean {propext, Classical.choice,
    Quot.sound}.  Enforced (build-failing) via #verify_clean. -/

#verify_clean measWindowedModNStepT_eq
#verify_clean measWindowedModNMulT_eq
#verify_clean measWindowedModNStepT_eq_at
#verify_clean measWindowedModNMulT_eq_at
#verify_clean modNStepInvT_step_at
#verify_clean modNStepInvT_fold_at
#verify_clean modNStepInvT_fold_at_full
#verify_clean measWindowedModNMulT_eq_at_full
#verify_clean rowLoop2MeasuredAt_at_default
#verify_clean rowLoop2MeasuredAt_output_state
#verify_clean rowLoop2MeasuredAt_value
#verify_clean modNStepInvAt_of_default
#verify_clean measWindowedModNMulT_eq_reAt
#verify_clean rowLoop2Measured_eq_cuccaro
#verify_clean rowLoop2Measured_value
#verify_clean rowLoop2Measured_residue
#verify_clean toffoli_rowLoop2Measured
#verify_clean rowLoop2Measured_residue_witness
#verify_clean toffoli_rowLoop2Measured_witness_value
#verify_clean modNReduceFlag_frame_outside
#verify_clean measModNLookupAddStep_frame
#verify_clean measWindowedModNStepT_frame
#verify_clean measWindowedModNMulT_frame
#verify_clean rowLoop2MeasuredAt_frame

end FormalRV.Audit.Gidney2025.RealModexpLoop2Measured
