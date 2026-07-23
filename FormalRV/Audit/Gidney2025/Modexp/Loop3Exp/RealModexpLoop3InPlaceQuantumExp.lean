/-
  FormalRV.Audit.Gidney2025.RealModexpLoop3InPlaceQuantumExp
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917, technique B), loop3 -- a MEASURED, IN-PLACE
  windowed modular EXPONENTIATION whose GATE IS FIXED (independent of the
  exponent value) and whose multiplier is selected at RUNTIME by an exponent
  value read from a SEPARATE quantum register.

  ## Why this file exists (the requirement the classical-baked version misses)

  The sibling file `RealModexpLoop3InPlace.lean` folds `selMulInPlace` with the
  per-window multiplier `mSel p g_p w3 S k = g_p^(window w3 S k * (2^w3)^k) % p`
  BAKED INTO THE TABLE.  Because `mSel` is a function of the CLASSICAL exponent
  `S`, that gate DEPENDS on `S` -- there is no quantum exponent register, so the
  "quantum-selected" claim is a MISLABEL.  The genuine object must hold the
  exponent in a SEPARATE register, read at every pass via `copyWindowAt`, with
  ONE FIXED gate serving every exponent value.

  ## What this file delivers -- OPTION 2 (transport of the coherent object)

  `WindowedCircuit.windowedExpInPlaceQ` (WindowedExpInPlaceQ.lean:1153) is ALREADY
  PROVEN (`windowedExpInPlaceQ_correct`, :1240) to be a FIXED reversible `Gate`
  (no exponent parameter) that, on an `ExpReady` state whose SEPARATE exponent
  register holds basis value `e`, lands `y <- g^e * y mod 2^bits` with the
  EXPONENT REGISTER PRESERVED.  The multiplier is genuinely selected at runtime:
  each `expWindowStepOf` uses `copyWindowAt` to read BOTH the mul-window (from the
  y-register) AND the exp-window (from the SEPARATE exponent register `eBase`), so
  the gate is independent of `e` and the tables carry only the CLASSICAL base
  `g_k`.  This is the same separate-register mechanism as `expWindowStepOf`.

  Here we TRANSPORT that coherent object onto the MEASURED / `EGate.toffoli`
  n-track, exactly as `RealModexpLoop2Measured` transports the loop2 reduce
  circuit.  We build a measured `EGate` `measWindowedExpInPlaceQ` whose
  `EGate.applyNat` EQUALS `windowedExpInPlaceQ`'s `Gate.applyNat` on every
  `ExpReady` input, by replacing each reversible lookup UNCOMPUTE read (the second
  `lookupReadAt` inside `lookupAddAtOf`) with a measurement-clear `mz` of the
  addend word.  The equality is discharged, step by step, by the ALREADY-PROVEN
  crux `MeasuredWindowedModN.mzClear_eq_lookupRead_on_loaded` (the `mz`-clear and
  the re-read agree on the loaded-addend subspace), carrying the coherent object's
  own `ExpStepInv` / `ExpReady` invariant across the fold.  The FIXED measured
  gate then inherits `windowedExpInPlaceQ_correct`'s value AND exponent-register
  preservation VERBATIM.

  ## HONEST label: mod-2^bits COSET (NOT g_p^S mod p)

  This is the mod-`2^bits` COSET / runway representation (`y <- g^S mod 2^bits`),
  the paper's coset arithmetic, NOT the exact `g_p^S mod p` per-prime residue.
  The exact mod-`p` reduce is the NAMED residual (OPTION 1), deliberately not
  attempted here: it would require a measured mod-`p` concatenated-address step
  proof from scratch (~500 lines).  What IS delivered is the non-negotiable
  property: a SINGLE FIXED measured gate, quantified over the exponent value held
  in a SEPARATE register, exponent register preserved.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.
  ASCII-only comments.
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Arithmetic.Windowed.WindowedExpInPlaceQ
import FormalRV.Shor.MeasuredWindowedModN

namespace FormalRV.Audit.Gidney2025.RealModexpLoop3InPlaceQuantumExp

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor
open FormalRV.Shor.WindowedCircuit
open FormalRV.Shor.MeasUncompute
open FormalRV.Shor.MeasuredWindowedModN

/-============================================================================
  PART 1 -- The MEASURED plain (mod-2^bits) lookup-add and its transport.

  The coherent object's inner brick is `lookupAddAtOf A w W T bits q_start`
  = `read ; A.circuit ; read` (the SECOND read is the reversible uncompute).
  On the Cuccaro adder its measured analogue replaces that uncompute read with an
  `mz`-clear of the addend word: `measLookupAdd` (MeasUncompute.lean:77) is
  EXACTLY that object (`read ; cuccaro_n_bit_adder_full ; mz-clear`).  We prove
  it equals `lookupAddAtOf cuccaroAdder` on any loaded-address clean state, via
  the crux `mzClear_eq_lookupRead_on_loaded`.
============================================================================-/

/-- **Plain measured lookup-add = reversible lookup-add on a loaded state.**
    On a state with the lookup ctrl set, address `= v` (`< 2^w`), AND-ancillas
    `0`, addend word clean, accumulator `= s`, and carry-in clean, the measured
    `measLookupAdd` (read ; add ; `mz`-clear) has the SAME `applyNat` as the
    reversible `lookupAddAtOf cuccaroAdder` (read ; add ; read).  The two share
    the read+add prefix; the trailing uncompute read and the `mz`-clear agree on
    the post-add loaded-addend state by `mzClear_eq_lookupRead_on_loaded`. -/
theorem measLookupAdd_applyNat_eq
    (w bits : Nat) (T : Nat → Nat) (q_start v : Nat) (f : Nat → Bool)
    (hw : 0 < w) (hv : v < 2 ^ w) (hq : 2 * w < q_start)
    (hctrl : f ulookup_ctrl_idx = true)
    (haddr : ∀ i, i < w → f (ulookup_address_idx i) = v.testBit i)
    (hand : ∀ i, i < w → f (ulookup_and_idx i) = false)
    (h_clean : ∀ j, j < bits → f (addendIdx q_start j) = false) :
    EGate.applyNat (measLookupAdd w bits T bits q_start) f
      = Gate.applyNat (lookupAddAtOf cuccaroAdder w bits T bits q_start) f := by
  -- position facts
  have hph : ∀ k, k < bits → 2 * w < addendIdx q_start k := fun k _ => by
    unfold addendIdx; omega
  have hpi : ∀ k l, k < bits → l < bits →
      addendIdx q_start k = addendIdx q_start l → k = l :=
    fun k l _ _ h => by unfold addendIdx at h; omega
  have hctrl_ne : ∀ k, k < bits → ulookup_ctrl_idx ≠ addendIdx q_start k :=
    fun k _ => by unfold ulookup_ctrl_idx addendIdx; omega
  have haddr_ne : ∀ i, i < w → ∀ k, k < bits →
      ulookup_address_idx i ≠ addendIdx q_start k :=
    fun i hi k _ => by unfold ulookup_address_idx addendIdx; omega
  have hand_ne : ∀ i, i < w → ∀ k, k < bits →
      ulookup_and_idx i ≠ addendIdx q_start k :=
    fun i hi k _ => by unfold ulookup_and_idx addendIdx; omega
  -- shared prefix: g1 = read f, g2 = add g1
  set g1 := Gate.applyNat (lookupReadAt w (addendIdx q_start) bits T) f with hg1
  set g2 := Gate.applyNat (cuccaro_n_bit_adder_full bits q_start) g1 with hg2
  obtain ⟨hs1v, hs1f⟩ :=
    lookupReadAt_selects w bits T (addendIdx q_start) f v hw hv hctrl haddr hand hph hpi
  -- g1 register facts
  have hg1_ctrl : g1 ulookup_ctrl_idx = true := by
    rw [hg1, hs1f _ (fun k hk => hctrl_ne k hk)]; exact hctrl
  have hg1_addr : ∀ i, i < w → g1 (ulookup_address_idx i) = v.testBit i := fun i hi => by
    rw [hg1, hs1f _ (fun k hk => haddr_ne i hi k hk)]; exact haddr i hi
  have hg1_and : ∀ i, i < w → g1 (ulookup_and_idx i) = false := fun i hi => by
    rw [hg1, hs1f _ (fun k hk => hand_ne i hi k hk)]; exact hand i hi
  have hg1_addend : ∀ j, j < bits → g1 (addendIdx q_start j) = (T v).testBit j := fun j hj => by
    rw [hg1, hs1v j hj, h_clean j hj, Bool.false_xor]
  -- g2 register facts (cuccaro frames the lookup regs below q_start, restores the addend)
  have hg2_ctrl : g2 ulookup_ctrl_idx = true := by
    rw [hg2, cuccaro_n_bit_adder_full_frame_below bits q_start g1 _
      (by unfold ulookup_ctrl_idx; omega)]
    exact hg1_ctrl
  have hg2_addr : ∀ i, i < w → g2 (ulookup_address_idx i) = v.testBit i := fun i hi => by
    rw [hg2, cuccaro_n_bit_adder_full_frame_below bits q_start g1 _
      (by unfold ulookup_address_idx; omega)]
    exact hg1_addr i hi
  have hg2_and : ∀ i, i < w → g2 (ulookup_and_idx i) = false := fun i hi => by
    rw [hg2, cuccaro_n_bit_adder_full_frame_below bits q_start g1 _
      (by unfold ulookup_and_idx; omega)]
    exact hg1_and i hi
  have hg2_addend : ∀ j, j < bits → g2 (addendIdx q_start j) = (T v).testBit j := fun j hj => by
    rw [hg2]
    show Gate.applyNat (cuccaro_n_bit_adder_full bits q_start) g1 (q_start + 2 * j + 2) = _
    rw [(cuccaro_n_bit_adder_full_correct bits q_start g1).2.2 j hj]
    exact hg1_addend j hj
  -- the CRUX: the trailing uncompute read = the mz-clear on the loaded g2
  have hcrux := mzClear_eq_lookupRead_on_loaded w bits T q_start v g2 hw hv hq
    hg2_ctrl hg2_addr hg2_and hg2_addend
  -- unfold both objects; both share the read+add prefix (cuccaroAdder.circuit =
  -- cuccaro_n_bit_adder_full, cuccaroAdder.addendIdx = addendIdx definitionally).
  -- The measured tail is `mz`-clear on g2; the reversible tail is the uncompute read
  -- on g2; the crux equates them.
  show EGate.applyNat (mzList ((List.range bits).map (addendIdx q_start))) g2
      = Gate.applyNat (lookupReadAt w (addendIdx q_start) bits T) g2
  rw [hcrux]

/-============================================================================
  PART 2 -- The MEASURED exponent-window step (mirror of `expWindowStepOf`).

  `measExpWindowStepOf` is `expWindowStepOf` with its inner `lookupAddAtOf`'s
  UNCOMPUTE read replaced by an `mz`-clear -- i.e. the two `copyWindowAt`
  wrappers (T-free plumbing, external to the uncompute divergence) are IDENTICAL,
  and the middle `read;add;read` becomes `read;add;mz` (`measLookupAdd`).  The
  exponent still enters ONLY through the `copyWindowAt wE eBase k wM` read of the
  SEPARATE exponent register -- the gate is FIXED (no exponent parameter).
============================================================================-/

/-- **The MEASURED exponent-window step** (`A := cuccaroAdder`).  Copy the
    mul-window into address bits `[0, wM)`, copy the exp-window (from the SEPARATE
    exponent register `eBase`) into `[wM, wM+wE)`, MEASURED lookup-add the
    two-argument row over the widened address, then uncopy both.  The exponent is
    read at RUNTIME via `copyWindowAt`; nothing in the gate depends on its value. -/
def measExpWindowStepOf (wE wM : Nat) (T : Nat → Nat)
    (bits q_start yBase eBase k j : Nat) : EGate :=
  EGate.seq (EGate.seq (EGate.seq (EGate.seq
    (EGate.base (copyWindowAt wM yBase j 0))
    (EGate.base (copyWindowAt wE eBase k wM)))
    (measLookupAdd (wE + wM) bits T bits q_start))
    (EGate.base (copyWindowAt wE eBase k wM)))
    (EGate.base (copyWindowAt wM yBase j 0))

/-============================================================================
  PART 3 -- STEP TRANSPORT: measured step = reversible step on `ExpStepInv`.

  The measured step and the coherent `expWindowStepOf cuccaroAdder` share the two
  `copyWindowAt` prefixes and the read+add; they diverge ONLY at the uncompute
  read vs the `mz`-clear, then re-converge on the two identical uncopies.  We
  derive the post-two-copy register facts from `ExpStepInv` (ctrl set, widened
  address holding the concatenated `window(y,j) + 2^wM*window(e,k)`, AND-ancillas
  and addend clean, accumulator `= s`, carry-in clean) and discharge the
  divergence by `measLookupAdd_applyNat_eq` -- the same shape as
  `RealModexpLoop2Measured.measWindowedModNStepT_eq`, only the mod-N reduce is
  absent (plain mod-2^bits) and the copy is doubled (mul + exp).
============================================================================-/

/-- **Step-level transport.**  On any `ExpStepInv` state (accumulator `s`), the
    MEASURED exponent-window step equals the coherent `expWindowStepOf
    cuccaroAdder` step (same `applyNat`).  The exponent enters only through the
    separate-register copy; the two objects are the same gate except the
    uncompute read is measured. -/
theorem measExpWindowStepOf_eq (wE wM bits numWin numExpWin y e k : Nat)
    (T : Nat → Nat) (hwM : 0 < wM) (hk : k < numExpWin)
    (j : Nat) (hj : j < numWin) (s : Nat) (g : Nat → Bool)
    (hg : ExpStepInv cuccaroAdder wE wM bits numWin numExpWin y e s g) :
    EGate.applyNat
        (measExpWindowStepOf wE wM T bits (1 + 2 * (wE + wM))
          (1 + 2 * (wE + wM) + cuccaroAdder.span bits)
          (1 + 2 * (wE + wM) + cuccaroAdder.span bits + numWin * wM) k j) g
      = Gate.applyNat
        (expWindowStepOf cuccaroAdder wE wM T bits (1 + 2 * (wE + wM))
          (1 + 2 * (wE + wM) + cuccaroAdder.span bits)
          (1 + 2 * (wE + wM) + cuccaroAdder.span bits + numWin * wM) k j) g := by
  obtain ⟨hF, hD, hC, hV⟩ := hg
  have hspan : cuccaroAdder.span bits = 2 * bits + 1 := rfl
  -- abbreviations for the yBase / eBase / q_start
  set q_start := 1 + 2 * (wE + wM) with hqs
  set yBase := 1 + 2 * (wE + wM) + cuccaroAdder.span bits with hyb
  set eBase := 1 + 2 * (wE + wM) + cuccaroAdder.span bits + numWin * wM with heb
  -- window range fact
  have hjw_le : j * wM + wM ≤ numWin * wM := by
    have h1 : (j + 1) * wM ≤ numWin * wM := Nat.mul_le_mul_right wM (by omega)
    have h2 : (j + 1) * wM = j * wM + wM := by ring
    omega
  -- copy-control disjointness (source wires never the targeted address wires)
  have hctrlM : ∀ i k', i < wM → k' < wM →
      yBase + j * wM + i ≠ ulookup_address_idx (0 + k') :=
    copyWindowAt_ctrl_ne wM yBase j 0 (by rw [hyb, hspan]; omega)
  have hctrlE : ∀ i k', i < wE → k' < wE →
      eBase + k * wE + i ≠ ulookup_address_idx (wM + k') :=
    copyWindowAt_ctrl_ne wE eBase k wM (by rw [heb, hspan]; omega)
  -- off-block facts for the two data registers
  have hy_out : ∀ i, i < wM →
      ¬ inBlock q_start (cuccaroAdder.span bits) (yBase + j * wM + i) := by
    intro i hi; rw [hqs, hyb, hspan]; unfold inBlock; omega
  have he_out : ∀ i, i < wE →
      ¬ inBlock q_start (cuccaroAdder.span bits) (eBase + k * wE + i) := by
    intro i hi; rw [hqs, heb, hspan]; unfold inBlock; omega
  -- pre-copy (g) register values, from the frame conjunct
  have hg_ctrl : g ulookup_ctrl_idx = true := by
    rw [hF _ (by rw [hqs, hspan]; unfold inBlock ulookup_ctrl_idx; omega)]
    exact expMulInputOf_ctrl cuccaroAdder wE wM bits numWin numExpWin y e
  have hg_addr_clean : ∀ i, i < wE + wM → g (ulookup_address_idx i) = false := by
    intro i hi
    rw [hF _ (by rw [hqs, hspan]; unfold inBlock ulookup_address_idx; omega)]
    exact expMulInputOf_low cuccaroAdder wE wM bits numWin numExpWin y e _
      (by unfold ulookup_ctrl_idx ulookup_address_idx; omega)
      (by rw [hspan]; unfold ulookup_address_idx; omega)
  have hg_and_clean : ∀ i, i < wE + wM → g (ulookup_and_idx i) = false := by
    intro i hi
    rw [hF _ (by rw [hqs, hspan]; unfold inBlock ulookup_and_idx; omega)]
    exact expMulInputOf_low cuccaroAdder wE wM bits numWin numExpWin y e _
      (by unfold ulookup_ctrl_idx ulookup_and_idx; omega)
      (by rw [hspan]; unfold ulookup_and_idx; omega)
  have hg_y : ∀ i, i < wM →
      g (yBase + j * wM + i)
        = encodeReg yBase (numWin * wM) y (yBase + j * wM + i) := by
    intro i hi
    rw [hF _ (hy_out i hi)]
    refine expMulInputOf_y cuccaroAdder wE wM bits numWin numExpWin y e _
      (by unfold ulookup_ctrl_idx; rw [hyb, hspan]; omega) ?_
    rw [hyb, hspan]; omega
  have hg_e : ∀ i, i < wE →
      g (eBase + k * wE + i)
        = encodeReg eBase (numExpWin * wE) e (eBase + k * wE + i) := by
    intro i hi
    rw [hF _ (he_out i hi)]
    exact expMulInputOf_e cuccaroAdder wE wM bits numWin numExpWin y e _
      (by rw [heb, hspan]; omega)
  -- g1 = copy mul-window: address[0,wM) receives the mul-window digit
  set g1 := Gate.applyNat (copyWindowAt wM yBase j 0) g with hg1def
  have hg1_frame : ∀ p, (∀ i, i < wM → p ≠ ulookup_address_idx i) → g1 p = g p := by
    intro p hp
    rw [hg1def]
    exact copyWindowAt_frame wM yBase j 0 g p
      (fun i hi => by rw [Nat.zero_add]; exact hp i hi)
  have hg1_addr_lo : ∀ i, i < wM →
      g1 (ulookup_address_idx i) = (WindowedArith.window wM y j).testBit i := by
    intro i hi
    have h := copyWindowAt_copies wM yBase j 0 g hctrlM
      (fun i' hi' => by rw [Nat.zero_add]; exact hg_addr_clean i' (by omega)) i hi
    rw [Nat.zero_add] at h
    rw [hg1def, h, hg_y i hi, encodeReg_window_bit yBase wM numWin y j i hi hj]
  have hg1_addr_hi : ∀ i, i < wE → g1 (ulookup_address_idx (wM + i)) = false := by
    intro i hi
    rw [hg1_frame _ (fun i' hi' => by unfold ulookup_address_idx; omega)]
    exact hg_addr_clean (wM + i) (by omega)
  have hg1_ctrl : g1 ulookup_ctrl_idx = true := by
    rw [hg1_frame _ (fun i hi => by unfold ulookup_ctrl_idx ulookup_address_idx; omega)]
    exact hg_ctrl
  have hg1_and : ∀ i, i < wE + wM → g1 (ulookup_and_idx i) = false := by
    intro i hi
    rw [hg1_frame _ (fun i' hi' => by unfold ulookup_and_idx ulookup_address_idx; omega)]
    exact hg_and_clean i hi
  have hg1_e : ∀ i, i < wE →
      g1 (eBase + k * wE + i) = g (eBase + k * wE + i) :=
    fun i hi => hg1_frame _ (fun i' hi' => by rw [heb, hspan]; unfold ulookup_address_idx; omega)
  -- g2 = copy exp-window: address[wM,wM+wE) receives the exp-window digit
  set g2 := Gate.applyNat (copyWindowAt wE eBase k wM) g1 with hg2def
  have hg2_frame : ∀ p, (∀ i, i < wE → p ≠ ulookup_address_idx (wM + i)) →
      g2 p = g1 p := by
    intro p hp
    rw [hg2def]
    exact copyWindowAt_frame wE eBase k wM g1 p hp
  have hg2_addr_hi : ∀ i, i < wE →
      g2 (ulookup_address_idx (wM + i)) = (WindowedArith.window wE e k).testBit i := by
    intro i hi
    rw [hg2def,
        copyWindowAt_copies wE eBase k wM g1 hctrlE (fun i' hi' => hg1_addr_hi i' hi') i hi,
        hg1_e i hi, hg_e i hi, encodeReg_window_bit eBase wE numExpWin e k i hi hk]
  have hg2_addr_lo : ∀ i, i < wM →
      g2 (ulookup_address_idx i) = (WindowedArith.window wM y j).testBit i := by
    intro i hi
    rw [hg2_frame _ (fun i' hi' => by unfold ulookup_address_idx; omega)]
    exact hg1_addr_lo i hi
  -- the widened address holds the CONCATENATED value
  have hg2_addr : ∀ i, i < wE + wM →
      g2 (ulookup_address_idx i)
        = (WindowedArith.window wM y j
            + 2 ^ wM * WindowedArith.window wE e k).testBit i := by
    intro i hi
    rw [concat_testBit wM (WindowedArith.window wM y j)
          (WindowedArith.window wE e k) i (WindowedArith.window_lt wM y j)]
    by_cases hilo : i < wM
    · rw [if_pos hilo]; exact hg2_addr_lo i hilo
    · rw [if_neg hilo]
      have h := hg2_addr_hi (i - wM) (by omega)
      rw [show wM + (i - wM) = i by omega] at h
      exact h
  have hg2_ctrl : g2 ulookup_ctrl_idx = true := by
    rw [hg2_frame _ (fun i hi => by unfold ulookup_ctrl_idx ulookup_address_idx; omega)]
    exact hg1_ctrl
  have hg2_and : ∀ i, i < wE + wM → g2 (ulookup_and_idx i) = false := by
    intro i hi
    rw [hg2_frame _ (fun i' hi' => by unfold ulookup_and_idx ulookup_address_idx; omega)]
    exact hg1_and i hi
  -- concrete cuccaro index values (addend/augend never an address wire, since
  -- addend/augend >= q_start + 1 > 1 + 2i = ulookup_address_idx i for i < wE+wM,
  -- using q_start = 1 + 2(wE+wM)).
  have haddr_lt_qs : ∀ i, i < wE + wM → ulookup_address_idx i < q_start := by
    intro i hi; unfold ulookup_address_idx; rw [hqs]; omega
  -- addend clean (from D, framed past both copies)
  have haddend_frame : ∀ l, l < bits →
      g2 (cuccaroAdder.addendIdx q_start l) = false := by
    intro l hl
    have hval : cuccaroAdder.addendIdx q_start l = q_start + 2 * l + 2 := rfl
    rw [hval,
        hg2_frame _ (fun i hi => by have := haddr_lt_qs (wM + i) (by omega); omega),
        hg1_frame _ (fun i hi => by have := haddr_lt_qs i (by omega); omega),
        ← hval]
    exact hD l hl
  -- concatenated address value and its bound
  set v := WindowedArith.window wM y j + 2 ^ wM * WindowedArith.window wE e k with hvdef
  have hv : v < 2 ^ (wE + wM) :=
    concat_lt wE wM _ _ (WindowedArith.window_lt wM y j) (WindowedArith.window_lt wE e k)
  have hw : 0 < wE + wM := by omega
  have hq : 2 * (wE + wM) < q_start := by rw [hqs]; omega
  -- the MIDDLE transport on g2 (measLookupAdd = lookupAddAtOf on the loaded state)
  have hmid := measLookupAdd_applyNat_eq (wE + wM) bits T q_start v g2
    hw hv hq hg2_ctrl hg2_addr hg2_and haddend_frame
  -- assemble: both steps are copyMul ; copyExp ; MIDDLE ; copyExp ; copyMul
  unfold measExpWindowStepOf expWindowStepOf
  simp only [EGate.applyNat, Gate.applyNat_seq]
  -- fold the two shared copy prefixes into g1, g2
  rw [← hg1def, ← hg2def, hmid]

/-============================================================================
  PART 4 -- PASS TRANSPORT: measured pass = reversible pass on `ExpStepInv`.

  Fold the step transport over the mul-windows.  Mirrors
  `RealModexpLoop2Measured.measWindowedModNMulT_eq`: the invariant is carried by
  the coherent `expStepInvRow_fold_acc` (each measured step's reversible
  counterpart advances `ExpStepInv`), and each step agrees by
  `measExpWindowStepOf_eq`.
============================================================================-/

/-- **The MEASURED exponent-window pass** (fold of measured steps over the
    mul-windows), the `EGate` analogue of `expWindowPassOf cuccaroAdder`. -/
def measExpWindowPassOf (wE wM : Nat) (Tfam : Nat → Nat → Nat)
    (bits q_start yBase eBase k numWin : Nat) : EGate :=
  (List.range numWin).foldl
    (fun g j => EGate.seq g
      (measExpWindowStepOf wE wM (Tfam j) bits q_start yBase eBase k j))
    (EGate.base Gate.I)

/-- **Pass-level transport.**  From ANY `ExpStepInv` state with partial sum
    `acc0`, the MEASURED pass over the first `n <= numWin` mul-windows equals the
    coherent `expWindowPassOf cuccaroAdder` pass (same `applyNat`).  The invariant
    is carried by `expStepInvRow_fold_acc`; each window agrees by
    `measExpWindowStepOf_eq`. -/
theorem measExpWindowPassOf_eq (wE wM bits numWin numExpWin y e k acc0 : Nat)
    (Tfam : Nat → Nat → Nat) (hwM : 0 < wM) (hk : k < numExpWin)
    (g : Nat → Bool)
    (hg : ExpStepInv cuccaroAdder wE wM bits numWin numExpWin y e acc0 g) :
    ∀ n, n ≤ numWin →
      EGate.applyNat
          (measExpWindowPassOf wE wM Tfam bits (1 + 2 * (wE + wM))
            (1 + 2 * (wE + wM) + cuccaroAdder.span bits)
            (1 + 2 * (wE + wM) + cuccaroAdder.span bits + numWin * wM) k n) g
        = Gate.applyNat
          (expWindowPassOf cuccaroAdder wE wM Tfam bits (1 + 2 * (wE + wM))
            (1 + 2 * (wE + wM) + cuccaroAdder.span bits)
            (1 + 2 * (wE + wM) + cuccaroAdder.span bits + numWin * wM) k n) g := by
  intro n
  induction n with
  | zero =>
    intro _
    simp [measExpWindowPassOf, expWindowPassOf, EGate.applyNat, Gate.applyNat_I]
  | succ n ih =>
    intro hn
    have hn' : n ≤ numWin := by omega
    have hsplit_m : measExpWindowPassOf wE wM Tfam bits (1 + 2 * (wE + wM))
          (1 + 2 * (wE + wM) + cuccaroAdder.span bits)
          (1 + 2 * (wE + wM) + cuccaroAdder.span bits + numWin * wM) k (n + 1)
        = EGate.seq (measExpWindowPassOf wE wM Tfam bits (1 + 2 * (wE + wM))
            (1 + 2 * (wE + wM) + cuccaroAdder.span bits)
            (1 + 2 * (wE + wM) + cuccaroAdder.span bits + numWin * wM) k n)
            (measExpWindowStepOf wE wM (Tfam n) bits (1 + 2 * (wE + wM))
              (1 + 2 * (wE + wM) + cuccaroAdder.span bits)
              (1 + 2 * (wE + wM) + cuccaroAdder.span bits + numWin * wM) k n) := by
      unfold measExpWindowPassOf
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hsplit_u : expWindowPassOf cuccaroAdder wE wM Tfam bits (1 + 2 * (wE + wM))
          (1 + 2 * (wE + wM) + cuccaroAdder.span bits)
          (1 + 2 * (wE + wM) + cuccaroAdder.span bits + numWin * wM) k (n + 1)
        = Gate.seq (expWindowPassOf cuccaroAdder wE wM Tfam bits (1 + 2 * (wE + wM))
            (1 + 2 * (wE + wM) + cuccaroAdder.span bits)
            (1 + 2 * (wE + wM) + cuccaroAdder.span bits + numWin * wM) k n)
            (expWindowStepOf cuccaroAdder wE wM (Tfam n) bits (1 + 2 * (wE + wM))
              (1 + 2 * (wE + wM) + cuccaroAdder.span bits)
              (1 + 2 * (wE + wM) + cuccaroAdder.span bits + numWin * wM) k n) := by
      unfold expWindowPassOf
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hsplit_m, hsplit_u]
    simp only [EGate.applyNat, Gate.applyNat_seq]
    rw [ih hn']
    -- carry the invariant with the coherent generic-ROW fold, then agree per step.
    have hinv := expStepInvRow_fold_acc cuccaroAdder wE wM bits numWin numExpWin y e k
      acc0 Tfam hwM hk g hg n hn'
    exact measExpWindowStepOf_eq wE wM bits numWin numExpWin y e k (Tfam n)
      hwM hk n (by omega) _ _ hinv

/-============================================================================
  PART 5 -- ROUND TRANSPORT: measured in-place round = reversible round on
  `ExpReady`.

  `measExpWindowInPlaceOf` is `expWindowInPlaceOf cuccaroAdder` with both passes
  measured (the `accYSwap` is already T-free and shared).  On an `ExpReady`
  state, pass 1 transports from `ExpReady.toExpStepInv` (acc0 = 0), the swap is
  the SAME `Gate.applyNat` on the (now equal) states, and pass 2 transports from
  the reconstructed post-swap `ExpStepInv` (acc0 = y) -- the same post-swap
  invariant `expWindowInPlace_correct` builds internally.
============================================================================-/

/-- **The MEASURED in-place quantum-selected window round** (`A := cuccaroAdder`):
    `measPass(expTable g_k) ; accYSwap ; measPass(expTableInv g_kinv)`.  The gate
    is FIXED -- only the tables carry the classical base `g_k`/`g_kinv`; the
    exponent enters only through the separate-register copies inside each pass. -/
def measExpWindowInPlaceOf (wE wM bits numWin g_k g_kinv k : Nat) : EGate :=
  EGate.seq
    (EGate.seq
      (measExpWindowPassOf wE wM (expTable g_k wM) bits (1 + 2 * (wE + wM))
        (1 + 2 * (wE + wM) + cuccaroAdder.span bits)
        (1 + 2 * (wE + wM) + cuccaroAdder.span bits + numWin * wM) k numWin)
      (EGate.base (accYSwap cuccaroAdder (wE + wM) bits)))
    (measExpWindowPassOf wE wM (expTableInv g_kinv wM bits) bits
      (1 + 2 * (wE + wM))
      (1 + 2 * (wE + wM) + cuccaroAdder.span bits)
      (1 + 2 * (wE + wM) + cuccaroAdder.span bits + numWin * wM) k numWin)

/-- **Round-level transport.**  On any `ExpReady` state with y-value `y < 2^bits`,
    the MEASURED in-place round equals the coherent `expWindowInPlaceOf
    cuccaroAdder` round (same `applyNat`), for `numWin*wM = bits`.  The two passes
    transport by `measExpWindowPassOf_eq`; the swap is identical. -/
theorem measExpWindowInPlaceOf_eq (wE wM bits numWin numExpWin g_k g_kinv y e k : Nat)
    (hwM : 0 < wM) (hbits : numWin * wM = bits) (hk : k < numExpWin)
    (hy : y < 2 ^ bits)
    (f : Nat → Bool) (hf : ExpReady cuccaroAdder wE wM bits numWin numExpWin y e f) :
    EGate.applyNat (measExpWindowInPlaceOf wE wM bits numWin g_k g_kinv k) f
      = Gate.applyNat (expWindowInPlaceOf cuccaroAdder wE wM bits numWin g_k g_kinv k) f := by
  have hpow : (2 : Nat) ^ (wM * numWin) = 2 ^ bits := by
    rw [Nat.mul_comm wM numWin, hbits]
  have hy1 : y < 2 ^ (wM * numWin) := by rw [hpow]; exact hy
  have hinj : ∀ i j, i < bits → j < bits →
      cuccaroAdder.augendIdx (1 + 2 * (wE + wM)) i
        = cuccaroAdder.augendIdx (1 + 2 * (wE + wM)) j → i = j :=
    fun i j _ _ h => cuccaroAdder_augendIdx_inj (1 + 2 * (wE + wM)) i j h
  -- standing zone facts (mirroring expWindowInPlace_correct)
  have hadd_lt : ∀ i, i < bits →
      cuccaroAdder.addendIdx (1 + 2 * (wE + wM)) i
        < 1 + 2 * (wE + wM) + cuccaroAdder.span bits := by
    intro i hi
    have hblk := cuccaroAdder.addendIdx_inBlock bits (1 + 2 * (wE + wM)) i hi
    unfold inBlock at hblk; omega
  have hy_off : ∀ i : Nat,
      ¬ inBlock (1 + 2 * (wE + wM)) (cuccaroAdder.span bits)
        (1 + 2 * (wE + wM) + cuccaroAdder.span bits + i) := by
    intro i; unfold inBlock; omega
  -- expose the three stages
  unfold measExpWindowInPlaceOf expWindowInPlaceOf
  simp only [EGate.applyNat, Gate.applyNat_seq]
  set s1 : Nat → Bool :=
    Gate.applyNat (expWindowPassOf cuccaroAdder wE wM (expTable g_k wM) bits
      (1 + 2 * (wE + wM)) (1 + 2 * (wE + wM) + cuccaroAdder.span bits)
      (1 + 2 * (wE + wM) + cuccaroAdder.span bits + numWin * wM) k numWin) f with hs1def
  set s2 : Nat → Bool :=
    Gate.applyNat (accYSwap cuccaroAdder (wE + wM) bits) s1 with hs2def
  -- PASS 1 TRANSPORT: measured pass1 f = reversible pass1 f = s1
  have hpass1 : EGate.applyNat
      (measExpWindowPassOf wE wM (expTable g_k wM) bits (1 + 2 * (wE + wM))
        (1 + 2 * (wE + wM) + cuccaroAdder.span bits)
        (1 + 2 * (wE + wM) + cuccaroAdder.span bits + numWin * wM) k numWin) f = s1 := by
    rw [hs1def]
    exact measExpWindowPassOf_eq wE wM bits numWin numExpWin y e k 0
      (expTable g_k wM) hwM hk f hf.toExpStepInv numWin le_rfl
  -- reconstruct the post-swap invariant h2 (acc0 = y), exactly as
  -- expWindowInPlace_correct does.
  have h1 := expStepInvT_full_pass cuccaroAdder wE wM bits
    (g_k ^ WindowedArith.window wE e k) numWin numExpWin y e k 0
    (expTable g_k wM)
    (fun j _ => expTable_row g_k wM j _ _ (WindowedArith.window_lt wM y j))
    hwM hk hy1 f hf.toExpStepInv
  rw [Nat.zero_add] at h1
  obtain ⟨h1F, h1D, h1C, h1V⟩ := h1
  rw [← hs1def] at h1F h1D h1C h1V
  have h1aug : ∀ i, i < bits →
      s1 (cuccaroAdder.augendIdx (1 + 2 * (wE + wM)) i)
        = (g_k ^ WindowedArith.window wE e k * y % 2 ^ bits).testBit i := by
    intro i hi
    rw [← decodeReg_testBit (cuccaroAdder.augendIdx (1 + 2 * (wE + wM))) bits s1 i hi, h1V]
  have h1y : ∀ i, i < bits →
      s1 (1 + 2 * (wE + wM) + cuccaroAdder.span bits + i) = y.testBit i := by
    intro i hi
    rw [h1F _ (hy_off i),
        expMulInputOf_y cuccaroAdder wE wM bits numWin numExpWin y e _
          (by unfold ulookup_ctrl_idx; omega) (by omega),
        encodeReg_at _ _ _ i (by omega)]
  obtain ⟨hsw_acc, hsw_y, hsw_fr⟩ := accYSwap_apply cuccaroAdder (wE + wM) bits s1 hinj
  rw [← hs2def] at hsw_acc hsw_y hsw_fr
  have h2 : ExpStepInv cuccaroAdder wE wM bits numWin numExpWin
      (g_k ^ WindowedArith.window wE e k * y % 2 ^ bits) e y s2 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p hp
      by_cases hpy : ∃ i, i < bits ∧ p = 1 + 2 * (wE + wM) + cuccaroAdder.span bits + i
      · obtain ⟨i, hi, rfl⟩ := hpy
        rw [hsw_y i hi, h1aug i hi,
            expMulInputOf_y cuccaroAdder wE wM bits numWin numExpWin _ e _
              (by unfold ulookup_ctrl_idx; omega) (by omega),
            encodeReg_at _ _ _ i (by omega)]
      · push Not at hpy
        have hpa : ∀ i, i < bits → p ≠ cuccaroAdder.augendIdx (1 + 2 * (wE + wM)) i :=
          fun i hi heq =>
            hp (heq ▸ cuccaroAdder.augendIdx_inBlock bits (1 + 2 * (wE + wM)) i hi)
        rw [hsw_fr p (fun i hi => ⟨hpa i hi, hpy i hi⟩), h1F p hp]
        by_cases hpc : p = ulookup_ctrl_idx
        · rw [hpc, expMulInputOf_ctrl, expMulInputOf_ctrl]
        · unfold inBlock at hp
          push Not at hp
          by_cases hplow : p < 1 + 2 * (wE + wM) + cuccaroAdder.span bits
          · have hlow : p < 1 + 2 * (wE + wM) := by
              by_contra hcon
              have := hp (by omega); omega
            rw [expMulInputOf_low cuccaroAdder wE wM bits numWin numExpWin y e p hpc
                  (by omega),
                expMulInputOf_low cuccaroAdder wE wM bits numWin numExpWin _ e p hpc
                  (by omega)]
          · have hphigh : 1 + 2 * (wE + wM) + cuccaroAdder.span bits + numWin * wM ≤ p := by
              by_contra hcon
              exact hpy (p - (1 + 2 * (wE + wM) + cuccaroAdder.span bits)) (by omega)
                (by omega)
            rw [expMulInputOf_e cuccaroAdder wE wM bits numWin numExpWin y e p hphigh,
                expMulInputOf_e cuccaroAdder wE wM bits numWin numExpWin _ e p hphigh]
    · intro i hi
      rw [hsw_fr _ (fun l hl =>
            ⟨Ne.symm (cuccaroAdder.augend_addend_disjoint (1 + 2 * (wE + wM)) l i),
             by have := hadd_lt i hi; omega⟩)]
      exact h1D i hi
    · refine cuccaroAdder.ancClean_ext bits (1 + 2 * (wE + wM)) s1 s2 ?_ h1C
      intro p hin hoff
      exact (hsw_fr p (fun l hl =>
        ⟨(hoff l hl).1, by unfold inBlock at hin; omega⟩)).symm
    · exact decodeReg_eq_mod_of_testBit _ bits y s2
        (fun i hi => by rw [hsw_acc i hi, h1y i hi])
  -- PASS 2 TRANSPORT: measured pass2 s2 = reversible pass2 s2
  have hpass2 : EGate.applyNat
      (measExpWindowPassOf wE wM (expTableInv g_kinv wM bits) bits (1 + 2 * (wE + wM))
        (1 + 2 * (wE + wM) + cuccaroAdder.span bits)
        (1 + 2 * (wE + wM) + cuccaroAdder.span bits + numWin * wM) k numWin) s2
      = Gate.applyNat
      (expWindowPassOf cuccaroAdder wE wM (expTableInv g_kinv wM bits) bits (1 + 2 * (wE + wM))
        (1 + 2 * (wE + wM) + cuccaroAdder.span bits)
        (1 + 2 * (wE + wM) + cuccaroAdder.span bits + numWin * wM) k numWin) s2 :=
    measExpWindowPassOf_eq wE wM bits numWin numExpWin
      (g_k ^ WindowedArith.window wE e k * y % 2 ^ bits) e k y
      (expTableInv g_kinv wM bits) hwM hk s2 h2 numWin le_rfl
  -- assemble: measured (pass1 ; swap ; pass2) f = reversible (pass1 ; swap ; pass2) f
  rw [hpass1, ← hs2def, hpass2]

/-============================================================================
  PART 6 -- CHAIN TRANSPORT: the FIXED measured gate = the FIXED reversible gate
  on every `ExpReady` input.

  Fold the round transport over the exponent windows.  The `ExpReady` invariant
  is carried by the coherent `windowedExpInPlaceQ_fold` (each reversible round
  returns `ExpReady` with the SAME exponent value `e`), and each round agrees by
  `measExpWindowInPlaceOf_eq`.  Round `k` uses the CLASSICAL constants
  `g^((2^wE)^k)` / `ginv^((2^wE)^k)`; NOTHING depends on the exponent value `e`.
============================================================================-/

/-- **THE FIXED MEASURED gate.**  The `nE`-fold chain of measured in-place
    quantum-selected rounds, round `k` with the CLASSICAL constants
    `g^((2^wE)^k)` / `ginv^((2^wE)^k)`.  This is ONE gate independent of the
    exponent value: `windowedExpInPlaceQ`'s measured analogue.  The exponent
    enters ONLY through the separate register read (via `copyWindowAt`) inside
    each round -- the `def` does NOT take the exponent value as a parameter. -/
def measWindowedExpInPlaceQ (wE wM bits numWin g ginv nE : Nat) : EGate :=
  (List.range nE).foldl
    (fun gate k => EGate.seq gate
      (measExpWindowInPlaceOf wE wM bits numWin
        (g ^ (2 ^ wE) ^ k) (ginv ^ (2 ^ wE) ^ k) k))
    (EGate.base Gate.I)

/-- **Chain-level transport (fold).**  On any `ExpReady` state with y-value
    `y < 2^bits`, the first `n <= numExpWin` measured rounds equal the first `n`
    coherent `windowedExpInPlaceQ` rounds (same `applyNat`).  The `ExpReady`
    invariant is carried by `windowedExpInPlaceQ_fold`; each round agrees by
    `measExpWindowInPlaceOf_eq`. -/
theorem measWindowedExpInPlaceQ_eq (wE wM bits numWin numExpWin g ginv y e : Nat)
    (hwM : 0 < wM) (hbits : numWin * wM = bits) (hy : y < 2 ^ bits)
    (hg : g * ginv % 2 ^ bits = 1)
    (f : Nat → Bool)
    (hf : ExpReady cuccaroAdder wE wM bits numWin numExpWin y e f) :
    ∀ n, n ≤ numExpWin →
      EGate.applyNat (measWindowedExpInPlaceQ wE wM bits numWin g ginv n) f
        = Gate.applyNat (windowedExpInPlaceQ cuccaroAdder wE wM bits numWin g ginv n) f := by
  have hinj : ∀ i j, i < bits → j < bits →
      cuccaroAdder.augendIdx (1 + 2 * (wE + wM)) i
        = cuccaroAdder.augendIdx (1 + 2 * (wE + wM)) j → i = j :=
    fun i j _ _ h => cuccaroAdder_augendIdx_inj (1 + 2 * (wE + wM)) i j h
  intro n
  induction n with
  | zero =>
    intro _
    simp [measWindowedExpInPlaceQ, windowedExpInPlaceQ, EGate.applyNat, Gate.applyNat_I]
  | succ n ih =>
    intro hn
    have hn' : n ≤ numExpWin := by omega
    have hsplit_m : measWindowedExpInPlaceQ wE wM bits numWin g ginv (n + 1)
        = EGate.seq (measWindowedExpInPlaceQ wE wM bits numWin g ginv n)
            (measExpWindowInPlaceOf wE wM bits numWin
              (g ^ (2 ^ wE) ^ n) (ginv ^ (2 ^ wE) ^ n) n) := by
      unfold measWindowedExpInPlaceQ
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hsplit_u : windowedExpInPlaceQ cuccaroAdder wE wM bits numWin g ginv (n + 1)
        = Gate.seq (windowedExpInPlaceQ cuccaroAdder wE wM bits numWin g ginv n)
            (expWindowInPlaceOf cuccaroAdder wE wM bits numWin
              (g ^ (2 ^ wE) ^ n) (ginv ^ (2 ^ wE) ^ n) n) := by
      unfold windowedExpInPlaceQ
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hsplit_m, hsplit_u]
    simp only [EGate.applyNat, Gate.applyNat_seq]
    rw [ih hn']
    -- After n reversible rounds: an ExpReady state with the running-product
    -- y-value and the SAME exponent value e.
    have hready := windowedExpInPlaceQ_fold cuccaroAdder wE wM bits numWin numExpWin
      g ginv y e hwM hbits hy hg hinj f hf n hn'
    exact measExpWindowInPlaceOf_eq wE wM bits numWin numExpWin
      (g ^ (2 ^ wE) ^ n) (ginv ^ (2 ^ wE) ^ n)
      ((∏ k ∈ Finset.range n,
          g ^ ((2 ^ wE) ^ k * WindowedArith.window wE e k)) * y % 2 ^ bits)
      e n hwM hbits (by omega) (Nat.mod_lt _ (Nat.two_pow_pos bits)) _ hready

/-============================================================================
  PART 7 -- HEADLINE: FIXED-GATE / SEPARATE-REGISTER measured in-place modexp.

  The whole measured chain equals `windowedExpInPlaceQ` on every `ExpReady`
  input, so it INHERITS `windowedExpInPlaceQ_correct`'s value AND exponent
  register preservation VERBATIM.  Quantified over the exponent value `e` held in
  the SEPARATE register, with ONE fixed gate serving every `e`.
============================================================================-/

/-- *** HEADLINE (VALUE + EXP-REGISTER PRESERVED, FIXED GATE, SEPARATE
    REGISTER).**  For `numWin*wM = bits`, `g*ginv = 1 (mod 2^bits)`, and ANY
    basis exponent `e < (2^wE)^numExpWin` held in the SEPARATE quantum exponent
    register, the FIXED measured gate `measWindowedExpInPlaceQ` maps the
    `ExpReady` state with y-value `y < 2^bits` to the `ExpReady` state with

        y <- g^e * y  mod 2^bits    (mod-2^bits COSET, NOT g_p^e mod p)

    and the EXPONENT REGISTER PRESERVED -- on the MEASURED object's OWN
    `EGate.applyNat`.  The gate is INDEPENDENT of `e` (its `def` takes only the
    classical `g`/`ginv`); the exponent enters ONLY through the register content.
    This holds for EVERY `e` with ONE gate -- inherited from
    `windowedExpInPlaceQ_correct` through the chain transport
    `measWindowedExpInPlaceQ_eq`. -/
theorem measWindowedExpInPlaceQ_correct (wE wM bits numWin numExpWin g ginv y e : Nat)
    (hwM : 0 < wM) (hbits : numWin * wM = bits) (hy : y < 2 ^ bits)
    (he : e < (2 ^ wE) ^ numExpWin) (hg : g * ginv % 2 ^ bits = 1)
    (f : Nat → Bool)
    (hf : ExpReady cuccaroAdder wE wM bits numWin numExpWin y e f) :
    ExpReady cuccaroAdder wE wM bits numWin numExpWin (g ^ e * y % 2 ^ bits) e
      (EGate.applyNat (measWindowedExpInPlaceQ wE wM bits numWin g ginv numExpWin) f) := by
  rw [measWindowedExpInPlaceQ_eq wE wM bits numWin numExpWin g ginv y e
        hwM hbits hy hg f hf numExpWin le_rfl]
  exact windowedExpInPlaceQ_correct cuccaroAdder wE wM bits numWin numExpWin
    g ginv y e hwM hbits hy he hg
    (fun i j _ _ h => cuccaroAdder_augendIdx_inj (1 + 2 * (wE + wM)) i j h) f hf

/-- *** HEADLINE (VALUE, on the clean encoded input).**  The FIXED measured gate
    run on the clean encoded input (`y` in the y-register, basis exponent `e` in
    the SEPARATE exponent register) lands the `ExpReady` state with y-value
    `g^e*y mod 2^bits` and the exponent register preserved -- Cuccaro's `ancClean`
    discharged concretely.  The exponent register is genuinely SEPARATE and
    PRESERVED. -/
theorem measWindowedExpInPlaceQ_correct_input (wE wM bits numWin numExpWin g ginv y e : Nat)
    (hwM : 0 < wM) (hbits : numWin * wM = bits) (hy : y < 2 ^ bits)
    (he : e < (2 ^ wE) ^ numExpWin) (hg : g * ginv % 2 ^ bits = 1) :
    ExpReady cuccaroAdder wE wM bits numWin numExpWin (g ^ e * y % 2 ^ bits) e
      (EGate.applyNat (measWindowedExpInPlaceQ wE wM bits numWin g ginv numExpWin)
        (expMulInputOf cuccaroAdder wE wM bits numWin numExpWin y e)) := by
  refine measWindowedExpInPlaceQ_correct wE wM bits numWin numExpWin g ginv y e
    hwM hbits hy he hg _ (expReady_expMulInputOf cuccaroAdder wE wM bits numWin numExpWin y e ?_)
  show expMulInputOf cuccaroAdder wE wM bits numWin numExpWin y e
    (1 + 2 * (wE + wM)) = false
  have hspan : cuccaroAdder.span bits = 2 * bits + 1 := rfl
  exact expMulInputOf_low cuccaroAdder wE wM bits numWin numExpWin y e _
    (by unfold ulookup_ctrl_idx; omega) (by omega)

/-============================================================================
  PART 8 -- THE COUNT (on the measured object's OWN `EGate.toffoli`).

  `copyWindowAt` is T-free; `measLookupAdd` has T-count `14*w*2^w + 14*bits` (one
  LOAD read + one adder; the uncompute read is a Toffoli-free `mz`-clear).  So the
  measured step T-count is `14*(wE+wM)*2^(wE+wM) + 14*bits` (both copies T-free),
  a pass is `numWin` of these, a round is `2` passes (the `accYSwap` is T-free),
  and the chain is `numExpWin` rounds.  Every per-step count is a multiple of 7,
  so `EGate.toffoli` distributes with no rounding loss.
============================================================================-/

/-- T-count of a measured step: `14*(wE+wM)*2^(wE+wM) + 14*bits` (copies T-free,
    `measLookupAdd` = one read + one adder, `mz`-clear Toffoli-free). -/
theorem tcount_measExpWindowStepOf (wE wM bits q_start yBase eBase k j : Nat)
    (T : Nat → Nat) :
    EGate.tcount (measExpWindowStepOf wE wM T bits q_start yBase eBase k j)
      = 14 * (wE + wM) * 2 ^ (wE + wM) + 14 * bits := by
  unfold measExpWindowStepOf measLookupAdd
  simp only [EGate.tcount, tcount_mzList]
  rw [show Gate.tcount (copyWindowAt wM yBase j 0) = 0 by
        rw [copyWindowAt]; simp [tcount_foldl_seq_const, Gate.tcount],
      show Gate.tcount (copyWindowAt wE eBase k wM) = 0 by
        rw [copyWindowAt]; simp [tcount_foldl_seq_const, Gate.tcount],
      tcount_lookupReadAt, tcount_cuccaro_n_bit_adder_full]
  ring

/-- T-count of a left-fold of measured steps, each of constant T-count `7*c`: `n*(7*c)`. -/
private theorem tcount_foldl_measStep (step : Nat → EGate) (c : Nat)
    (hc : ∀ j, EGate.tcount (step j) = 7 * c) :
    ∀ n, EGate.tcount
        ((List.range n).foldl (fun g j => EGate.seq g (step j)) (EGate.base Gate.I))
      = n * (7 * c) := by
  intro n
  induction n with
  | zero => simp [EGate.tcount, Gate.tcount]
  | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      show EGate.tcount ((List.range k).foldl (fun g j => EGate.seq g (step j))
          (EGate.base Gate.I)) + EGate.tcount (step k) = (k + 1) * (7 * c)
      rw [ih, hc k]; ring

/-- T-count of a measured pass: `numWin * (14*(wE+wM)*2^(wE+wM) + 14*bits)`. -/
theorem tcount_measExpWindowPassOf (wE wM bits q_start yBase eBase k numWin : Nat)
    (Tfam : Nat → Nat → Nat) :
    EGate.tcount (measExpWindowPassOf wE wM Tfam bits q_start yBase eBase k numWin)
      = numWin * (14 * (wE + wM) * 2 ^ (wE + wM) + 14 * bits) := by
  unfold measExpWindowPassOf
  have h := tcount_foldl_measStep
    (fun j => measExpWindowStepOf wE wM (Tfam j) bits q_start yBase eBase k j)
    (2 * (wE + wM) * 2 ^ (wE + wM) + 2 * bits)
    (fun j => by
      rw [tcount_measExpWindowStepOf]; ring) numWin
  rw [h]; ring

/-- **HEADLINE (COUNT).**  The FIXED measured in-place quantum-selected modexp
    costs exactly

      numExpWin * (2 * (numWin * (2*(wE+wM)*2^(wE+wM) + 2*bits)))

    Toffoli -- `numExpWin` rounds, each two measured passes (the `accYSwap` is
    T-free) of `numWin` measured steps, each step one LOAD read
    (`2*(wE+wM)*2^(wE+wM)` Toffoli over the widened concatenated address) plus one
    adder (`2*bits`); the uncompute read is a Toffoli-free `mz`-clear.  On the
    object's OWN `EGate.toffoli`. -/
theorem toffoli_measWindowedExpInPlaceQ (wE wM bits numWin g ginv nE : Nat) :
    EGate.toffoli (measWindowedExpInPlaceQ wE wM bits numWin g ginv nE)
      = nE * (2 * (numWin * (2 * (wE + wM) * 2 ^ (wE + wM) + 2 * bits))) := by
  unfold EGate.toffoli measWindowedExpInPlaceQ
  have hround : ∀ k,
      EGate.tcount (measExpWindowInPlaceOf wE wM bits numWin
        (g ^ (2 ^ wE) ^ k) (ginv ^ (2 ^ wE) ^ k) k)
        = 7 * (2 * (numWin * (2 * (wE + wM) * 2 ^ (wE + wM) + 2 * bits))) := by
    intro k
    unfold measExpWindowInPlaceOf
    simp only [EGate.tcount]
    rw [tcount_measExpWindowPassOf, tcount_measExpWindowPassOf, tcount_accYSwap]
    ring
  have hfold := tcount_foldl_measStep
    (fun k => measExpWindowInPlaceOf wE wM bits numWin
      (g ^ (2 ^ wE) ^ k) (ginv ^ (2 ^ wE) ^ k) k)
    (2 * (numWin * (2 * (wE + wM) * 2 ^ (wE + wM) + 2 * bits))) hround nE
  rw [hfold,
      show nE * (7 * (2 * (numWin * (2 * (wE + wM) * 2 ^ (wE + wM) + 2 * bits))))
        = (nE * (2 * (numWin * (2 * (wE + wM) * 2 ^ (wE + wM) + 2 * bits)))) * 7 by ring,
      Nat.mul_div_cancel _ (by norm_num)]

/-============================================================================
  PART 9 -- READING THE Y-REGISTER + NON-VACUITY (FIXED gate, SEPARATE register).

  We read the y-register value off the `ExpReady` output (a decode corollary),
  then PIN the FIXED-gate / SEPARATE-register property at a concrete instance:
  ONE gate `measWindowedExpInPlaceQ 1 1 3 3 3 3 2`, applied to inputs that differ
  ONLY in the exponent register's value, lands DIFFERENT (correct) powers.  Since
  the gate does not depend on `e`, this is decisive evidence that the exponent is
  read from the register, not baked in.
============================================================================-/

/-- **Read the y-register off an `ExpReady` state.**  When the y-register value
    `yv < 2^(numWin*wM)`, the y-register of an `ExpReady cuccaroAdder ... yv e`
    state decodes back to `yv` (the y-register is off the adder block and encodes
    `yv` through the frame conjunct). -/
theorem expReady_decode_yReg (wE wM bits numWin numExpWin yv e : Nat) (f : Nat → Bool)
    (hf : ExpReady cuccaroAdder wE wM bits numWin numExpWin yv e f)
    (hy : yv < 2 ^ (numWin * wM)) :
    decodeReg (fun i => (1 + 2 * (wE + wM) + cuccaroAdder.span bits) + i)
        (numWin * wM) f = yv := by
  obtain ⟨hF, _, _, _⟩ := hf
  have hspan : cuccaroAdder.span bits = 2 * bits + 1 := rfl
  rw [decodeReg_eq_mod_of_testBit _ (numWin * wM) yv f (fun i hi => by
    have hoff : ¬ inBlock (1 + 2 * (wE + wM)) (cuccaroAdder.span bits)
        ((1 + 2 * (wE + wM) + cuccaroAdder.span bits) + i) := by
      unfold inBlock; omega
    rw [hF _ hoff,
        expMulInputOf_y cuccaroAdder wE wM bits numWin numExpWin yv e _
          (by unfold ulookup_ctrl_idx; omega) (by rw [hspan]; omega),
        encodeReg_at _ _ _ i hi])]
  exact Nat.mod_eq_of_lt hy

/-- **HEADLINE (Y-REGISTER VALUE, FIXED gate, SEPARATE register).**  Running the
    FIXED measured gate on the clean encoded input with basis exponent `e` in the
    SEPARATE register lands the y-register decoding to `g^e * y mod 2^bits` (given
    `g^e*y mod 2^bits < 2^(numWin*wM) = 2^bits`).  Reads the LITERAL y-register
    off the measured object's own `EGate.applyNat`. -/
theorem measWindowedExpInPlaceQ_yReg (wE wM bits numWin numExpWin g ginv y e : Nat)
    (hwM : 0 < wM) (hbits : numWin * wM = bits) (hy : y < 2 ^ bits)
    (he : e < (2 ^ wE) ^ numExpWin) (hg : g * ginv % 2 ^ bits = 1) :
    decodeReg (fun i => (1 + 2 * (wE + wM) + cuccaroAdder.span bits) + i) (numWin * wM)
        (EGate.applyNat (measWindowedExpInPlaceQ wE wM bits numWin g ginv numExpWin)
          (expMulInputOf cuccaroAdder wE wM bits numWin numExpWin y e))
      = g ^ e * y % 2 ^ bits :=
  expReady_decode_yReg wE wM bits numWin numExpWin (g ^ e * y % 2 ^ bits) e _
    (measWindowedExpInPlaceQ_correct_input wE wM bits numWin numExpWin g ginv y e
      hwM hbits hy he hg)
    (by rw [hbits]; exact Nat.mod_lt _ (Nat.two_pow_pos bits))

/-- **NON-VACUITY (FIXED GATE serves DIFFERENT exponents).**  The SINGLE fixed
    gate `measWindowedExpInPlaceQ 1 1 3 3 3 3 2` (wE=1, wM=1, bits=3, numWin=3,
    g=3, ginv=3 (3*3=9=1 mod 8), numExpWin=2), applied to the clean input with
    y=1, lands the y-register at `3^e mod 8` for the exponent value `e` HELD IN
    THE SEPARATE REGISTER: `e=1 -> 3` but `e=2 -> 1`.  DIFFERENT outputs from the
    SAME gate prove the exponent enters through the register, NOT the table. -/
theorem measWindowedExpInPlaceQ_fixed_gate_witness :
    decodeReg (fun i => (1 + 2 * (1 + 1) + cuccaroAdder.span 3) + i) (3 * 1)
        (EGate.applyNat (measWindowedExpInPlaceQ 1 1 3 3 3 3 2)
          (expMulInputOf cuccaroAdder 1 1 3 3 2 1 1))
      = 3
    ∧ decodeReg (fun i => (1 + 2 * (1 + 1) + cuccaroAdder.span 3) + i) (3 * 1)
        (EGate.applyNat (measWindowedExpInPlaceQ 1 1 3 3 3 3 2)
          (expMulInputOf cuccaroAdder 1 1 3 3 2 1 2))
      = 1 := by
  refine ⟨?_, ?_⟩
  · rw [measWindowedExpInPlaceQ_yReg 1 1 3 3 2 3 3 1 1
        (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)]
    decide
  · rw [measWindowedExpInPlaceQ_yReg 1 1 3 3 2 3 3 1 2
        (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)]
    decide

/-- **NON-VACUITY (COUNT).**  The FIXED measured gate's Toffoli count pins to a
    concrete number at `wE=1, wM=1, bits=3, numWin=3, numExpWin=nE=2`:
    `2 * (2 * (3 * (2*2*2^2 + 2*3))) = 2 * (2 * (3 * (16 + 6))) = 2 * (2 * 66) = 264`. -/
theorem toffoli_measWindowedExpInPlaceQ_witness :
    EGate.toffoli (measWindowedExpInPlaceQ 1 1 3 3 3 3 2) = 264 := by
  rw [toffoli_measWindowedExpInPlaceQ]; norm_num

/-! ## Verification gate -- every headline axiom-clean {propext, Classical.choice,
    Quot.sound}.  Enforced (build-failing) via #verify_clean. -/

#verify_clean measLookupAdd_applyNat_eq
#verify_clean measExpWindowStepOf_eq
#verify_clean measExpWindowPassOf_eq
#verify_clean measExpWindowInPlaceOf_eq
#verify_clean measWindowedExpInPlaceQ_eq
#verify_clean measWindowedExpInPlaceQ_correct
#verify_clean measWindowedExpInPlaceQ_correct_input
#verify_clean toffoli_measWindowedExpInPlaceQ
#verify_clean expReady_decode_yReg
#verify_clean measWindowedExpInPlaceQ_yReg
#verify_clean measWindowedExpInPlaceQ_fixed_gate_witness
#verify_clean toffoli_measWindowedExpInPlaceQ_witness

end FormalRV.Audit.Gidney2025.RealModexpLoop3InPlaceQuantumExp
