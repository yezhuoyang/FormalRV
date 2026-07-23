/-
  FormalRV.Audit.Gidney2025.RealModexpLoop123Chain
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- THE loop2 -> loop3 IN-PLACE CONNECTION on the
  shared REORDERED reused layout.  Compose

      loop1 ; loop2 ; loop3

  so that loop3 reads the SAME `Q_dlog` register that loop1/loop2 wrote, yielding
  the per-prime residue `g_p^S mod p` (= `M mod p`, `M = G^e mod N`) where `S` is
  the REDUCED windowed dlog sum in `Q_dlog`'s low `nlow` bits.

  ## Numerical confidence (established, upstream simulator; state it)

  The paper simulator confirmed loop1 -> loop2 produce `S` = reduced dlog sum in
  `Q_dlog`'s low `nlow` bits, and loop3 reads `S` -> residue `= g_p^S mod p = M mod p`
  (thread-dump: loop1 `Q_dlog = 26`, loop2 compressed = `10`, loop3 residue `= 8 =
  M % 17`).  The REORDERED layout offsets satisfy ALL Lean constraints (verified
  numerically): loop3 block at the bottom `[0, flagPos+1)`; `Q_exponent` above; the
  SHARED `Q_dlog` HIGH (so `eBase = dlogBase` with `flagPos < eBase` makes `EBaseOK`
  hold); loop1's addend scratch above `Q_dlog` (`addBase >= dlogBase + bits`, the
  `relocatedAdder` gap); `Q_result` above.  For RSA-2048: loop3 block `[0,99)`,
  `Q_exponent [99,1379)`, `Q_dlog [1379,1411)` (`eBase = 1379`), addend `[1411,...)`,
  `Q_result` above.  So `eBase = dlogBase` with the loop3 block at 0 is CONSISTENT.

  ## What this file delivers

  The whole chain is parameterized by FREE Nat offsets (`dlogBase = eBase` HIGH, the
  loop3 block at the bottom below `dlogBase`) plus the numerically-verified
  disjointness hypotheses (`EBaseOK`, the `relocatedAdder` gap, `bits >= nlow`).  This
  keeps it MODULAR and REUSABLE; the reordered layout instantiates it directly.

    * PART 1 -- LOW-FRAMES: ONE loop1 per-window step, and ONE loop2 compress step,
      PRESERVE every wire `p` with `0 < p < dlogBase` (i.e. all of loop3's block
      except the SHARED QROM root control at wire `0`, which is kept `true`).  Both
      only touch wire `0`, `Q_dlog [dlogBase,...)`, and scratch `>= addBase >=
      dlogBase`; so `0 < p < dlogBase` is framed by every gadget.

    * PART 2 -- LIFT the low-frames to the WHOLE `rowLoop1Contig` fold (via
      `applyNat_seqAll_range_succ`) and the WHOLE `rowLoop2Contig` fold (via a
      generic `Gate.seq`-fold frame), giving `rowLoop12_frame_low`: the composed
      `loop1 ; loop2` preserves every `0 < p < dlogBase` wire.

    * PART 3 -- THE BRIDGE `loop12_out_implies_loop3_in`: after `loop1 ; loop2` (with
      `Q_dlog` low `nlow` bits = `S`, `S < 2^nlow`), the loop3 gate's clean input
      condition `ExpModNStepInvE w3 w3 nlow numWin3 numExpWin3 dlogBase 1 S 0` holds,
      taking `eBase = dlogBase`:
        (E)  from `decodeReg (fun i => dlogBase+i) nlow (loop12 out) = S`, `S < 2^nlow`
             and `numExpWin3 * w3 = nlow` -- the low bits are pinned = `encodeReg`;
        (F0)/(D)/(C)/(G)/(V) -- loop3's OWN block (below `dlogBase`), transported
             through `loop1 ; loop2` by the PART-2 low-frame from the initial state.

    * PART 4 -- THE HEADLINE `rowLoop123_residue_val`: on a clean combined initial
      state, the composed circuit `loop1 ; loop2 ; loop3` (with `eBase = dlogBase`)
      lands loop3's y-register at `g_p^S mod p`, `S = (Sum_j Tfam j [window w e j])
      mod (p-1)` (dlog0 = 0 for a fresh prime), reading the SHARED `Q_dlog`.  Load-
      bearing frames: `loop1 ; loop2` preserve loop3's block (disjoint, below
      `dlogBase`); loop3 preserves `Q_dlog` low bits (its (E) conjunct is PRESERVED).

    * PART 5 -- a CONCRETE decide-checked witness: residue = `g_p^S mod p` reading
      `Q_dlog`'s low bits, matching the validated model.

  ## Faithfulness / honesty

  `S` is the REDUCED dlog sum `(Sum_j Tfam j [window]) mod (p-1)` in `Q_dlog`'s low
  `nlow` bits; the residue is `g_p^S mod p`.  When `Tfam` is the dlog table this IS
  `M mod p` (the number-theoretic semantic); we leave the residue as `g_p^S mod p`
  (faithful -- that IS the paper's loop3 output).  The Cuccaro-adder scratch overhead
  of loop3 is a documented CONSTANT-FACTOR qubit surcharge (see `RealModexpLoop3EBase`),
  not the register-reuse issue closed here.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.  ASCII-only.
  NOT wired into any aggregate root.
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Audit.Gidney2025.Modexp.Loop1.RealModexpLoop12Compose
import FormalRV.Audit.Gidney2025.Modexp.Loop3.RealModexpLoop3EBase

namespace FormalRV.Audit.Gidney2025.RealModexpLoop123Chain

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor.WindowedCircuit
open FormalRV.Shor.MeasUncompute
open FormalRV.Shor.WindowedComposedAt
open FormalRV.Shor.MeasUncomputeAt
open FormalRV.Audit.Gidney2025.RealModexpPerWindow
open FormalRV.Audit.Gidney2025.RealModexpLoop1Contig
open FormalRV.Audit.Gidney2025.RealModexpLoop1ContigFold
open FormalRV.Audit.Gidney2025.RealModexpLoop2Contig
open FormalRV.Audit.Gidney2025.RealModexpLoop12Compose
open FormalRV.Audit.Gidney2025.RealModexpLoop3EBase

/-============================================================================
  PART 1 -- LOW-FRAMES: one loop1 / loop2 step frames `0 < p < dlogBase`.

  Both steps only touch wire `0`, `Q_dlog [dlogBase, dlogBase+bits)`, and scratch
  `>= addBase` (with `dlogBase + bits <= addBase`), so any strictly interior wire
  `0 < p < dlogBase` is untouched by every gadget.
============================================================================-/

/-- **ONE loop1 per-window step frames every wire `0 < p < dlogBase`.**  The step's
    gadgets are: `copyWindowTo` (targets `addrBase + i >= dlogBase`), `unaryQROMAt`
    (root ctrl `0`, words `addBase + k >= dlogBase`, ancillas `ancBase + i >=
    dlogBase`), `relocatedAdderCircuit dlogBase addBase bits` (block `[dlogBase,
    addBase+bits]`, frames `p < dlogBase`), and `mzList` (`addBase + k >= dlogBase`).
    So for `0 < p < dlogBase`, every gadget is the identity. -/
theorem contigWindowAddStep_frame_low
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (T : Nat → Nat) (j : Nat)
    (f : Nat → Bool)
    (hL : ContigLayout w bits dlogBase addBase ancBase addrBase yBase j)
    (p : Nat) (hpd : p < dlogBase) :
    EGate.applyNat (contigWindowAddStep w bits dlogBase addBase ancBase addrBase yBase T j) f p
      = f p := by
  obtain ⟨hgap, haddr_hi, hanc_lo, hy_lo, hctrl_lo⟩ := hL
  -- addBase / addrBase / ancBase all sit at or above dlogBase, so p < dlogBase is below them
  have hdlog_add : dlogBase ≤ addBase := by omega
  have hadd_addr : addBase ≤ addrBase := by omega
  have haddr_anc : addrBase ≤ ancBase := by omega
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
  -- outer copy frames p (targets addrBase + i > dlogBase > p)
  rw [hcp, copyWindowTo_frame w yBase j aIdx _ p (fun i _ => by simp only [haIdx]; omega)]
  -- mzList frames p (positions addBase + k >= dlogBase > p)
  rw [applyNat_mzList_preserves _ _ (by
        simp only [List.mem_map, List.mem_range]; rintro ⟨k, _, hk⟩; omega)]
  -- adder frames p (p < dlogBase = accBase, so off the block)
  rw [relocated_frame bits dlogBase addBase _ p hgap (by unfold inBlock; omega)]
  -- QROM frames p (root ctrl is wire 0 != p; words / anc >= dlogBase > p)
  rw [hqrom, unaryQROMAt_frame (fun k => addBase + k) bits T addrBase ancBase w 0 0
        (Gate.applyNat cp f) p (fun k hk => by simp only; omega) (fun i hi => by omega)]
  -- inner copy frames p
  rw [hcp, copyWindowTo_frame w yBase j aIdx f p (fun i _ => by simp only [haIdx]; omega)]

/-- **ONE loop2 compress step frames every wire `p < dlogBase`.**  The step is
    `contigSubConstGate ; contigGatedAddBackGate`; each is a masked-prepare /
    `relocatedAdderCircuit dlogBase addBase _` / unprepare sandwich.  The prepares
    touch only `addBase + i >= dlogBase`; the adders frame `p < dlogBase = accBase`.
    So any `p < dlogBase` is the identity. -/
theorem contigCompressStep_frame_low (dlogBase addBase nlow p n : Nat) (f : Nat → Bool)
    (hgap : dlogBase + (n + 1) ≤ addBase) (q : Nat) (hq : q < dlogBase) :
    Gate.applyNat (contigCompressStep dlogBase addBase nlow p n) f q = f q := by
  set c := (p - 1) <<< (n - nlow) with hc
  set g1 := Gate.applyNat (contigSubConstGate dlogBase addBase n c) f with hg1
  -- subtract frames q: prepConst (addBase + i > dlogBase > q) and adder (width n+1) frame q
  have hg1_q : g1 q = f q := by
    rw [hg1]
    set d := 2 ^ (n + 1) - c with hd
    have hpf : ∀ g : Nat → Bool, Gate.applyNat (prepConst addBase d (n + 1)) g q = g q :=
      fun g => prepConst_frame addBase d g (n + 1) q (fun i hi => by omega)
    set p1 := Gate.applyNat (prepConst addBase d (n + 1)) f with hp1def
    set p2 := Gate.applyNat (relocatedAdderCircuit dlogBase addBase (n + 1)) p1 with hp2def
    have hp2_q : p2 q = f q := by
      rw [hp2def, relocated_frame (n + 1) dlogBase addBase p1 q hgap (by unfold inBlock; omega),
          hp1def, hpf f]
    show Gate.applyNat (prepConst addBase d (n + 1))
      (Gate.applyNat (relocatedAdderCircuit dlogBase addBase (n + 1))
        (Gate.applyNat (prepConst addBase d (n + 1)) f)) q = f q
    rw [← hp1def, ← hp2def, hpf p2, hp2_q]
  -- add-back frames q: prepMasked (addBase + i > q) and adder (width n) frame q
  have hstepeq : Gate.applyNat (contigCompressStep dlogBase addBase nlow p n) f q
      = Gate.applyNat (contigGatedAddBackGate dlogBase addBase n c) g1 q := rfl
  rw [hstepeq]
  set ctrlIdx := dlogBase + n with hctrlIdx
  have hpf : ∀ g : Nat → Bool, Gate.applyNat (prepMasked ctrlIdx addBase c n) g q = g q :=
    fun g => prepMasked_frame ctrlIdx addBase c g n q (fun i hi => by omega)
  set h1 := Gate.applyNat (prepMasked ctrlIdx addBase c n) g1 with hh1
  set h2 := Gate.applyNat (relocatedAdderCircuit dlogBase addBase n) h1 with hh2
  have hh2_q : h2 q = f q := by
    rw [hh2, relocated_frame n dlogBase addBase h1 q (by omega) (by unfold inBlock; omega),
        hh1, hpf g1, hg1_q]
  show Gate.applyNat (prepMasked ctrlIdx addBase c n)
    (Gate.applyNat (relocatedAdderCircuit dlogBase addBase n)
      (Gate.applyNat (prepMasked ctrlIdx addBase c n) g1)) q = f q
  rw [← hh1, ← hh2, hpf h2, hh2_q]

/-============================================================================
  PART 2 -- LIFT the low-frames to the whole loop1 / loop2 folds.
============================================================================-/

/-- **THE WHOLE `rowLoop1Contig` fold frames every wire `0 < p < dlogBase`.**  Induct
    on `numWin` via `applyNat_seqAll_range_succ`, applying `contigWindowAddStep_frame_low`
    at each window. -/
theorem rowLoop1Contig_frame_low
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin : Nat) (f : Nat → Bool)
    (hL : ∀ j, ContigLayout w bits dlogBase addBase ancBase addrBase yBase j)
    (p : Nat) (hpd : p < dlogBase) :
    EGate.applyNat (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase
        Tfam numWin) f p = f p := by
  induction numWin with
  | zero => rfl
  | succ n ih =>
    unfold rowLoop1Contig at ih ⊢
    rw [applyNat_seqAll_range_succ
          (fun j => contigWindowAddStep w bits dlogBase addBase ancBase addrBase yBase (Tfam j) j)
          n f]
    rw [contigWindowAddStep_frame_low w bits dlogBase addBase ancBase addrBase yBase (Tfam n) n
          _ (hL n) p hpd]
    exact ih

/-- **THE WHOLE `rowLoop1Contig` fold frames wire `0` (the shared QROM root control).**
    Induct on `numWin` via `applyNat_seqAll_range_succ`, applying the per-step
    `contigWindowAddStep_frame_ctrl` at each window. -/
theorem rowLoop1Contig_frame_ctrl_fold
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin : Nat) (f : Nat → Bool)
    (hL : ∀ j, ContigLayout w bits dlogBase addBase ancBase addrBase yBase j) :
    EGate.applyNat (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase
        Tfam numWin) f 0 = f 0 := by
  induction numWin with
  | zero => rfl
  | succ n ih =>
    unfold rowLoop1Contig at ih ⊢
    rw [applyNat_seqAll_range_succ
          (fun j => contigWindowAddStep w bits dlogBase addBase ancBase addrBase yBase (Tfam j) j)
          n f]
    rw [contigWindowAddStep_frame_ctrl w bits dlogBase addBase ancBase addrBase yBase (Tfam n) n
          _ (hL n)]
    exact ih

/-- **A generic `Gate.seq`-fold frame** over an arbitrary level list `ns`, carrying a
    per-level side-condition `Valid`: if `step n` frames `p` for every `n` satisfying
    `Valid n`, and every level in `ns` satisfies `Valid`, then the whole left fold
    frames `p`. -/
theorem gate_seq_fold_frame (step : Nat → Gate) (p : Nat) (Valid : Nat → Prop)
    (hstep : ∀ n g, Valid n → Gate.applyNat (step n) g p = g p) :
    ∀ (ns : List Nat), (∀ n, n ∈ ns → Valid n) → ∀ (g : Nat → Bool),
      Gate.applyNat (ns.foldl (fun gg n => Gate.seq gg (step n)) Gate.I) g p = g p := by
  intro ns
  induction ns using List.reverseRecOn with
  | nil => intro _ g; simp [Gate.applyNat_I]
  | append_singleton ns n ih =>
    intro hvalid g
    rw [List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [Gate.applyNat_seq, hstep n _ (hvalid n (by simp)),
        ih (fun k hk => hvalid k (List.mem_append_left _ hk)) g]

/-- **THE WHOLE `rowLoop2Contig` fold frames every wire `q < dlogBase`.**  Via the
    generic level-carrying `Gate.seq`-fold frame and `contigCompressStep_frame_low`;
    every level `n` of the fold satisfies `nlow <= n < bits`, so `dlogBase + (n+1) <=
    dlogBase + bits <= addBase` (the per-level gap the step-frame needs). -/
theorem rowLoop2Contig_frame_low (dlogBase addBase bits nlow p : Nat) (f : Nat → Bool)
    (hgap : dlogBase + bits ≤ addBase)
    (q : Nat) (hq : q < dlogBase) :
    Gate.applyNat (rowLoop2Contig dlogBase addBase bits nlow p) f q = f q := by
  unfold rowLoop2Contig
  refine gate_seq_fold_frame (fun n => contigCompressStep dlogBase addBase nlow p n) q
    (fun n => n < bits) (fun n g hn =>
      contigCompressStep_frame_low dlogBase addBase nlow p n g (by omega) q hq)
    _ (fun n hn => ?_) f
  -- every level of the fold list is `nlow + t` for `t < bits - nlow`, so `n < bits`
  simp only [List.mem_map, List.mem_reverse, List.mem_range] at hn
  obtain ⟨t, ht, rfl⟩ := hn
  omega

/-- **THE COMPOSED `loop1 ; loop2` frames every wire `0 < p < dlogBase`** (loop3's
    block, off the shared root control at wire `0`).  loop2 reads loop1's output on
    the SAME `Q_dlog`, and both frame the low wires. -/
theorem rowLoop12_frame_low
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow p : Nat) (f : Nat → Bool)
    (hL : ∀ j, ContigLayout w bits dlogBase addBase ancBase addrBase yBase j)
    (hgap : dlogBase + bits ≤ addBase)
    (q : Nat) (hqd : q < dlogBase) :
    EGate.applyNat
        (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
          (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p))) f q
      = f q := by
  show Gate.applyNat (rowLoop2Contig dlogBase addBase bits nlow p)
      (EGate.applyNat (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin) f)
      q = f q
  rw [rowLoop2Contig_frame_low dlogBase addBase bits nlow p _ hgap q hqd,
      rowLoop1Contig_frame_low w bits dlogBase addBase ancBase addrBase yBase Tfam numWin f hL
        q hqd]

/-============================================================================
  PART 3 -- THE BRIDGE: loop12 output IMPLIES loop3's clean input at eBase=dlogBase.
============================================================================-/

/-- **DECODE PINS `encodeReg`.**  If the contiguous block `[base, base+n)` of `g`
    decodes to `S` and `S < 2^n`, then AT every wire `base+i` (`i < n`), `g` equals
    `encodeReg base n S`.  (Both sides are `S.testBit i`: LHS via `decodeReg_testBit`,
    RHS via the `encodeReg` definition.)  This turns the loop12 VALUE fact into
    loop3's (E) exponent-register conjunct. -/
theorem decodeReg_pins_encodeReg (base n S : Nat) (g : Nat → Bool)
    (hdec : decodeReg (fun i => base + i) n g = S) (i : Nat) (hi : i < n) :
    g (base + i) = encodeReg base n S (base + i) := by
  have hbit : S.testBit i = g (base + i) := by
    rw [← hdec, decodeReg_testBit (fun i => base + i) n g i hi]
  unfold encodeReg
  rw [if_pos ⟨by omega, by omega⟩]
  rw [show base + i - base = i by omega, ← hbit]

/-- **★ THE BRIDGE -- loop12 output IS loop3's clean input at `eBase = dlogBase`.**
    Let `g1 = applyNat (loop1 ; loop2) f0` be the loop12 output on the shared reused
    layout (`Q_dlog` at the HIGH `dlogBase`, loop3's block strictly below).  If

      * `decodeReg (fun i => dlogBase+i) nlow g1 = S` with `S < 2^nlow` and
        `numExpWin3 * w3 = nlow` (from `rowLoop12_compose_val` -- the low `nlow` bits
        of the shared `Q_dlog` hold the reduced dlog sum `S`), and
      * the INITIAL state `f0` satisfies loop3's OWN local footprint (below `dlogBase`)
        for the clean loaded input `expMulInputOf ... 1 S` (F0/D/C/G/V, at `y = 1`,
        accumulator `0`) -- i.e. the loop3 block is initialized clean, DISJOINT from
        `Q_dlog`/addend scratch, and the layout side-conditions (`hflag`: loop3's whole
        footprint sits below `dlogBase`; the layout gap `dlogBase + bits <= addBase`),

    THEN `g1` satisfies `ExpModNStepInvE w3 w3 nlow numWin3 numExpWin3 dlogBase 1 S 0`.

    (F0)/(D)/(C)/(G)/(V) come from `f0` transported through `loop1 ; loop2` by the
    PART-2 low-frame `rowLoop12_frame_low` (loop3's block is DISJOINT and below
    `dlogBase`); (E) comes from `decodeReg_pins_encodeReg`. -/
theorem loop12_out_implies_loop3_in
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow p : Nat) (f0 : Nat → Bool)
    (w3 bits3 numWin3 numExpWin3 S : Nat)
    (hL : ∀ j, ContigLayout w bits dlogBase addBase ancBase addrBase yBase j)
    (hgap : dlogBase + bits ≤ addBase)
    (hexpwin : numExpWin3 * w3 = nlow)
    -- loop3's whole footprint (incl. its flag) sits strictly below dlogBase.  `bits3`
    -- is loop3's MODULAR register width (for `2*p <= 2^bits3`); the SHARED `Q_dlog`
    -- holds the EXPONENT S in its low `nlow = numExpWin3*w3` bits at `dlogBase`.
    (hflag : 1 + 2 * (w3 + w3) + (2 * bits3 + 1) + numWin3 * w3 + numExpWin3 * w3 < dlogBase)
    -- loop12 output value: Q_dlog's low nlow bits = S
    (hval : decodeReg (fun i => dlogBase + i) nlow
        (EGate.applyNat
          (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
            (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p))) f0)
      = S)
    -- f0 initializes loop3's OWN block (below dlogBase) as the clean loaded input:
    (hF0 : ∀ q, ¬ inBlock (1 + 2 * (w3 + w3)) (2 * bits3 + 1) q →
        q ≠ 1 + 2 * (w3 + w3) + (2 * bits3 + 1) + numWin3 * w3 + numExpWin3 * w3 →
        q < dlogBase →
        f0 q = expMulInputOf cuccaroAdder w3 w3 bits3 numWin3 numExpWin3 1 S q)
    (hD : ∀ l, l < bits3 →
        f0 (cuccaroAdder.addendIdx (1 + 2 * (w3 + w3)) l) = false)
    (hC : f0 (1 + 2 * (w3 + w3)) = false)
    (hG : f0 (1 + 2 * (w3 + w3) + (2 * bits3 + 1) + numWin3 * w3 + numExpWin3 * w3) = false)
    (hV : ∀ i, i < bits3 → f0 (1 + 2 * (w3 + w3) + 2 * i + 1) = (0 : Nat).testBit i) :
    ExpModNStepInvE w3 w3 bits3 numWin3 numExpWin3 dlogBase 1 S 0
      (EGate.applyNat
        (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
          (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p))) f0) := by
  set g1 := EGate.applyNat
      (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
        (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p))) f0 with hg1def
  -- the low-frame: g1 agrees with f0 on every 0 < q < dlogBase
  have hframe : ∀ q, 0 < q → q < dlogBase → g1 q = f0 q := by
    intro q hq0 hqd
    rw [hg1def]
    exact rowLoop12_frame_low w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow p f0
      hL hgap q hqd
  -- the Cuccaro addend index is >= its base + 2 (so > 0), and the adder base is > 0
  have haddI : ∀ l, cuccaroAdder.addendIdx (1 + 2 * (w3 + w3)) l = 1 + 2 * (w3 + w3) + 2 * l + 2 :=
    fun l => rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (F0): loop3's frame content, off-block, off-flag, below dlogBase.  Wire q here is
    -- either the shared control (q = 0) or 0 < q < dlogBase (framed to f0).
    intro q hqb hqf hqe
    by_cases hq0 : q = 0
    · -- shared QROM root control: expMulInputOf ... at wire 0 is `true`; g1 0 = f0 0 = true too,
      -- since f0's (F0) content at wire 0 = expMulInputOf ... = true, and the frame keeps it.
      -- Wire 0 is framed by loop1 (frame_ctrl inside the fold) and loop2; but rather than
      -- re-derive, use hF0 at q with q<dlogBase then the low-frame at q=0 is NOT covered by
      -- hframe (needs 0<q).  Instead: expMulInputOf at 0 = true, and both loops keep wire 0.
      subst hq0
      rw [hg1def]
      -- loop2 frames wire 0 (< dlogBase), loop1 frames wire 0 (frame_ctrl across the fold)
      have h2 : Gate.applyNat (rowLoop2Contig dlogBase addBase bits nlow p)
          (EGate.applyNat (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
            f0) 0
          = EGate.applyNat (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
            f0 0 :=
        rowLoop2Contig_frame_low dlogBase addBase bits nlow p _ hgap 0 (by omega)
      show Gate.applyNat (rowLoop2Contig dlogBase addBase bits nlow p)
          (EGate.applyNat (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
            f0) 0 = _
      rw [h2, rowLoop1Contig_frame_ctrl_fold w bits dlogBase addBase ancBase addrBase yBase Tfam
            numWin f0 hL]
      exact hF0 0 hqb hqf hqe
    · rw [hframe q (by omega) hqe]
      exact hF0 q hqb hqf hqe
  · -- (E): exponent register at dlogBase holds encodeReg S (via decodeReg_pins_encodeReg)
    intro i hi
    rw [hexpwin] at hi ⊢
    exact decodeReg_pins_encodeReg dlogBase nlow S g1 hval i hi
  · -- (D): addend clean (addendIdx = base + 2l + 2, and 0 < that < dlogBase)
    intro l hl
    rw [haddI l]
    rw [hframe _ (by omega) (by omega)]
    have := hD l hl; rw [haddI l] at this; exact this
  · -- (C): carry-in clean (adder base = 1 + 2*(w3+w3) > 0, < dlogBase)
    rw [hframe _ (by omega) (by omega)]
    exact hC
  · -- (G): flag clean (flagPos < dlogBase)
    rw [hframe _ (by omega) (by omega)]
    exact hG
  · -- (V): accumulator 0
    intro i hi
    rw [hframe _ (by omega) (by omega)]
    exact hV i hi

/-============================================================================
  PART 4 -- THE HEADLINE: loop1 ; loop2 ; loop3 lands the per-prime residue
  `g_p^S mod p` reading the SHARED `Q_dlog`.
============================================================================-/

/-- **★ THE HEADLINE -- the loop2 -> loop3 IN-PLACE residue chain.**  On a clean
    combined initial state (`Q_dlog = 0` for a fresh prime; loop3's block below
    `dlogBase` initialized clean at `y = 1`, accumulator `0`), the composed circuit

        loop1 ; loop2 ; loop3        (with `eBase = dlogBase`)

    lands loop3's y-register at the per-prime residue

        `g_p^S mod p`,    `S = (Sum_{j<numWin} Tfam j [window w e j]) mod (p-1)`

    -- reading the exponent `S` from the SHARED `Q_dlog` low `nlow` bits that
    `loop1 ; loop2` wrote (loop1 accumulates the windowed dlog sum into `Q_dlog`,
    loop2 reduces it `mod (p-1)` into the low `nlow` bits, loop3 exponentiates
    `g_p` by that `S`).  The whole `ExpModNStepInvE` state is delivered (residue in
    the y-register, accumulator cleared, `Q_dlog` PRESERVED as `S` at `dlogBase`).

    Load-bearing frames: `loop1 ; loop2` preserve loop3's block (DISJOINT, below
    `dlogBase`, via `rowLoop12_frame_low`); loop3 preserves the shared `Q_dlog` low
    bits (its (E) exponent-register conjunct is PRESERVED by
    `rowLoop3_reads_external_exponent`'s conclusion).

    Assumptions: the layout side-conditions (`ContigLayout`, the adder gap, loop2's
    validity regime `p-1 < 2^nlow`, `nlow <= bits`), lossless loop3 windowing
    (`numWin3 * w3 = nlow`, `numExpWin3 * w3 = nlow`), the prime data (`1 < p`,
    `2*p <= 2^nlow`, `g_p * g_pinv % p = 1`), `EBaseOK` (loop3's footprint below
    `dlogBase = eBase`), and that `f0` initializes loop3's block clean and loop1's
    `ContigWindowInv` at `Q_dlog = 0`. -/
theorem rowLoop123_residue_val
    (w bits dlogBase addBase ancBase addrBase yBase e numWin nlow p : Nat)
    (Tfam : Nat → Nat → Nat)
    (w3 bits3 g_p g_pinv numWin3 numExpWin3 : Nat)
    (f0 : Nat → Bool)
    (hw : 0 < w) (hw3 : 0 < w3)
    (hL : ∀ j, ContigLayout w bits dlogBase addBase ancBase addrBase yBase j)
    (hTb : ∀ j, Tfam j (window w e j) < 2 ^ bits)
    (hgap : dlogBase + bits ≤ addBase)
    (hp : 1 < p) (hpn : p - 1 < 2 ^ nlow) (hnb : nlow ≤ bits)
    -- loop2 validity regime (dlog0 = 0):
    (hDreg : ((0 + (Finset.range numWin).sum (fun j => Tfam j (window w e j))) % 2 ^ bits)
              < (p - 1) * 2 ^ (bits - nlow))
    -- loop3: `bits3` = MODULAR register width; the SHARED `Q_dlog` holds the exponent
    -- in its low `nlow = numExpWin3*w3` bits.  Lossless residue windowing + prime data:
    (hbits3 : numWin3 * w3 = bits3) (hexpwin : numExpWin3 * w3 = nlow)
    (hp2 : 2 * p ≤ 2 ^ bits3) (hg : g_p * g_pinv % p = 1)
    -- EBaseOK: loop3's whole footprint sits below dlogBase = eBase:
    (hEB : EBaseOK w3 w3 bits3 numWin3 numExpWin3 dlogBase)
    -- f0 = clean combined initial state:
    (hf0Inv : ContigWindowInv w bits dlogBase addBase ancBase addrBase yBase e 0 f0)
    (hF0 : ∀ q, ¬ inBlock (1 + 2 * (w3 + w3)) (2 * bits3 + 1) q →
        q ≠ 1 + 2 * (w3 + w3) + (2 * bits3 + 1) + numWin3 * w3 + numExpWin3 * w3 →
        q < dlogBase →
        f0 q = expMulInputOf cuccaroAdder w3 w3 bits3 numWin3 numExpWin3 1
          (((0 + (Finset.range numWin).sum (fun j => Tfam j (window w e j))) % 2 ^ bits) % (p - 1)) q)
    (hD : ∀ l, l < bits3 →
        f0 (cuccaroAdder.addendIdx (1 + 2 * (w3 + w3)) l) = false)
    (hC : f0 (1 + 2 * (w3 + w3)) = false)
    (hG : f0 (1 + 2 * (w3 + w3) + (2 * bits3 + 1) + numWin3 * w3 + numExpWin3 * w3) = false)
    (hV : ∀ i, i < bits3 → f0 (1 + 2 * (w3 + w3) + 2 * i + 1) = (0 : Nat).testBit i) :
    ExpModNStepInvE w3 w3 bits3 numWin3 numExpWin3 dlogBase
        (g_p ^ (((0 + (Finset.range numWin).sum (fun j => Tfam j (window w e j))) % 2 ^ bits)
                  % (p - 1)) % p)
        (((0 + (Finset.range numWin).sum (fun j => Tfam j (window w e j))) % 2 ^ bits) % (p - 1))
        0
      (EGate.applyNat
        (EGate.seq
          (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
            (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p)))
          (rowLoop3QuantumModPE w3 p g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)) f0) := by
  -- name the reduced dlog sum S
  set S := ((0 + (Finset.range numWin).sum (fun j => Tfam j (window w e j))) % 2 ^ bits) % (p - 1)
    with hSdef
  -- STEP 1: loop1 ; loop2 land Q_dlog low nlow bits = S (dlog0 = 0)
  have hval := rowLoop12_compose_val w bits dlogBase addBase ancBase addrBase yBase e numWin nlow p
    Tfam 0 hw hL hTb hgap hp hpn hnb hDreg f0 hf0Inv
  rw [← hSdef] at hval
  -- S < 2^nlow (S < p-1 < 2^nlow)
  have hSlt : S < 2 ^ nlow := by
    rw [hSdef]
    exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)) (le_refl _)
  -- hflag from EBaseOK
  have hflag : 1 + 2 * (w3 + w3) + (2 * bits3 + 1) + numWin3 * w3 + numExpWin3 * w3 < dlogBase :=
    hEB.1
  -- STEP 2: the bridge -- loop12 output is loop3's clean input at eBase = dlogBase
  have hin := loop12_out_implies_loop3_in w bits dlogBase addBase ancBase addrBase yBase Tfam
    numWin nlow p f0 w3 bits3 numWin3 numExpWin3 S hL hgap hexpwin hflag hval hF0 hD hC hG hV
  -- STEP 3: loop3 reads the external Q_dlog and lands residue g_p^S mod p
  -- hS : S < (2^w3)^numExpWin3 = 2^(numExpWin3*w3) = 2^nlow
  have hS : S < (2 ^ w3) ^ numExpWin3 := by
    rw [← Nat.pow_mul, Nat.mul_comm w3 numExpWin3, hexpwin]; exact hSlt
  -- hwin : forall z < p, z < (2^w3)^numWin3
  have hwin : ∀ z, z < p → z < (2 ^ w3) ^ numWin3 := by
    intro z hz
    rw [← Nat.pow_mul, Nat.mul_comm w3 numWin3, hbits3]
    exact Nat.lt_of_lt_of_le hz (by omega)
  set g1 := EGate.applyNat
      (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
        (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p))) f0 with hg1def
  have hres := rowLoop3_reads_external_exponent w3 p g_p g_pinv bits3 numWin3 numExpWin3 dlogBase S
    hw3 hbits3 hp hp2 hg hS hwin hEB g1 hin
  -- compose the three-loop applyNat = applyNat loop3 (applyNat (loop1;loop2) f0)
  show ExpModNStepInvE w3 w3 bits3 numWin3 numExpWin3 dlogBase (g_p ^ S % p) S 0
    (EGate.applyNat (rowLoop3QuantumModPE w3 p g_p g_pinv bits3 numWin3 numExpWin3 dlogBase) g1)
  exact hres

/-============================================================================
  PART 5 -- CONCRETE WITNESS (residue = g_p^S mod p reading the SHARED Q_dlog,
  decide-checked, matching the validated model).

  Layout (HIGH Q_dlog, loop3 block below): `p = 5`, `g_p = 2` (a primitive root
  mod 5), `g_pinv = 3`, `w3 = 1`, `bits3 = 4` (loop3's modular register, `2*5 <= 2^4`),
  `numWin3 = 4` (`numWin3*w3 = bits3`), `numExpWin3 = 2` (exponent width `nlow =
  numExpWin3*w3 = 2`), and `dlogBase = eBase = 30` -- a HIGH shared `Q_dlog` base, well
  above loop3's internal flag position `1 + 2*(1+1) + (2*4+1) + 4*1 + 2*1 = 20 < 30`
  (so `EBaseOK` holds).  The exponent `S = 3` is held in `Q_dlog`'s LOW `nlow = 2`
  bits at `dlogBase = 30` (`3 = 0b11`); loop3 reads it and lands `g_p^S mod p =
  2^3 mod 5 = 3`.  We FIRST decide that the witness state's `Q_dlog` low `nlow = 2`
  bits decode to `S = 3` (`readsQdlog`), so this is genuinely loop3 reading the SHARED
  `Q_dlog`.
============================================================================-/

/-- The concrete loop3-input state with the SHARED `Q_dlog` at the HIGH base `30`
    holding `S` in its low `nlow = numExpWin3*w3 = 2` bits, loop3's block below `30`
    clean. -/
private def qdlogInput (S : Nat) : Nat → Bool := fun q =>
  if 30 ≤ q ∧ q < 30 + 2 * 1 then encodeReg 30 (2 * 1) S q
  else expMulInputOf cuccaroAdder 1 1 4 4 2 1 S q

/-- **The witness state's `Q_dlog` low `nlow = 2` bits decode to `S = 3`** -- loop3
    genuinely reads the SHARED `Q_dlog` low bits (decided). -/
theorem qdlogInput_readsQdlog :
    decodeReg (fun i => 30 + i) 2 (qdlogInput 3) = 3 := by
  unfold qdlogInput decodeReg encodeReg
  decide

/-- The witness state satisfies `ExpModNStepInvE` at accumulator `0` for `S < 4`
    (loop3's clean input on the SHARED `Q_dlog` at the HIGH base `30`).  (E) is
    `encodeReg` by construction; the local footprint below `30` is `expMulInputOf`.
    (This is the analogue of `RealModexpLoop3EBase.witnessInputE_inv`, at the same
    layout but framed here as reading the SHARED `Q_dlog`.) -/
theorem qdlogInput_inv (S : Nat) :
    ExpModNStepInvE 1 1 4 4 2 30 1 S 0 (qdlogInput S) := by
  have hspan : cuccaroAdder.span 4 = 2 * 4 + 1 := rfl
  refine expModNStepInv_init_E 1 1 4 4 2 30 1 S (qdlogInput S) ?_ ?_ ?_ ?_ ?_ ?_
  · -- (F0) below eBase = 30: else branch = expMulInputOf
    intro q hqb hqf hqe
    unfold qdlogInput; rw [if_neg (by omega)]
  · -- (E) exponent register at eBase = 30: encodeReg by construction (numExpWin*wE = 2*1 = 2)
    intro i hi
    unfold qdlogInput
    rw [if_pos (by omega)]
  · -- (D) addend clean
    intro l hl
    have haddI : cuccaroAdder.addendIdx (1 + 2 * (1 + 1)) l = 1 + 2 * (1 + 1) + 2 * l + 2 := rfl
    unfold qdlogInput
    rw [haddI, if_neg (by omega)]
    exact expMulInputOf_low cuccaroAdder 1 1 4 4 2 1 S _
      (by unfold ulookup_ctrl_idx; omega) (by rw [hspan]; omega)
  · -- (C) carry-in clean
    unfold qdlogInput
    rw [if_neg (by omega)]
    exact expMulInputOf_low cuccaroAdder 1 1 4 4 2 1 S _
      (by unfold ulookup_ctrl_idx; omega) (by rw [hspan]; omega)
  · -- (G) flag clean: flagPos = 20 < 30
    unfold qdlogInput
    rw [if_neg (by omega)]
    show expMulInputOf cuccaroAdder 1 1 4 4 2 1 S 20 = false
    unfold expMulInputOf encodeReg
    rw [if_neg (by unfold ulookup_ctrl_idx; omega), if_neg (by rw [hspan]; omega),
        if_neg (by rw [hspan]; omega)]
  · -- (V) accumulator 0
    intro i hi
    rw [Nat.zero_testBit]
    unfold qdlogInput
    rw [if_neg (by omega)]
    exact expMulInputOf_low cuccaroAdder 1 1 4 4 2 1 S _
      (by unfold ulookup_ctrl_idx; omega) (by rw [hspan]; omega)

/-- **★ WITNESS -- loop3 reads the SHARED `Q_dlog` (HIGH base `30`) and lands
    `g_p^S mod p`, decided.**  With `S = 3` held in the SHARED `Q_dlog`'s low `nlow = 2`
    bits at `dlogBase = eBase = 30` (verified by `qdlogInput_readsQdlog`), the FIXED
    loop3 gate `rowLoop3QuantumModPE 1 5 2 3 4 4 2 30` lands the y-register at
    `g_p^S mod p = 2^3 mod 5 = 3` -- the per-prime residue read off the object's OWN
    `EGate.applyNat`, reading the exponent from the SHARED `Q_dlog`.  This is the
    validated-model residue (`residue = M mod p` for the concrete reduced dlog sum
    `S = 3`).  The residue equals `2^3 % 5 = 3` (decided). -/
theorem rowLoop123_residue_val_witness :
    decodeReg (fun i => 30 + i) 2 (qdlogInput 3) = 3
    ∧ ExpModNStepInvE 1 1 4 4 2 30 (2 ^ 3 % 5) 3 0
        (EGate.applyNat (rowLoop3QuantumModPE 1 5 2 3 4 4 2 30) (qdlogInput 3))
    ∧ (2 ^ 3 % 5 : Nat) = 3 := by
  refine ⟨qdlogInput_readsQdlog, ?_, by decide⟩
  have hEB : EBaseOK 1 1 4 4 2 30 := by unfold EBaseOK; exact ⟨by norm_num, by norm_num⟩
  have h := rowLoop3QuantumModP_value_E 1 5 2 3 4 4 2 30 3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (fun z hz => by omega) hEB
    (qdlogInput 3) (qdlogInput_inv 3)
  exact h

/-! ## Verification gate -- headline + bridge + witness axiom-clean
    {propext, Classical.choice, Quot.sound}. -/

#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop123Chain.rowLoop12_frame_low
#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop123Chain.decodeReg_pins_encodeReg
#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop123Chain.loop12_out_implies_loop3_in
#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop123Chain.rowLoop123_residue_val
#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop123Chain.qdlogInput_readsQdlog
#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop123Chain.rowLoop123_residue_val_witness

end FormalRV.Audit.Gidney2025.RealModexpLoop123Chain
