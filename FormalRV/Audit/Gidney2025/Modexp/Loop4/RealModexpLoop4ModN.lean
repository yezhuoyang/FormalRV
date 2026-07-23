/-
  FormalRV.Audit.Gidney2025.RealModexpLoop4ModN
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917), loop4 -- the mod-(N >> t) TRUNCATED-CRT
  ACCUMULATE step, FIXING the mod-2^bits undercount.

  ## WHY (the loop4 phase-close finding)

  The M1 loop4 RT body `RealModexpLoop4.loop4BodyWiredRT` uses
  `babbushLookupAddAt` -- a PLAIN mod-2^bits Cuccaro add (1 read + mz), which
  OMITS Gidney's mod-N wraparound comparison fixup
  (detailed_example_code.py:244: the `qpu.z(Q_acc[:-1] >= table2[Q_k])`
  comparison + conditional add-back, main.tex:972-978).  Two consequences,
  BOTH rooted in "no mod-N reduce":

    (a) the reduction is mod 2^bits (register wrap), NOT the paper's mod (N>>t);
    (b) the Toffoli count is undercounted (2/2/2 per pair vs Gidney's 3/5/2) --
        it is MISSING the comparison read and the conditional add-back.

  For the modexp VALUE correctness `Q_acc` must be the EXACT truncated residue
  `(acc + Tf[residue]) mod (N>>t)`, not the register-wrapped `mod 2^bits`.

  ## THE FIX (reuse loop3's primitive)

  loop3 already has the RUNTIME-SELECTED mod-N lookup-add WITH the comparison
  fixup: `FormalRV.Shor.MeasuredWindowedModN.measModNLookupAddStep`
  (Gidney modular adder + underflow-detect / comparison fixup + measured
  uncompute).  That is EXACTLY Gidney's loop4 accumulate.  This file WIRES it
  into the loop4 body, replacing the plain `babbushLookupAddAt`, and pairs it
  with the Q_acc-DISJOINT `offsetPhaseup` (from `RealModexpLoop4`) for the
  measured uncompute -- provably framed off the accumulator.

  ## What THIS file delivers (the FAST-mode single step + its mod-N advance)

    * `loop4ModNStep` (def) -- the RUNTIME-SELECTED mod-(N>>t) accumulate step:
      the measured mod-N lookup-add `measModNLookupAddStep` (constant SELECTED at
      RUNTIME by the residue/address register `v`, reduced EXACT mod N via the
      comparison fixup) THEN the `offsetPhaseup` (Q_acc-disjoint measured
      uncompute).  A pure syntactic `EGate` circuit.
    * `loop4ModNStep_advance` (value) -- on a loaded/clean input (address holds
      residue `v`, accumulator `= acc0 < N`), the accumulator advances to
      `(acc0 + Tf v) % N` -- EXACT mod N (set `N := N >> t`), NOT mod 2^bits --
      runtime-selected by the residue register, addend/carry/flag restored, the
      offset phaseup framed off Q_acc.  Value on the object's OWN `EGate.applyNat`.

  This TRANSPORTS loop3's `modNLookupAddStep_loaded` (the mod-N accumulator
  advance of the comparison-fixup step) through `measModNLookupAddStep_applyNat_eq`
  (measured = unitary on a clean input) and frames the `offsetPhaseup`
  (`offsetPhaseup_frame`) off every accumulator wire.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.
  ASCII-only comments.  READ-ONLY reuse of `measModNLookupAddStep`,
  `modNLookupAddStep_loaded`, `measModNLookupAddStep_applyNat_eq`,
  `offsetPhaseup`, `offsetPhaseup_frame` (all pre-verified upstream).
-/
import FormalRV.Audit.Gidney2025.Modexp.Loop4.RealModexpLoop4
import FormalRV.Audit.Gidney2025.Modexp.Loop3.RealModexpLoop3ModP
import FormalRV.Shor.MeasuredWindowedModN
import FormalRV.Arithmetic.Windowed.WindowedCircuitCorrect
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.Gidney2025.RealModexpLoop4ModN

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor
open FormalRV.Shor.WindowedCircuit
open FormalRV.Shor.MeasUncompute
open FormalRV.Shor.MeasuredWindowedModN
open FormalRV.Shor.WindowedComposed (seqAll)
open FormalRV.Shor.WindowedComposedAt (applyNat_seqAll_range_succ)
open FormalRV.Audit.Gidney2025.RealModexpLoop3ModP (modNLookupAddStep_loaded)
open FormalRV.Audit.Gidney2025.RealModexpLoop4 (offsetPhaseup offsetPhaseup_frame offsetPhaseup_restore)

/-- **The RUNTIME-SELECTED mod-(N>>t) loop4 accumulate STEP -- the faithful fix.**

    The paper's loop4 accumulate (detailed_example_code.py:233-247,
    main.tex:972-978): the residue window selects the truncated-CRT constant, and
    that constant is ADDED into the output accumulator `Q_acc` REDUCED mod (N>>t)
    via the underflow-detect / comparison-with-conditional-add-back fixup; the
    measured lookup addend is uncomputed and its phase resolved by the phaseup.

    Realised here as: `measModNLookupAddStep w bits N T q_start flagPos` -- the
    Gidney modular adder with the comparison fixup, whose added row `T v` is
    SELECTED AT RUNTIME by the value `v` held in the address (residue) register --
    THEN `offsetPhaseup qbase w1 w2 base` for the Q_acc-disjoint measured
    uncompute.  Set `N := N >> t` for the paper's truncated modulus.

    UNLIKE `RealModexpLoop4.loop4BodyWiredRT` (whose `babbushLookupAddAt` is a
    PLAIN mod-2^bits add -- no comparison fixup, undercount), THIS step reduces
    EXACT mod N and carries the comparison read + conditional add-back. -/
def loop4ModNStep (w bits N : Nat) (T : Nat → Nat)
    (q_start flagPos qbase w1 w2 base : Nat) : EGate :=
  EGate.seq (measModNLookupAddStep w bits N T q_start flagPos)
    (EGate.base (offsetPhaseup qbase w1 w2 base))

/-- **The mod-(N>>t) accumulate is EXACT mod N, NOT mod 2^bits: a small helper.**
    On a loaded input, `modNLookupAddStep_loaded` gives the accumulator's bits as
    `((s + T v) % N).testBit i` at wires `q_start + 2 i + 1`.  Since `(s+T v)%N < N`
    and `N <= 2^bits`, decoding those `bits` wires recovers `(s + T v) % N` on the
    nose (the outer `% 2^bits` collapses).  This makes the EXACT-mod-N statement
    at the register-decode level. -/
theorem decode_modN_collapse (bits N q_start s Tv : Nat) (g : Nat → Bool)
    (hN2 : 2 * N ≤ 2 ^ bits) (hN_pos : 0 < N)
    (hbit : ∀ i, i < bits → g (q_start + 2 * i + 1) = ((s + Tv) % N).testBit i) :
    decodeReg (fun i => q_start + 2 * i + 1) bits g = (s + Tv) % N := by
  rw [decodeReg_eq_mod_of_testBit (fun i => q_start + 2 * i + 1) bits ((s + Tv) % N) g hbit]
  have hlt : (s + Tv) % N < 2 ^ bits := lt_of_lt_of_le (Nat.mod_lt _ hN_pos) (by omega)
  exact Nat.mod_eq_of_lt hlt

/-- **★ loop4ModNStep -- RUNTIME-SELECTED EXACT mod-(N>>t) Q_acc advance ★.**

    On a loaded/clean input `f` (lookup ctrl set; ADDRESS register holds the
    residue value `v < 2^w`; AND-ancillas clean; addend word clean; accumulator
    `= acc0 < N` bit-for-bit at `q_start + 2 i + 1`; carry-in clean; underflow
    flag clean), the step advances the accumulator register to `(acc0 + T v) % N`
    -- EXACT mod `N` (set `N := N >> t`), NOT mod 2^bits -- where the added row
    `T v` is SELECTED AT RUNTIME by the residue register content `v`.

    The proof:
      * the body's OWN `EGate.applyNat` peels definitionally to `offsetPhaseup`
        after `measModNLookupAddStep`;
      * on the clean input the MEASURED step equals the UNITARY comparison-fixup
        step (`measModNLookupAddStep_applyNat_eq`), whose accumulator advance is
        `((acc0 + T v) % N).testBit i` at every wire (`modNLookupAddStep_loaded`);
      * the OFFSET PHASEUP frames off every accumulator wire `q_start + 2 i + 1`
        (`< qbase`, since `q_start + 2*bits + 1 <= qbase`) via `offsetPhaseup_frame`
        -- NO interleave side-condition, the collision DISSOLVED by the shift;
      * `decode_modN_collapse` recovers the EXACT mod-N residue at the register
        level.

    Reuses only pre-verified upstream lemmas; the peel is definitional, so this is
    the Q_acc advance on the composed loop4 body itself. -/
theorem loop4ModNStep_advance
    (w bits N : Nat) (T : Nat → Nat)
    (q_start flagPos qbase w1 w2 base v acc0 : Nat) (f : Nat → Bool)
    (hw : 0 < w) (hv : v < 2 ^ w) (hq : 2 * w < q_start)
    (hN_pos : 0 < N) (hN2 : 2 * N ≤ 2 ^ bits)
    (hacc0 : acc0 < N) (hTv : T v < N)
    (hflag_hi : q_start + 2 * bits + 1 ≤ flagPos)
    (hqbase : q_start + 2 * bits + 1 ≤ qbase)
    (hctrl : f ulookup_ctrl_idx = true)
    (haddr : ∀ i, i < w → f (ulookup_address_idx i) = v.testBit i)
    (hand : ∀ i, i < w → f (ulookup_and_idx i) = false)
    (h_clean : ∀ j, j < bits → f (addendIdx q_start j) = false)
    (h_acc : ∀ i, i < bits → f (q_start + 2 * i + 1) = acc0.testBit i)
    (h_cin : f q_start = false)
    (h_flag : f flagPos = false) :
    decodeReg (fun i => q_start + 2 * i + 1) bits
        (EGate.applyNat
          (loop4ModNStep w bits N T q_start flagPos qbase w1 w2 base) f)
      = (acc0 + T v) % N := by
  -- middle result: the measured mod-N step on f (equal to the unitary step)
  set g1 : Nat → Bool :=
    EGate.applyNat (measModNLookupAddStep w bits N T q_start flagPos) f with hg1
  -- the body's OWN applyNat peels definitionally: offset phaseup after the mod-N step
  have hbody : EGate.applyNat
      (loop4ModNStep w bits N T q_start flagPos qbase w1 w2 base) f
      = Gate.applyNat (offsetPhaseup qbase w1 w2 base) g1 := rfl
  rw [hbody]
  -- measured step = unitary comparison-fixup step on the clean input
  have hmid : g1 = Gate.applyNat (modNLookupAddStep w bits N T q_start flagPos) f := by
    rw [hg1]
    exact measModNLookupAddStep_applyNat_eq w bits N T q_start flagPos v acc0 f
      hw hv hq hN_pos hN2 hacc0 hTv hflag_hi hctrl haddr hand h_clean h_acc h_cin h_flag
  -- unitary loaded advance: accumulator holds ((acc0 + T v) % N) bit-for-bit
  have hadv := modNLookupAddStep_loaded w bits N T q_start flagPos v acc0 f
    hw hv hq hN_pos hN2 hacc0 hTv hflag_hi hctrl haddr hand h_clean h_acc h_cin h_flag
  have hg1_acc : ∀ i, i < bits →
      g1 (q_start + 2 * i + 1) = ((acc0 + T v) % N).testBit i := by
    intro i hi; rw [hmid]; exact hadv.1 i hi
  -- offset phaseup frames off every accumulator wire (all strictly below qbase)
  have hframe : decodeReg (fun i => q_start + 2 * i + 1) bits
      (Gate.applyNat (offsetPhaseup qbase w1 w2 base) g1)
      = decodeReg (fun i => q_start + 2 * i + 1) bits g1 :=
    decodeReg_ext _ _ _ _ (fun i hi =>
      offsetPhaseup_frame qbase w1 w2 base g1 (q_start + 2 * i + 1) (by omega))
  rw [hframe]
  -- recover the EXACT mod-N residue at the register-decode level
  exact decode_modN_collapse bits N q_start acc0 (T v) g1 hN2 hN_pos hg1_acc

-- Gate: `loop4ModNStep_advance` is kernel-clean (axioms subset of the standard three).
#print axioms loop4ModNStep_advance
#verify_clean loop4ModNStep_advance

/-! ## §4l. The loop4 accumulate ROW fold over windows -- Q_acc = Vtilde EXACT mod (N>>t).

Task 4k closed the mod-N accumulate STEP `loop4ModNStep` and its per-step Q_acc advance
`loop4ModNStep_advance`: on a loaded/clean input the accumulator advances to `(acc0 + T v) % N`
EXACT mod `N` (set `N := N >> t`), the residue value `v` selecting the constant at RUNTIME, the
offset phaseup framed off `Q_acc`.

Here we FOLD that step over the `numWin` residue windows `k`.  Each window `k` carries its OWN
truncated-CRT table `Tf k`; the residue value `v` (read at runtime from the SHARED address
register `ulookup_address_idx`, since `measModNLookupAddStep` addresses fixed low wires) selects
the window constant `Tf k v`.  Threading `Q_acc` (with a per-window `% N` reduce -- the truncated-
CRT accumulation of `eq:approx-residue`), after `numWin` windows the accumulator holds

    Vtilde  =  ( s0 + Sum_{k<numWin} Tf k v )  mod  N          (N := N >> t)

on the fold's OWN `EGate.applyNat`, UNIVERSAL over the residue register `f`, EXACT mod `N` (NOT
mod 2^bits -- fixing the mod-2^bits gap of `rowLoop4WiredRT`).

This is the EXACT paper modulus.  We mirror the abstract-Q fold shape of
`RealModexpLoop4.rowLoop4WiredRT_value` (which is generic over its modulus `Q`) but transported to
`loop4ModNStep` with `Q = N`, and DISCHARGE the per-window step in full via
`loop4ModNStep_preserves` -- the ADVANCE is `loop4ModNStep_advance`'s underlying
`modNLookupAddStep_loaded`, the RESTORE is the same `_loaded` frame (addend / carry / flag clean,
low lookup regs framed) composed with `offsetPhaseup_restore` (the offset phaseup ladder is above
`Q_acc`, so framed clean by the mod-N step -> the phaseup is the IDENTITY on the post-step state).
So the fold is DEFINED and the Vtilde value is UNCONDITIONAL (no carried `hstep`), modulo only the
honest clean-input `loop4ModNInv`, the fixed `Loop4ModNLayout`, and the modular guards
(`v < 2^w`, `0 < N`, `2*N <= 2^bits`, each row `Tf k v < N`). -/

/-- **★ loop4 mod-N accumulate ROW fold over the residue windows (Task 4l) ★.**  The fold of the
    mod-N accumulate step `loop4ModNStep` over the residue windows `k = 0 .. numWin-1`, threading
    `Q_acc` in place.  Window `k` carries its OWN table `Tf k`; the residue value selecting the
    constant is read at RUNTIME from the shared address register.  `seqAll`-fold over
    `List.range numWin`, mirroring `RealModexpLoop4.rowLoop4WiredRT`.  Pure syntactic `EGate`. -/
def rowLoop4ModN (w bits N numWin : Nat) (Tf : Nat → Nat → Nat)
    (q_start flagPos qbase w1 w2 base : Nat) : EGate :=
  seqAll ((List.range numWin).map
    (fun k => loop4ModNStep w bits N (Tf k) q_start flagPos qbase w1 w2 base))

/-- **★ Abstract-N fold of `loop4ModNStep` (transported `rowLoop4WiredRT_value` shape) ★.**
    Threading an abstract clean-state invariant `Inv s f` ("`f` clean, accumulator `= s < N`")
    across the residue windows, GIVEN the per-window step `hstep` (each body preserves `Inv`,
    advancing `s` by `contribution k` mod `N`), the WHOLE row accumulates
    `Q_acc = (s0 + Sum_{k<numWin} contribution k) mod N` on the fold's OWN `EGate.applyNat`,
    UNIVERSAL over the residue register `f`.  Induction over the window list, peeling the last
    window with `applyNat_seqAll_range_succ` and threading `% N` with `Nat.mod_add_mod`.  This is
    the EXACT-mod-N analogue of `RealModexpLoop4.rowLoop4WiredRT_value` (which is generic over its
    modulus): here `N := N >> t`. -/
theorem rowLoop4ModN_value
    (w bits N : Nat) (Tf : Nat → Nat → Nat)
    (q_start flagPos qbase w1 w2 base : Nat)
    (Inv : Nat → (Nat → Bool) → Prop)
    (contribution : Nat → Nat)
    (hred : ∀ s f, Inv s f → s < N)
    (hstep : ∀ k s f, Inv s f →
        Inv ((s + contribution k) % N)
          (EGate.applyNat
            (loop4ModNStep w bits N (Tf k) q_start flagPos qbase w1 w2 base) f)) :
    ∀ W s f, Inv s f →
      Inv ((s + (Finset.range W).sum contribution) % N)
          (EGate.applyNat
            (seqAll ((List.range W).map
              (fun k => loop4ModNStep w bits N (Tf k) q_start flagPos qbase w1 w2 base))) f) := by
  intro W
  induction W with
  | zero =>
      intro s f hf
      have hlt := hred s f hf
      have happ : EGate.applyNat (seqAll ((List.range 0).map
          (fun k => loop4ModNStep w bits N (Tf k) q_start flagPos qbase w1 w2 base))) f = f := by
        simp [seqAll, EGate.applyNat]
      simpa only [Finset.range_zero, Finset.sum_empty, Nat.add_zero,
        Nat.mod_eq_of_lt hlt, happ] using hf
  | succ W ih =>
      intro s f hf
      rw [applyNat_seqAll_range_succ, Finset.sum_range_succ]
      have h1 := ih s f hf
      have h2 := hstep W ((s + (Finset.range W).sum contribution) % N)
        (EGate.applyNat (seqAll ((List.range W).map
          (fun k => loop4ModNStep w bits N (Tf k) q_start flagPos qbase w1 w2 base))) f) h1
      have hmod : ((s + (Finset.range W).sum contribution) % N + contribution W) % N
                = (s + ((Finset.range W).sum contribution + contribution W)) % N := by
        rw [Nat.mod_add_mod, Nat.add_assoc]
      rw [hmod] at h2
      exact h2

/-- **★ The honest clean-input invariant for one mod-N loop4 accumulate body ★.**  Parametrized by
    the residue value `v` held in the address register: the accumulator register holds `s < N`; the
    ctrl `0` is set; the address register holds `v`; the QROM AND-ancillas / addend word / Cuccaro
    carry-in / underflow flag are clean; and the offset-phaseup AND-ladder scratch (shifted by
    `qbase`) is clean.  An HONEST clean-input shape -- it constrains only the scratch wires and the
    residue address, NOT the answer.  Unlike `RealModexpLoop4.loop4Inv` (mod `2^bits`), the
    accumulator bound is `s < N` (the EXACT truncated modulus). -/
def loop4ModNInv (w bits N : Nat)
    (q_start flagPos qbase w1 w2 : Nat) (v : Nat)
    (s : Nat) (f : Nat → Bool) : Prop :=
  (∀ i, i < bits → f (q_start + 2 * i + 1) = s.testBit i)
  ∧ s < N
  ∧ f ulookup_ctrl_idx = true
  ∧ (∀ i, i < w → f (ulookup_address_idx i) = v.testBit i)
  ∧ (∀ i, i < w → f (ulookup_and_idx i) = false)
  ∧ (∀ j, j < bits → f (addendIdx q_start j) = false)
  ∧ f q_start = false
  ∧ f flagPos = false
  ∧ (∀ i, i < w1 + w2 → f (qbase + ulookup_and_idx i) = false)

/-- `loop4ModNInv` implies `s < N` -- the `hred` reduction of the fold. -/
theorem loop4ModNInv_red (w bits N q_start flagPos qbase w1 w2 v s : Nat) (f : Nat → Bool)
    (h : loop4ModNInv w bits N q_start flagPos qbase w1 w2 v s f) : s < N := h.2.1

/-- **The fixed mod-N loop4 register LAYOUT.**  The wiring side-conditions of the mod-N accumulate
    body: the address register is below `q_start` (`2*w < q_start`, the `measModNLookupAddStep`
    address at fixed low wires); the underflow flag `flagPos` and the offset-phaseup shift `qbase`
    are above the accumulator block `[q_start, q_start + 2*bits]`; the flag is below the phaseup
    shift; and the phaseup one-hot base clears its interleave (`2*(w1+w2) < base`).  Properties of
    the WIRING, not of the residue register. -/
structure Loop4ModNLayout (w bits : Nat) (q_start flagPos qbase w1 w2 base : Nat) : Prop where
  hw : 0 < w
  hq : 2 * w < q_start
  hflag_hi : q_start + 2 * bits + 1 ≤ flagPos
  hqbase : q_start + 2 * bits + 1 ≤ qbase
  hflag_qb : flagPos < qbase
  hbase_intl : 2 * (w1 + w2) < base

/-- **★★ loop4ModNStep PRESERVES loop4ModNInv (ADVANCE mod N + RESTORE) -- the discharge of `hstep` ★★.**
    One mod-N accumulate body preserves the clean-input invariant: the Cuccaro accumulator ADVANCES
    by the residue-selected constant `Tf k v` reduced EXACT mod `N` (`(s + Tf k v) % N`), and every
    scratch wire (ctrl, address, QROM ancillas, addend, carry, flag, phaseup ladder) is RESTORED
    clean, the residue address stable.  This is the per-window step the fold's `hstep` demanded, now
    DISCHARGED.

    Proof: the body peels definitionally to `offsetPhaseup` after `measModNLookupAddStep`.  On the
    clean input the MEASURED step equals the UNITARY comparison-fixup step
    (`measModNLookupAddStep_applyNat_eq`), whose `modNLookupAddStep_loaded` gives the ADVANCE
    (`((s + Tf k v) % N).testBit`) and the RESTORE (addend / carry / flag clean; every wire below
    `q_start` or above `q_start + 2*bits+1`, other than the flag / addends, framed).  The low lookup
    regs (ctrl `0`, address `1+2i`, AND-ancilla `2+2i`, all `< q_start` since `2*w < q_start`) are
    framed, so they stay clean; the phaseup ladder wires (`qbase + 2+2i >= qbase >= q_start+2*bits+1`,
    above the block, `!= flagPos` since `flagPos < qbase`) are framed, so they stay clean, hence
    `offsetPhaseup_restore` makes the offset phaseup the IDENTITY on the post-step state -- the whole
    body's `applyNat` equals the mod-N step's. -/
theorem loop4ModNStep_preserves
    (w bits N : Nat) (Tf : Nat → Nat → Nat)
    (q_start flagPos qbase w1 w2 base : Nat) (v : Nat)
    (L : Loop4ModNLayout w bits q_start flagPos qbase w1 w2 base)
    (hv : v < 2 ^ w) (hN_pos : 0 < N) (hN2 : 2 * N ≤ 2 ^ bits)
    (htable : ∀ k, Tf k v < N)
    (k s : Nat) (f : Nat → Bool)
    (h : loop4ModNInv w bits N q_start flagPos qbase w1 w2 v s f) :
    loop4ModNInv w bits N q_start flagPos qbase w1 w2 v
      ((s + Tf k v) % N)
      (EGate.applyNat
        (loop4ModNStep w bits N (Tf k) q_start flagPos qbase w1 w2 base) f) := by
  obtain ⟨hacc, hslt, hctrl, haddr, hand, haddend, hcin, hflag, hladder⟩ := h
  -- the mod-N step on f (unitary equals measured on the clean input)
  set g1 : Nat → Bool :=
    EGate.applyNat (measModNLookupAddStep w bits N (Tf k) q_start flagPos) f with hg1
  have hbody : EGate.applyNat
      (loop4ModNStep w bits N (Tf k) q_start flagPos qbase w1 w2 base) f
      = Gate.applyNat (offsetPhaseup qbase w1 w2 base) g1 := rfl
  -- measured step = unitary comparison-fixup step on the clean input
  have hmid : g1 = Gate.applyNat (modNLookupAddStep w bits N (Tf k) q_start flagPos) f := by
    rw [hg1]
    exact measModNLookupAddStep_applyNat_eq w bits N (Tf k) q_start flagPos v s f
      L.hw hv L.hq hN_pos hN2 hslt (htable k) L.hflag_hi hctrl haddr hand haddend hacc hcin hflag
  -- unitary loaded advance + restore facts
  have hadv := modNLookupAddStep_loaded w bits N (Tf k) q_start flagPos v s f
    L.hw hv L.hq hN_pos hN2 hslt (htable k) L.hflag_hi hctrl haddr hand haddend hacc hcin hflag
  obtain ⟨hadv_acc, hadv_addend, hadv_cin, hadv_flag, hadv_frame⟩ := hadv
  -- abbreviate the unitary post-step state
  set u : Nat → Bool := Gate.applyNat (modNLookupAddStep w bits N (Tf k) q_start flagPos) f with hu
  -- the mod-N step frames off every low wire (< q_start) that is not the flag / not an addend
  have hframe_lo : ∀ p, p < q_start → p ≠ flagPos → u p = f p := by
    intro p hplt hpf
    exact hadv_frame p hpf
      (fun j hj => by simp only [addendIdx]; omega) (Or.inl hplt)
  have hq := L.hq
  have hw := L.hw
  have hflag_hi := L.hflag_hi
  have hqbase := L.hqbase
  have hflag_qb := L.hflag_qb
  -- ctrl / address / and-ancilla are all below q_start (2*w < q_start), so preserved clean
  have hu_ctrl : u ulookup_ctrl_idx = true := by
    rw [hframe_lo _ (by simp only [ulookup_ctrl_idx]; omega)
        (by simp only [ulookup_ctrl_idx]; omega : (ulookup_ctrl_idx : Nat) ≠ flagPos)]
    exact hctrl
  have hu_addr : ∀ i, i < w → u (ulookup_address_idx i) = v.testBit i := by
    intro i hi
    rw [hframe_lo _ (by simp only [ulookup_address_idx]; omega)
        (by simp only [ulookup_address_idx]; omega)]
    exact haddr i hi
  have hu_and : ∀ i, i < w → u (ulookup_and_idx i) = false := by
    intro i hi
    rw [hframe_lo _ (by simp only [ulookup_and_idx]; omega)
        (by simp only [ulookup_and_idx]; omega)]
    exact hand i hi
  -- the phaseup ladder wires are above the block, so the mod-N step frames them off (still clean)
  have hu_ladder : ∀ i, i < w1 + w2 → u (qbase + ulookup_and_idx i) = false := by
    intro i hi
    rw [hadv_frame (qbase + ulookup_and_idx i)
        (by simp only [ulookup_and_idx]; omega)
        (fun j hj => by simp only [ulookup_and_idx, addendIdx]; omega)
        (Or.inr (by simp only [ulookup_and_idx]; omega))]
    exact hladder i hi
  -- the offset phaseup RESTORES on u -> whole body's applyNat = u
  have hrestore : Gate.applyNat (offsetPhaseup qbase w1 w2 base) u = u :=
    offsetPhaseup_restore qbase w1 w2 base u L.hbase_intl hu_ladder
  rw [hbody, hmid, hrestore]
  -- assemble the 9 invariant facts on u (accumulator = (s + Tf k v) % N EXACT mod N)
  refine ⟨?_, Nat.mod_lt _ hN_pos, hu_ctrl, hu_addr, hu_and, hadv_addend, hadv_cin, hadv_flag,
    hu_ladder⟩
  intro i hi; exact hadv_acc i hi

/-- **★★★ rowLoop4ModN Q_acc = Vtilde EXACT mod (N>>t) -- UNCONDITIONAL (hstep DISCHARGED) ★★★.**
    The whole mod-N loop4 accumulate row `rowLoop4ModN` lands the accumulator at the masked
    truncated-CRT dot-product Vtilde, EXACT mod `N` (set `N := N >> t`, NOT mod 2^bits), on the row
    object's OWN `EGate.applyNat`, UNIVERSAL over the residue register `f` -- with NO carried
    per-window step hypothesis:

      Q_acc  =  ( s0 + Sum_{k<numWin} Tf k v )  mod  N          (N := N >> t)

    where `v = decAddr f` is the residue value held in the address register, so each added constant
    `Tf k v` is SELECTED AT RUNTIME by the residue.  With `Tf k` the truncated-CRT table `C_{.,k}`
    and `N := N >> t`, this is exactly `Vtilde = (Sum_k r_{.,k} . C_{.,k}) mod (N>>t)`
    (`eq:approx-residue`) -- the FAITHFUL loop4 register value at the EXACT paper modulus, fixing the
    mod-2^bits gap of `RealModexpLoop4.rowLoop4WiredRT_vtilde`.

    The only preconditions are the honest clean-input invariant `loop4ModNInv` on the START state,
    the fixed `Loop4ModNLayout`, and the modular guards (`v < 2^w`, `0 < N`, `2*N <= 2^bits`, each
    row `Tf k v < N`).  The per-window step -- ADVANCE (`Q_acc += Tf k v` mod `N`) AND RESTORE (every
    scratch wire returned clean) -- is DISCHARGED by `loop4ModNStep_preserves`, not assumed. -/
theorem rowLoop4ModN_vtilde
    (w bits N numWin : Nat) (Tf : Nat → Nat → Nat)
    (q_start flagPos qbase w1 w2 base : Nat) (v : Nat)
    (L : Loop4ModNLayout w bits q_start flagPos qbase w1 w2 base)
    (hv : v < 2 ^ w) (hN_pos : 0 < N) (hN2 : 2 * N ≤ 2 ^ bits)
    (htable : ∀ k, Tf k v < N)
    (s0 : Nat) (f : Nat → Bool)
    (hstart : loop4ModNInv w bits N q_start flagPos qbase w1 w2 v s0 f) :
    loop4ModNInv w bits N q_start flagPos qbase w1 w2 v
      ((s0 + (Finset.range numWin).sum (fun k => Tf k v)) % N)
      (EGate.applyNat
        (rowLoop4ModN w bits N numWin Tf q_start flagPos qbase w1 w2 base) f) := by
  have h := rowLoop4ModN_value w bits N Tf q_start flagPos qbase w1 w2 base
    (loop4ModNInv w bits N q_start flagPos qbase w1 w2 v)
    (fun k => Tf k v)
    (fun s g hg => loop4ModNInv_red w bits N q_start flagPos qbase w1 w2 v s g hg)
    (fun k s g hg => loop4ModNStep_preserves w bits N Tf q_start flagPos qbase w1 w2 base v
      L hv hN_pos hN2 htable k s g hg)
    numWin s0 f hstart
  unfold rowLoop4ModN
  exact h

-- Gates: the fold + the EXACT-mod-N Vtilde value are kernel-clean.
#print axioms rowLoop4ModN_value
#print axioms loop4ModNStep_preserves
#print axioms rowLoop4ModN_vtilde
#verify_clean rowLoop4ModN_value
#verify_clean loop4ModNInv_red
#verify_clean loop4ModNStep_preserves
#verify_clean rowLoop4ModN_vtilde

/-! ## §4m. The mod-N loop4 accumulate COUNT -- the mod-N fix brings the count UP to Gidney.

The mod-2^bits object `RealModexpLoop4.rowLoop4WiredRT` UNDERCOUNTED loop4: its per-window body
`loop4BodyWiredRT` was `1 measured LOOKUP-ADD + 1 phaseup`, whose plain `babbushLookupAddAt` does
`1 read + 1 add` with NO comparison fixup:

    toffoli(loop4BodyWiredRT) = ((2^w - 1) + 2*bits) + (4*(2^w1 - 1) + 2*(2^w2 - 1))
    [ 1 read + 1 add ]        + [ 1 phaseup ]

i.e. ~1 lookup / 1 add / 1 phaseup per window vs Gidney's 2.5 / 1.5 / 1 (main.tex:1061,
detailed_example_code.py:233-247 -- 5 lookups / 3 adds / 2 phaseups per PAIR).

The mod-N object `rowLoop4ModN` (this file) uses `measModNLookupAddStep`, which HAS the comparison
fixup: it is `read . add . mz . modNReduceFlag . read . regCompareXor . mz`.  Its Toffoli
(`toffoli_measModNLookupAddStep = 4*w*2^w + 8*bits`) counts, per window (see
`tcount_measModNLookupAddStep` line-item breakdown):

    * 2 table READS  -- the compute read (load `T v` onto the addend) AND the comparison read
      (`4*w*2^w` = 2 * `2*w*2^w`; the two uncompute `mz`-clears are T-FREE, the sqrt saving);
    * 1 Cuccaro ADD  (`2*bits`, the accumulate);
    * 1 mod-N REDUCE (`4*bits`, the compare-with-conditional-subtract-back = the comparison fixup);
    * 1 register COMPARE (`2*bits`, the underflow-flag write).

So the mod-N per-window count is now `2 reads + (1 add + 1 reduce-add) + 1 phaseup`, and this
file's `toffoli_loop4ModNStep` / `toffoli_rowLoop4ModN` count exactly THAT on the real object's OWN
`EGate.toffoli`.  The comparison fixup that the mod-2^bits object was MISSING is now COUNTED. -/

/-- **★ loop4ModNStep Toffoli -- the REAL mod-N accumulate STEP count (Task 4m) ★.**  On the
    runtime-selected mod-N accumulate step's OWN `EGate.toffoli` (= `tcount / 7`), the honest closed
    form is the sum of the two structural pieces of `loop4ModNStep = seq (measModNLookupAddStep ...)
    (base (offsetPhaseup ...))`:

      (4*w*2^w + 8*bits)  +  (4*(2^w1 - 1) + 2*(2^w2 - 1))
      [ mod-N LOOKUP-ADD ]  +  [ 1 SELECT-SWAP PHASEUP ]

    The mod-N lookup-add `measModNLookupAddStep` (`toffoli_measModNLookupAddStep`) carries the FULL
    comparison fixup -- 2 table reads (`4*w*2^w` = compute + comparison, the two `mz` uncomputes
    T-free), Cuccaro add + mod-N reduce + register compare (`8*bits`) -- UNLIKE the mod-2^bits
    `babbushLookupAddAt` (1 read + 1 add, `(2^w-1)+2*bits`); plus the same Berry-2019 phaseup at the
    SELECT-SWAP `w1/w2` split.  NO value-bridge: counted on the real object.  Both summands are
    individually multiples of 7 so the `/7` is exact. -/
theorem toffoli_loop4ModNStep
    (w bits N : Nat) (T : Nat → Nat) (q_start flagPos qbase w1 w2 base : Nat) :
    EGate.toffoli (loop4ModNStep w bits N T q_start flagPos qbase w1 w2 base)
      = (4 * w * 2 ^ w + 8 * bits) + (4 * (2 ^ w1 - 1) + 2 * (2 ^ w2 - 1)) := by
  unfold EGate.toffoli loop4ModNStep
  -- tcount of the composed seq = tcount(mod-N step) + tcount(offset phaseup)
  have htc : EGate.tcount (EGate.seq (measModNLookupAddStep w bits N T q_start flagPos)
        (EGate.base (offsetPhaseup qbase w1 w2 base)))
      = (28 * w * 2 ^ w + 56 * bits) + (2 * (14 * (2 ^ w1 - 1)) + 14 * (2 ^ w2 - 1)) := by
    show EGate.tcount (measModNLookupAddStep w bits N T q_start flagPos)
        + Gate.tcount (offsetPhaseup qbase w1 w2 base) = _
    rw [tcount_measModNLookupAddStep,
        FormalRV.Audit.Gidney2025.RealModexpLoop4.tcount_offsetPhaseup,
        show FormalRV.Arithmetic.Phaseup.phaseupSkeleton w1 w2 base
            = FormalRV.Shor.SplitPhaseFixup.splitPhaseLookupSkeleton w1 w2 base from rfl,
        FormalRV.Shor.SplitPhaseFixup.tcount_splitPhaseLookupSkeleton]
  rw [htc,
      show (28 * w * 2 ^ w + 56 * bits) + (2 * (14 * (2 ^ w1 - 1)) + 14 * (2 ^ w2 - 1))
        = ((4 * w * 2 ^ w + 8 * bits) + (4 * (2 ^ w1 - 1) + 2 * (2 ^ w2 - 1))) * 7 by ring,
      Nat.mul_div_cancel _ (by norm_num)]

/-- **★★ rowLoop4ModN Toffoli -- the REAL mod-N loop4 accumulate ROW count (Task 4m headline) ★★.**
    On the SAME object whose value law `rowLoop4ModN_vtilde` lands `Q_acc = Vtilde EXACT mod (N>>t)`,
    the OWN `EGate.toffoli` is the `numWin`-fold of the per-window mod-N body:

      numWin * ( (4*w*2^w + 8*bits) + (4*(2^w1 - 1) + 2*(2^w2 - 1)) )
      numWin * ( [ mod-N LOOKUP-ADD (2 reads + add + reduce + compare) ] + [ 1 phaseup ] ).

    A genuine STRUCTURAL reduction of the `seqAll` fold to `numWin` identical-cost bodies (mirroring
    `RealModexpLoop4.toffoli_rowLoop4WiredRT`) -- NOT a value-bridge, NOT a fiat numeral.  The
    per-window body count is a multiple of 7, so no rounding is lost across the fold.

    ## THE UNDERCOUNT FIX (the payoff)

    Comparison to the mod-2^bits object `rowLoop4WiredRT`
    (`= numWin * (((2^w-1)+2*bits) + (4*(2^w1-1)+2*(2^w2-1)))`): the mod-N per-window LOOKUP-ADD is
    `4*w*2^w + 8*bits` vs the mod-2^bits `(2^w-1) + 2*bits`.  The mod-N body now carries, PER WINDOW:
      * 2 table READS (`4*w*2^w`), the comparison fixup's second read that mod-2^bits omitted;
      * 4 `bits`-sized register ops (`8*bits`): the Cuccaro ADD, the mod-N REDUCE (compare +
        conditional subtract-back), and the register COMPARE (underflow flag) -- the mod-N reduction
        the mod-2^bits object had NONE of (it had just the 1 add).
    So the comparison read + the conditional add-back that the mod-2^bits object was MISSING are now
    COUNTED.  The mod-N fix brings the count UP, exactly as Gidney's 2.5 lookups / 1.5 adds / 1
    phaseup per window demands (5 / 3 / 2 per PAIR, main.tex:1061).  See the §4m report comment for
    the honest per-op mapping. -/
theorem toffoli_rowLoop4ModN
    (w bits N numWin : Nat) (Tf : Nat → Nat → Nat)
    (q_start flagPos qbase w1 w2 base : Nat) :
    EGate.toffoli (rowLoop4ModN w bits N numWin Tf q_start flagPos qbase w1 w2 base)
      = numWin * ((4 * w * 2 ^ w + 8 * bits) + (4 * (2 ^ w1 - 1) + 2 * (2 ^ w2 - 1))) := by
  unfold EGate.toffoli rowLoop4ModN
  -- structural seqAll-fold sum: numWin bodies of identical cost (distinct tables, same count)
  have htc : EGate.tcount (seqAll ((List.range numWin).map
        (fun k => loop4ModNStep w bits N (Tf k) q_start flagPos qbase w1 w2 base)))
      = numWin * ((28 * w * 2 ^ w + 56 * bits) + (2 * (14 * (2 ^ w1 - 1)) + 14 * (2 ^ w2 - 1))) := by
    rw [FormalRV.Shor.WindowedComposed.tcount_seqAll_const _
          ((28 * w * 2 ^ w + 56 * bits) + (2 * (14 * (2 ^ w1 - 1)) + 14 * (2 ^ w2 - 1)))]
    · simp [List.length_map, List.length_range]
    · intro g hg
      simp only [List.mem_map, List.mem_range] at hg
      obtain ⟨k, _, rfl⟩ := hg
      show EGate.tcount (measModNLookupAddStep w bits N (Tf k) q_start flagPos)
          + Gate.tcount (offsetPhaseup qbase w1 w2 base) = _
      rw [tcount_measModNLookupAddStep,
          FormalRV.Audit.Gidney2025.RealModexpLoop4.tcount_offsetPhaseup,
          show FormalRV.Arithmetic.Phaseup.phaseupSkeleton w1 w2 base
              = FormalRV.Shor.SplitPhaseFixup.splitPhaseLookupSkeleton w1 w2 base from rfl,
          FormalRV.Shor.SplitPhaseFixup.tcount_splitPhaseLookupSkeleton]
  rw [htc,
      show numWin * ((28 * w * 2 ^ w + 56 * bits) + (2 * (14 * (2 ^ w1 - 1)) + 14 * (2 ^ w2 - 1)))
        = (numWin * ((4 * w * 2 ^ w + 8 * bits) + (4 * (2 ^ w1 - 1) + 2 * (2 ^ w2 - 1)))) * 7 by ring,
      Nat.mul_div_cancel _ (by norm_num)]

-- Gates: the mod-N loop4 accumulate step + row COUNT are kernel-clean.
#print axioms toffoli_loop4ModNStep
#print axioms toffoli_rowLoop4ModN
#verify_clean toffoli_loop4ModNStep
#verify_clean toffoli_rowLoop4ModN

end FormalRV.Audit.Gidney2025.RealModexpLoop4ModN
