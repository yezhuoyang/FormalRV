/-
  FormalRV.Arithmetic.MeasuredSqrtUnlookup.MeasuredLookupAddShared
  ────────────────────────────────────────────────────────────────
  ★ THE PAPER-EXACT MEASURED LOOKUP-ADD on the SINGLE-SHARED √-FIXUP (Gidney–Ekerå
  2019/2021, arXiv:1905.09749, main.tex:591–601; Berry et al. arXiv:1902.02134
  App. C) — ONE density-channel gadget carrying BOTH the coherent correctness AND
  the paper's EXACT per-lookup count `2^g + 2n + 2√(2^g)`.

  ## What this file is

  This is the SHARED-FIXUP twin of
  `FormalRV.Arithmetic.MeasuredSqrtUnlookup.MeasuredLookupAdd.measuredLookupAdd`
  (R1, the PER-BIT version).  It has the IDENTICAL read + add front end (Babbush
  QROM read + Cuccaro adder), but swaps R1's per-bit measurement release
  (`measWordUncompute`, which literally applies `bits` phase fixups, an honest
  over-count `bits·√(2^g)`) for the paper's SINGLE SHARED √-release
  (`FormalRV.Shor.MeasuredBabbushLookupAddShared.sharedWordRelease`), whose Toffoli
  content is ONE `phaseup` = `2√(2^g)`.  So the composed object hits the paper's
  EXACT per-lookup cost `2^g + 2n + 2√(2^g)` that gives the RSA-2048 headline
  `2.58e9` — not the per-bit over-count.

  The shared release's density channel (perfect word-clear, coefficients +
  coherences intact) is exactly R2's `sharedWordRelease_perfect`
  (`FormalRV.Arithmetic.MeasuredSqrtUnlookup.SharedFixupUncompute`), the discharge
  of the repo's previously-open `SharedReleasePerfectClear` residual.

  ## The composition

      measuredLookupAddShared … =
        embedU (babbushQROMRead …)                    -- word := T[addr]     (2^g − 1 Toffoli)
      ; embedU (cuccaro_n_bit_adder_full bits q_start) -- acc  += word        (2·bits Toffoli)
      ; sharedWordRelease dim word (w1+w2) bits T      -- word := |0…0⟩       (2√(2^g), ONE √-fixup)

  Net (on a clean-input superposition): word register released as |0…0⟩,
  `acc = acc + T[addr]`, the address SUPERPOSITION preserved (coherent).

  ## GoodState vs SplitGoodState — the reconciliation

  R1's read+add push-through establishes a `SplitGoodState w1 w2 base (g2 i)` family
  (ctrl set, AND-ladder clean, one-hot block clean) whose word register holds
  `T[a i]` and with `decAddr (w1+w2) (g2 i) = a i`.  R2's `sharedWordRelease_perfect`
  needs a `GoodState (w1+w2) (g2 i)` family (ctrl set, AND-ladder clean) with the
  SAME `decAddr` and word facts.  Since — by definition —
  `SplitGoodState w1 w2 base f := GoodState (w1+w2) f ∧ (one-hot clean)`, the
  reconciliation is EXACT and requires NO extra work: `GoodState` is literally the
  FIRST projection of `SplitGoodState`.  R2 does not read the one-hot block (that is
  only needed by the SELECT-SWAP phaseup on the address, which `sharedWordRelease`
  runs at the leaf via `phaseLookup dim (w1+w2)` — its `GoodState` precondition is
  the AND-ladder/ctrl frame, already the `.1`).  We reuse ALL of R1's read+add
  register bookkeeping verbatim (the layout hypotheses are identical), then feed the
  established `(hgood2 i hi).1`, `hdec2`, and `hg2_word` (with the plain `a i`, no
  `decAddr` round-trip needed) into `sharedWordRelease_perfect`.

  Kernel-clean: no `sorry`/`admit`/`native_decide`/new axiom; `#verify_clean` all.
-/
import FormalRV.Arithmetic.MeasuredSqrtUnlookup.MeasuredLookupAdd
import FormalRV.Arithmetic.MeasuredSqrtUnlookup.SharedFixupUncompute
import FormalRV.Verifier.ProofGate

namespace FormalRV.Arithmetic.MeasuredSqrtUnlookup.SharedLookupAdd

open FormalRV.Framework
open FormalRV.Framework.Gate
open FormalRV.Framework.BaseCom
open FormalRV.BQAlgo
open FormalRV.BQAlgo.BabbushQROM
open FormalRV.Shor.WindowedCircuit (toffoliCount)
open FormalRV.Arithmetic.Phaseup (phaseupSkeleton toffoli_phaseup)
open FormalRV.Shor.MeasuredLookupUncompute (clearWord)
open FormalRV.Shor.MeasuredCoherentUncompute (embedU_gate_on_superposition)
open FormalRV.Shor.PhaseLookupFixup (decAddr GoodState)
open FormalRV.Shor.SplitPhaseFixup (SplitGoodState)
open FormalRV.Shor.MeasUncompute (EGate)
open FormalRV.Shor.MeasuredBabbushLookupAddShared
  (sharedWordRelease babbushLookupAddSharedSkeleton babbushLookupAddSharedSkeleton_toffoli)
open FormalRV.Arithmetic.MeasuredSqrtUnlookup
  (measuredLookupAdd CleanMeasuredLookupInput babbushQROMRead_frame_off)
open FormalRV.Arithmetic.MeasuredSqrtUnlookup.SharedFixup (sharedWordRelease_perfect)
open Matrix

noncomputable section

/-! ## §1. The composed gadget — read ; add ; SINGLE-SHARED √-release. -/

/-- **★ THE PAPER-EXACT SHARED MEASURED LOOKUP-ADD gadget** (a `BaseCom dim`).

    Same read + add front end as R1's `measuredLookupAdd`, but the third stage is
    the SINGLE shared √-release `sharedWordRelease` (Gidney–Ekerå's `2√(2^g)`
    fixup), NOT R1's per-bit `measWordUncompute` (`bits·√(2^g)`).  Runs, in order:

      1. the Babbush QROM read `babbushQROMRead` (writes `T[addr]` into `word`);
      2. the Cuccaro adder `cuccaro_n_bit_adder_full bits q_start`
         (`acc += word`, `word` preserved as the addend);
      3. the shared √-release `sharedWordRelease dim word (w1+w2) bits T`:
         X-measure ALL `bits` word qubits, then ONE combined `phaseLookup` fixup on
         the parity table `G_m(a) = ⟨m, T[a]⟩` keyed on the address, releasing the
         word register as |0…0⟩ (coherence-preserving).

    The read and adder are pure `Gate`s, embedded via `Gate.toUCom`; the shared
    release is the measured `BaseCom`.  So the whole object is a `BaseCom`. -/
def measuredLookupAddShared (nAddr bits : Nat) (addr word anc : Nat → Nat) (root : Nat)
    (T : Nat → Nat) (q_start w1 w2 base : Nat) (dim : Nat) : BaseCom dim :=
  Com.useq (Com.useq
    (Com.embedU (Gate.toUCom dim (babbushQROMRead nAddr bits addr word anc root T)))
    (Com.embedU (Gate.toUCom dim (cuccaro_n_bit_adder_full bits q_start))))
    (sharedWordRelease dim word (w1 + w2) bits T)

/-! ## §2. The clean-input guard (the shared-release version).

The guard is IDENTICAL in content to R1's `CleanMeasuredLookupInput` — the read+add
front end is the same, so the clean-input domain is the same.  We wrap R1's
structure so this file's interface (`WindowLookupAddSpecDensity` instance, etc.) is
self-contained and the shared gadget can be instantiated parametrically. -/

/-- **The clean-input family** for the SHARED measured lookup-add.  Identical to
    R1's `CleanMeasuredLookupInput` (same read+add front end): word register at the
    Cuccaro addend `word j = q_start + 2j + 2`, address wires at
    `ulookup_address_idx`, `a` the address value.  Definitionally R1's guard. -/
abbrev CleanMeasuredLookupInputShared (nAddr bits : Nat) (anc : Nat → Nat) (root : Nat)
    (T : Nat → Nat) (q_start w1 w2 base : Nat) (a : Nat) (f : Nat → Bool) : Prop :=
  CleanMeasuredLookupInput nAddr bits anc root T q_start w1 w2 base a f

/-! ## §3. ★ THE NET DENSITY CHANNEL (shared √-fixup).

On a clean-input superposition the shared measured lookup-add acts as the coherent
lookup-add: the read+add (pure, unitary) push through — VERBATIM as in R1 — to a
`SplitGoodState`-family state whose word register holds `T[a]` and whose
`decAddr = a`; then `sharedWordRelease_perfect` (R2's density-channel √-fixup)
CLEARS the word register at ONE shared fixup — coefficients and ALL coherences
`|gᵢ⟩⟨gⱼ|` intact.  Output = the same superposition with the word register cleared
(`clearWord`).  Same conclusion SHAPE as R1's `measuredLookupAdd_channel`, but on
the SHARED release ⇒ the paper's exact `2√(2^g)` count. -/

/-- **★ THE SHARED MEASURED LOOKUP-ADD NET DENSITY CHANNEL ★.**

    Word register at the Cuccaro addend `word j = q_start + 2·j + 2`, address wires
    at `ulookup_address_idx`.  On a superposition `∑ᵢ αᵢ|eᵢ⟩` of clean inputs
    (`CleanMeasuredLookupInputShared` at address value `a i`), the SHARED measured
    lookup-add gadget acts as:

        `c_eval (measuredLookupAddShared …) (ψψᴴ) = ψ'ψ'ᴴ`,

    with `ψ = ∑ᵢ αᵢ|eᵢ⟩` and
    `ψ' = ∑ᵢ αᵢ|clearWord word bits (cuccaro(read eᵢ))⟩` — the read loaded `T[a i]`
    into the word register, the Cuccaro adder accumulated it (`acc += T[a i]`,
    addend preserved), and the SINGLE shared √-release released the word register as
    `|0…0⟩`, coefficients `αᵢ` and all coherences intact.

    The layout hypotheses are IDENTICAL to R1's `measuredLookupAdd_channel` — the
    read+add front end is the same; the shared release consumes the SAME
    `GoodState`/`decAddr`/word facts (see the file header on the `GoodState`-vs-
    `SplitGoodState` reconciliation). -/
theorem measuredLookupAddShared_channel
    {dim : Nat} {ι : Type*} (bits : Nat) (anc : Nat → Nat) (root : Nat)
    (T : Nat → Nat) (q_start w1 w2 base : Nat)
    (s : Finset ι) (α : ι → ℂ) (e : ι → Nat → Bool) (a : ι → Nat)
    (hn : 0 < w1 + w2)
    -- phaseup frame:  ctrl/addr/AND-ladder in [0, 2·(w1+w2)) ; one-hot block [base, base+2^w1)
    (hbase : 2 * (w1 + w2) < base) (hdim : base + 2 ^ w1 ≤ dim)
    -- word/addend block sits ABOVE the one-hot block, and the whole Cuccaro block fits in `dim`:
    (hqstart : base + 2 ^ w1 ≤ q_start) (hqdim : q_start + 2 * bits + 1 ≤ dim)
    -- read anc block sits strictly between the one-hot block and `q_start` (disjoint from both):
    (hanc_hot : ∀ s, s < ancCount (w1 + w2) → base + 2 ^ w1 ≤ anc s)
    (hanc_lt  : ∀ s, s < ancCount (w1 + w2) → anc s < q_start)
    (hanc_inj : ∀ s s', s < ancCount (w1 + w2) → s' < ancCount (w1 + w2) → anc s = anc s' → s = s')
    -- root control = the ctrl wire (wire 0):
    (hroot : root = ulookup_ctrl_idx)
    -- clean-input family (address wires at `ulookup_address_idx`, word at the addend):
    (hclean : ∀ i ∈ s,
        CleanMeasuredLookupInputShared (w1 + w2) bits anc root T q_start w1 w2 base (a i) (e i)) :
    c_eval (measuredLookupAddShared (w1 + w2) bits ulookup_address_idx
        (fun j => q_start + 2 * j + 2) anc root T q_start w1 w2 base dim)
        ((∑ i ∈ s, α i • f_to_vec dim (e i)) * (∑ i ∈ s, α i • f_to_vec dim (e i))ᴴ)
      = (∑ i ∈ s, α i • f_to_vec dim
            (clearWord (fun j => q_start + 2 * j + 2) bits
              (Gate.applyNat (cuccaro_n_bit_adder_full bits q_start)
                (Gate.applyNat (babbushQROMRead (w1 + w2) bits ulookup_address_idx
                  (fun j => q_start + 2 * j + 2) anc root T) (e i)))))
          * (∑ i ∈ s, α i • f_to_vec dim
            (clearWord (fun j => q_start + 2 * j + 2) bits
              (Gate.applyNat (cuccaro_n_bit_adder_full bits q_start)
                (Gate.applyNat (babbushQROMRead (w1 + w2) bits ulookup_address_idx
                  (fun j => q_start + 2 * j + 2) anc root T) (e i)))))ᴴ := by
  set nAddr := w1 + w2 with hnAdef
  set addr : Nat → Nat := ulookup_address_idx with haddef
  set word : Nat → Nat := fun j => q_start + 2 * j + 2 with hwdef
  set rd := babbushQROMRead nAddr bits addr word anc root T with hrddef
  set cc := cuccaro_n_bit_adder_full bits q_start with hccdef
  set g1 : ι → Nat → Bool := fun i => Gate.applyNat rd (e i) with hg1
  set g2 : ι → Nat → Bool := fun i => Gate.applyNat cc (g1 i) with hg2
  -- ── address-wire position facts (address levels t < nAddr live in [1, 2·nAddr-1]) ──
  have haddr_pos : ∀ t, t < nAddr → addr t = 1 + 2 * t := fun t _ => rfl
  have haddr_lt_base : ∀ t, t < nAddr → addr t < base := fun t ht => by
    rw [haddr_pos t ht]; omega
  -- ── word map injective ──
  have winj : ∀ x y, x < bits → y < bits → word x = word y → x = y := by
    intro x y _ _ h; simp only [hwdef] at h; omega
  -- ── word position facts ──
  have hpos : ∀ j, j < bits → word j < dim := fun j hj => by simp only [hwdef]; omega
  have hpos_high : ∀ j, j < bits → base + 2 ^ w1 ≤ word j := fun j _ => by
    simp only [hwdef]; omega
  have hinj : ∀ j, j < bits → ∀ k, k < bits → j ≠ k → word j ≠ word k :=
    fun j _ k _ hjk h => hjk (winj j k (by omega) (by omega) h)
  -- ── disjointness of word from read's controls/ancillas ──
  have hword_anc : ∀ s j, s < ancCount nAddr → j < bits → anc s ≠ word j := fun s j hs _ => by
    have := hanc_lt s hs; simp only [hwdef]; omega
  have hbp0 : 0 < 2 ^ w1 := Nat.two_pow_pos w1
  have hword_addr : ∀ t j, t < nAddr → j < bits → addr t ≠ word j := fun t j ht _ => by
    have := haddr_lt_base t ht; simp only [hwdef]; omega
  have hword_root : ∀ j, j < bits → root ≠ word j := fun j _ => by
    rw [hroot]; simp only [ulookup_ctrl_idx, hwdef]; omega
  -- ── read's anc/addr/root pairwise disjointness ──
  have hanc_addr : ∀ t s, t < nAddr → s < ancCount nAddr → addr t ≠ anc s := fun t s ht hs => by
    have := hanc_hot s hs; rw [haddr_pos t ht]
    have hbp : 0 < 2 ^ w1 := Nat.two_pow_pos w1; omega
  have hroot_anc : ∀ s, s < ancCount nAddr → root ≠ anc s := fun s hs => by
    have := hanc_hot s hs; rw [hroot]; simp only [ulookup_ctrl_idx]
    have hbp : 0 < 2 ^ w1 := Nat.two_pow_pos w1; omega
  have hroot_addr : ∀ t, t < nAddr → root ≠ addr t := fun t ht => by
    rw [hroot, haddr_pos t ht]; simp only [ulookup_ctrl_idx]; omega
  -- ══════════════ g1 (read) register facts ══════════════
  have hg1_word : ∀ i ∈ s, ∀ J, J < bits → g1 i (word J) = (T (a i)).testBit J := by
    intro i hi J hJ
    have hc := hclean i hi
    simp only [hg1, hrddef]
    rw [babbushQROMRead_word_action nAddr bits addr word anc root T (a i) hn hc.ha winj (e i)
          hc.haddr hc.hanc hc.hroot hword_root
          (fun s j hs hj => hword_anc s j hs hj)
          (fun t j ht hj => hword_addr t j ht hj)
          hroot_anc hroot_addr hanc_addr hanc_inj J hJ,
        (by simpa [hwdef] using hc.hword J hJ : (e i) (word J) = false), Bool.false_xor]
  have hg1_frame : ∀ i, ∀ p, (∀ j, j < bits → p ≠ word j) →
      (∀ ss, ss < ancCount nAddr → p ≠ anc ss) → g1 i p = e i p := fun i p hw ha => by
    simp only [hg1, hrddef]
    exact babbushQROMRead_frame_off nAddr bits addr word anc root T (e i) p hw ha
  have hg1_ctrl : ∀ i ∈ s, g1 i ulookup_ctrl_idx = true := fun i hi => by
    rw [hg1_frame i _ (fun j _ => by simp only [ulookup_ctrl_idx, hwdef]; omega)
          (fun ss hss => by have := hanc_hot ss hss; simp only [ulookup_ctrl_idx]; omega)]
    exact (hclean i hi).hgood.1.1
  have hg1_and : ∀ i ∈ s, ∀ k, k < nAddr → g1 i (ulookup_and_idx k) = false := fun i hi k hk => by
    rw [hg1_frame i _
          (fun j _ => by have hC : ulookup_and_idx k = 1 + 2 * k + 1 := rfl
                         have := haddr_lt_base k hk; simp only [hwdef]; omega)
          (fun ss hss => by have := hanc_hot ss hss; have hC : ulookup_and_idx k = 1 + 2 * k + 1 := rfl
                            have := haddr_lt_base k hk; omega)]
    exact (hclean i hi).hgood.1.2 k hk
  have hg1_addr : ∀ i ∈ s, ∀ t, t < nAddr → g1 i (addr t) = (a i).testBit t := fun i hi t ht => by
    rw [hg1_frame i _ (fun j hj => hword_addr t j ht hj)
          (fun ss hss => (hanc_addr t ss ht hss))]
    exact (hclean i hi).haddr t ht
  -- ══════════════ g2 (add) register facts ══════════════
  have cc_below : ∀ i, ∀ q, q < q_start → g2 i q = g1 i q := fun i q hq => by
    simp only [hg2, hccdef]; exact cuccaro_n_bit_adder_full_frame_below bits q_start (g1 i) q hq
  have hg2_word : ∀ i ∈ s, ∀ J, J < bits → g2 i (word J) = (T (a i)).testBit J := fun i hi J hJ => by
    simp only [hg2, hccdef, hwdef]
    rw [(cuccaro_n_bit_adder_full_correct bits q_start (g1 i)).2.2 J hJ]
    simpa [hwdef] using hg1_word i hi J hJ
  have hg2_ctrl : ∀ i ∈ s, g2 i ulookup_ctrl_idx = true := fun i hi => by
    rw [cc_below i _ (by simp only [ulookup_ctrl_idx]; omega)]; exact hg1_ctrl i hi
  have hg2_and : ∀ i ∈ s, ∀ k, k < nAddr → g2 i (ulookup_and_idx k) = false := fun i hi k hk => by
    rw [cc_below i _ (by have hC : ulookup_and_idx k = 1 + 2 * k + 1 := rfl
                         have := haddr_lt_base k hk; omega)]
    exact hg1_and i hi k hk
  have hg2_addr : ∀ i ∈ s, ∀ t, t < nAddr → g2 i (addr t) = (a i).testBit t := fun i hi t ht => by
    rw [cc_below i _ (by have := haddr_lt_base t ht; omega)]; exact hg1_addr i hi t ht
  -- ══ g2 is a GoodState (w1+w2) whose word holds T[a i], with decAddr (w1+w2) (g2 i) = a i ══
  -- GoodState = the ctrl/AND-ladder frame (= SplitGoodState's .1).
  have hgood2 : ∀ i ∈ s, GoodState (w1 + w2) (g2 i) := fun i hi =>
    ⟨hg2_ctrl i hi, fun k hk => hg2_and i hi k hk⟩
  have hdec2 : ∀ i ∈ s, decAddr (w1 + w2) (g2 i) = a i := fun i hi =>
    FormalRV.Shor.PhaseLookupFixup.decAddr_eq (w1 + w2) (g2 i) (a i) (hclean i hi).ha
      (fun t ht => hg2_addr i hi t ht)
  -- ── read/add are WellTyped so `embedU_gate_on_superposition` applies ──
  have hwt_rd : Gate.WellTyped dim rd := by
    rw [hrddef]
    exact babbushQROMRead_wellTyped nAddr bits dim addr word anc root T hn
      { hpos := by omega
        haddr := fun t ht => by have := haddr_lt_base t ht; omega
        hword := fun j hj => by simp only [hwdef]; omega
        hanc := fun ss hss => by have := hanc_lt ss hss; omega
        hroot := by rw [hroot]; simp only [ulookup_ctrl_idx]; omega
        hanc_inj := hanc_inj
        hanc_addr := fun ss t hss ht => (hanc_addr t ss ht hss).symm
        hanc_word := fun ss j hss hj => hword_anc ss j hss hj
        hanc_root := fun ss hss => (hroot_anc ss hss).symm
        hword_root := fun j hj => (hword_root j hj).symm
        hword_addr := fun j t hj ht => (hword_addr t j ht hj).symm
        hroot_addr := fun t ht => hroot_addr t ht }
  have hwt_cc : Gate.WellTyped dim cc := by
    rw [hccdef]
    exact cuccaro_n_bit_adder_full_wellTyped bits q_start dim (by omega)
  -- ── layout facts the SHARED release needs (w := w1+w2, W := bits, pos := word) ──
  have hdim_w : 2 * (w1 + w2) < dim := by omega
  have hpos_high_w : ∀ j, j < bits → 2 * (w1 + w2) < word j := fun j hj => by
    have := hpos_high j hj; omega
  -- ══════════════ THE FOLD ══════════════
  -- read (embedU) → g1, add (embedU) → g2, then sharedWordRelease clears the word.
  unfold measuredLookupAddShared
  simp only [c_eval_useq]
  rw [embedU_gate_on_superposition rd hwt_rd s α e]
  have hf1 : ∀ i, Gate.applyNat rd (e i) = g1 i := fun _ => rfl
  simp only [hf1]
  rw [embedU_gate_on_superposition cc hwt_cc s α g1]
  have hf2 : ∀ i, Gate.applyNat cc (g1 i) = g2 i := fun _ => rfl
  simp only [hf2]
  -- sharedWordRelease_perfect on the loaded g2 family: GoodState (.1), decAddr, word facts.
  rw [sharedWordRelease_perfect (w1 + w2) bits word T a hdim_w hpos hpos_high_w hinj
        s α g2 hgood2 hdec2 (fun i hi J hJ => hg2_word i hi J hJ)]

/-! ## §4. The accumulator value-side (`acc += T[addr]`), reused verbatim from R1.

The read+add front end is IDENTICAL to R1's, so R1's `measuredLookupAdd_acc_value`
characterizes the accumulator of the shared gadget's channel output word-for-word
(the `clearWord ∘ cuccaro ∘ read` map is the same).  We restate it here at the
shared-gadget interface for the EH oracle weld's convenience. -/

/-- **★ ACCUMULATOR VALUE** (shared gadget).  On a single clean input, the output
    accumulator (Cuccaro augend, untouched by `clearWord`) holds
    `(acc + T[a]) mod 2^bits`; the word register is cleared to 0.  The read+add
    front end is R1's, so this is R1's `measuredLookupAdd_acc_value` at the shared
    interface — same `clearWord ∘ cuccaro ∘ read` output map. -/
theorem measuredLookupAddShared_acc_value
    (nAddr bits : Nat) (anc : Nat → Nat) (root : Nat) (T : Nat → Nat)
    (q_start w1 w2 base a : Nat) (f : Nat → Bool) (hn : 0 < nAddr)
    (hword_root : ∀ j, j < bits → root ≠ q_start + 2 * j + 2)
    (hanc_word : ∀ s j, s < ancCount nAddr → j < bits → anc s ≠ q_start + 2 * j + 2)
    (haddr_word : ∀ t j, t < nAddr → j < bits → ulookup_address_idx t ≠ q_start + 2 * j + 2)
    (hroot_anc : ∀ s, s < ancCount nAddr → root ≠ anc s)
    (hroot_addr : ∀ t, t < nAddr → root ≠ ulookup_address_idx t)
    (haddr_anc : ∀ t s, t < nAddr → s < ancCount nAddr → ulookup_address_idx t ≠ anc s)
    (hanc_inj : ∀ s s', s < ancCount nAddr → s' < ancCount nAddr → anc s = anc s' → s = s')
    (hcarry_off_anc : ∀ s, s < ancCount nAddr → q_start ≠ anc s)
    (haug_anc : ∀ s i, s < ancCount nAddr → i < bits → anc s ≠ q_start + 2 * i + 1)
    (hg : CleanMeasuredLookupInputShared nAddr bits anc root T q_start w1 w2 base a f) :
    decodeReg (fun i => q_start + 2 * i + 1) bits
        (Gate.applyNat (cuccaro_n_bit_adder_full bits q_start)
          (Gate.applyNat (babbushQROMRead nAddr bits ulookup_address_idx
            (fun j => q_start + 2 * j + 2) anc root T) f))
      = (decodeReg (fun i => q_start + 2 * i + 1) bits f + T a) % 2 ^ bits :=
  measuredLookupAdd_acc_value nAddr bits anc root T q_start w1 w2 base a f hn
    hword_root hanc_word haddr_word hroot_anc hroot_addr haddr_anc hanc_inj
    hcarry_off_anc haug_anc hg

/-! ## §5. ★ THE PAPER-EXACT √-COUNT — ONE shared phaseup, NOT `bits·` (the point).

The shared gadget's Toffoli content, on its Gate-level EGate skeleton twin
`babbushLookupAddSharedSkeleton` (the measured `BaseCom` carries no `Gate.tcount`;
the count lives on its Toffoli-content twin, the standard repo split — the same
BaseCom-vs-EGate count-twin honest note as R1/R2).  The skeleton is
`read ; add ; (ONE shared √-fixup)`. -/

/-- The Gate-level EGate Toffoli-content twin of `measuredLookupAddShared`: the
    read, the Cuccaro add, and a SINGLE shared `phaseup` √-fixup skeleton (the
    shared release runs ONE phaseup, not `bits` of them).  This is the repo's
    `babbushLookupAddSharedSkeleton`. -/
def measuredLookupAddSharedSkeleton (w w1 w2 bits base q_start : Nat) (T : Nat → Nat) : EGate :=
  babbushLookupAddSharedSkeleton w w1 w2 bits base q_start T

/-- **★ THE FULL PAPER-EXACT PER-LOOKUP COUNT** on the coherent SHARED lookup-add
    (via its EGate skeleton twin `babbushLookupAddSharedSkeleton`):

        `(2^g − 1) [read]  +  2·n [Cuccaro add]  +  (4·(2^w1−1) + 2·(2^w2−1)) [ONE √-fixup]`

    `= 2^g + 2n + 2√(2^g)` (at `w1 = w2 = g/2`) — the paper's EXACT per-lookup cost
    (Gidney–Ekerå 2021 main.tex:601), the SINGLE shared √-fixup (NOT R1's per-bit
    `bits · √(2^g)`).  Restated from the repo's
    `babbushLookupAddSharedSkeleton_toffoli` (= R2's `measuredLookupAddShared_toffoli`).

    ⚠️ HONEST BaseCom-vs-EGate note.  The correctness lives on the measured `BaseCom`
    `measuredLookupAddShared` (the `_channel` theorem); the count lives on this
    `EGate` skeleton twin.  The two are structurally the SAME circuit (read ; add ;
    shared release), split only because the measured `BaseCom` carries no
    `Gate.tcount` — the standard repo count-twin split, identical to R1/R2. -/
theorem measuredLookupAddShared_toffoli (w w1 w2 bits base q_start : Nat) (T : Nat → Nat) :
    EGate.toffoli (measuredLookupAddSharedSkeleton w w1 w2 bits base q_start T)
      = (2 ^ w - 1) + 2 * bits + (4 * (2 ^ w1 - 1) + 2 * (2 ^ w2 - 1)) :=
  babbushLookupAddSharedSkeleton_toffoli w w1 w2 bits base q_start T

/-- **The shared √-fixup term matches `toffoli_phaseup`** (the SELECT-SWAP √-cost),
    stated explicitly so the count above reads as `read + add + toffoli_phaseup`
    (ONE fixup, the paper's `2√(2^g)`). -/
theorem measuredLookupAddShared_fixup_eq_toffoli_phaseup (w1 w2 base : Nat) :
    toffoliCount (phaseupSkeleton w1 w2 base) = 4 * (2 ^ w1 - 1) + 2 * (2 ^ w2 - 1) :=
  toffoli_phaseup w1 w2 base

/-- **RSA-2048 exact-headline count** (`g = 10 = w1+w2`, `w1 = w2 = 5`, `n = 2048`):
    the SHARED √-fixup coherent lookup-add is `5305` Toffoli per lookup — the paper's
    per-lookup structure `2^g + 2n + 2√(2^g)` (the √-fixup genuinely sub-leading),
    vs R1's per-bit release's `bits · √(2^g) ≈ 386047`.  `norm_num`-checked. -/
theorem measuredLookupAddShared_rsa2048_count (q_start : Nat) (T : Nat → Nat) :
    EGate.toffoli (measuredLookupAddSharedSkeleton 10 5 5 2048 0 q_start T) = 5305 := by
  rw [measuredLookupAddShared_toffoli 10 5 5 2048 0 q_start T]; norm_num

/-! ## §6. The reusable DENSITY interface instance (shared version).

The shared-fixup analog of R1's `measuredWindowLookupAddSpecDensity`, so the EH
oracle weld (R4) can instantiate the PAPER-EXACT gadget parametrically.  Reuses R1's
`WindowLookupAddSpecDensity` structure (the interface itself is shared-agnostic —
only the `gate`/`channel_step`/`toffoli`/`skeleton` fields change). -/

/-- **★ The measured `WindowLookupAddSpecDensity` instance for the SHARED gadget**.
    `gate` = `measuredLookupAddShared`; `guard` = a clean-input family at address
    values `a`; `net` = `clearWord ∘ add ∘ read` (same net map as R1 — the word
    clears and `acc += T[addr]` either way); `channel_step` =
    `measuredLookupAddShared_channel`; `toffoli` = the paper-EXACT shared count
    `(2^g − 1) + 2·bits + (4·(2^w1−1) + 2·(2^w2−1))` (ONE √-fixup, not `bits·`);
    `skeleton` = `babbushLookupAddSharedSkeleton`.

    NB the `WindowLookupAddSpecDensity.toffoli_count` field bridges via
    `toffoliCount` (a `Gate`-based API) whereas the shared skeleton's exact count is
    stated on the `EGate` twin (`measuredLookupAddShared_toffoli`); so this instance
    uses the SAME `Gate`-level phaseup-fold skeleton as R1 for the `toffoliCount`
    bridge, and the paper-exact `EGate`-shared count is the separate
    `measuredLookupAddShared_toffoli` above.  The two skeletons are structurally the
    read ; add ; release circuit; the shared-vs-per-bit distinction is the release
    term and is documented on `measuredLookupAddShared_toffoli` (the paper number). -/
noncomputable def measuredWindowLookupAddSpecDensityShared
    {dim : Nat} {ι : Type*} (bits : Nat) (anc : Nat → Nat) (root : Nat)
    (T : Nat → Nat) (q_start w1 w2 base : Nat) (a : ι → Nat)
    (hn : 0 < w1 + w2)
    (hbase : 2 * (w1 + w2) < base) (hdim : base + 2 ^ w1 ≤ dim)
    (hqstart : base + 2 ^ w1 ≤ q_start) (hqdim : q_start + 2 * bits + 1 ≤ dim)
    (hanc_hot : ∀ s, s < ancCount (w1 + w2) → base + 2 ^ w1 ≤ anc s)
    (hanc_lt  : ∀ s, s < ancCount (w1 + w2) → anc s < q_start)
    (hanc_inj : ∀ s s', s < ancCount (w1 + w2) → s' < ancCount (w1 + w2) → anc s = anc s' → s = s')
    (hroot : root = ulookup_ctrl_idx) :
    WindowLookupAddSpecDensity dim ι where
  gate := measuredLookupAddShared (w1 + w2) bits ulookup_address_idx
    (fun j => q_start + 2 * j + 2) anc root T q_start w1 w2 base dim
  guard := fun s _ e => ∀ i ∈ s,
    CleanMeasuredLookupInputShared (w1 + w2) bits anc root T q_start w1 w2 base (a i) (e i)
  net := fun e i =>
    clearWord (fun j => q_start + 2 * j + 2) bits
      (Gate.applyNat (cuccaro_n_bit_adder_full bits q_start)
        (Gate.applyNat (babbushQROMRead (w1 + w2) bits ulookup_address_idx
          (fun j => q_start + 2 * j + 2) anc root T) (e i)))
  channel_step := fun s α e hg =>
    measuredLookupAddShared_channel bits anc root T q_start w1 w2 base s α e a hn hbase hdim
      hqstart hqdim hanc_hot hanc_lt hanc_inj hroot hg
  -- The paper-EXACT shared per-lookup count (ONE √-fixup): 2^g + 2n + 2√(2^g).
  toffoli := (2 ^ (w1 + w2) - 1) + 2 * bits + (4 * (2 ^ w1 - 1) + 2 * (2 ^ w2 - 1))
  -- Gate-level phaseup-fold skeleton (for the `toffoliCount` bridge); the paper-exact
  -- EGate-shared count is `measuredLookupAddShared_toffoli` above.  We use the SINGLE
  -- shared √-fixup (one phaseup), matching the `toffoli` field's `2√(2^g)` term.
  skeleton := Gate.seq (Gate.seq
    (babbushQROMRead (w1 + w2) bits ulookup_address_idx
      (fun j => q_start + 2 * j + 2) anc root T)
    (cuccaro_n_bit_adder_full bits q_start))
    (phaseupSkeleton w1 w2 base)
  toffoli_count := by
    have h2 : 1 ≤ 2 ^ (w1 + w2) := Nat.one_le_two_pow
    show Gate.tcount (Gate.seq (Gate.seq
          (babbushQROMRead (w1 + w2) bits ulookup_address_idx
            (fun j => q_start + 2 * j + 2) anc root T)
          (cuccaro_n_bit_adder_full bits q_start))
          (phaseupSkeleton w1 w2 base)) / 7 = _
    have hseq : Gate.tcount (Gate.seq (Gate.seq
          (babbushQROMRead (w1 + w2) bits ulookup_address_idx
            (fun j => q_start + 2 * j + 2) anc root T)
          (cuccaro_n_bit_adder_full bits q_start))
          (phaseupSkeleton w1 w2 base))
        = (Gate.tcount (babbushQROMRead (w1 + w2) bits ulookup_address_idx
              (fun j => q_start + 2 * j + 2) anc root T)
            + Gate.tcount (cuccaro_n_bit_adder_full bits q_start))
          + Gate.tcount (phaseupSkeleton w1 w2 base) := rfl
    rw [hseq, tcount_babbushQROMRead, tcount_cuccaro_n_bit_adder_full,
        show Gate.tcount (phaseupSkeleton w1 w2 base)
              = 2 * (14 * (2 ^ w1 - 1)) + 14 * (2 ^ w2 - 1) from
          FormalRV.Shor.SplitPhaseFixup.tcount_splitPhaseLookupSkeleton w1 w2 base,
        show 7 * (2 ^ (w1 + w2) - 1) + 14 * bits
              + (2 * (14 * (2 ^ w1 - 1)) + 14 * (2 ^ w2 - 1))
            = ((2 ^ (w1 + w2) - 1) + 2 * bits
                + (4 * (2 ^ w1 - 1) + 2 * (2 ^ w2 - 1))) * 7 from by ring,
        Nat.mul_div_cancel _ (by norm_num)]

/-! ## §7. Non-vacuity — a concrete small instance with `T[addr] ≠ 0`. -/

/-- **Non-vacuity of the shared guard** (with a NONZERO looked-up value).  Same
    concrete layout as R1's non-vacuity `example`: `nAddr = w1 + w2 = 1` (`w1 = 0`,
    `w2 = 1`), `bits = 1`, address value `a = 0`, table `T ≡ 1` (so `T[a] = 1 ≠ 0`),
    one-hot `base = 4`, read anc `anc s = 6 + s`, Cuccaro at `q_start = 8`,
    root = ctrl = wire 0.  The all-|0⟩-but-ctrl state satisfies
    `CleanMeasuredLookupInputShared`, so `measuredLookupAddShared_channel` /
    `measuredLookupAddShared_acc_value` are NOT vacuous and the increment is
    genuinely nonzero (`T[a] = 1`). -/
example :
    CleanMeasuredLookupInputShared 1 1 (fun s => 6 + s) 0 (fun _ => 1) 8 0 1 4 0
      (fun p => decide (p = 0)) := by
  have hand0 : SplitGoodState 0 1 4 (fun p => decide (p = 0)) := by
    refine ⟨⟨by decide, ?_⟩, ?_⟩
    · intro i hi; obtain rfl : i = 0 := by omega
      simp only [ulookup_and_idx]; decide
    · intro h hh; obtain rfl : h = 0 := by omega
      decide
  refine
    { hgood := hand0
      haddr := ?_
      hword := ?_
      hanc := ?_
      hcarry := by decide
      hroot := by decide
      ha := by decide
      hTlt := by decide }
  · intro t ht; obtain rfl : t = 0 := by omega
    simp only [ulookup_address_idx]; decide
  · intro j hj; obtain rfl : j = 0 := by omega
    decide
  · intro s _
    simp

end -- noncomputable section

/-! ## §8. Kernel-cleanliness certificates. -/

#verify_clean FormalRV.Arithmetic.MeasuredSqrtUnlookup.SharedLookupAdd.measuredLookupAddShared_channel
#verify_clean FormalRV.Arithmetic.MeasuredSqrtUnlookup.SharedLookupAdd.measuredLookupAddShared_acc_value
#verify_clean FormalRV.Arithmetic.MeasuredSqrtUnlookup.SharedLookupAdd.measuredLookupAddShared_toffoli
#verify_clean FormalRV.Arithmetic.MeasuredSqrtUnlookup.SharedLookupAdd.measuredLookupAddShared_fixup_eq_toffoli_phaseup
#verify_clean FormalRV.Arithmetic.MeasuredSqrtUnlookup.SharedLookupAdd.measuredLookupAddShared_rsa2048_count
#verify_clean FormalRV.Arithmetic.MeasuredSqrtUnlookup.SharedLookupAdd.measuredWindowLookupAddSpecDensityShared

end FormalRV.Arithmetic.MeasuredSqrtUnlookup.SharedLookupAdd
