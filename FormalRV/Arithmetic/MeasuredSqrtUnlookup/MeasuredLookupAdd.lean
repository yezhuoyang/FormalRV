/-
  FormalRV.Arithmetic.MeasuredSqrtUnlookup.MeasuredLookupAdd
  ────────────────────────────────────────────────────────────
  ★ THE PAPER-FAITHFUL MEASURED LOOKUP-ADD GADGET (a reusable, GENERIC arithmetic
  gadget — NOT EH-specific).

  Gidney–Ekerå 2019/2021 (arXiv:1905.09749, main.tex:591–597, 712, 769–794) build
  a per-window "lookup-add" out of three pieces:

      (1)  Babbush QROM READ      : word := T[addr]                 (2^g − 1 Toffoli)
      (2)  Cuccaro ADD            : acc  += word                    (2·bits Toffoli)
      (3)  MEASUREMENT-BASED √-UNLOOKUP (Berry et al. arXiv:1902.02134 App. C):
              X-measure the word register (measure away the `bits` word qubits),
              then a classically-controlled PHASE FIXUP keyed on ~√(2^g) address
              bits (a SELECT-SWAP phase lookup, the repo's `phaseup`), and release
              the word register as |0…0⟩.
           Net: word → |0…0⟩, acc = acc + T[addr], the address SUPERPOSITION
           PRESERVED (coherent — NOT a Z-basis / `mzList` collapse).

  This gadget is the COMPOSITION of already-verified pieces — no new circuit
  semantics is re-derived here:

    * READ  : `FormalRV.BQAlgo.BabbushQROM.babbushQROMRead`
              (word-action `babbushQROMRead_word_action` : `word J ^= (T a).bit J`);
    * ADD   : `FormalRV.BQAlgo.cuccaro_n_bit_adder_full`
              (`cuccaro_n_bit_adder_full_correct`: augend ← augend+addend, addend
              PRESERVED, carry restored);
    * √-FIX : `FormalRV.Arithmetic.Phaseup.measWordUncompute_phaseup`
              (the density-channel PERFECT word clear on the `SplitGoodState`
              family, at the √-cost — coefficients + coherences intact).

  Because the read+add are pure reversible `Gate`s and the √-unlookup is a measured
  `BaseCom` (it contains X-basis measurements), the composed gadget is a
  `BaseCom dim` and its net behaviour is a DENSITY CHANNEL (`c_eval`).

  ## Deliverables (all `#verify_clean`; parametric in `nAddr`, `bits`, `T`)

    * `measuredLookupAdd`         — the composed `BaseCom` gadget;
    * `measuredLookupAdd_channel` — ★ the NET density channel: on a clean-input
      superposition, `c_eval (measuredLookupAdd …) ρ` = the same superposition with
      the WORD register CLEARED (`clearWord`), coefficients + coherences intact;
    * `measuredLookupAdd_acc_value` — the accumulator gains `T[addr]` (value-side);
    * `measuredLookupAddSkeleton_toffoliCount` — the honest Toffoli count
      `(2^nAddr − 1) + 2·bits + bits · toffoli_phaseup w1 w2 base`;
    * a non-vacuity `example`;
    * `WindowLookupAddSpecDensity` — the density analog of G1's `WindowLookupAddSpec`.

  ## Wire alignment (why the address wires are `ulookup_address_idx`)

  The √-unlookup's phase fixup re-derives `T[addr]` from the ADDRESS register via
  the phaseup decoder `decAddr`, which reads the address wires at
  `ulookup_address_idx i = 1 + 2·i` (and the ctrl at `ulookup_ctrl_idx = 0`, the
  AND-ladder at `ulookup_and_idx i`, the one-hot ancillas at `base + h`).  So the
  read is instantiated with its address map = `ulookup_address_idx` and its `root`
  control = `ulookup_ctrl_idx` (the single control wire, held `true`); the word /
  Cuccaro-addend register sits ABOVE the one-hot block, exactly the frame
  `measWordUncompute_phaseup` demands.  This is the SAME wire alignment the
  existing `Shor.MeasuredBabbushLookupAddChannel` uses.

  Kernel-clean: no `sorry`/`admit`/`native_decide`/new axiom.
-/
import FormalRV.Arithmetic.Phaseup.PhaseupCorrectness
import FormalRV.Arithmetic.Phaseup.PhaseupResource
import FormalRV.Arithmetic.BabbushQROM.BabbushQROMCorrect
import FormalRV.Arithmetic.BabbushQROM.BabbushQROMResource
import FormalRV.Arithmetic.Cuccaro.CuccaroAdderCorrectness
import FormalRV.Arithmetic.Cuccaro.CuccaroAdderDef
import FormalRV.Arithmetic.Adder.Cuccaro
import FormalRV.Arithmetic.BabbushQROM.BabbushLookupAddValue
import FormalRV.Shor.MeasuredLookupUncompute
import FormalRV.Shor.MeasuredCoherentUncompute
import FormalRV.Verifier.ProofGate

namespace FormalRV.Arithmetic.MeasuredSqrtUnlookup

open FormalRV.Framework
open FormalRV.Framework.Gate
open FormalRV.Framework.BaseCom
open FormalRV.BQAlgo
open FormalRV.BQAlgo.BabbushQROM
open FormalRV.Shor.WindowedCircuit (toffoliCount)
open FormalRV.Arithmetic.Phaseup
open FormalRV.Shor.MeasuredLookupUncompute
open FormalRV.Shor.MeasuredCoherentUncompute (embedU_gate_on_superposition)
open FormalRV.Shor.PhaseLookupFixup (decAddr GoodState)
open FormalRV.Shor.SplitPhaseFixup (SplitGoodState)
open Matrix

noncomputable section

/-! ## §1. The composed gadget. -/

/-- **★ THE MEASURED LOOKUP-ADD gadget** (a `BaseCom dim`).

    `measuredLookupAdd nAddr bits addr word anc root T q_start w1 w2 base` runs, in
    order:

      1. the Babbush QROM read `babbushQROMRead` (writes `T[addr]` into `word`);
      2. the Cuccaro adder `cuccaro_n_bit_adder_full bits q_start`
         (`acc += word`, `word` preserved as the addend);
      3. Gidney's measurement-based √-unlookup `measWordUncompute` with the per-bit
         SELECT-SWAP `phaseup` fixup (X-measures + clears the word register,
         coherence-preserving — NOT a Z-basis collapse).

    The read and adder are pure `Gate`s, embedded via `Gate.toUCom`; the unlookup
    is the measured `BaseCom`.  So the whole object is a `BaseCom`. -/
def measuredLookupAdd (nAddr bits : Nat) (addr word anc : Nat → Nat) (root : Nat)
    (T : Nat → Nat) (q_start w1 w2 base : Nat) (dim : Nat) : BaseCom dim :=
  Com.useq (Com.useq
    (Com.embedU (Gate.toUCom dim (babbushQROMRead nAddr bits addr word anc root T)))
    (Com.embedU (Gate.toUCom dim (cuccaro_n_bit_adder_full bits q_start))))
    (measWordUncompute dim word
      (fun j => phaseup dim (fun v => (T v).testBit j) w1 w2 base) bits)

/-! ## §2. The clean-input guard.

The composed gadget acts as the coherent lookup-add on a clean-input domain.  The
guard bundles: the phaseup-frame `SplitGoodState` (ctrl set at wire 0, AND-ladder
clean, one-hot ancillas clean), the clean word / addend register, the clean tree
select ancillas + clean Cuccaro carry, the root control held (= the ctrl at
wire 0), the address value in range, and `T[addr]` fitting the accumulator. -/

/-- **The clean-input family** for the measured lookup-add with word register at
    the Cuccaro addend `word j = q_start + 2j + 2` and address wires at
    `ulookup_address_idx`.  `a` names the address value the state holds. -/
structure CleanMeasuredLookupInput (nAddr bits : Nat) (anc : Nat → Nat) (root : Nat)
    (T : Nat → Nat) (q_start w1 w2 base : Nat) (a : Nat) (f : Nat → Bool) : Prop where
  /-- the phaseup one-hot / AND-ladder / ctrl frame is clean+set (`SplitGoodState`). -/
  hgood     : SplitGoodState w1 w2 base f
  /-- the address register at `ulookup_address_idx` holds the bits of `a`. -/
  haddr     : ∀ t, t < nAddr → f (ulookup_address_idx t) = a.testBit t
  /-- the word / Cuccaro-addend register is clean. -/
  hword     : ∀ j, j < bits → f (q_start + 2 * j + 2) = false
  /-- the tree select ancillas are clean. -/
  hanc      : ∀ s, s < ancCount nAddr → f (anc s) = false
  /-- the Cuccaro carry-in is clean. -/
  hcarry    : f q_start = false
  /-- the root control (= the ctrl wire) is held `true`. -/
  hroot     : f root = true
  /-- the address value is in range. -/
  ha        : a < 2 ^ nAddr
  /-- the looked-up word fits the accumulator width. -/
  hTlt      : T a < 2 ^ bits

/-! ## §3. Read + add preserve the phaseup frame and load the word register.

The read+add are pure `Gate`s.  On a `CleanMeasuredLookupInput` state the
composition `g2 = cuccaro (read f)` (with the word register at the Cuccaro addend
`q_start + 2j + 2` and address wires at `ulookup_address_idx`) is a
`SplitGoodState`-family state whose word bits hold `T[a]` — exactly the
precondition `measWordUncompute_phaseup` consumes.

We require the phaseup frame (ctrl 0, AND-ladder, one-hot block) and the read's
ancilla/address wires to all sit BELOW the Cuccaro block `[q_start, q_start+2·bits]`,
and the read's ancillas to be disjoint from the frame — the natural layout
`[ctrl 0 · addr · AND-ladder] < [read anc] < [one-hot] < q_start < [carry · acc · word]`. -/

/-- **Read frame** (a thin corollary of `qromTree_frame`): the read preserves any
    wire `p` that is neither a word wire nor a tree ancilla. -/
theorem babbushQROMRead_frame_off (nAddr bits : Nat) (addr word anc : Nat → Nat)
    (root : Nat) (T : Nat → Nat) (f : Nat → Bool) (p : Nat)
    (hword : ∀ j, j < bits → p ≠ word j)
    (hanc : ∀ s, s < ancCount nAddr → p ≠ anc s) :
    Gate.applyNat (babbushQROMRead nAddr bits addr word anc root T) f p = f p := by
  show Gate.applyNat (qromTree addr word anc bits T nAddr (nAddr - 1) 0 root 0) f p = f p
  exact qromTree_frame addr word anc bits T f p hword nAddr (nAddr - 1) 0 root 0
    (fun s _ hs2 => hanc s (by simpa using hs2))

end -- noncomputable section

/-! ## §4. The honest Toffoli count.

The composed gadget's Toffoli content, on the Gate-level SKELETON twin (the
measured `BaseCom` carries no `Gate.tcount`; the count lives on its
Toffoli-content twin, as elsewhere in the repo).  The skeleton is
`read ; add ; (bits copies of the phaseup √-fixup skeleton)`. -/

/-- The Gate-level Toffoli-content twin of `measuredLookupAdd`: the read, the
    Cuccaro add, and `bits` copies of the per-bit `phaseup` √-fixup skeleton
    (`measWordUncompute` runs ONE phaseup fixup PER word bit). -/
def measuredLookupAddSkeleton (nAddr bits : Nat) (addr word anc : Nat → Nat)
    (root : Nat) (T : Nat → Nat) (q_start w1 w2 base : Nat) : Gate :=
  Gate.seq (Gate.seq
    (babbushQROMRead nAddr bits addr word anc root T)
    (cuccaro_n_bit_adder_full bits q_start))
    ((List.range bits).foldl
      (fun g _ => Gate.seq g (phaseupSkeleton w1 w2 base)) Gate.I)

/-- `tcount` of a left-fold of a constant-`tcount` step: `n · c`. -/
theorem tcount_gate_foldl_const (step : Gate) (n : Nat) :
    Gate.tcount ((List.range n).foldl (fun g _ => Gate.seq g step) Gate.I)
      = n * Gate.tcount step := by
  induction n with
  | zero => simp [Gate.tcount]
  | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      show Gate.tcount ((List.range k).foldl (fun g _ => Gate.seq g step) Gate.I)
            + Gate.tcount step = _
      rw [ih]; ring

/-- **The per-bit √-fixup block's Toffoli count**: `bits` copies of the phaseup
    SELECT-SWAP √-fixup skeleton, `bits · (4·(2^w1 − 1) + 2·(2^w2 − 1))`.  Reuses
    `toffoli_phaseup`. -/
theorem releaseBlock_toffoliCount (bits w1 w2 base : Nat) :
    toffoliCount ((List.range bits).foldl
        (fun g _ => Gate.seq g (phaseupSkeleton w1 w2 base)) Gate.I)
      = bits * (4 * (2 ^ w1 - 1) + 2 * (2 ^ w2 - 1)) := by
  show Gate.tcount ((List.range bits).foldl
        (fun g _ => Gate.seq g (phaseupSkeleton w1 w2 base)) Gate.I) / 7 = _
  rw [tcount_gate_foldl_const]
  show bits * Gate.tcount (FormalRV.Shor.SplitPhaseFixup.splitPhaseLookupSkeleton w1 w2 base) / 7 = _
  rw [FormalRV.Shor.SplitPhaseFixup.tcount_splitPhaseLookupSkeleton]
  show bits * (2 * (14 * (2 ^ w1 - 1)) + 14 * (2 ^ w2 - 1)) / 7 = _
  rw [show 2 * (14 * (2 ^ w1 - 1)) + 14 * (2 ^ w2 - 1)
        = (4 * (2 ^ w1 - 1) + 2 * (2 ^ w2 - 1)) * 7 from by ring,
      ← Nat.mul_assoc, Nat.mul_div_cancel _ (by norm_num)]

/-- **★ THE FULL FAITHFUL TOFFOLI COUNT** of the measured lookup-add, on its
    Gate-level Toffoli-content twin:

        `(2^nAddr − 1) [read]  +  2·bits [Cuccaro add]  +  bits · toffoli_phaseup`.

    The read term is `babbushQROMRead_toffoliCount = 2^nAddr − 1`; the add term is
    `tcount_cuccaro_n_bit_adder_full = 14·bits ⇒ toffoli 2·bits`; the √-fixup term
    is `bits` copies of `toffoli_phaseup w1 w2 base = 4·(2^w1 − 1) + 2·(2^w2 − 1)`
    (`measWordUncompute` runs one fixup per word bit).

    ⚠️ HONEST NOTE — paper vs object.  Gidney–Ekerå charge a SINGLE shared √-fixup
    `2·√(2^g)` per lookup-add (one phase lookup on `F(v) = m·T[v]`), i.e. the paper
    per-lookup cost is `2^g + 2·bits + 2·√(2^g)` (main.tex:601, with `toffoli_phaseup
    = 4·(2^w1 − 1) + 2·(2^w2 − 1) = Θ(√(2^g))` the repo's concrete SELECT-SWAP
    realization of the `2√(2^g)` term).  The repo's `measWordUncompute` object clears
    the word register ONE X-basis-measured bit at a time, so it literally applies
    `bits` fixups; hence the `bits ·` factor here is FAITHFUL TO THE REPO OBJECT and
    is an honest over-count of the paper's shared-fixup construction (the release
    term is `Θ(bits·√(2^g))` here vs `Θ(√(2^g))` in the paper — the same modeling gap
    documented in `Shor.MeasuredBabbushLookupAddChannel`). -/
theorem measuredLookupAddSkeleton_toffoliCount (nAddr bits : Nat)
    (addr word anc : Nat → Nat) (root : Nat) (T : Nat → Nat) (q_start w1 w2 base : Nat) :
    toffoliCount (measuredLookupAddSkeleton nAddr bits addr word anc root T q_start w1 w2 base)
      = (2 ^ nAddr - 1) + 2 * bits + bits * (4 * (2 ^ w1 - 1) + 2 * (2 ^ w2 - 1)) := by
  have h2 : 1 ≤ 2 ^ nAddr := Nat.one_le_two_pow
  show Gate.tcount (Gate.seq (Gate.seq
        (babbushQROMRead nAddr bits addr word anc root T)
        (cuccaro_n_bit_adder_full bits q_start))
        ((List.range bits).foldl
          (fun g _ => Gate.seq g (phaseupSkeleton w1 w2 base)) Gate.I)) / 7 = _
  have hseq : Gate.tcount (Gate.seq (Gate.seq
        (babbushQROMRead nAddr bits addr word anc root T)
        (cuccaro_n_bit_adder_full bits q_start))
        ((List.range bits).foldl
          (fun g _ => Gate.seq g (phaseupSkeleton w1 w2 base)) Gate.I))
      = (Gate.tcount (babbushQROMRead nAddr bits addr word anc root T)
          + Gate.tcount (cuccaro_n_bit_adder_full bits q_start))
        + Gate.tcount ((List.range bits).foldl
            (fun g _ => Gate.seq g (phaseupSkeleton w1 w2 base)) Gate.I) := rfl
  rw [hseq, tcount_babbushQROMRead, tcount_cuccaro_n_bit_adder_full,
      tcount_gate_foldl_const,
      show Gate.tcount (phaseupSkeleton w1 w2 base)
            = 2 * (14 * (2 ^ w1 - 1)) + 14 * (2 ^ w2 - 1) from
        FormalRV.Shor.SplitPhaseFixup.tcount_splitPhaseLookupSkeleton w1 w2 base,
      show 7 * (2 ^ nAddr - 1) + 14 * bits
            + bits * (2 * (14 * (2 ^ w1 - 1)) + 14 * (2 ^ w2 - 1))
          = ((2 ^ nAddr - 1) + 2 * bits
              + bits * (4 * (2 ^ w1 - 1) + 2 * (2 ^ w2 - 1))) * 7 from by ring,
      Nat.mul_div_cancel _ (by norm_num)]

/-- **The √-fixup term matches `toffoli_phaseup`** (the SELECT-SWAP √-cost), stated
    explicitly so the count above reads as `read + add + bits·toffoli_phaseup`. -/
theorem measuredLookupAdd_fixup_eq_toffoli_phaseup (w1 w2 base : Nat) :
    toffoliCount (phaseupSkeleton w1 w2 base) = 4 * (2 ^ w1 - 1) + 2 * (2 ^ w2 - 1) :=
  toffoli_phaseup w1 w2 base

/-! ## §5. ★ THE NET DENSITY CHANNEL.

On a clean-input superposition the measured lookup-add acts as the coherent
lookup-add: the read+add (pure, unitary) push through to a `SplitGoodState`-family
state whose word register holds `T[a]`; then `measWordUncompute_phaseup` (the
density-channel √-fixup) CLEARS the word register — coefficients and ALL coherences
`|gᵢ⟩⟨gⱼ|` intact.  The output is the same superposition with the word register
cleared (`clearWord`) — a genuine COHERENT / density statement, NOT a value-only
`mzList` collapse. -/

noncomputable section

/-- **★ THE MEASURED LOOKUP-ADD NET DENSITY CHANNEL ★.**

    Word register at the Cuccaro addend `word j = q_start + 2·j + 2`, address wires
    at `ulookup_address_idx`.  On a superposition `∑ᵢ αᵢ|eᵢ⟩` of clean inputs
    (`CleanMeasuredLookupInput` at address value `a i`), the measured lookup-add
    gadget acts as:

        `c_eval (measuredLookupAdd …) (ψψᴴ) = ψ'ψ'ᴴ`,

    where `ψ = ∑ᵢ αᵢ|eᵢ⟩` and `ψ' = ∑ᵢ αᵢ|clearWord word bits (cuccaro(read eᵢ))⟩` —
    the read loaded `T[a i]` into the word register, the Cuccaro adder accumulated
    it (`acc += T[a i]`, addend preserved), and the √-unlookup released the word
    register as `|0…0⟩`, coefficients `αᵢ` and all coherences intact.

    The layout hypotheses place the phaseup frame (ctrl 0, AND-ladder, one-hot block)
    and the read's ancilla/address wires all BELOW the Cuccaro block; the word/addend
    block sits ABOVE the one-hot block (the frame `measWordUncompute_phaseup` needs). -/
theorem measuredLookupAdd_channel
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
        CleanMeasuredLookupInput (w1 + w2) bits anc root T q_start w1 w2 base (a i) (e i)) :
    c_eval (measuredLookupAdd (w1 + w2) bits ulookup_address_idx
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
  -- ── word position facts (for measWordUncompute_phaseup) ──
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
  -- ── read's anc/addr/root pairwise disjointness (all below `q_start`, addr below `base`) ──
  have hanc_addr : ∀ t s, t < nAddr → s < ancCount nAddr → addr t ≠ anc s := fun t s ht hs => by
    have := hanc_hot s hs; rw [haddr_pos t ht]
    have hbp : 0 < 2 ^ w1 := Nat.two_pow_pos w1; omega
  have hroot_anc : ∀ s, s < ancCount nAddr → root ≠ anc s := fun s hs => by
    have := hanc_hot s hs; rw [hroot]; simp only [ulookup_ctrl_idx]
    have hbp : 0 < 2 ^ w1 := Nat.two_pow_pos w1; omega
  have hroot_addr : ∀ t, t < nAddr → root ≠ addr t := fun t ht => by
    rw [hroot, haddr_pos t ht]; simp only [ulookup_ctrl_idx]; omega
  -- ══════════════ g1 (read) register facts ══════════════
  -- The read writes `T[a i]` into the (clean) word register, and frames everything
  -- that is neither a word wire nor a tree ancilla (ctrl 0, AND-ladder, one-hot, address).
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
  -- read frames any wire off word ∪ anc.
  have hg1_frame : ∀ i, ∀ p, (∀ j, j < bits → p ≠ word j) →
      (∀ ss, ss < ancCount nAddr → p ≠ anc ss) → g1 i p = e i p := fun i p hw ha => by
    simp only [hg1, hrddef]
    exact babbushQROMRead_frame_off nAddr bits addr word anc root T (e i) p hw ha
  -- read preserves ctrl (wire 0)/AND-ladder/one-hot/address (all off word ∪ anc).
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
  have hg1_hot : ∀ i ∈ s, ∀ h, h < 2 ^ w1 → g1 i (base + h) = false := fun i hi h hh => by
    rw [hg1_frame i _ (fun j _ => by simp only [hwdef]; omega)
          (fun ss hss => by have := hanc_hot ss hss; omega)]
    exact (hclean i hi).hgood.2 h hh
  have hg1_addr : ∀ i ∈ s, ∀ t, t < nAddr → g1 i (addr t) = (a i).testBit t := fun i hi t ht => by
    rw [hg1_frame i _ (fun j hj => hword_addr t j ht hj)
          (fun ss hss => (hanc_addr t ss ht hss))]
    exact (hclean i hi).haddr t ht
  -- ══════════════ g2 (add) register facts ══════════════
  -- The Cuccaro block is [q_start, q_start+2·bits]; ctrl 0 / AND-ladder / one-hot / address are
  -- all BELOW q_start, so `frame_below` preserves them; the addend register (= word) is RESTORED.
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
  have hg2_hot : ∀ i ∈ s, ∀ h, h < 2 ^ w1 → g2 i (base + h) = false := fun i hi h hh => by
    rw [cc_below i _ (by omega)]; exact hg1_hot i hi h hh
  have hg2_addr : ∀ i ∈ s, ∀ t, t < nAddr → g2 i (addr t) = (a i).testBit t := fun i hi t ht => by
    rw [cc_below i _ (by have := haddr_lt_base t ht; omega)]; exact hg1_addr i hi t ht
  -- ══ g2 is a SplitGoodState whose word holds T[a i], with decAddr nAddr (g2 i) = a i ══
  have hgood2 : ∀ i ∈ s, SplitGoodState w1 w2 base (g2 i) := fun i hi =>
    ⟨⟨hg2_ctrl i hi, fun k hk => hg2_and i hi k hk⟩, fun h hh => hg2_hot i hi h hh⟩
  have hdec2 : ∀ i ∈ s, decAddr (w1 + w2) (g2 i) = a i := fun i hi =>
    FormalRV.Shor.PhaseLookupFixup.decAddr_eq (w1 + w2) (g2 i) (a i) (hclean i hi).ha
      (fun t ht => hg2_addr i hi t ht)
  have hword2 : ∀ i ∈ s, ∀ J, J < bits →
      g2 i (word J) = (T (decAddr (w1 + w2) (g2 i))).testBit J := fun i hi J hJ => by
    rw [hdec2 i hi]; exact hg2_word i hi J hJ
  -- ══════════════ THE FOLD ══════════════
  -- read (embedU) → g1, add (embedU) → g2, then measWordUncompute_phaseup clears the word.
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
  -- unfold and push the two unitary blocks through, then apply the √-fixup channel.
  unfold measuredLookupAdd
  simp only [c_eval_useq]
  rw [embedU_gate_on_superposition rd hwt_rd s α e]
  have hf1 : ∀ i, Gate.applyNat rd (e i) = g1 i := fun _ => rfl
  simp only [hf1]
  rw [embedU_gate_on_superposition cc hwt_cc s α g1]
  have hf2 : ∀ i, Gate.applyNat cc (g1 i) = g2 i := fun _ => rfl
  simp only [hf2]
  -- measWordUncompute_phaseup on the loaded g2 family.
  rw [measWordUncompute_phaseup w1 w2 base bits word T hbase hdim hpos hpos_high hinj s α g2
        hgood2 hword2]

/-! ## §6. The accumulator value-side characterization (`acc += T[addr]`).

The channel output is `clearWord word bits (cuccaro (read eᵢ))`.  Its accumulator
register (the Cuccaro augend `q_start + 2·i + 1`, untouched by `clearWord` which
only clears the word/addend register) decodes to `(acc + T[a]) mod 2^bits` — the
value-side of `acc += T[addr]`.  This is the shape the EH window step consumes. -/

/-- **★ ACCUMULATOR VALUE**: on a single clean input, the measured lookup-add's
    output accumulator (Cuccaro augend) holds `(acc + T[a]) mod 2^bits`, and the
    word register is cleared to 0.  Reuses `cuccaroAdder.sumCorrect` (the add) and
    `babbushQROMRead_addend_decode` (the read loads `T[a]` into the addend). -/
theorem measuredLookupAdd_acc_value
    (nAddr bits : Nat) (anc : Nat → Nat) (root : Nat) (T : Nat → Nat)
    (q_start w1 w2 base a : Nat) (f : Nat → Bool) (hn : 0 < nAddr)
    -- read layout disjointness (all consequences of the wire layout):
    (hword_root : ∀ j, j < bits → root ≠ q_start + 2 * j + 2)
    (hanc_word : ∀ s j, s < ancCount nAddr → j < bits → anc s ≠ q_start + 2 * j + 2)
    (haddr_word : ∀ t j, t < nAddr → j < bits → ulookup_address_idx t ≠ q_start + 2 * j + 2)
    (hroot_anc : ∀ s, s < ancCount nAddr → root ≠ anc s)
    (hroot_addr : ∀ t, t < nAddr → root ≠ ulookup_address_idx t)
    (haddr_anc : ∀ t s, t < nAddr → s < ancCount nAddr → ulookup_address_idx t ≠ anc s)
    (hanc_inj : ∀ s s', s < ancCount nAddr → s' < ancCount nAddr → anc s = anc s' → s = s')
    -- carry-in / augend register disjoint from the read's write region (so read preserves them):
    (hcarry_off_anc : ∀ s, s < ancCount nAddr → q_start ≠ anc s)
    (haug_anc : ∀ s i, s < ancCount nAddr → i < bits → anc s ≠ q_start + 2 * i + 1)
    (hg : CleanMeasuredLookupInput nAddr bits anc root T q_start w1 w2 base a f) :
    decodeReg (fun i => q_start + 2 * i + 1) bits
        (Gate.applyNat (cuccaro_n_bit_adder_full bits q_start)
          (Gate.applyNat (babbushQROMRead nAddr bits ulookup_address_idx
            (fun j => q_start + 2 * j + 2) anc root T) f))
      = (decodeReg (fun i => q_start + 2 * i + 1) bits f + T a) % 2 ^ bits := by
  set word : Nat → Nat := fun j => q_start + 2 * j + 2 with hwdef
  set g1 := Gate.applyNat (babbushQROMRead nAddr bits ulookup_address_idx word anc root T) f
    with hg1
  -- read loads T[a] into the (clean) addend register; augend & carry are preserved.
  have hg1_addend : decodeReg word bits g1 = T a := by
    rw [hg1]
    exact babbushQROMRead_addend_decode nAddr bits ulookup_address_idx anc root T a q_start hn
      hg.ha hg.hTlt f (fun j hj => by simpa [hwdef] using hg.hword j hj) hg.haddr hg.hanc hg.hroot
      hanc_word haddr_word hword_root hroot_anc hroot_addr haddr_anc hanc_inj
  -- read frames the carry-in and augend register (off word ∪ anc).
  have hg1_frame : ∀ p, (∀ j, j < bits → p ≠ word j) →
      (∀ ss, ss < ancCount nAddr → p ≠ anc ss) → g1 p = f p := fun p hw ha => by
    rw [hg1]
    exact babbushQROMRead_frame_off nAddr bits ulookup_address_idx word anc root T f p hw ha
  have hg1_carry : g1 q_start = false := by
    rw [hg1_frame q_start (fun j _ => by simp only [hwdef]; omega)
          (fun s hs => hcarry_off_anc s hs)]
    exact hg.hcarry
  have hg1_aug : decodeReg (fun i => q_start + 2 * i + 1) bits g1
      = decodeReg (fun i => q_start + 2 * i + 1) bits f :=
    decodeReg_ext _ bits g1 f (fun i hi =>
      hg1_frame (q_start + 2 * i + 1)
        (fun j _ => by simp only [hwdef]; omega)
        (fun s hs => (haug_anc s i hs hi).symm))
  -- Cuccaro adds addend into augend.
  have hsc := cuccaroAdder.sumCorrect bits q_start g1 (by
    show g1 q_start = false; exact hg1_carry)
  simp only [cuccaroAdder] at hsc
  rw [hsc, hg1_aug]
  have haddend : decodeReg (fun i => q_start + 2 * i + 2) bits g1 = T a := by
    simpa [hwdef] using hg1_addend
  rw [haddend]

/-! ## §7. The word register is cleared to |0⟩ in the channel output. -/

/-- `clearWord` sets every word wire `pos j` (`j < W`, distinct positions) to
    `false` — the channel output's word register is released as `|0…0⟩`. -/
theorem clearWord_word_false (pos : Nat → Nat) :
    ∀ (W : Nat), (∀ j k, j < W → k < W → pos j = pos k → j = k) →
      ∀ (f : Nat → Bool) (j : Nat), j < W → clearWord pos W f (pos j) = false := by
  intro W
  induction W with
  | zero => intro _ _ _ hj; omega
  | succ W ih =>
      intro hinj f j hj
      simp only [clearWord]
      by_cases hjW : j = W
      · subst hjW; rw [update_eq]
      · have hjW' : j < W := by omega
        rw [update_neq _ _ _ _ (fun h => hjW (hinj j W (by omega) (by omega) h))]
        exact ih (fun a b ha hb => hinj a b (by omega) (by omega)) f j hjW'

/-! ## §8. The reusable DENSITY interface `WindowLookupAddSpecDensity`.

The density analog of G1's `WindowLookupAddSpec` (`BabbushLookupAddValue`): the EH
window step (or any consumer) can be PARAMETRIC over a reversible (value-only) vs a
measured (density-channel) lookup-add.  The measured instance's `channel_step` is a
`c_eval` density statement — the coherent net channel — rather than a `Gate.applyNat`
value round-trip.  Bundled minimally + general so `measuredLookupAdd` (here) and any
future measured lookup-add can instantiate it. -/

/-- A `BaseCom`-level measured lookup-add interface, density-channel form.  `guard`
    is the clean-input predicate on the superposition family (indexed by `ι`);
    `net` is the deterministic per-branch net map (word cleared, `acc += T[addr]`);
    `channel_step` asserts the gadget's `c_eval` sends `ψψᴴ` to `(net ψ)(net ψ)ᴴ`
    (coefficients + coherences intact); `toffoli` is the Toffoli count on the
    Gate-level content twin. -/
structure WindowLookupAddSpecDensity (dim : Nat) (ι : Type _) where
  /-- The measured lookup-add density program. -/
  gate : BaseCom dim
  /-- The clean-input guard on a superposition family `(s, α, e)`. -/
  guard : Finset ι → (ι → ℂ) → (ι → Nat → Bool) → Prop
  /-- The deterministic net per-branch map (word cleared, accumulator incremented). -/
  net : (ι → Nat → Bool) → ι → Nat → Bool
  /-- **The net density channel** — the coherent lookup-add on every guarded family. -/
  channel_step : ∀ (s : Finset ι) (α : ι → ℂ) (e : ι → Nat → Bool), guard s α e →
    c_eval gate ((∑ i ∈ s, α i • f_to_vec dim (e i)) * (∑ i ∈ s, α i • f_to_vec dim (e i))ᴴ)
      = (∑ i ∈ s, α i • f_to_vec dim (net e i)) * (∑ i ∈ s, α i • f_to_vec dim (net e i))ᴴ
  /-- The gadget's Toffoli count (on the Gate-level Toffoli-content twin). -/
  toffoli : Nat
  /-- The Gate-level Toffoli-content twin. -/
  skeleton : Gate
  /-- Bridge to the shared `toffoliCount` API. -/
  toffoli_count : toffoliCount skeleton = toffoli

/-- **★ The measured `WindowLookupAddSpecDensity` instance** for `measuredLookupAdd`.
    `guard` = a clean-input family at address values `a`; `net` = clearWord ∘ add ∘ read;
    `channel_step` = `measuredLookupAdd_channel`; `toffoli` = the honest per-bit count. -/
noncomputable def measuredWindowLookupAddSpecDensity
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
  gate := measuredLookupAdd (w1 + w2) bits ulookup_address_idx
    (fun j => q_start + 2 * j + 2) anc root T q_start w1 w2 base dim
  guard := fun s _ e => ∀ i ∈ s,
    CleanMeasuredLookupInput (w1 + w2) bits anc root T q_start w1 w2 base (a i) (e i)
  net := fun e i =>
    clearWord (fun j => q_start + 2 * j + 2) bits
      (Gate.applyNat (cuccaro_n_bit_adder_full bits q_start)
        (Gate.applyNat (babbushQROMRead (w1 + w2) bits ulookup_address_idx
          (fun j => q_start + 2 * j + 2) anc root T) (e i)))
  channel_step := fun s α e hg =>
    measuredLookupAdd_channel bits anc root T q_start w1 w2 base s α e a hn hbase hdim
      hqstart hqdim hanc_hot hanc_lt hanc_inj hroot hg
  toffoli := (2 ^ (w1 + w2) - 1) + 2 * bits + bits * (4 * (2 ^ w1 - 1) + 2 * (2 ^ w2 - 1))
  skeleton := measuredLookupAddSkeleton (w1 + w2) bits ulookup_address_idx
    (fun j => q_start + 2 * j + 2) anc root T q_start w1 w2 base
  toffoli_count :=
    measuredLookupAddSkeleton_toffoliCount (w1 + w2) bits ulookup_address_idx
      (fun j => q_start + 2 * j + 2) anc root T q_start w1 w2 base

/-! ## §9. Non-vacuity — a concrete small instance with `T[addr] ≠ 0`. -/

/-- **Non-vacuity of the guard** (with a NONZERO looked-up value).  Concrete layout
    `nAddr = w1 + w2 = 1` (`w1 = 0`, `w2 = 1`), `bits = 1`, address value `a = 0`,
    table `T ≡ 1` (so `T[a] = 1 ≠ 0`), one-hot `base = 4`, read anc `anc s = 6 + s`,
    Cuccaro at `q_start = 8`, root = ctrl = wire 0.  The all-|0⟩-but-ctrl state
    satisfies `CleanMeasuredLookupInput`, so `measuredLookupAdd_channel` /
    `measuredLookupAdd_acc_value` are NOT vacuous and the increment is genuinely
    nonzero (`T[a] = 1`). -/
example :
    CleanMeasuredLookupInput 1 1 (fun s => 6 + s) 0 (fun _ => 1) 8 0 1 4 0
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

/-! ## §10. Kernel-cleanliness certificates. -/

#verify_clean FormalRV.Arithmetic.MeasuredSqrtUnlookup.babbushQROMRead_frame_off
#verify_clean FormalRV.Arithmetic.MeasuredSqrtUnlookup.tcount_gate_foldl_const
#verify_clean FormalRV.Arithmetic.MeasuredSqrtUnlookup.releaseBlock_toffoliCount
#verify_clean FormalRV.Arithmetic.MeasuredSqrtUnlookup.measuredLookupAddSkeleton_toffoliCount
#verify_clean FormalRV.Arithmetic.MeasuredSqrtUnlookup.measuredLookupAdd_fixup_eq_toffoli_phaseup
#verify_clean FormalRV.Arithmetic.MeasuredSqrtUnlookup.measuredLookupAdd_channel
#verify_clean FormalRV.Arithmetic.MeasuredSqrtUnlookup.measuredLookupAdd_acc_value
#verify_clean FormalRV.Arithmetic.MeasuredSqrtUnlookup.clearWord_word_false
#verify_clean FormalRV.Arithmetic.MeasuredSqrtUnlookup.measuredWindowLookupAddSpecDensity

end FormalRV.Arithmetic.MeasuredSqrtUnlookup
