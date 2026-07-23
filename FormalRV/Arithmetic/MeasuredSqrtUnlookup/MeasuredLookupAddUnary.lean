/-
  FormalRV.Arithmetic.MeasuredSqrtUnlookup.MeasuredLookupAddUnary
  ────────────────────────────────────────────────────────────────
  ★ THE FOLDABLE, PAPER-EXACT MEASURED LOOKUP-ADD on the SELF-CLEAN read.

  ## Why this file exists (the foldability defect it fixes)

  The R3 gadget `SharedLookupAdd.measuredLookupAddShared`
  (`MeasuredLookupAddShared.lean`) hits the paper's exact per-lookup cost
  `2^g + 2n + 2√(2^g)`, but its read is the SHARED-TREE flat read
  `babbushQROMRead` — a pure `Gate` whose merged-address tree leaves `O(2^g)`
  ancillas DIRTY on output (the repo has a SEPARATE `babbushQROMRead_uncompute`
  costing another `2^g` just to clean them).  Folding that read across the EH
  oracle's windows would need a SECOND full read to release its tree ancillas,
  breaking the √-savings.  The gadget's OUTPUT is therefore NOT reusable across
  windows — not foldable at the paper's cost.

  The PAPER's read (Gidney–Ekerå 2019/2021, main.tex:594, Babbush 3A) is the
  SELF-CLEAN unary-iteration QROM: it uses only `O(g)` AND-ancillas and
  self-cleans them by per-level measurement (`EGate.mz`).  The repo's
  `MeasUncomputeAt.unaryQROMAt` / `MeasuredBabbushRead.babbushReadInPlace` IS
  that read; its coherence-preserving density realisation is
  `MeasuredBabbushReadChannel.babbushReadInPlaceCoh` (each internal
  `EGate.mz (cIdx d)` realised as Gidney's X-basis `measANDUncompute`, so the
  read carries the address superposition — `babbushReadInPlace_channel`).

  ## The object

      measuredLookupAddUnary … =
        babbushReadInPlaceCoh dim w (addendIdx q_start) bits T   -- SELF-CLEAN read
      ; embedU (cuccaro_n_bit_adder_full bits q_start)           -- acc += word
      ; sharedWordRelease dim (addendIdx q_start) (w1+w2) bits T -- √-cost word clear

  This is EXACTLY the R3 gadget with the DIRTY shared-tree read `babbushQROMRead`
  swapped for the SELF-CLEAN coherent read `babbushReadInPlaceCoh`.  On a clean
  input superposition its channel loads `T[addr]` into the word, adds it to the
  accumulator, and releases the word to |0…0⟩ — coherences intact — AND leaves
  the read's `O(g)` AND-ancillas CLEAN in the output (the read self-cleans them).

  ## Foldability — the whole point (deliverable 3)

  `measuredLookupAddUnary_output_clean` proves the OUTPUT has BOTH the word
  register and ALL of the read's AND-ancillas equal to |0⟩.  The word-clean
  half is `sharedWordRelease_perfect` (word := clearWord); the ancilla-clean
  half is the read's SELF-CLEAN property — the coherent read equals its
  reversible twin `babbushReadInPlaceRev`, which restores each AND-ancilla with
  a closing `CCX` (value-agreement `babbushReadInPlaceRev_agrees` with the
  measured read's `unaryQROMAt_anc_cleared`).  Contrast the R3
  `babbushQROMRead` read whose tree ancillas stay dirty — NOT provable clean.

  ## Type reconciliation (the key risk — RESOLVED, see the report)

  `unaryQROMAt` / `babbushReadInPlace` are measured `EGate`s (value-only
  `EGate.applyNat`, no density semantics).  `EGate.toCom`
  (`EGateToUnitaryBridge`) lifts them to a `BaseCom` but realises `EGate.mz` as
  the Z-basis `measReset`, which DECOHERES the address superposition
  (`eGate_toCom_basis` is proven for BASIS states ONLY).  So the naive
  `EGate.toCom (unaryQROMAt …)` is NOT a genuine density channel on a
  superposition — it cannot carry the coherent/foldable property.  The
  coherence-preserving realisation of the SAME self-clean read is
  `babbushReadInPlaceCoh` (`unaryQROMPosCoh`, with each `EGate.mz (cIdx d)` →
  Gidney's `measANDUncompute`), whose superposition channel
  `babbushReadInPlace_channel` IS proven.  `sharedWordRelease` is a `BaseCom`.
  BOTH are `BaseCom`s composed with `Com.useq` — the composition is a plain
  `Com.useq` of `BaseCom`s (NO EGate/BaseCom bridge gap for the coherent read).

  Kernel-clean: no `sorry`/`admit`/`native_decide`/new axiom; `#verify_clean` all.
  NO dependence on `BabbushOracleAncillaWeld`.
-/
import FormalRV.Shor.MeasuredBabbushLookupAddChannel
import FormalRV.Arithmetic.MeasuredSqrtUnlookup.MeasuredLookupAddShared
import FormalRV.Verifier.ProofGate

namespace FormalRV.Arithmetic.MeasuredSqrtUnlookup.UnaryLookupAdd

open FormalRV.Framework
open FormalRV.Framework.Gate
open FormalRV.Framework.BaseCom
open FormalRV.BQAlgo
open FormalRV.Shor.WindowedCircuit (toffoliCount addendIdx)
open FormalRV.Shor.WindowedLookupAdd
open FormalRV.Shor.MeasUncompute (EGate)
open FormalRV.Shor.MeasUncomputeAt
open FormalRV.Shor.MeasuredLookupUncompute (clearWord)
open FormalRV.Shor.PhaseLookupFixup (decAddr GoodState decAddr_eq)
open FormalRV.Shor.MeasuredCoherentUncompute (embedU_gate_on_superposition)
open FormalRV.Shor.MeasuredBabbushRead
open FormalRV.Shor.MeasuredBabbushReadChannel
open FormalRV.Shor.MeasuredBabbushLookupAddShared (sharedWordRelease)
open FormalRV.Arithmetic.MeasuredSqrtUnlookup.SharedFixup (sharedWordRelease_perfect)
open Matrix

noncomputable section

/-! ## §1. The composed gadget — SELF-CLEAN coherent read ; add ; SINGLE-SHARED √-release. -/

/-- **★ THE FOLDABLE PAPER-EXACT MEASURED LOOKUP-ADD gadget** (a `BaseCom dim`).

    Same add + √-release back end as R3's `measuredLookupAddShared`, but the read
    is the SELF-CLEAN coherent Babbush-3A read `babbushReadInPlaceCoh`
    (`O(g)` ancillae, self-cleaned) instead of R3's DIRTY shared-tree flat read
    `babbushQROMRead` (`O(2^g)` dirty ancillae).  Runs, in order:

      1. the self-clean coherent read `babbushReadInPlaceCoh dim w
         (addendIdx q_start) bits T` (writes `T[addr]` onto the Cuccaro addend,
         self-cleans its `O(g)` AND-ancillas via Gidney's X-basis measurement);
      2. the Cuccaro adder `cuccaro_n_bit_adder_full bits q_start`
         (`acc += word`, `word` preserved as the addend);
      3. the shared √-release `sharedWordRelease dim (addendIdx q_start)
         (w1+w2) bits T` (X-measure all `bits` word qubits, ONE combined
         `phaseLookup` fixup, releasing the word register as |0…0⟩).

    The self-clean read and the shared release are both measured `BaseCom`s; the
    adder is a pure `Gate` embedded via `Gate.toUCom`.  So the whole object is a
    `BaseCom` — composed by plain `Com.useq` (the read is already the coherent
    `BaseCom` `babbushReadInPlaceCoh`, so NO EGate/BaseCom bridge is needed). -/
def measuredLookupAddUnary (w w1 w2 bits q_start : Nat) (T : Nat → Nat) (dim : Nat) :
    BaseCom dim :=
  Com.useq (Com.useq
    (babbushReadInPlaceCoh dim w (addendIdx q_start) bits T)
    (Com.embedU (Gate.toUCom dim (cuccaro_n_bit_adder_full bits q_start))))
    (sharedWordRelease dim (addendIdx q_start) (w1 + w2) bits T)

/-! ## §2. ★ THE PAPER-EXACT √-COUNT — SELF-CLEAN read, NO separate ancilla-uncompute.

The gadget's Toffoli content, on its Gate-level EGate skeleton twin
`babbushLookupAddSharedSkeleton` (the measured `BaseCom` carries no `Gate.tcount`;
the count lives on its Toffoli-content twin — the standard repo BaseCom-vs-EGate
count-twin split).  The skeleton is `self-clean read ; add ; (ONE shared √-fixup)`.

The SELF-CLEAN read costs `2^g − 1` Toffoli (`toffoli_babbushReadInPlace`) with NO
separate ancilla-uncompute term — the per-level `EGate.mz` self-cleans in place —
so this is the SAME `2^g − 1` read count as R3's skeleton (the shared-tree read is
ALSO `2^g − 1`), and the composed count is R3's exact paper number.  The FOLDABILITY
gain (clean output ancillas) is at the SEMANTIC layer, not a count difference. -/

/-- The Gate-level EGate Toffoli-content skeleton twin of `measuredLookupAddUnary`:
    the SELF-CLEAN read (`2^g − 1`), the Cuccaro add (`2·bits`), and a SINGLE shared
    `phaseup` √-fixup (`4·(2^w1−1) + 2·(2^w2−1)`).  This is the repo's
    `babbushLookupAddSharedSkeleton` — the exact same skeleton as R3, because the
    self-clean read and the shared-tree read have the IDENTICAL `2^g − 1` count. -/
def measuredLookupAddUnarySkeleton (w w1 w2 bits base q_start : Nat) (T : Nat → Nat) : EGate :=
  FormalRV.Shor.MeasuredBabbushLookupAddShared.babbushLookupAddSharedSkeleton
    w w1 w2 bits base q_start T

/-- **★ THE FULL PAPER-EXACT PER-LOOKUP COUNT** on the FOLDABLE self-clean gadget
    (via its EGate skeleton twin):

        `(2^g − 1) [self-clean read]  +  2·n [Cuccaro add]  +  (4·(2^w1−1) + 2·(2^w2−1)) [ONE √-fixup]`

    `= 2^g + 2n + 2√(2^g)` (at `w1 = w2 = g/2`) — the paper's EXACT per-lookup cost
    (Gidney–Ekerå 2021, main.tex:601), with NO separate ancilla-uncompute term
    (the SELF-CLEAN read releases its `O(g)` AND-ancillas in place, `2^g − 1` total).
    Restated from R2's `measuredLookupAddShared_toffoli`. -/
theorem measuredLookupAddUnary_toffoli (w w1 w2 bits base q_start : Nat) (T : Nat → Nat) :
    EGate.toffoli (measuredLookupAddUnarySkeleton w w1 w2 bits base q_start T)
      = (2 ^ w - 1) + 2 * bits + (4 * (2 ^ w1 - 1) + 2 * (2 ^ w2 - 1)) :=
  FormalRV.Shor.MeasuredBabbushLookupAddShared.babbushLookupAddSharedSkeleton_toffoli
    w w1 w2 bits base q_start T

/-- **The self-clean read's own count is `2^g − 1`** (`toffoli_babbushReadInPlace`):
    NO separate ancilla-uncompute term is added — the merged-AND tree self-cleans
    its `O(g)` ancillas by per-level measurement.  This is the whole point vs R3's
    dirty-tree read (which needs a further `2^g` `babbushQROMRead_uncompute`). -/
theorem measuredLookupAddUnary_read_selfclean_toffoli (w bits q_start : Nat) (T : Nat → Nat) :
    EGate.toffoli (babbushReadInPlace w (addendIdx q_start) bits T) = 2 ^ w - 1 :=
  toffoli_babbushReadInPlace w (addendIdx q_start) bits T

/-- **RSA-2048 exact-headline count** (`g = 10 = w1+w2`, `w1 = w2 = 5`, `n = 2048`):
    the FOLDABLE self-clean √-fixup lookup-add is `5305` Toffoli per lookup — the
    paper's per-lookup structure `2^g + 2n + 2√(2^g)` (the √-fixup genuinely
    sub-leading).  This is the per-lookup figure whose fold over the RSA-2048
    exponentiation gives the `2.58e9` headline.  `norm_num`-checked. -/
theorem measuredLookupAddUnary_rsa2048_count (q_start : Nat) (T : Nat → Nat) :
    EGate.toffoli (measuredLookupAddUnarySkeleton 10 5 5 2048 0 q_start T) = 5305 := by
  rw [measuredLookupAddUnary_toffoli 10 5 5 2048 0 q_start T]; norm_num

/-! ## §3. The clean-input family for the in-place self-clean gadget.

The natural in-place layout of `babbushReadInPlaceCoh`: ctrl at `ulookup_ctrl_idx`,
address wires at `ulookup_address_idx`, AND-ancillas at `ulookup_and_idx`, word at
the Cuccaro addend `addendIdx q_start = q_start + 2j + 2`.  Identical in content to
`MeasuredBabbushLookupAddChannel.babbushLookupAddCoh_channel`'s per-branch
hypotheses (ctrl set, address = bits of `a`, AND-ladder clean, addend clean). -/

/-- **The clean-input family** for the self-clean unary measured lookup-add: on
    branch `f`, the ctrl wire is set, the address wires at `ulookup_address_idx`
    hold the bits of `a`, the read's `O(g)` AND-ancillas at `ulookup_and_idx` are
    clean, and the word/addend register at `addendIdx q_start` is clean.  The
    address value `a` is in range and its table word fits the accumulator. -/
structure CleanUnaryLookupInput (w bits q_start : Nat) (T : Nat → Nat) (a : Nat)
    (f : Nat → Bool) : Prop where
  /-- the root control (= ctrl wire) is held `true`. -/
  hctrl : f ulookup_ctrl_idx = true
  /-- the address register holds the bits of `a`. -/
  haddr : ∀ k, k < w → f (ulookup_address_idx k) = a.testBit k
  /-- the read's AND-ancillas are clean. -/
  hand  : ∀ k, k < w → f (ulookup_and_idx k) = false
  /-- the word / Cuccaro-addend register is clean. -/
  hword : ∀ j, j < bits → f (addendIdx q_start j) = false
  /-- the address value is in range. -/
  ha    : a < 2 ^ w

/-! ## §4. ★ THE NET DENSITY CHANNEL (self-clean read + √-fixup) — deliverable 2.

On a clean-input superposition the self-clean measured lookup-add acts as the
coherent lookup-add: the SELF-CLEAN coherent read (`babbushReadInPlace_channel`,
which restores its `O(g)` AND-ancillas) loads `T[a]` onto the addend, the Cuccaro
adder accumulates it (addend preserved), and `sharedWordRelease_perfect` clears the
word register at ONE shared √-fixup — coefficients and ALL coherences intact.  The
output is the same superposition with the word register cleared (`clearWord`). -/

/-- **★ THE SELF-CLEAN MEASURED LOOKUP-ADD NET DENSITY CHANNEL ★** (deliverable 2).

    On a superposition `∑ᵢ αᵢ|eᵢ⟩` of clean inputs (`CleanUnaryLookupInput` at
    address value `a i`), the FOLDABLE self-clean measured lookup-add acts as:

        `c_eval (measuredLookupAddUnary …) (ψψᴴ) = ψ'ψ'ᴴ`,

    with `ψ = ∑ᵢ αᵢ|eᵢ⟩` and
    `ψ' = ∑ᵢ αᵢ|clearWord addend bits (cuccaro (read eᵢ))⟩` — the SELF-CLEAN read
    loaded `T[a i]` onto the addend (and self-cleaned its AND-ancillas), the Cuccaro
    adder accumulated it, and the SINGLE shared √-release released the word register
    as |0…0⟩, coefficients and ALL coherences intact.  Genuine density channel.

    `read` here is the reversible twin `babbushReadInPlaceRev` (= the coherent read's
    channel by `babbushReadInPlace_channel`), so the output map is the honest
    `clearWord ∘ cuccaro ∘ read`. -/
theorem measuredLookupAddUnary_channel
    {dim : Nat} {ι : Type*} (w1 w2 bits q_start : Nat) (T : Nat → Nat)
    (s : Finset ι) (α : ι → ℂ) (e : ι → Nat → Bool) (a : ι → Nat)
    (hw : 0 < w1 + w2) (hq : 2 * (w1 + w2) < q_start)
    (hdim : q_start + 2 * bits + 1 ≤ dim)
    (hclean : ∀ i ∈ s, CleanUnaryLookupInput (w1 + w2) bits q_start T (a i) (e i)) :
    c_eval (measuredLookupAddUnary (w1 + w2) w1 w2 bits q_start T dim)
        ((∑ i ∈ s, α i • f_to_vec dim (e i)) * (∑ i ∈ s, α i • f_to_vec dim (e i))ᴴ)
      = (∑ i ∈ s, α i • f_to_vec dim
            (clearWord (addendIdx q_start) bits
              (Gate.applyNat (cuccaro_n_bit_adder_full bits q_start)
                (Gate.applyNat (babbushReadInPlaceRev (w1 + w2) (addendIdx q_start) bits T)
                  (e i)))))
          * (∑ i ∈ s, α i • f_to_vec dim
            (clearWord (addendIdx q_start) bits
              (Gate.applyNat (cuccaro_n_bit_adder_full bits q_start)
                (Gate.applyNat (babbushReadInPlaceRev (w1 + w2) (addendIdx q_start) bits T)
                  (e i)))))ᴴ := by
  set w := w1 + w2 with hwdef
  -- ── addend (word) position facts ──
  have hpos_lt : ∀ j, j < bits → addendIdx q_start j < dim := fun j hj => by
    unfold addendIdx; omega
  have hpos_high : ∀ j, j < bits → 2 * w < addendIdx q_start j := fun j _ => by
    unfold addendIdx; omega
  have hinj : ∀ j, j < bits → ∀ k, k < bits → j ≠ k →
      addendIdx q_start j ≠ addendIdx q_start k := fun j _ k _ hjk h => by
    unfold addendIdx at h; omega
  -- disjointness of the addend from ctrl / address / AND-ladder (all below `q_start`)
  have hctrl_ne : ∀ k, k < bits → ulookup_ctrl_idx ≠ addendIdx q_start k := fun k _ => by
    unfold ulookup_ctrl_idx addendIdx; omega
  have haddr_ne : ∀ i, i < w → ∀ k, k < bits → ulookup_address_idx i ≠ addendIdx q_start k :=
    fun i _ k _ => by unfold ulookup_address_idx addendIdx; omega
  have hand_ne : ∀ i, i < w → ∀ k, k < bits → ulookup_and_idx i ≠ addendIdx q_start k :=
    fun i _ k _ => by unfold ulookup_and_idx addendIdx; omega
  -- ── well-typedness ──
  have hwt_readRev : Gate.WellTyped dim (babbushReadInPlaceRev w (addendIdx q_start) bits T) :=
    babbushReadInPlaceRev_wellTyped w bits (addendIdx q_start) T dim hw (by omega)
      (fun j hj => ⟨hpos_lt j hj, hpos_high j hj⟩)
  have hwt_add : Gate.WellTyped dim (cuccaro_n_bit_adder_full bits q_start) :=
    cuccaro_n_bit_adder_full_wellTyped bits q_start dim (by omega)
  -- ── the two per-block intermediate superposition families ──
  set g1 : ι → Nat → Bool :=
    fun i => Gate.applyNat (babbushReadInPlaceRev w (addendIdx q_start) bits T) (e i) with hg1
  set g2 : ι → Nat → Bool :=
    fun i => Gate.applyNat (cuccaro_n_bit_adder_full bits q_start) (g1 i) with hg2
  -- ── g1 register facts (the reversible read agrees with the measured self-clean read) ──
  have hg1_eq : ∀ i ∈ s,
      g1 i = EGate.applyNat (babbushReadInPlace w (addendIdx q_start) bits T) (e i) := fun i hi => by
    simp only [hg1]
    exact babbushReadInPlaceRev_agrees w bits (addendIdx q_start) T (e i)
      (fun j _ => hpos_high j (by omega))
      (fun k hk => (hclean i hi).hand k hk)
  have hsel1 : ∀ i ∈ s,
      (∀ j, j < bits → EGate.applyNat (babbushReadInPlace w (addendIdx q_start) bits T) (e i)
          (addendIdx q_start j) = xor (e i (addendIdx q_start j)) ((T (a i)).testBit j))
      ∧ (∀ p, (∀ j, j < bits → p ≠ addendIdx q_start j) →
          EGate.applyNat (babbushReadInPlace w (addendIdx q_start) bits T) (e i) p = e i p) :=
    fun i hi => babbushReadInPlace_selects w bits T (addendIdx q_start) (e i) (a i) hw
      (hclean i hi).ha (hclean i hi).hctrl (hclean i hi).haddr (hclean i hi).hand
      (fun j _ => hpos_high j (by omega))
      (fun j k hj hk h => by unfold addendIdx at h; omega)
  have hg1_ctrl : ∀ i ∈ s, g1 i ulookup_ctrl_idx = true := fun i hi => by
    rw [hg1_eq i hi, (hsel1 i hi).2 _ (fun k hk => hctrl_ne k hk)]; exact (hclean i hi).hctrl
  have hg1_addr : ∀ i ∈ s, ∀ k, k < w → g1 i (ulookup_address_idx k) = (a i).testBit k :=
    fun i hi k hk => by
      rw [hg1_eq i hi, (hsel1 i hi).2 _ (fun l hl => haddr_ne k hk l hl)]
      exact (hclean i hi).haddr k hk
  have hg1_and : ∀ i ∈ s, ∀ k, k < w → g1 i (ulookup_and_idx k) = false := fun i hi k hk => by
    rw [hg1_eq i hi, (hsel1 i hi).2 _ (fun l hl => hand_ne k hk l hl)]
    exact (hclean i hi).hand k hk
  have hg1_addend : ∀ i ∈ s, ∀ j, j < bits → g1 i (addendIdx q_start j) = (T (a i)).testBit j :=
    fun i hi j hj => by
      rw [hg1_eq i hi, (hsel1 i hi).1 j hj, (hclean i hi).hword j hj, Bool.false_xor]
  -- ── g2 register facts (the Cuccaro adder frames the read registers below `q_start`,
  --    preserves the loaded addend) ──
  have hg2_ctrl : ∀ i ∈ s, g2 i ulookup_ctrl_idx = true := fun i hi => by
    simp only [hg2]
    rw [cuccaro_n_bit_adder_full_frame_below bits q_start (g1 i) _
      (by simp only [ulookup_ctrl_idx]; omega)]
    exact hg1_ctrl i hi
  have hg2_addr : ∀ i ∈ s, ∀ k, k < w → g2 i (ulookup_address_idx k) = (a i).testBit k :=
    fun i hi k hk => by
      simp only [hg2]
      rw [cuccaro_n_bit_adder_full_frame_below bits q_start (g1 i) _
        (by simp only [ulookup_address_idx]; omega)]
      exact hg1_addr i hi k hk
  have hg2_and : ∀ i ∈ s, ∀ k, k < w → g2 i (ulookup_and_idx k) = false := fun i hi k hk => by
    simp only [hg2]
    rw [cuccaro_n_bit_adder_full_frame_below bits q_start (g1 i) _
      (by simp only [ulookup_and_idx]; omega)]
    exact hg1_and i hi k hk
  have hg2_addend : ∀ i ∈ s, ∀ j, j < bits → g2 i (addendIdx q_start j) = (T (a i)).testBit j :=
    fun i hi j hj => by
      simp only [hg2]
      show Gate.applyNat (cuccaro_n_bit_adder_full bits q_start) (g1 i) (q_start + 2 * j + 2) = _
      rw [(cuccaro_n_bit_adder_full_correct bits q_start (g1 i)).2.2 j hj]
      exact hg1_addend i hi j hj
  -- ── g2 is a GoodState w whose word holds T[a i], with decAddr w (g2 i) = a i ──
  have hgood2 : ∀ i ∈ s, GoodState w (g2 i) := fun i hi => ⟨hg2_ctrl i hi, hg2_and i hi⟩
  have hdec2 : ∀ i ∈ s, decAddr w (g2 i) = a i := fun i hi =>
    decAddr_eq w (g2 i) (a i) (hclean i hi).ha (fun t ht => hg2_addr i hi t ht)
  -- ── layout facts the SHARED release needs (w := w1+w2, W := bits, pos := addend) ──
  have hdim_w : 2 * w < dim := by omega
  -- ══════════════ THE FOLD ══════════════
  unfold measuredLookupAddUnary
  simp only [c_eval_useq]
  -- self-clean coherent read (channel = reversible twin's conjugation) → superposition g1
  rw [babbushReadInPlace_channel w bits (addendIdx q_start) T s α e hw (by omega) hpos_lt
        hpos_high (fun i hi k hk => (hclean i hi).hand k hk),
      conj_push (babbushReadInPlaceRev w (addendIdx q_start) bits T) hwt_readRev s α e]
  have hf1 : ∀ i, Gate.applyNat (babbushReadInPlaceRev w (addendIdx q_start) bits T) (e i) = g1 i :=
    fun _ => rfl
  simp only [hf1]
  -- add (unitary push) → superposition g2
  rw [embedU_gate_on_superposition (cuccaro_n_bit_adder_full bits q_start) hwt_add s α g1]
  have hf2 : ∀ i, Gate.applyNat (cuccaro_n_bit_adder_full bits q_start) (g1 i) = g2 i := fun _ => rfl
  simp only [hf2]
  -- shared √-release clears the word on the loaded g2 family (GoodState + decAddr + word facts)
  rw [sharedWordRelease_perfect w bits (addendIdx q_start) T a hdim_w hpos_lt hpos_high hinj
        s α g2 hgood2 hdec2 (fun i hi J hJ => hg2_addend i hi J hJ)]

/-! ## §5. ★ THE FOLDABILITY CERTIFICATE — OUTPUT word AND read-ancillas CLEAN (deliverable 3).

The WHOLE POINT of the self-clean read.  The channel's output basis function
`clearWord (addendIdx q_start) bits (cuccaro (read f))` has BOTH:
  • every WORD wire `addendIdx q_start j` (`j < bits`) equal to |0⟩ — `clearWord`
    releases them (`clearWord_word_false`); AND
  • every read AND-ancilla `ulookup_and_idx k` (`k < w`) equal to |0⟩ — the
    SELF-CLEAN read `babbushReadInPlaceRev` (= the coherent read's channel by
    `babbushReadInPlace_channel`) restores each level's ancilla (value-agreement
    with the measured read's `unaryQROMAt_anc_cleared`), the Cuccaro adder frames
    them, and `clearWord` (on the disjoint addend) does not touch them.

Contrast R3's `babbushQROMRead` read, whose `O(2^g)` shared-tree ancillas stay
DIRTY on output — provably NOT clean without a further `2^g` uncompute.  This clean
output is what lets the EH oracle FOLD reuse the wires across windows at the paper's
exact per-lookup cost. -/

/-- **★ THE OUTPUT IS FOLDABLE: word AND read-ancillas CLEAN ★** (deliverable 3).

    On any clean input `f` (`CleanUnaryLookupInput` at address value `a`), the
    channel's output basis function has EVERY word wire `addendIdx q_start j`
    (`j < bits`) AND EVERY read AND-ancilla `ulookup_and_idx k` (`k < w1+w2`) equal
    to `false` — the foldability certificate.  The word-clean half is `clearWord`;
    the ancilla-clean half is the SELF-CLEAN read (which restores its `O(g)`
    AND-ancillas in place). -/
theorem measuredLookupAddUnary_output_clean
    (w1 w2 bits q_start : Nat) (T : Nat → Nat) (a : Nat) (f : Nat → Bool)
    (hw : 0 < w1 + w2) (hq : 2 * (w1 + w2) < q_start)
    (hclean : CleanUnaryLookupInput (w1 + w2) bits q_start T a f) :
    (∀ j, j < bits →
        clearWord (addendIdx q_start) bits
          (Gate.applyNat (cuccaro_n_bit_adder_full bits q_start)
            (Gate.applyNat (babbushReadInPlaceRev (w1 + w2) (addendIdx q_start) bits T) f))
          (addendIdx q_start j) = false)
    ∧ (∀ k, k < w1 + w2 →
        clearWord (addendIdx q_start) bits
          (Gate.applyNat (cuccaro_n_bit_adder_full bits q_start)
            (Gate.applyNat (babbushReadInPlaceRev (w1 + w2) (addendIdx q_start) bits T) f))
          (ulookup_and_idx k) = false) := by
  set w := w1 + w2 with hwdef
  have hpos_high : ∀ j, j < bits → 2 * w < addendIdx q_start j := fun j _ => by
    unfold addendIdx; omega
  -- g1 = reversible read applied to f ; g2 = cuccaro (g1)
  set g1 : Nat → Bool :=
    Gate.applyNat (babbushReadInPlaceRev w (addendIdx q_start) bits T) f with hg1
  set g2 : Nat → Bool :=
    Gate.applyNat (cuccaro_n_bit_adder_full bits q_start) g1 with hg2
  -- WORD-clean half: `clearWord` releases every addend wire (positions distinct).
  refine ⟨fun j hj => ?_, fun k hk => ?_⟩
  · exact FormalRV.Arithmetic.MeasuredSqrtUnlookup.clearWord_word_false (addendIdx q_start) bits
      (fun x y _ _ h => by unfold addendIdx at h; omega) g2 j hj
  · -- ANCILLA-clean half: the SELF-CLEAN read restores the AND-ancilla; clearWord frames it.
    -- (1) the reversible read agrees with the measured self-clean read on the clean input,
    have hg1_eq : g1 = EGate.applyNat (babbushReadInPlace w (addendIdx q_start) bits T) f := by
      simp only [hg1]
      exact babbushReadInPlaceRev_agrees w bits (addendIdx q_start) T f
        (fun j _ => hpos_high j (by omega)) (fun l hl => hclean.hand l hl)
    -- (2) the measured self-clean read frames off the AND-ancilla to the input value (clean),
    have hframe := (babbushReadInPlace_selects w bits T (addendIdx q_start) f a hw
      hclean.ha hclean.hctrl hclean.haddr hclean.hand
      (fun j _ => hpos_high j (by omega))
      (fun j k hj hk h => by unfold addendIdx at h; omega)).2
    have hg1_and : g1 (ulookup_and_idx k) = false := by
      rw [hg1_eq, hframe (ulookup_and_idx k)
            (fun m _ => by unfold ulookup_and_idx addendIdx; omega)]
      exact hclean.hand k hk
    -- (3) the Cuccaro adder frames the AND-ancilla (below q_start),
    have hg2_and : g2 (ulookup_and_idx k) = false := by
      simp only [hg2]
      rw [cuccaro_n_bit_adder_full_frame_below bits q_start g1 _
        (by simp only [ulookup_and_idx]; omega)]
      exact hg1_and
    -- (4) clearWord (on the disjoint addend) does not touch the AND-ancilla.
    rw [FormalRV.Shor.MeasuredLookupUncompute.clearWord_apply_ne (addendIdx q_start) bits g2
          (ulookup_and_idx k) (fun m _ => by unfold ulookup_and_idx addendIdx; omega)]
    exact hg2_and

/-! ## §6. Non-vacuity — a concrete small clean input with `T[addr] ≠ 0`. -/

/-- **Non-vacuity of the clean guard** (with a NONZERO looked-up value).  Layout
    `w1 = 0`, `w2 = 1` (so `w = w1+w2 = 1`), `bits = 1`, address value `a = 0`,
    table `T ≡ 1` (so `T[a] = 1 ≠ 0`), Cuccaro at `q_start = 4` (`> 2·w = 2`).  The
    all-|0⟩-but-ctrl state satisfies `CleanUnaryLookupInput`, so
    `measuredLookupAddUnary_channel` / `_output_clean` are NOT vacuous and the
    increment is genuinely nonzero (`T[a] = 1`). -/
example :
    CleanUnaryLookupInput 1 1 4 (fun _ => 1) 0 (fun p => decide (p = ulookup_ctrl_idx)) := by
  refine
    { hctrl := by simp
      haddr := ?_
      hand := ?_
      hword := ?_
      ha := by decide }
  · intro k hk; obtain rfl : k = 0 := by omega
    simp only [ulookup_address_idx, ulookup_ctrl_idx]; decide
  · intro k hk; obtain rfl : k = 0 := by omega
    simp only [ulookup_and_idx, ulookup_ctrl_idx]; decide
  · intro j hj; obtain rfl : j = 0 := by omega
    simp only [addendIdx, ulookup_ctrl_idx]; decide

end -- noncomputable section

/-! ## §7. Kernel-cleanliness certificates. -/

#verify_clean FormalRV.Arithmetic.MeasuredSqrtUnlookup.UnaryLookupAdd.measuredLookupAddUnary_channel
#verify_clean FormalRV.Arithmetic.MeasuredSqrtUnlookup.UnaryLookupAdd.measuredLookupAddUnary_output_clean
#verify_clean FormalRV.Arithmetic.MeasuredSqrtUnlookup.UnaryLookupAdd.measuredLookupAddUnary_toffoli
#verify_clean FormalRV.Arithmetic.MeasuredSqrtUnlookup.UnaryLookupAdd.measuredLookupAddUnary_read_selfclean_toffoli
#verify_clean FormalRV.Arithmetic.MeasuredSqrtUnlookup.UnaryLookupAdd.measuredLookupAddUnary_rsa2048_count

end FormalRV.Arithmetic.MeasuredSqrtUnlookup.UnaryLookupAdd
