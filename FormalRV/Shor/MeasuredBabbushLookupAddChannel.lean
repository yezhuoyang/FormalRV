/-
  FormalRV.Shor.MeasuredBabbushLookupAddChannel — STEP 7: the coherence-preserving
  count-optimal LOOKUP-ADD as a density channel.
  ════════════════════════════════════════════════════════════════════════════════════════════

  The exact-count oracle's per-window lookup-add is `babbushReadInPlace ; Cuccaro-add ; mzList`,
  where the final `mzList` (Z-basis) clears the addend register AFTER the add — but that Z-basis
  release DECOHERES the QPE-entangled word.  STEP 6 made the count-optimal read coherence-transparent
  (`babbushReadInPlace_channel`).  STEP 7 composes it with the Cuccaro adder and the coherence-
  PRESERVING release (Gidney's X-basis measurement + phase-lookup fixup, `measWordUncompute`) into a
  COHERENT lookup-add, and proves it equals the reversible lookup-add's unitary conjugation as a
  density channel — coefficients and ALL coherences `|gᵢ⟩⟨gⱼ|` intact.

    • `babbushLookupAddCoh`         — `babbushReadInPlaceCoh ; cuccaro ; measWordUncompute(phaseLookup)`,
      a `BaseCom` (density program).  The success-carrying coherent lookup-add.
    • `babbushLookupAddRev`         — `babbushReadInPlaceRev ; cuccaro ; lookupReadAt`, a pure `Gate`
      (Bennett: read, add, re-read-to-clear).  The reversible twin.
    • `babbushLookupAddCoh_channel` — **THE HEADLINE**: on any clean-ancilla loaded superposition,
      `c_eval(babbushLookupAddCoh …) ρ = uc_eval(toUCom(babbushLookupAddRev …)) · ρ · (…)ᴴ`.
      Composed from the STEP-6 read channel + `embedU_gate_on_superposition` (the add pushes through,
      the Cuccaro FRAME preserving the loaded addend) + `measUncompute_eq_reread_on_loaded`.

  Mirrors the first three blocks of `MeasuredCoherentStep.physMeasStep_channel`, with the flat read
  swapped for the count-optimal merged-AND Babbush read.

  No `sorry`, no `native_decide`, no axioms beyond the prelude.
-/
import FormalRV.Shor.MeasuredBabbushReadChannel
import FormalRV.Shor.MeasuredCoherentStep
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.MeasuredBabbushLookupAddChannel

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Framework.Gate
open FormalRV.BQAlgo
open FormalRV.BQAlgo.WindowedModNShor
open FormalRV.Shor.WindowedCircuit
open FormalRV.Shor.WindowedLookupAdd
open FormalRV.Shor.MeasUncompute
open FormalRV.Shor.MeasuredLookupUncompute
open FormalRV.Shor.PhaseLookupFixup
open FormalRV.Shor.MeasuredCoherentUncompute
open FormalRV.Shor.MeasuredANDUncompute (conj_outer_product)
open FormalRV.Shor.MeasuredBabbushRead
open FormalRV.Shor.MeasuredBabbushReadChannel
open Matrix

noncomputable section

/-! ## §1. The coherent lookup-add and its reversible twin. -/

/-- **The coherence-preserving count-optimal lookup-add** (a `BaseCom`).  The count-optimal Babbush
    merged-AND read (coherent form, STEP 6) loads `T[addr]` onto the Cuccaro addend
    `addendIdx q_start`, the Cuccaro adder accumulates it, then Gidney's measurement-based uncompute
    (`measWordUncompute` with the concrete `phaseLookup` fixups) clears the addend register — the
    coherence-preserving replacement of the exact-count oracle's decohering `mzList`. -/
def babbushLookupAddCoh (dim w bits q_start : Nat) (T : Nat → Nat) : BaseCom dim :=
  Com.useq (Com.useq
    (babbushReadInPlaceCoh dim w (addendIdx q_start) bits T)
    (Com.embedU (Gate.toUCom dim (cuccaro_n_bit_adder_full bits q_start))))
    (measWordUncompute dim (addendIdx q_start)
      (fun j => phaseLookup dim w (fun v => (T v).testBit j)) bits)

/-- **The reversible twin** — a pure `Gate`: the count-optimal reversible read
    (`babbushReadInPlaceRev`) loads the addend, Cuccaro adds, then the reversible re-read
    (`lookupReadAt`) Bennett-uncomputes the addend (re-XORing `T[addr]` clears it). -/
def babbushLookupAddRev (w bits q_start : Nat) (T : Nat → Nat) : Gate :=
  Gate.seq (Gate.seq
    (babbushReadInPlaceRev w (addendIdx q_start) bits T)
    (cuccaro_n_bit_adder_full bits q_start))
    (lookupReadAt w (addendIdx q_start) bits T)

/-! ## §2. ★ THE HEADLINE — the coherent lookup-add = the reversible twin's conjugation. -/

/-- **★ COHERENCE-PRESERVING COUNT-OPTIMAL LOOKUP-ADD CHANNEL ★.**  On a superposition
    `∑ᵢ αᵢ|eᵢ⟩` of clean-ancilla inputs (ctrl set, address holding `v i`, AND-ladder clean, addend
    register clean), the coherent lookup-add `babbushLookupAddCoh` acts as the reversible twin
    `babbushLookupAddRev`'s unitary conjugation — coefficients and ALL coherences intact.  The
    density-channel weld of the count-optimal read (STEP 6), the Cuccaro adder (which preserves the
    loaded addend so the release's precondition still holds), and the coherence-preserving release. -/
theorem babbushLookupAddCoh_channel
    {dim : Nat} {ι : Type*} (w bits q_start : Nat) (T : Nat → Nat)
    (s : Finset ι) (α : ι → ℂ) (e : ι → Nat → Bool) (v : ι → Nat)
    (hw : 0 < w) (hq : 2 * w < q_start) (hdim : q_start + 2 * bits + 1 ≤ dim)
    (hv : ∀ i ∈ s, v i < 2 ^ w)
    (hctrl : ∀ i ∈ s, e i ulookup_ctrl_idx = true)
    (haddr : ∀ i ∈ s, ∀ k, k < w → e i (ulookup_address_idx k) = (v i).testBit k)
    (hand : ∀ i ∈ s, ∀ k, k < w → e i (ulookup_and_idx k) = false)
    (h_clean : ∀ i ∈ s, ∀ j, j < bits → e i (addendIdx q_start j) = false) :
    c_eval (babbushLookupAddCoh dim w bits q_start T)
        ((∑ i ∈ s, α i • f_to_vec dim (e i)) * (∑ i ∈ s, α i • f_to_vec dim (e i))ᴴ)
      = uc_eval (Gate.toUCom dim (babbushLookupAddRev w bits q_start T))
          * ((∑ i ∈ s, α i • f_to_vec dim (e i)) * (∑ i ∈ s, α i • f_to_vec dim (e i))ᴴ)
          * (uc_eval (Gate.toUCom dim (babbushLookupAddRev w bits q_start T)))ᴴ := by
  -- ════ position / injectivity facts for the addend register ════
  have hpos_lt : ∀ j, j < bits → addendIdx q_start j < dim := fun j hj => by
    unfold addendIdx; omega
  have hpos_high : ∀ j, j < bits → 2 * w < addendIdx q_start j := fun j _ => by
    unfold addendIdx; omega
  have hpos_inj : ∀ j k, j < bits → k < bits →
      addendIdx q_start j = addendIdx q_start k → j = k := fun j k _ _ h => by
    unfold addendIdx at h; omega
  have hinj : ∀ j, j < bits → ∀ k, k < bits → j ≠ k →
      addendIdx q_start j ≠ addendIdx q_start k := fun j _ k _ hjk h => by
    unfold addendIdx at h; omega
  -- ctrl/address/AND-ladder are disjoint from (and below) the addend register
  have hctrl_ne : ∀ k, k < bits → ulookup_ctrl_idx ≠ addendIdx q_start k := fun k _ => by
    unfold ulookup_ctrl_idx addendIdx; omega
  have haddr_ne : ∀ i, i < w → ∀ k, k < bits → ulookup_address_idx i ≠ addendIdx q_start k :=
    fun i _ k _ => by unfold ulookup_address_idx addendIdx; omega
  have hand_ne : ∀ i, i < w → ∀ k, k < bits → ulookup_and_idx i ≠ addendIdx q_start k :=
    fun i _ k _ => by unfold ulookup_and_idx addendIdx; omega
  -- ════ well-typedness ════
  have hwt_readRev : Gate.WellTyped dim (babbushReadInPlaceRev w (addendIdx q_start) bits T) :=
    babbushReadInPlaceRev_wellTyped w bits (addendIdx q_start) T dim hw (by omega)
      (fun j hj => ⟨hpos_lt j hj, hpos_high j hj⟩)
  have hwt_add : Gate.WellTyped dim (cuccaro_n_bit_adder_full bits q_start) :=
    cuccaro_n_bit_adder_full_wellTyped bits q_start dim (by omega)
  have hwt_read : Gate.WellTyped dim (lookupReadAt w (addendIdx q_start) bits T) := by
    apply lookupReadAt_wellTyped w bits (addendIdx q_start) T dim hw (by omega)
    intro j hj; refine ⟨hpos_lt j hj, ?_⟩
    unfold ulookup_and_idx addendIdx; omega
  have hwt_step : Gate.WellTyped dim (babbushLookupAddRev w bits q_start T) :=
    ⟨⟨hwt_readRev, hwt_add⟩, hwt_read⟩
  -- ════ the three per-block intermediate superposition families ════
  set g1 : ι → Nat → Bool :=
    fun i => Gate.applyNat (babbushReadInPlaceRev w (addendIdx q_start) bits T) (e i) with hg1
  set g2 : ι → Nat → Bool :=
    fun i => Gate.applyNat (cuccaro_n_bit_adder_full bits q_start) (g1 i) with hg2
  set g3 : ι → Nat → Bool :=
    fun i => Gate.applyNat (lookupReadAt w (addendIdx q_start) bits T) (g2 i) with hg3
  -- ── g1 register facts: the reversible read agrees with the measured read, whose selection
  --    XORs `T[v]` onto the clean addend and frames everything else ──
  have hg1_eq : ∀ i ∈ s,
      g1 i = EGate.applyNat (babbushReadInPlace w (addendIdx q_start) bits T) (e i) := fun i hi => by
    simp only [hg1]
    exact babbushReadInPlaceRev_agrees w bits (addendIdx q_start) T (e i) hpos_high
      (fun k hk => hand i hi k hk)
  have hsel1 : ∀ i ∈ s,
      (∀ j, j < bits → EGate.applyNat (babbushReadInPlace w (addendIdx q_start) bits T) (e i)
          (addendIdx q_start j) = xor (e i (addendIdx q_start j)) ((T (v i)).testBit j))
      ∧ (∀ p, (∀ j, j < bits → p ≠ addendIdx q_start j) →
          EGate.applyNat (babbushReadInPlace w (addendIdx q_start) bits T) (e i) p = e i p) :=
    fun i hi => babbushReadInPlace_selects w bits T (addendIdx q_start) (e i) (v i) hw (hv i hi)
      (hctrl i hi) (haddr i hi) (hand i hi) hpos_high hpos_inj
  have hg1_ctrl : ∀ i ∈ s, g1 i ulookup_ctrl_idx = true := fun i hi => by
    rw [hg1_eq i hi, (hsel1 i hi).2 _ (fun k hk => hctrl_ne k hk)]; exact hctrl i hi
  have hg1_addr : ∀ i ∈ s, ∀ k, k < w → g1 i (ulookup_address_idx k) = (v i).testBit k :=
    fun i hi k hk => by
      rw [hg1_eq i hi, (hsel1 i hi).2 _ (fun l hl => haddr_ne k hk l hl)]; exact haddr i hi k hk
  have hg1_and : ∀ i ∈ s, ∀ k, k < w → g1 i (ulookup_and_idx k) = false := fun i hi k hk => by
    rw [hg1_eq i hi, (hsel1 i hi).2 _ (fun l hl => hand_ne k hk l hl)]; exact hand i hi k hk
  have hg1_addend : ∀ i ∈ s, ∀ j, j < bits → g1 i (addendIdx q_start j) = (T (v i)).testBit j :=
    fun i hi j hj => by
      rw [hg1_eq i hi, (hsel1 i hi).1 j hj, h_clean i hi j hj, Bool.false_xor]
  -- ── g2 register facts: the Cuccaro adder FRAMES the read registers (all below q_start) and
  --    PRESERVES the loaded addend (it writes the accumulator, not the addend) ──
  have hg2_ctrl : ∀ i ∈ s, g2 i ulookup_ctrl_idx = true := fun i hi => by
    simp only [hg2]
    rw [cuccaro_n_bit_adder_full_frame_below bits q_start (g1 i) _
      (by simp only [ulookup_ctrl_idx]; omega)]
    exact hg1_ctrl i hi
  have hg2_addr : ∀ i ∈ s, ∀ k, k < w → g2 i (ulookup_address_idx k) = (v i).testBit k :=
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
  have hg2_addend : ∀ i ∈ s, ∀ j, j < bits → g2 i (addendIdx q_start j) = (T (v i)).testBit j :=
    fun i hi j hj => by
      simp only [hg2]
      show Gate.applyNat (cuccaro_n_bit_adder_full bits q_start) (g1 i) (q_start + 2 * j + 2) = _
      rw [(cuccaro_n_bit_adder_full_correct bits q_start (g1 i)).2.2 j hj]
      exact hg1_addend i hi j hj
  have hgood2 : ∀ i ∈ s, GoodState w (g2 i) := fun i hi => ⟨hg2_ctrl i hi, hg2_and i hi⟩
  -- ── pointwise fold equalities (keep each stage's superposition in `gₖ i` form) ──
  have f1 : ∀ i, Gate.applyNat (babbushReadInPlaceRev w (addendIdx q_start) bits T) (e i) = g1 i :=
    fun _ => rfl
  have f2 : ∀ i, Gate.applyNat (cuccaro_n_bit_adder_full bits q_start) (g1 i) = g2 i := fun _ => rfl
  have f3 : ∀ i, Gate.applyNat (lookupReadAt w (addendIdx q_start) bits T) (g2 i) = g3 i :=
    fun _ => rfl
  -- ════ THE FOLD: push the superposition through the three blocks ════
  unfold babbushLookupAddCoh
  simp only [c_eval_useq]
  -- read (STEP 6 channel) → the reversible read's conjugation → pushed superposition g1
  rw [babbushReadInPlace_channel w bits (addendIdx q_start) T s α e hw (by omega) hpos_lt hpos_high
        hand,
      conj_push (babbushReadInPlaceRev w (addendIdx q_start) bits T) hwt_readRev s α e]
  simp only [f1]
  -- add (unitary push)
  rw [embedU_gate_on_superposition (cuccaro_n_bit_adder_full bits q_start) hwt_add s α g1]
  simp only [f2]
  -- release (measurement-uncompute = reversible re-read on the loaded superposition)
  rw [measUncompute_eq_reread_on_loaded w bits (addendIdx q_start) T hw (by omega) hpos_lt
        hpos_high hinj s α g2 v hv hgood2 hg2_addr hg2_addend,
      conj_push (lookupReadAt w (addendIdx q_start) bits T) hwt_read s α g2]
  simp only [f3]
  -- ════ REPACKAGE the RHS conjugation as the SAME final superposition ════
  have hstep_apply : ∀ i ∈ s,
      Gate.applyNat (babbushLookupAddRev w bits q_start T) (e i) = g3 i := fun i _ => by
    simp only [babbushLookupAddRev, Gate.applyNat_seq]; rfl
  rw [conj_outer_product (uc_eval (Gate.toUCom dim (babbushLookupAddRev w bits q_start T)))
        (∑ i ∈ s, α i • f_to_vec dim (e i))]
  have hpush : uc_eval (Gate.toUCom dim (babbushLookupAddRev w bits q_start T))
        * (∑ i ∈ s, α i • f_to_vec dim (e i))
      = ∑ i ∈ s, α i • f_to_vec dim (g3 i) := by
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Matrix.mul_smul, uc_eval_toUCom_acts_on_basis dim _ hwt_step (e i), hstep_apply i hi]
  rw [hpush]

/-! ## §3. The Toffoli count via the shared `EGate.tcount`/`EGate.toffoli` API.

    ⚠️ FINDING (honest): the coherence-preserving release in the repo's model, `measWordUncompute`,
    runs ONE per-bit measurement + phase-lookup fixup PER word bit (`bits` fixups total, see
    `MeasuredLookupUncompute.measWordUncompute`).  So its Toffoli content is `bits ×` a single
    phase-lookup fixup — NOT the single shared `O(√(2^w))` fixup of Gidney's real construction.
    The count below is FAITHFUL (each Com fixup's Toffoli = its Gate-level skeleton
    `phaseLookupSkeleton`; the H/CZ/X/measurement are Clifford, T-free), and it shows the release
    term `bits · 2·(2^w−1)` DOMINATES the read+add `(2^w−1) + 2·bits`.  Hence the coherent object
    does NOT preserve the exact ~2.55×10⁹ leading constant (which rides the FREE decohering
    `mzList`); the sub-leading coherence-preserving count needs Gidney's SHARED single-lookup
    release (one fixup, `F(v) = m·T[v]`), a modeling refinement not yet in the repo. -/

/-- The **faithful Toffoli-content twin** (an `EGate`) of `babbushLookupAddCoh`: the count-optimal
    read, the Cuccaro add, and the release's per-bit phase-lookup fixups (`bits` copies of the
    Gate-level twin `phaseLookupSkeleton`).  Counted via the shared `EGate.tcount` API only. -/
def babbushLookupAddCohSkeleton (w bits q_start : Nat) (T : Nat → Nat) : EGate :=
  EGate.seq (EGate.seq
    (babbushReadInPlace w (addendIdx q_start) bits T)
    (EGate.base (cuccaro_n_bit_adder_full bits q_start)))
    ((List.range bits).foldl
      (fun g _ => EGate.seq g (EGate.base (phaseLookupSkeleton w))) (EGate.base Gate.I))

/-- **The LEADING structure = the exact ~2.55×10⁹ per-lookup read+add**: the count-optimal read
    (`2^w − 1`) plus the Cuccaro add (`2·bits`), via the shared API — identical to the free-release
    `mzList` object's per-lookup Toffoli `toffoli_babbushLookupAddAt`. -/
theorem babbushLookupAdd_readAdd_toffoli (w bits q_start : Nat) (T : Nat → Nat) :
    EGate.toffoli (EGate.seq (babbushReadInPlace w (addendIdx q_start) bits T)
        (EGate.base (cuccaro_n_bit_adder_full bits q_start)))
      = (2 ^ w - 1) + 2 * bits := by
  have h2w : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  unfold EGate.toffoli
  have hseq : EGate.tcount (EGate.seq (babbushReadInPlace w (addendIdx q_start) bits T)
      (EGate.base (cuccaro_n_bit_adder_full bits q_start)))
      = EGate.tcount (babbushReadInPlace w (addendIdx q_start) bits T)
        + Gate.tcount (cuccaro_n_bit_adder_full bits q_start) := rfl
  rw [hseq, tcount_babbushReadInPlace, tcount_cuccaro_n_bit_adder_full,
      show 7 * (2 ^ w - 1) + 14 * bits = ((2 ^ w - 1) + 2 * bits) * 7 from by omega,
      Nat.mul_div_cancel _ (by norm_num)]

/-- T-count of a left-fold of constant-T-count `EGate` steps: `n·c` (generic, via the shared
    `EGate.tcount` API — a local copy of the `EHGrayMeasOracle` helper to avoid a backward import). -/
theorem tcount_egate_foldl_const (step : Nat → EGate) (c : Nat)
    (hc : ∀ j, EGate.tcount (step j) = c) :
    ∀ n, EGate.tcount
        ((List.range n).foldl (fun g j => EGate.seq g (step j)) (EGate.base Gate.I)) = n * c := by
  intro n
  induction n with
  | zero => simp [EGate.tcount, Gate.tcount]
  | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hsplit : EGate.tcount
          (EGate.seq ((List.range k).foldl (fun g j => EGate.seq g (step j)) (EGate.base Gate.I))
            (step k))
          = EGate.tcount ((List.range k).foldl (fun g j => EGate.seq g (step j)) (EGate.base Gate.I))
            + EGate.tcount (step k) := rfl
      rw [hsplit, ih, hc k]; ring

/-- T-count of the per-bit release skeleton: `bits · 14·(2^w − 1)` — `bits` phase-lookup fixups. -/
theorem tcount_releaseSkeleton (w bits : Nat) :
    EGate.tcount ((List.range bits).foldl
        (fun g _ => EGate.seq g (EGate.base (phaseLookupSkeleton w))) (EGate.base Gate.I))
      = bits * (14 * (2 ^ w - 1)) :=
  tcount_egate_foldl_const (fun _ => EGate.base (phaseLookupSkeleton w)) (14 * (2 ^ w - 1))
    (fun _ => tcount_phaseLookupSkeleton w) bits

/-- **★ THE FULL FAITHFUL TOFFOLI COUNT ★** via the shared API:
    `(2^w − 1) [read] + 2·bits [add] + bits·(2·(2^w − 1)) [per-bit release]`.  The release term
    (the last summand) is `Ω(bits · 2^w)` and DOMINATES the read+add. -/
theorem babbushLookupAddCohSkeleton_toffoli (w bits q_start : Nat) (T : Nat → Nat) :
    EGate.toffoli (babbushLookupAddCohSkeleton w bits q_start T)
      = (2 ^ w - 1) + 2 * bits + bits * (2 * (2 ^ w - 1)) := by
  have h2w : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  unfold EGate.toffoli babbushLookupAddCohSkeleton
  have hseq : EGate.tcount (EGate.seq (EGate.seq (babbushReadInPlace w (addendIdx q_start) bits T)
        (EGate.base (cuccaro_n_bit_adder_full bits q_start)))
        ((List.range bits).foldl
          (fun g _ => EGate.seq g (EGate.base (phaseLookupSkeleton w))) (EGate.base Gate.I)))
      = (EGate.tcount (babbushReadInPlace w (addendIdx q_start) bits T)
          + Gate.tcount (cuccaro_n_bit_adder_full bits q_start))
        + EGate.tcount ((List.range bits).foldl
            (fun g _ => EGate.seq g (EGate.base (phaseLookupSkeleton w))) (EGate.base Gate.I)) := rfl
  rw [hseq, tcount_babbushReadInPlace, tcount_cuccaro_n_bit_adder_full, tcount_releaseSkeleton,
      show 7 * (2 ^ w - 1) + 14 * bits + bits * (14 * (2 ^ w - 1))
          = ((2 ^ w - 1) + 2 * bits + bits * (2 * (2 ^ w - 1))) * 7 from by ring,
      Nat.mul_div_cancel _ (by norm_num)]

/-- **The finding, at the RSA-2048 canonical schedule** (`w = wEmax+wMmax = 10`, `bits = n = 2048`):
    the coherent object's per-lookup Toffoli count is `4 195 327`, whereas the exact ~2.55×10⁹
    read+add leading structure is `5 119` — the per-bit release inflates the per-lookup cost by
    ~820×.  This makes precise that the repo's per-bit measurement-uncompute release does NOT
    preserve the exact leading constant (Gidney's shared single-lookup release would). -/
theorem babbushLookupAddCoh_rsa2048_finding (q_start : Nat) (T : Nat → Nat) :
    EGate.toffoli (babbushLookupAddCohSkeleton 10 2048 q_start T) = 4195327
    ∧ EGate.toffoli (EGate.seq (babbushReadInPlace 10 (addendIdx q_start) 2048 T)
        (EGate.base (cuccaro_n_bit_adder_full 2048 q_start))) = 5119 := by
  refine ⟨?_, ?_⟩
  · rw [babbushLookupAddCohSkeleton_toffoli]; norm_num
  · rw [babbushLookupAdd_readAdd_toffoli]; norm_num

end

/-! ## §4. Kernel-cleanliness gates. -/

#verify_clean babbushLookupAddCoh_channel
#verify_clean babbushLookupAdd_readAdd_toffoli
#verify_clean babbushLookupAddCohSkeleton_toffoli
#verify_clean babbushLookupAddCoh_rsa2048_finding

end FormalRV.Shor.MeasuredBabbushLookupAddChannel
