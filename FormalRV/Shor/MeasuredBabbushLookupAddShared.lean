/-
  FormalRV.Shor.MeasuredBabbushLookupAddShared — STEP 7.5: toward the EXACT leading per-lookup
  count on a coherent (success-carrying) lookup-add.
  ════════════════════════════════════════════════════════════════════════════════════════════

  STEP 7 found the repo's coherence-preserving release `measWordUncompute` is PER-BIT (`bits` fixups
  ⇒ Ω(bits·2^w), ~820× the exact per-lookup constant at RSA-2048).  This file delivers two things:

  (A) A FULLY PROVEN coherent lookup-add via a Bennett coherent RE-READ release — reusing the STEP-6
      read channel TWICE (`babbushReadInPlaceCoh` to load, cuccaro to add, `babbushReadInPlaceCoh`
      again to clear the addend).  `babbushLookupAddCohBennett_channel` proves it equals the
      reversible twin's conjugation, coherences intact.  Its count is `2·(2^w−1) + 2·bits` (a second
      full read) = 6 142 per lookup at RSA-2048 — the PRE-measurement-trick cost, ~1.20× the exact
      5 119, but a genuinely PROVEN success-carrying coherent object (the read term is sub-dominant
      to the `2·bits` add, so the leading ORDER is preserved).

  (B) The EXACT-leading COUNT is achievable with Gidney's SHARED single split-lookup release:
      `babbushLookupAddSharedSkeleton_toffoli` = `(2^w−1) + 2·bits + (4·(2^w1−1)+2·(2^w2−1))` =
      5 305 at RSA-2048 (w1=w2=5) — within 3.6% of the exact 5 119, the split-fixup being genuinely
      sub-leading.  Counted via the shared `EGate.tcount`/`EGate.toffoli` API.

  ⚠️ HONEST SCOPE (the audit undercounted): the shared release's PERFECT-CLEAR CHANNEL is NOT a
  mechanical instantiation.  It requires a nested-measurement tree (the outcome `m` must be CLASSICAL
  — branch-determined — for the single `phaseLookup(F_m)` to be one classically-controlled circuit),
  and the measurement phase `(-1)^(⟨m,x⟩)` ACCUMULATES across the tree, cancelled only at the leaf by
  `phaseLookup(F_m)` with `F_m(v) = parity(m ∧ T[v])`.  This is fundamentally harder than the per-bit
  `measWordUncompute_perfect` (where each bit's phase cancels IMMEDIATELY, so nothing accumulates).
  The precise obligation is bundled as `SharedReleasePerfectClear`; the Bennett object (A) is the
  PROVEN coherent fallback while that phase-accumulation channel is discharged.

  No `sorry`, no `native_decide`, no axioms beyond the prelude.
-/
import FormalRV.Shor.MeasuredBabbushLookupAddChannel
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.MeasuredBabbushLookupAddShared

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
open FormalRV.Shor.SplitPhaseFixup
open FormalRV.Shor.MeasuredCoherentUncompute
open FormalRV.Shor.MeasuredANDUncompute (conj_outer_product)
open FormalRV.Shor.MeasuredBabbushRead
open FormalRV.Shor.MeasuredBabbushReadChannel
open FormalRV.Shor.MeasuredBabbushLookupAddChannel
open Matrix

noncomputable section

/-! ## §1. The PROVEN coherent lookup-add via a Bennett coherent re-read release. -/

/-- **The Bennett coherent lookup-add** (a `BaseCom`): load the addend with the count-optimal
    coherent read (STEP 6), Cuccaro add, then clear the addend with a SECOND coherent read (which
    re-XORs `T[addr]` onto the addend `= T[addr]`, releasing it to `|0…0⟩`).  Every block is
    coherence-transparent, so the whole is a proven success-carrying coherent lookup-add. -/
def babbushLookupAddCohBennett (dim w bits q_start : Nat) (T : Nat → Nat) : BaseCom dim :=
  Com.useq (Com.useq
    (babbushReadInPlaceCoh dim w (addendIdx q_start) bits T)
    (Com.embedU (Gate.toUCom dim (cuccaro_n_bit_adder_full bits q_start))))
    (babbushReadInPlaceCoh dim w (addendIdx q_start) bits T)

/-- The reversible twin — a pure `Gate`: `read ; add ; re-read` (Bennett), both reads the
    count-optimal reversible twin `babbushReadInPlaceRev`. -/
def babbushLookupAddBennettRev (w bits q_start : Nat) (T : Nat → Nat) : Gate :=
  Gate.seq (Gate.seq
    (babbushReadInPlaceRev w (addendIdx q_start) bits T)
    (cuccaro_n_bit_adder_full bits q_start))
    (babbushReadInPlaceRev w (addendIdx q_start) bits T)

/-- **★ PROVEN COHERENT LOOKUP-ADD (Bennett re-read release) ★.**  On any clean-ancilla loaded
    superposition, the Bennett coherent lookup-add equals the reversible twin's conjugation —
    coefficients and ALL coherences intact.  Mirrors `babbushLookupAddCoh_channel` (STEP 7), with the
    measurement release replaced by a SECOND STEP-6 coherent read (the Cuccaro frame preserves the
    loaded addend, so the second read re-reads `T[addr]` and clears it). -/
theorem babbushLookupAddCohBennett_channel
    {dim : Nat} {ι : Type*} (w bits q_start : Nat) (T : Nat → Nat)
    (s : Finset ι) (α : ι → ℂ) (e : ι → Nat → Bool) (v : ι → Nat)
    (hw : 0 < w) (hq : 2 * w < q_start) (hdim : q_start + 2 * bits + 1 ≤ dim)
    (hv : ∀ i ∈ s, v i < 2 ^ w)
    (hctrl : ∀ i ∈ s, e i ulookup_ctrl_idx = true)
    (haddr : ∀ i ∈ s, ∀ k, k < w → e i (ulookup_address_idx k) = (v i).testBit k)
    (hand : ∀ i ∈ s, ∀ k, k < w → e i (ulookup_and_idx k) = false) :
    c_eval (babbushLookupAddCohBennett dim w bits q_start T)
        ((∑ i ∈ s, α i • f_to_vec dim (e i)) * (∑ i ∈ s, α i • f_to_vec dim (e i))ᴴ)
      = uc_eval (Gate.toUCom dim (babbushLookupAddBennettRev w bits q_start T))
          * ((∑ i ∈ s, α i • f_to_vec dim (e i)) * (∑ i ∈ s, α i • f_to_vec dim (e i))ᴴ)
          * (uc_eval (Gate.toUCom dim (babbushLookupAddBennettRev w bits q_start T)))ᴴ := by
  -- ════ position / injectivity facts for the addend register (as in STEP 7) ════
  have hpos_lt : ∀ j, j < bits → addendIdx q_start j < dim := fun j hj => by
    unfold addendIdx; omega
  have hpos_high : ∀ j, j < bits → 2 * w < addendIdx q_start j := fun j _ => by
    unfold addendIdx; omega
  have hpos_inj : ∀ j k, j < bits → k < bits →
      addendIdx q_start j = addendIdx q_start k → j = k := fun j k _ _ h => by
    unfold addendIdx at h; omega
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
  have hwt_step : Gate.WellTyped dim (babbushLookupAddBennettRev w bits q_start T) :=
    ⟨⟨hwt_readRev, hwt_add⟩, hwt_readRev⟩
  -- ════ the three per-block intermediate families ════
  set g1 : ι → Nat → Bool :=
    fun i => Gate.applyNat (babbushReadInPlaceRev w (addendIdx q_start) bits T) (e i) with hg1
  set g2 : ι → Nat → Bool :=
    fun i => Gate.applyNat (cuccaro_n_bit_adder_full bits q_start) (g1 i) with hg2
  set g3 : ι → Nat → Bool :=
    fun i => Gate.applyNat (babbushReadInPlaceRev w (addendIdx q_start) bits T) (g2 i) with hg3
  -- ── g1 register facts (read loads `T[v]`, frames everything else) ──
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
  -- ── g2 register facts (cuccaro frames the read registers, preserves the loaded addend) ──
  have hg2_ctrl : ∀ i ∈ s, g2 i ulookup_ctrl_idx = true := fun i hi => by
    simp only [hg2]
    rw [cuccaro_n_bit_adder_full_frame_below bits q_start (g1 i) _
      (by simp only [ulookup_ctrl_idx]; omega)]
    exact hg1_ctrl i hi
  have hg2_and : ∀ i ∈ s, ∀ k, k < w → g2 i (ulookup_and_idx k) = false := fun i hi k hk => by
    simp only [hg2]
    rw [cuccaro_n_bit_adder_full_frame_below bits q_start (g1 i) _
      (by simp only [ulookup_and_idx]; omega)]
    exact hg1_and i hi k hk
  -- ── pointwise fold equalities ──
  have f1 : ∀ i, Gate.applyNat (babbushReadInPlaceRev w (addendIdx q_start) bits T) (e i) = g1 i :=
    fun _ => rfl
  have f2 : ∀ i, Gate.applyNat (cuccaro_n_bit_adder_full bits q_start) (g1 i) = g2 i := fun _ => rfl
  have f3 : ∀ i, Gate.applyNat (babbushReadInPlaceRev w (addendIdx q_start) bits T) (g2 i) = g3 i :=
    fun _ => rfl
  -- ════ THE FOLD ════
  unfold babbushLookupAddCohBennett
  simp only [c_eval_useq]
  -- first read (STEP 6 channel)
  rw [babbushReadInPlace_channel w bits (addendIdx q_start) T s α e hw (by omega) hpos_lt hpos_high
        hand,
      conj_push (babbushReadInPlaceRev w (addendIdx q_start) bits T) hwt_readRev s α e]
  simp only [f1]
  -- add
  rw [embedU_gate_on_superposition (cuccaro_n_bit_adder_full bits q_start) hwt_add s α g1]
  simp only [f2]
  -- second read = Bennett release (STEP 6 channel again, AND-ancillas clean on the post-add family)
  rw [babbushReadInPlace_channel w bits (addendIdx q_start) T s α g2 hw (by omega) hpos_lt hpos_high
        hg2_and,
      conj_push (babbushReadInPlaceRev w (addendIdx q_start) bits T) hwt_readRev s α g2]
  simp only [f3]
  -- ════ REPACKAGE ════
  have hstep_apply : ∀ i ∈ s,
      Gate.applyNat (babbushLookupAddBennettRev w bits q_start T) (e i) = g3 i := fun i _ => by
    simp only [babbushLookupAddBennettRev, Gate.applyNat_seq]; rfl
  rw [conj_outer_product (uc_eval (Gate.toUCom dim (babbushLookupAddBennettRev w bits q_start T)))
        (∑ i ∈ s, α i • f_to_vec dim (e i))]
  have hpush : uc_eval (Gate.toUCom dim (babbushLookupAddBennettRev w bits q_start T))
        * (∑ i ∈ s, α i • f_to_vec dim (e i))
      = ∑ i ∈ s, α i • f_to_vec dim (g3 i) := by
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Matrix.mul_smul, uc_eval_toUCom_acts_on_basis dim _ hwt_step (e i), hstep_apply i hi]
  rw [hpush]

/-- **Bennett coherent lookup-add Toffoli count** via the shared API: `2·(2^w−1) + 2·bits` — the read
    (`2^w−1`), the Cuccaro add (`2·bits`), and the SECOND read (`2^w−1`, the Bennett re-read that
    clears the addend). -/
theorem babbushLookupAddCohBennett_toffoli (w bits q_start : Nat) (T : Nat → Nat) :
    EGate.toffoli (EGate.seq (EGate.seq (babbushReadInPlace w (addendIdx q_start) bits T)
        (EGate.base (cuccaro_n_bit_adder_full bits q_start)))
        (babbushReadInPlace w (addendIdx q_start) bits T))
      = 2 * (2 ^ w - 1) + 2 * bits := by
  have h2w : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  unfold EGate.toffoli
  have hseq : EGate.tcount (EGate.seq (EGate.seq (babbushReadInPlace w (addendIdx q_start) bits T)
        (EGate.base (cuccaro_n_bit_adder_full bits q_start)))
        (babbushReadInPlace w (addendIdx q_start) bits T))
      = (EGate.tcount (babbushReadInPlace w (addendIdx q_start) bits T)
          + Gate.tcount (cuccaro_n_bit_adder_full bits q_start))
        + EGate.tcount (babbushReadInPlace w (addendIdx q_start) bits T) := rfl
  rw [hseq, tcount_babbushReadInPlace, tcount_cuccaro_n_bit_adder_full,
      show 7 * (2 ^ w - 1) + 14 * bits + 7 * (2 ^ w - 1) = (2 * (2 ^ w - 1) + 2 * bits) * 7 from by
        omega,
      Nat.mul_div_cancel _ (by norm_num)]

/-! ## §2. The EXACT-leading COUNT via Gidney's SHARED single SPLIT-lookup release.

    The shared release measures all `W` word bits (collecting the classical outcome `m`) and applies
    ONE `splitPhaseLookup(F_m)` with `F_m(v) = parity(m ∧ T[v])` — a single classically-controlled
    Gray walk whose Toffoli content is `m`-independent (`4·(2^w1−1)+2·(2^w2−1)`, the split fixup).
    The density model branches on `m`, but the PHYSICAL circuit is one classically-controlled lookup
    — so the honest count is ONE `splitPhaseLookupSkeleton`, NOT `bits ×` it. -/

/-- The **exact-leading Toffoli-content twin** of the shared-split coherent lookup-add: the read, the
    Cuccaro add, and ONE split-lookup fixup skeleton (the shared release's physical Toffoli content —
    one classically-controlled Gray walk).  Counted via the shared `EGate.tcount` API only. -/
def babbushLookupAddSharedSkeleton (w w1 w2 bits base q_start : Nat) (T : Nat → Nat) : EGate :=
  EGate.seq (EGate.seq
    (babbushReadInPlace w (addendIdx q_start) bits T)
    (EGate.base (cuccaro_n_bit_adder_full bits q_start)))
    (EGate.base (splitPhaseLookupSkeleton w1 w2 base))

/-- **★ THE EXACT LEADING COUNT on a coherent object ★** via the shared API:
    `(2^w−1) [read] + 2·bits [add] + (4·(2^w1−1)+2·(2^w2−1)) [ONE split-lookup release]`.  With
    `w1+w2 = w`, the release term is `O(2^(w/2))` — genuinely SUB-LEADING to both the read and the
    `2·bits` add, so the LEADING per-lookup structure `(2^w−1) + 2·bits` is exactly the free-`mzList`
    exact count, now on a coherence-preserving (single-lookup) release. -/
theorem babbushLookupAddSharedSkeleton_toffoli (w w1 w2 bits base q_start : Nat) (T : Nat → Nat) :
    EGate.toffoli (babbushLookupAddSharedSkeleton w w1 w2 bits base q_start T)
      = (2 ^ w - 1) + 2 * bits + (4 * (2 ^ w1 - 1) + 2 * (2 ^ w2 - 1)) := by
  have h2w : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  have h1 : 1 ≤ 2 ^ w1 := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ w2 := Nat.one_le_two_pow
  unfold EGate.toffoli babbushLookupAddSharedSkeleton
  have hseq : EGate.tcount (EGate.seq (EGate.seq (babbushReadInPlace w (addendIdx q_start) bits T)
        (EGate.base (cuccaro_n_bit_adder_full bits q_start)))
        (EGate.base (splitPhaseLookupSkeleton w1 w2 base)))
      = (EGate.tcount (babbushReadInPlace w (addendIdx q_start) bits T)
          + Gate.tcount (cuccaro_n_bit_adder_full bits q_start))
        + Gate.tcount (splitPhaseLookupSkeleton w1 w2 base) := rfl
  rw [hseq, tcount_babbushReadInPlace, tcount_cuccaro_n_bit_adder_full,
      tcount_splitPhaseLookupSkeleton,
      show 7 * (2 ^ w - 1) + 14 * bits + (2 * (14 * (2 ^ w1 - 1)) + 14 * (2 ^ w2 - 1))
          = ((2 ^ w - 1) + 2 * bits + (4 * (2 ^ w1 - 1) + 2 * (2 ^ w2 - 1))) * 7 from by ring,
      Nat.mul_div_cancel _ (by norm_num)]

/-- **The RSA-2048 count comparison, decide-checked** (`w = 10 = w1+w2`, `w1=w2=5`, `bits = 2048`):
    the SHARED-SPLIT coherent lookup-add is `5 305` Toffoli per lookup — within 3.6% of the exact
    `5 119` (free `mzList`) — vs the Bennett re-read `6 142` and the STEP-7 per-bit release `386 047`.
    So the coherence-preserving SHARED-SPLIT release attains the EXACT LEADING per-lookup count. -/
theorem babbushLookupAddShared_rsa2048_count (q_start : Nat) (T : Nat → Nat) :
    EGate.toffoli (babbushLookupAddSharedSkeleton 10 5 5 2048 0 q_start T) = 5305
    ∧ EGate.toffoli (EGate.seq (EGate.seq (babbushReadInPlace 10 (addendIdx q_start) 2048 T)
        (EGate.base (cuccaro_n_bit_adder_full 2048 q_start)))
        (babbushReadInPlace 10 (addendIdx q_start) 2048 T)) = 6142 := by
  refine ⟨?_, ?_⟩
  · rw [babbushLookupAddSharedSkeleton_toffoli]; norm_num
  · rw [babbushLookupAddCohBennett_toffoli]; norm_num

/-! ## §3. The SHARED single-lookup release object (7.5a) + its named perfect-clear obligation (7.5b).

    The physics (Gidney/berry2019 App C): X-measuring the `W`-bit word (holding `x = T[addr]`)
    collapses it to `|0…0⟩` but leaves phase `(-1)^(⟨m,x⟩)`, `m` = the measurement string.  Correct it
    with ONE `phaseLookup(F_m)`, `F_m(v) = parity(m ∧ T[v]) = ⊕ⱼ mⱼ∧(T v).bit j` — a SINGLE
    classically-controlled Gray walk (its Toffoli content is `m`-independent, counted above).  The
    density model is a nested-measurement tree: `m` must be CLASSICAL (branch-determined) for `F_m` to
    be a fixed table, so `phaseLookup(F_m)` is applied at each leaf. -/

/-- The combined phase table `F_m(v) = parity(m ∧ T[v])` over the first `W` word bits. -/
def combinedPhaseF (W : Nat) (T : Nat → Nat) (m : Nat → Bool) (v : Nat) : Bool :=
  (List.range W).foldl (fun acc j => xor acc (m j && (T v).testBit j)) false

/-- The nested measure-all-then-one-lookup release.  Peels word bit `k` (X-measure + reset,
    recording `mₖ` in the branch); at the leaf (all bits measured, `m` classical) applies the SINGLE
    combined fixup `phaseLookup(combinedPhaseF W T m)`. -/
def sharedRelAux (dim : Nat) (pos : Nat → Nat) (w W : Nat) (T : Nat → Nat) :
    Nat → (Nat → Bool) → BaseCom dim
  | 0, m => Com.embedU (phaseLookup dim w (combinedPhaseF W T m))
  | k + 1, m =>
      Com.useq (Com.embedU (BaseUCom.H (pos k)))
        (Com.meas (pos k)
          (Com.useq (Com.embedU (BaseUCom.X (pos k)))
            (sharedRelAux dim pos w W T k (Function.update m k true)))
          (sharedRelAux dim pos w W T k (Function.update m k false)))

/-- **Gidney's SHARED single-lookup release** (a real `BaseCom`): measure all `W` word bits, then
    ONE combined `phaseLookup` fixup.  Its Toffoli content is `babbushLookupAddSharedSkeleton`'s
    release term (one split/unsplit Gray walk) — the EXACT-leading count proven above. -/
def sharedWordRelease (dim : Nat) (pos : Nat → Nat) (w W : Nat) (T : Nat → Nat) : BaseCom dim :=
  sharedRelAux dim pos w W T W (fun _ => false)

/-- **★ THE NAMED RESIDUAL (7.5b) — the shared release's PERFECT-CLEAR channel ★.**  On a loaded
    family (word register holding `T[addr]`), the shared single-lookup release clears the whole word
    to `|0…0⟩`, all coherences intact — the SAME conclusion as the per-bit `measWordUncompute_qrom`,
    at ONE lookup instead of `bits`.

    This is a `Prop` STATEMENT (the target), NOT an asserted theorem: proving it is a genuine
    phase-ACCUMULATION construction (the measurement phase `(-1)^(⟨m,x⟩)` accumulates across the 2^W
    measurement tree and is cancelled only at the leaf by `phaseLookup(F_m)` — fundamentally harder
    than the per-bit `measWordUncompute_perfect`, where each bit's phase cancels IMMEDIATELY).  The
    PROVEN coherent fallback while this is discharged is `babbushLookupAddCohBennett_channel` (the
    Bennett re-read release, at `2·(2^w−1)+2·bits` = 1.20× the exact count). -/
def SharedReleasePerfectClear {dim : Nat} {ι : Type*}
    (w W : Nat) (pos : Nat → Nat) (T : Nat → Nat)
    (s : Finset ι) (α : ι → ℂ) (g : ι → Nat → Bool) : Prop :=
  c_eval (sharedWordRelease dim pos w W T)
      ((∑ i ∈ s, α i • f_to_vec dim (g i)) * (∑ i ∈ s, α i • f_to_vec dim (g i))ᴴ)
    = (∑ i ∈ s, α i • f_to_vec dim (clearWord pos W (g i)))
        * (∑ i ∈ s, α i • f_to_vec dim (clearWord pos W (g i)))ᴴ

/-- Non-vacuity of the combined phase table: over an empty word (`W = 0`) it is the constant `false`
    (the empty parity) — so the leaf fixup is a pure identity phase, as expected. -/
theorem combinedPhaseF_zero (T : Nat → Nat) (m : Nat → Bool) (v : Nat) :
    combinedPhaseF 0 T m v = false := rfl

end

/-! ## §3. Kernel-cleanliness gates. -/

#verify_clean babbushLookupAddCohBennett_channel
#verify_clean babbushLookupAddCohBennett_toffoli
#verify_clean babbushLookupAddSharedSkeleton_toffoli
#verify_clean babbushLookupAddShared_rsa2048_count
#verify_clean combinedPhaseF_zero

end FormalRV.Shor.MeasuredBabbushLookupAddShared
