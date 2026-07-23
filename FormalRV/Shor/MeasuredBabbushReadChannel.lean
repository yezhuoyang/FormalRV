/-
  FormalRV.Shor.MeasuredBabbushReadChannel — the COHERENCE-TRANSPARENCY of the
  count-optimal Babbush merged-AND QROM read.
  ════════════════════════════════════════════════════════════════════════════════════════════

  STEP 6 of the exact-constant weld.  `MeasuredBabbushRead.babbushReadInPlace` is the count-optimal
  (`2^w − 1` Toffoli) unary-iteration QROM read, but it is proven correct only at the VALUE
  (single-basis-state) level (`babbushReadInPlace_selects`): every internal `EGate.mz (cIdx d)`
  clears the level-`d` AND ancilla, which at that point holds `ctrl ∧ addr_d` — a DATA-DEPENDENT
  value.  A naive Z-basis measure-and-reset of that ancilla (`EGateToUnitaryBridge.measReset`)
  reveals which-path information about the address and DECOHERES the QPE control register.

  This file proves the read is COHERENCE-TRANSPARENT once the `mz` is realised as Gidney's
  X-basis measurement with the classically-controlled `CZ` phase fixup (`measANDUncompute`, the
  merged-AND uncompute atom `measANDUncompute_perfect`): on an ARBITRARY superposition of
  clean-ladder loaded states, the coherent measured read's density channel equals the reversible
  twin's unitary conjugation — coefficients and ALL off-diagonal coherences `|gᵢ⟩⟨gⱼ|` intact.

    • `unaryQROMPosRev`         — the reversible twin: `unaryQROMPos` with every internal
      `EGate.mz (cIdx d)` replaced by the reversible `Gate.CCX ctrl (aIdx d) (cIdx d)` that clears
      the same `ctrl ∧ addr_d`.  A pure `Gate` (the pos-mapped mirror of
      `ModExpAtUnmul.unaryQROMAtRev`).
    • `unaryQROMPosRev_agrees`  — value agreement with the measured `unaryQROMPos` on clean inputs.
    • `unaryQROMPosCoh`         — the COHERENT measured read: `unaryQROMPos` with every internal
      `EGate.mz (cIdx d)` realised as `measANDUncompute dim ctrl (aIdx d) (cIdx d)`.  A `BaseCom`.
    • `unaryQROMPosCoh_channel` — **THE HEADLINE**: on a superposition family whose every branch is
      clean-ancilla, the coherent read's channel = the reversible twin's conjugation.  Proven by
      induction on the merged-AND depth, applying `measANDUncompute_perfect` at each node.
    • `babbushReadInPlace_channel` — the in-place instantiation.

  No `sorry`, no `native_decide`, no axioms beyond the prelude.
-/
import FormalRV.Shor.MeasuredBabbushRead
import FormalRV.Shor.MeasuredANDUncompute
import FormalRV.Arithmetic.Correctness
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.MeasuredBabbushReadChannel

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Framework.BaseCom
open FormalRV.Shor.WindowedCircuit FormalRV.Shor.WindowedLookupAdd
open FormalRV.Shor.MeasUncompute
open FormalRV.Shor.MeasUncomputeValue
open FormalRV.Shor.MeasUncomputeAt
open FormalRV.Shor.MeasuredBabbushRead
open FormalRV.Shor.MeasuredANDUncompute
open FormalRV.Shor.SplitPhaseFixup (cxGates_wellTyped)
open Matrix

noncomputable section

/-! ## §1. Local density push-through helpers (self-contained, no heavy imports).

    Two small repackaging lemmas — the same content as
    `MeasuredCoherentUncompute.embedU_gate_on_superposition` and
    `MeasuredCoherentCircuit.conj_eq_pushed_superposition`, re-proven here to keep the import
    surface minimal. -/

/-- **Embedded well-typed gate on a superposition.**  `c_eval (embedU (toUCom G))` sends
    `(∑ αᵢ|gᵢ⟩)(…)ᴴ` to `(∑ αᵢ|applyNat G gᵢ⟩)(…)ᴴ`. -/
theorem embedU_push {dim : Nat} {ι : Type*} (G : Gate) (hwt : Gate.WellTyped dim G)
    (s : Finset ι) (α : ι → ℂ) (g : ι → Nat → Bool) :
    c_eval (Com.embedU (Gate.toUCom dim G))
        ((∑ i ∈ s, α i • f_to_vec dim (g i)) * (∑ i ∈ s, α i • f_to_vec dim (g i))ᴴ)
      = (∑ i ∈ s, α i • f_to_vec dim (Gate.applyNat G (g i)))
          * (∑ i ∈ s, α i • f_to_vec dim (Gate.applyNat G (g i)))ᴴ := by
  have hpush : uc_eval (Gate.toUCom dim G) * (∑ i ∈ s, α i • f_to_vec dim (g i))
      = ∑ i ∈ s, α i • f_to_vec dim (Gate.applyNat G (g i)) := by
    rw [Matrix.mul_sum]; refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Matrix.mul_smul, uc_eval_toUCom_acts_on_basis dim G hwt (g i)]
  rw [c_eval_embedU, conj_outer_product (uc_eval (Gate.toUCom dim G))
        (∑ i ∈ s, α i • f_to_vec dim (g i)), hpush]

/-- **Conjugation by a well-typed gate's unitary = the pushed superposition's outer product.** -/
theorem conj_push {dim : Nat} {ι : Type*} (G : Gate) (hwt : Gate.WellTyped dim G)
    (s : Finset ι) (α : ι → ℂ) (g : ι → Nat → Bool) :
    uc_eval (Gate.toUCom dim G)
        * ((∑ i ∈ s, α i • f_to_vec dim (g i)) * (∑ i ∈ s, α i • f_to_vec dim (g i))ᴴ)
        * (uc_eval (Gate.toUCom dim G))ᴴ
      = (∑ i ∈ s, α i • f_to_vec dim (Gate.applyNat G (g i)))
          * (∑ i ∈ s, α i • f_to_vec dim (Gate.applyNat G (g i)))ᴴ := by
  have hpush : uc_eval (Gate.toUCom dim G) * (∑ i ∈ s, α i • f_to_vec dim (g i))
      = ∑ i ∈ s, α i • f_to_vec dim (Gate.applyNat G (g i)) := by
    rw [Matrix.mul_sum]; refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Matrix.mul_smul, uc_eval_toUCom_acts_on_basis dim G hwt (g i)]
  rw [conj_outer_product (uc_eval (Gate.toUCom dim G))
        (∑ i ∈ s, α i • f_to_vec dim (g i)), hpush]

/-! ## §2. The reversible twin of the position-mapped Babbush read. -/

/-- **Reversible mirror of `unaryQROMPos`** (a pure `Gate`, no `EGate.mz`).  Each measured
    `EGate.mz (cIdx d)` is replaced by the reversible `Gate.CCX ctrl (aIdx d) (cIdx d)`, which
    clears the level-`d` ancilla (holding `ctrl ∧ addr_d` at that point) back to `false`.  The
    position-mapped mirror of `ModExpAtUnmul.unaryQROMAtRev`. -/
def unaryQROMPosRev (aIdx cIdx pos : Nat → Nat) (W : Nat) (T : Nat → Nat) :
    Nat → Nat → Nat → Gate
  | 0,     ctrl, base =>
      cx_gates_from_indices ctrl (wordCnotsAt pos W (T base))
  | d + 1, ctrl, base =>
      Gate.seq (Gate.seq (Gate.seq (Gate.seq (Gate.seq
        (Gate.CCX ctrl (aIdx d) (cIdx d))
        (unaryQROMPosRev aIdx cIdx pos W T d (cIdx d) (base + 2 ^ d)))
        (Gate.CX ctrl (cIdx d)))
        (unaryQROMPosRev aIdx cIdx pos W T d (cIdx d) base))
        (Gate.CX ctrl (cIdx d)))
        (Gate.CCX ctrl (aIdx d) (cIdx d))

/-- Index/distinctness context for the position-mapped read at control `ctrl`, depth `d`.
    The pos-mapped mirror of `ModExpAtUnmul.QROMRevWT`. -/
structure QROMPosCtx (aIdx cIdx pos : Nat → Nat) (W dim d ctrl : Nat) : Prop where
  ctrl_lt   : ctrl < dim
  addr_lt   : ∀ i, i < d → aIdx i < dim
  anc_lt    : ∀ i, i < d → cIdx i < dim
  word_lt   : ∀ j, j < W → pos j < dim
  ctrl_addr : ∀ i, i < d → ctrl ≠ aIdx i
  ctrl_anc  : ∀ i, i < d → ctrl ≠ cIdx i
  ctrl_word : ∀ j, j < W → ctrl ≠ pos j
  addr_anc  : ∀ i i', i < d → i' < d → aIdx i ≠ cIdx i'
  addr_word : ∀ i j, i < d → j < W → aIdx i ≠ pos j
  anc_word  : ∀ i j, i < d → j < W → cIdx i ≠ pos j

/-- The shrunk context for the two depth-`d` sub-calls (control `cIdx d`). -/
theorem QROMPosCtx.rec_down (aIdx cIdx pos : Nat → Nat) (W dim d ctrl : Nat)
    (hc_inj : ∀ i i', cIdx i = cIdx i' → i = i')
    (H : QROMPosCtx aIdx cIdx pos W dim (d + 1) ctrl) :
    QROMPosCtx aIdx cIdx pos W dim d (cIdx d) := by
  have hlt := Nat.lt_succ_self d
  refine ⟨H.anc_lt d hlt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun i hi => H.addr_lt i (Nat.lt_succ_of_lt hi)
  · exact fun i hi => H.anc_lt i (Nat.lt_succ_of_lt hi)
  · exact fun j hj => H.word_lt j hj
  · exact fun i hi => Ne.symm (H.addr_anc i d (Nat.lt_succ_of_lt hi) hlt)
  · exact fun i hi h => by have := hc_inj d i h; omega
  · exact fun j hj => H.anc_word d j hlt hj
  · exact fun i i' hi hi' => H.addr_anc i i' (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hi')
  · exact fun i j hi hj => H.addr_word i j (Nat.lt_succ_of_lt hi) hj
  · exact fun i j hi hj => H.anc_word i j (Nat.lt_succ_of_lt hi) hj

/-- **`unaryQROMPosRev` is well-typed** under `QROMPosCtx`. -/
theorem unaryQROMPosRev_wellTyped (aIdx cIdx pos : Nat → Nat) (W : Nat) (T : Nat → Nat)
    (dim : Nat) (hdim : 0 < dim) (hc_inj : ∀ i i', cIdx i = cIdx i' → i = i') :
    ∀ (d ctrl base : Nat), QROMPosCtx aIdx cIdx pos W dim d ctrl →
      Gate.WellTyped dim (unaryQROMPosRev aIdx cIdx pos W T d ctrl base)
  | 0, ctrl, base, H => by
      show Gate.WellTyped dim (cx_gates_from_indices ctrl (wordCnotsAt pos W (T base)))
      apply cxGates_wellTyped dim ctrl _ (by omega) H.ctrl_lt
      intro t ht
      obtain ⟨j, hj, _, rfl⟩ := (mem_wordCnotsAt pos W (T base) t).mp ht
      exact ⟨H.word_lt j hj, H.ctrl_word j hj⟩
  | d + 1, ctrl, base, H => by
      have hlt := Nat.lt_succ_self d
      have hcd_lt  : cIdx d < dim := H.anc_lt d hlt
      have had_lt  : aIdx d < dim := H.addr_lt d hlt
      have hctrl_ad : ctrl ≠ aIdx d := H.ctrl_addr d hlt
      have hctrl_cd : ctrl ≠ cIdx d := H.ctrl_anc d hlt
      have had_cd  : aIdx d ≠ cIdx d := H.addr_anc d d hlt hlt
      have Hrec : QROMPosCtx aIdx cIdx pos W dim d (cIdx d) :=
        QROMPosCtx.rec_down aIdx cIdx pos W dim d ctrl hc_inj H
      refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · exact ⟨H.ctrl_lt, had_lt, hcd_lt, hctrl_ad, hctrl_cd, had_cd⟩
      · exact unaryQROMPosRev_wellTyped aIdx cIdx pos W T dim hdim hc_inj d (cIdx d)
          (base + 2 ^ d) Hrec
      · exact ⟨H.ctrl_lt, hcd_lt, hctrl_cd⟩
      · exact unaryQROMPosRev_wellTyped aIdx cIdx pos W T dim hdim hc_inj d (cIdx d) base Hrec
      · exact ⟨H.ctrl_lt, hcd_lt, hctrl_cd⟩
      · exact ⟨H.ctrl_lt, had_lt, hcd_lt, hctrl_ad, hctrl_cd, had_cd⟩

/-! ## §3. The reversible twin AGREES with the measured `unaryQROMPos` on clean-ancilla inputs. -/

/-- **THE AGREEMENT LEMMA.**  On a clean-ancilla state with the tree's registers pairwise disjoint,
    the reversible mirror `unaryQROMPosRev` has the SAME `Gate.applyNat` action as the measured
    `unaryQROMPos`'s `EGate.applyNat`.  The pos-mapped mirror of
    `ModExpAtUnmul.unaryQROMAtRev_agrees`. -/
theorem unaryQROMPosRev_agrees (aIdx cIdx pos : Nat → Nat) (W : Nat) (T : Nat → Nat)
    (hc_inj : ∀ i i', cIdx i = cIdx i' → i = i') :
    ∀ (d ctrl base : Nat) (f : Nat → Bool),
      (∀ i, i < d → ctrl ≠ cIdx i) →
      (∀ i, i < d → ctrl ≠ aIdx i) →
      (∀ i i', i < d → i' < d → aIdx i ≠ cIdx i') →
      (∀ j, j < W → ctrl ≠ pos j) →
      (∀ i j, i < d → j < W → aIdx i ≠ pos j) →
      (∀ i j, i < d → j < W → cIdx i ≠ pos j) →
      (∀ i, i < d → f (cIdx i) = false) →
      Gate.applyNat (unaryQROMPosRev aIdx cIdx pos W T d ctrl base) f
        = EGate.applyNat (unaryQROMPos aIdx cIdx pos W T d ctrl base) f := by
  intro d
  induction d with
  | zero =>
      intro ctrl base f _ _ _ _ _ _ _
      rfl
  | succ d ih =>
      intro ctrl base f h_ctrl_anc h_ctrl_addr h_addr_anc h_ctrl_word h_addr_word
        h_anc_word h_clean
      have hlt := Nat.lt_succ_self d
      have H_ctrl_anc' : ∀ i, i < d → cIdx d ≠ cIdx i := fun i hi h => by
        have := hc_inj d i h; omega
      have H_ctrl_addr' : ∀ i, i < d → cIdx d ≠ aIdx i :=
        fun i hi => Ne.symm (h_addr_anc i d (Nat.lt_succ_of_lt hi) hlt)
      have H_addr_anc' : ∀ i i', i < d → i' < d → aIdx i ≠ cIdx i' :=
        fun i i' hi hi' => h_addr_anc i i' (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hi')
      have H_ctrl_word' : ∀ j, j < W → cIdx d ≠ pos j := fun j hj => h_anc_word d j hlt hj
      have H_addr_word' : ∀ i j, i < d → j < W → aIdx i ≠ pos j :=
        fun i j hi hj => h_addr_word i j (Nat.lt_succ_of_lt hi) hj
      have H_anc_word' : ∀ i j, i < d → j < W → cIdx i ≠ pos j :=
        fun i j hi hj => h_anc_word i j (Nat.lt_succ_of_lt hi) hj
      set s1 := Gate.applyNat (Gate.CCX ctrl (aIdx d) (cIdx d)) f with hs1
      have hs1_clean : ∀ i, i < d → s1 (cIdx i) = false := by
        intro i hi
        rw [hs1, Gate.applyNat_CCX, update_neq _ _ _ _ (fun h => by have := hc_inj i d h; omega)]
        exact h_clean i (Nat.lt_succ_of_lt hi)
      have ih1 : Gate.applyNat (unaryQROMPosRev aIdx cIdx pos W T d (cIdx d) (base + 2 ^ d)) s1
          = (unaryQROMPos aIdx cIdx pos W T d (cIdx d) (base + 2 ^ d)).applyNat s1 :=
        ih (cIdx d) (base + 2 ^ d) s1 H_ctrl_anc' H_ctrl_addr' H_addr_anc'
          H_ctrl_word' H_addr_word' H_anc_word' hs1_clean
      set s2m := (unaryQROMPos aIdx cIdx pos W T d (cIdx d) (base + 2 ^ d)).applyNat s1 with hs2m
      set s3 := Gate.applyNat (Gate.CX ctrl (cIdx d)) s2m with hs3
      have hs2m_clean : ∀ i, i < d → s2m (cIdx i) = false := by
        intro i hi
        rw [hs2m]
        exact unaryQROMPos_anc_cleared aIdx cIdx pos W T hc_inj d (cIdx d) (base + 2 ^ d) s1 i hi
      have hs3_clean : ∀ i, i < d → s3 (cIdx i) = false := by
        intro i hi
        rw [hs3, Gate.applyNat_CX, update_neq _ _ _ _ (fun h => by have := hc_inj i d h; omega)]
        exact hs2m_clean i hi
      have ih2 : Gate.applyNat (unaryQROMPosRev aIdx cIdx pos W T d (cIdx d) base) s3
          = (unaryQROMPos aIdx cIdx pos W T d (cIdx d) base).applyNat s3 :=
        ih (cIdx d) base s3 H_ctrl_anc' H_ctrl_addr' H_addr_anc'
          H_ctrl_word' H_addr_word' H_anc_word' hs3_clean
      simp only [unaryQROMPosRev, unaryQROMPos, Gate.applyNat_seq, EGate.applyNat]
      rw [show Gate.applyNat (Gate.CCX ctrl (aIdx d) (cIdx d)) f = s1 from rfl]
      rw [ih1]
      rw [show (unaryQROMPos aIdx cIdx pos W T d (cIdx d) (base + 2 ^ d)).applyNat s1 = s2m from rfl]
      rw [show Gate.applyNat (Gate.CX ctrl (cIdx d)) s2m = s3 from rfl]
      rw [ih2]
      set s4 := (unaryQROMPos aIdx cIdx pos W T d (cIdx d) base).applyNat s3 with hs4
      set s5 := Gate.applyNat (Gate.CX ctrl (cIdx d)) s4 with hs5
      have frame_ctrl : ∀ (b : Nat) (s : Nat → Bool),
          (unaryQROMPos aIdx cIdx pos W T d (cIdx d) b).applyNat s ctrl = s ctrl :=
        fun b s => unaryQROMPos_frame aIdx cIdx pos W T d (cIdx d) b s ctrl
          (fun j hj => h_ctrl_word j hj) (fun i hi => h_ctrl_anc i (Nat.lt_succ_of_lt hi))
      have frame_addrd : ∀ (b : Nat) (s : Nat → Bool),
          (unaryQROMPos aIdx cIdx pos W T d (cIdx d) b).applyNat s (aIdx d) = s (aIdx d) :=
        fun b s => unaryQROMPos_frame aIdx cIdx pos W T d (cIdx d) b s (aIdx d)
          (fun j hj => h_addr_word d j hlt hj)
          (fun i hi => h_addr_anc d i hlt (Nat.lt_succ_of_lt hi))
      have frame_ancd : ∀ (b : Nat) (s : Nat → Bool),
          (unaryQROMPos aIdx cIdx pos W T d (cIdx d) b).applyNat s (cIdx d) = s (cIdx d) :=
        fun b s => unaryQROMPos_frame aIdx cIdx pos W T d (cIdx d) b s (cIdx d)
          (fun j hj => h_anc_word d j hlt hj)
          (fun i hi => fun h => by have := hc_inj d i h; omega)
      have hs1_ctrl : s1 ctrl = f ctrl := by
        rw [hs1, Gate.applyNat_CCX, update_neq _ _ _ _ (h_ctrl_anc d hlt)]
      have hs1_addrd : s1 (aIdx d) = f (aIdx d) := by
        rw [hs1, Gate.applyNat_CCX, update_neq _ _ _ _ (h_addr_anc d d hlt hlt)]
      have hs1_ancd : s1 (cIdx d) = (f ctrl && f (aIdx d)) := by
        rw [hs1, Gate.applyNat_CCX, update_eq, h_clean d hlt, Bool.false_xor]
      have hs2m_ctrl : s2m ctrl = f ctrl := by rw [hs2m, frame_ctrl, hs1_ctrl]
      have hs2m_addrd : s2m (aIdx d) = f (aIdx d) := by rw [hs2m, frame_addrd, hs1_addrd]
      have hs2m_ancd : s2m (cIdx d) = (f ctrl && f (aIdx d)) := by rw [hs2m, frame_ancd, hs1_ancd]
      have hs3_ctrl : s3 ctrl = f ctrl := by
        rw [hs3, Gate.applyNat_CX, update_neq _ _ _ _ (h_ctrl_anc d hlt), hs2m_ctrl]
      have hs3_addrd : s3 (aIdx d) = f (aIdx d) := by
        rw [hs3, Gate.applyNat_CX, update_neq _ _ _ _ (h_addr_anc d d hlt hlt), hs2m_addrd]
      have hs3_ancd : s3 (cIdx d) = (f ctrl && !(f (aIdx d))) := by
        rw [hs3, Gate.applyNat_CX, update_eq, hs2m_ancd, hs2m_ctrl]
        cases f ctrl <;> cases f (aIdx d) <;> rfl
      have hs4_ctrl : s4 ctrl = f ctrl := by rw [hs4, frame_ctrl, hs3_ctrl]
      have hs4_addrd : s4 (aIdx d) = f (aIdx d) := by rw [hs4, frame_addrd, hs3_addrd]
      have hs4_ancd : s4 (cIdx d) = (f ctrl && !(f (aIdx d))) := by
        rw [hs4, frame_ancd, hs3_ancd]
      have hs5_ctrl : s5 ctrl = f ctrl := by
        rw [hs5, Gate.applyNat_CX, update_neq _ _ _ _ (h_ctrl_anc d hlt), hs4_ctrl]
      have hs5_addrd : s5 (aIdx d) = f (aIdx d) := by
        rw [hs5, Gate.applyNat_CX, update_neq _ _ _ _ (h_addr_anc d d hlt hlt), hs4_addrd]
      have hs5_ancd : s5 (cIdx d) = (f ctrl && f (aIdx d)) := by
        rw [hs5, Gate.applyNat_CX, update_eq, hs4_ancd, hs4_ctrl]
        cases f ctrl <;> cases f (aIdx d) <;> rfl
      show Gate.applyNat (Gate.CCX ctrl (aIdx d) (cIdx d)) s5
          = Function.update s5 (cIdx d) false
      rw [Gate.applyNat_CCX]
      have hval : (s5 (cIdx d) ^^ s5 ctrl && s5 (aIdx d)) = false := by
        rw [hs5_ancd, hs5_ctrl, hs5_addrd]
        cases f ctrl <;> cases f (aIdx d) <;> rfl
      rw [hval]
      funext p
      by_cases hp : p = cIdx d
      · subst hp; rw [update_eq, Function.update_self]
      · rw [update_neq _ _ _ _ hp, Function.update_of_ne hp]

/-! ## §4. The COHERENT measured read: `mz` realised as Gidney's X-basis AND-uncompute. -/

/-- **The coherence-transparent measured position-mapped Babbush read** (a `BaseCom`).  Identical
    to `unaryQROMPos`, except every internal `EGate.mz (cIdx d)` — a value-layer clear that a naive
    Z-measurement would DECOHERE — is realised as Gidney's merged-AND uncompute
    `measANDUncompute dim ctrl (aIdx d) (cIdx d)` (X-basis measure + classically-controlled
    `CZ ctrl (aIdx d)` phase fixup + reset).  On the loaded subspace the level-`d` ancilla holds
    `ctrl ∧ addr_d`, so this uncompute is coherence-transparent (`measANDUncompute_perfect`). -/
def unaryQROMPosCoh (dim : Nat) (aIdx cIdx pos : Nat → Nat) (W : Nat) (T : Nat → Nat) :
    Nat → Nat → Nat → BaseCom dim
  | 0,     ctrl, base =>
      Com.embedU (Gate.toUCom dim (cx_gates_from_indices ctrl (wordCnotsAt pos W (T base))))
  | d + 1, ctrl, base =>
      Com.useq (Com.useq (Com.useq (Com.useq (Com.useq
        (Com.embedU (Gate.toUCom dim (Gate.CCX ctrl (aIdx d) (cIdx d))))
        (unaryQROMPosCoh dim aIdx cIdx pos W T d (cIdx d) (base + 2 ^ d)))
        (Com.embedU (Gate.toUCom dim (Gate.CX ctrl (cIdx d)))))
        (unaryQROMPosCoh dim aIdx cIdx pos W T d (cIdx d) base))
        (Com.embedU (Gate.toUCom dim (Gate.CX ctrl (cIdx d)))))
        (measANDUncompute dim ctrl (aIdx d) (cIdx d))

/-! ## §5. ★ THE HEADLINE — the coherent Babbush read = the reversible twin's conjugation, on
    an ARBITRARY superposition of clean-ancilla states, ALL coherences preserved. -/

/-- **★ COHERENCE TRANSPARENCY OF THE COUNT-OPTIMAL BABBUSH READ ★.**  On a superposition family
    `∑ᵢ αᵢ|gᵢ⟩` whose every branch is clean in the AND-ancilla register (`gᵢ (cIdx k) = false`,
    `k < d`), the coherent measured read `unaryQROMPosCoh` acts as a density channel EXACTLY equal
    to the reversible twin `unaryQROMPosRev`'s unitary conjugation — coefficients `α` and ALL
    off-diagonal coherences `|gᵢ⟩⟨gⱼ|` (i ≠ j) intact.

    Proven by induction on the merged-AND depth `d`: at each level the five unitary sub-blocks push
    the superposition through (`embedU_push` / IH + `conj_push`), and the level-`d` `mz`, now the
    coherent `measANDUncompute`, is discharged by `measANDUncompute_perfect` (the AND-ancilla holds
    `ctrl ∧ addr_d` on every branch — `hAND`, extracted from `unaryQROMPosRev_agrees`). -/
theorem unaryQROMPosCoh_channel {dim : Nat} {ι : Type*}
    (aIdx cIdx pos : Nat → Nat) (W : Nat) (T : Nat → Nat)
    (hc_inj : ∀ i i', cIdx i = cIdx i' → i = i')
    (s : Finset ι) (α : ι → ℂ) :
    ∀ (d ctrl base : Nat) (g : ι → Nat → Bool),
      QROMPosCtx aIdx cIdx pos W dim d ctrl →
      (∀ i ∈ s, ∀ k, k < d → g i (cIdx k) = false) →
      c_eval (unaryQROMPosCoh dim aIdx cIdx pos W T d ctrl base)
          ((∑ i ∈ s, α i • f_to_vec dim (g i)) * (∑ i ∈ s, α i • f_to_vec dim (g i))ᴴ)
        = uc_eval (Gate.toUCom dim (unaryQROMPosRev aIdx cIdx pos W T d ctrl base))
            * ((∑ i ∈ s, α i • f_to_vec dim (g i)) * (∑ i ∈ s, α i • f_to_vec dim (g i))ᴴ)
            * (uc_eval (Gate.toUCom dim (unaryQROMPosRev aIdx cIdx pos W T d ctrl base)))ᴴ := by
  intro d
  induction d with
  | zero =>
      intro ctrl base g _ _
      simp only [unaryQROMPosCoh, unaryQROMPosRev, c_eval_embedU]
  | succ d ih =>
      intro ctrl base g H h_clean
      have hlt := Nat.lt_succ_self d
      have hcd_lt  : cIdx d < dim := H.anc_lt d hlt
      have had_lt  : aIdx d < dim := H.addr_lt d hlt
      have hctrl_ad : ctrl ≠ aIdx d := H.ctrl_addr d hlt
      have hctrl_cd : ctrl ≠ cIdx d := H.ctrl_anc d hlt
      have had_cd  : aIdx d ≠ cIdx d := H.addr_anc d d hlt hlt
      have Hrec : QROMPosCtx aIdx cIdx pos W dim d (cIdx d) :=
        QROMPosCtx.rec_down aIdx cIdx pos W dim d ctrl hc_inj H
      have hccx_wt : Gate.WellTyped dim (Gate.CCX ctrl (aIdx d) (cIdx d)) :=
        ⟨H.ctrl_lt, had_lt, hcd_lt, hctrl_ad, hctrl_cd, had_cd⟩
      have hcx_wt : Gate.WellTyped dim (Gate.CX ctrl (cIdx d)) := ⟨H.ctrl_lt, hcd_lt, hctrl_cd⟩
      have hrevd_wt : ∀ b, Gate.WellTyped dim (unaryQROMPosRev aIdx cIdx pos W T d (cIdx d) b) :=
        fun b => unaryQROMPosRev_wellTyped aIdx cIdx pos W T dim (by omega) hc_inj d (cIdx d) b Hrec
      have hrev_succ_wt : Gate.WellTyped dim (unaryQROMPosRev aIdx cIdx pos W T (d + 1) ctrl base) :=
        unaryQROMPosRev_wellTyped aIdx cIdx pos W T dim (by omega) hc_inj (d + 1) ctrl base H
      -- disjointness hyps for `unaryQROMPosRev_agrees` at depth d, control `cIdx d`
      have A_ctrl_anc : ∀ i, i < d → cIdx d ≠ cIdx i := fun i hi h => by have := hc_inj d i h; omega
      have A_ctrl_addr : ∀ i, i < d → cIdx d ≠ aIdx i :=
        fun i hi => Ne.symm (H.addr_anc i d (Nat.lt_succ_of_lt hi) hlt)
      have A_addr_anc : ∀ i i', i < d → i' < d → aIdx i ≠ cIdx i' :=
        fun i i' hi hi' => H.addr_anc i i' (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hi')
      have A_ctrl_word : ∀ j, j < W → cIdx d ≠ pos j := fun j hj => H.anc_word d j hlt hj
      have A_addr_word : ∀ i j, i < d → j < W → aIdx i ≠ pos j :=
        fun i j hi hj => H.addr_word i j (Nat.lt_succ_of_lt hi) hj
      have A_anc_word : ∀ i j, i < d → j < W → cIdx i ≠ pos j :=
        fun i j hi hj => H.anc_word i j (Nat.lt_succ_of_lt hi) hj
      -- ════ the five per-level intermediate superposition families ════
      set g1 : ι → Nat → Bool := fun i => Gate.applyNat (Gate.CCX ctrl (aIdx d) (cIdx d)) (g i)
        with hg1
      have hg1_clean : ∀ i ∈ s, ∀ k, k < d → g1 i (cIdx k) = false := by
        intro i hi k hk
        simp only [hg1, Gate.applyNat_CCX,
          update_neq _ _ _ _ (fun h => by have := hc_inj k d h; omega)]
        exact h_clean i hi k (Nat.lt_succ_of_lt hk)
      set g2 : ι → Nat → Bool :=
        fun i => Gate.applyNat (unaryQROMPosRev aIdx cIdx pos W T d (cIdx d) (base + 2 ^ d)) (g1 i)
        with hg2
      have hg2_clean : ∀ i ∈ s, ∀ k, k < d → g2 i (cIdx k) = false := by
        intro i hi k hk
        simp only [hg2]
        rw [unaryQROMPosRev_agrees aIdx cIdx pos W T hc_inj d (cIdx d) (base + 2 ^ d) (g1 i)
              A_ctrl_anc A_ctrl_addr A_addr_anc A_ctrl_word A_addr_word A_anc_word
              (fun k' hk' => hg1_clean i hi k' hk')]
        exact unaryQROMPos_anc_cleared aIdx cIdx pos W T hc_inj d (cIdx d) (base + 2 ^ d) (g1 i) k hk
      set g3 : ι → Nat → Bool := fun i => Gate.applyNat (Gate.CX ctrl (cIdx d)) (g2 i) with hg3
      have hg3_clean : ∀ i ∈ s, ∀ k, k < d → g3 i (cIdx k) = false := by
        intro i hi k hk
        simp only [hg3, Gate.applyNat_CX,
          update_neq _ _ _ _ (fun h => by have := hc_inj k d h; omega)]
        exact hg2_clean i hi k hk
      set g4 : ι → Nat → Bool :=
        fun i => Gate.applyNat (unaryQROMPosRev aIdx cIdx pos W T d (cIdx d) base) (g3 i) with hg4
      set g5 : ι → Nat → Bool := fun i => Gate.applyNat (Gate.CX ctrl (cIdx d)) (g4 i) with hg5
      -- ════ `applyNat (Rev (d+1)) g = applyNat CCX g5` (the reversible prefix + final uncompute) ════
      have hRevSplit : ∀ i,
          Gate.applyNat (unaryQROMPosRev aIdx cIdx pos W T (d + 1) ctrl base) (g i)
            = Gate.applyNat (Gate.CCX ctrl (aIdx d) (cIdx d)) (g5 i) := by
        intro i
        simp only [unaryQROMPosRev, Gate.applyNat_seq, hg5, hg4, hg3, hg2, hg1]
      -- ════ the AND-property on `g5`: the level-`d` ancilla holds `ctrl ∧ addr_d` per branch ════
      have hAND : ∀ i ∈ s, g5 i (cIdx d) = (g5 i ctrl && g5 i (aIdx d)) := by
        intro i hi
        have hagree := unaryQROMPosRev_agrees aIdx cIdx pos W T hc_inj (d + 1) ctrl base (g i)
          (fun k hk => H.ctrl_anc k hk) (fun k hk => H.ctrl_addr k hk)
          (fun k k' hk hk' => H.addr_anc k k' hk hk') (fun j hj => H.ctrl_word j hj)
          (fun k j hk hj => H.addr_word k j hk hj) (fun k j hk hj => H.anc_word k j hk hj)
          (fun k hk => h_clean i hi k hk)
        have h1 : Gate.applyNat (unaryQROMPosRev aIdx cIdx pos W T (d + 1) ctrl base) (g i) (cIdx d)
            = EGate.applyNat (unaryQROMPos aIdx cIdx pos W T (d + 1) ctrl base) (g i) (cIdx d) := by
          rw [hagree]
        rw [hRevSplit i, Gate.applyNat_CCX, update_eq,
            unaryQROMPos_anc_cleared aIdx cIdx pos W T hc_inj (d + 1) ctrl base (g i) d
              (Nat.lt_succ_self d)] at h1
        -- h1 : g5 i (cIdx d) ^^ (g5 i ctrl && g5 i (aIdx d)) = false
        have key : ∀ a b : Bool, (a ^^ b) = false → a = b := by decide
        exact key _ _ h1
      -- ════ push the superposition through the six blocks ════
      simp only [unaryQROMPosCoh, c_eval_useq]
      rw [embedU_push (Gate.CCX ctrl (aIdx d) (cIdx d)) hccx_wt s α g,
          ih (cIdx d) (base + 2 ^ d) g1 Hrec hg1_clean,
          conj_push (unaryQROMPosRev aIdx cIdx pos W T d (cIdx d) (base + 2 ^ d)) (hrevd_wt _) s α g1,
          embedU_push (Gate.CX ctrl (cIdx d)) hcx_wt s α g2,
          ih (cIdx d) base g3 Hrec hg3_clean,
          conj_push (unaryQROMPosRev aIdx cIdx pos W T d (cIdx d) base) (hrevd_wt _) s α g3,
          embedU_push (Gate.CX ctrl (cIdx d)) hcx_wt s α g4,
          measANDUncompute_perfect ctrl (aIdx d) (cIdx d) H.ctrl_lt had_lt hcd_lt
            hctrl_ad hctrl_cd had_cd s α g5 hAND,
          conj_push (unaryQROMPosRev aIdx cIdx pos W T (d + 1) ctrl base) hrev_succ_wt s α g]
      -- ════ both sides are `(∑ α • |X i⟩)(…)ᴴ`; match the per-branch images ════
      have himg : (∑ i ∈ s, α i • f_to_vec dim (update (g5 i) (cIdx d) false))
          = ∑ i ∈ s, α i • f_to_vec dim
              (Gate.applyNat (unaryQROMPosRev aIdx cIdx pos W T (d + 1) ctrl base) (g i)) := by
        refine Finset.sum_congr rfl (fun i hi => ?_)
        have hxs : (g5 i (cIdx d) ^^ (g5 i ctrl && g5 i (aIdx d))) = false := by
          rw [hAND i hi]; cases (g5 i ctrl && g5 i (aIdx d)) <;> rfl
        rw [hRevSplit i, Gate.applyNat_CCX, hxs]
      rw [himg]

/-! ## §6. The in-place instantiation. -/

/-- The coherent (density) form of `MeasuredBabbushRead.babbushReadInPlace`: the count-optimal
    merged-AND read at the in-place windowed-multiplier layout, with each `mz` realised coherently. -/
def babbushReadInPlaceCoh (dim w : Nat) (pos : Nat → Nat) (W : Nat) (T : Nat → Nat) : BaseCom dim :=
  unaryQROMPosCoh dim ulookup_address_idx ulookup_and_idx pos W T w ulookup_ctrl_idx 0

/-- The reversible twin of `babbushReadInPlace` at the in-place layout (a pure `Gate`). -/
def babbushReadInPlaceRev (w : Nat) (pos : Nat → Nat) (W : Nat) (T : Nat → Nat) : Gate :=
  unaryQROMPosRev ulookup_address_idx ulookup_and_idx pos W T w ulookup_ctrl_idx 0

private theorem ucand_inj' : ∀ i i', ulookup_and_idx i = ulookup_and_idx i' → i = i' := by
  intro i i' h; simp only [ulookup_and_idx] at h; omega

/-- **★ THE BABBUSH READ CARRIES COHERENCE ★.**  On any superposition of clean-ancilla states at
    the in-place windowed-multiplier layout, the count-optimal (`2^w − 1` Toffoli) merged-AND read
    `babbushReadInPlaceCoh` acts as the reversible read `babbushReadInPlaceRev`'s unitary
    conjugation — all coherences intact.  The optimal read is coherence-transparent: it can carry
    the QPE-entangled success bound (unlike the value-level-only `babbushReadInPlace_selects`). -/
theorem babbushReadInPlace_channel {dim : Nat} {ι : Type*}
    (w W : Nat) (pos : Nat → Nat) (T : Nat → Nat)
    (s : Finset ι) (α : ι → ℂ) (g : ι → Nat → Bool)
    (hw : 0 < w) (hdim : 2 * w + 1 ≤ dim)
    (hpos_lt : ∀ j, j < W → pos j < dim)
    (hpos_high : ∀ j, j < W → 2 * w < pos j)
    (h_clean : ∀ i ∈ s, ∀ k, k < w → g i (ulookup_and_idx k) = false) :
    c_eval (babbushReadInPlaceCoh dim w pos W T)
        ((∑ i ∈ s, α i • f_to_vec dim (g i)) * (∑ i ∈ s, α i • f_to_vec dim (g i))ᴴ)
      = uc_eval (Gate.toUCom dim (babbushReadInPlaceRev w pos W T))
          * ((∑ i ∈ s, α i • f_to_vec dim (g i)) * (∑ i ∈ s, α i • f_to_vec dim (g i))ᴴ)
          * (uc_eval (Gate.toUCom dim (babbushReadInPlaceRev w pos W T)))ᴴ := by
  have H : QROMPosCtx ulookup_address_idx ulookup_and_idx pos W dim w ulookup_ctrl_idx := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [ulookup_ctrl_idx]; omega
    · intro i hi; simp only [ulookup_address_idx]; omega
    · intro i hi; simp only [ulookup_and_idx]; omega
    · intro j hj; exact hpos_lt j hj
    · intro i hi; simp only [ulookup_ctrl_idx, ulookup_address_idx]; omega
    · intro i hi; simp only [ulookup_ctrl_idx, ulookup_and_idx]; omega
    · intro j hj; have := hpos_high j hj; simp only [ulookup_ctrl_idx]; omega
    · intro i i' _ _; simp only [ulookup_address_idx, ulookup_and_idx]; omega
    · intro i j hi hj; have := hpos_high j hj; simp only [ulookup_address_idx]; omega
    · intro i j hi hj; have := hpos_high j hj; simp only [ulookup_and_idx]; omega
  exact unaryQROMPosCoh_channel ulookup_address_idx ulookup_and_idx pos W T ucand_inj' s α
    w ulookup_ctrl_idx 0 g H h_clean

/-- **The RHS is value-grounded.**  On a clean-ancilla input the reversible twin
    `babbushReadInPlaceRev` has the SAME `Gate.applyNat` action as the measured `babbushReadInPlace`
    — so, composed with `babbushReadInPlace_selects`, the twin's `uc_eval` genuinely XORs the
    addressed table row `T v` onto the word (the RHS of `babbushReadInPlace_channel` computes the
    intended read, not a free unitary). -/
theorem babbushReadInPlaceRev_agrees (w W : Nat) (pos : Nat → Nat) (T : Nat → Nat)
    (f : Nat → Bool)
    (hpos_high : ∀ j, j < W → 2 * w < pos j)
    (h_clean : ∀ k, k < w → f (ulookup_and_idx k) = false) :
    Gate.applyNat (babbushReadInPlaceRev w pos W T) f
      = EGate.applyNat (babbushReadInPlace w pos W T) f :=
  unaryQROMPosRev_agrees ulookup_address_idx ulookup_and_idx pos W T ucand_inj'
    w ulookup_ctrl_idx 0 f
    (fun i _ => by simp only [ulookup_ctrl_idx, ulookup_and_idx]; omega)
    (fun i _ => by simp only [ulookup_ctrl_idx, ulookup_address_idx]; omega)
    (fun i i' _ _ => by simp only [ulookup_address_idx, ulookup_and_idx]; omega)
    (fun j hj => by have := hpos_high j hj; simp only [ulookup_ctrl_idx]; omega)
    (fun i j _ hj => by have := hpos_high j hj; simp only [ulookup_address_idx]; omega)
    (fun i j _ hj => by have := hpos_high j hj; simp only [ulookup_and_idx]; omega)
    h_clean

/-- Well-typedness of the in-place reversible twin (mirror of `babbushReadInPlace_wellTypedAt`). -/
theorem babbushReadInPlaceRev_wellTyped (w W : Nat) (pos : Nat → Nat) (T : Nat → Nat)
    (dim : Nat) (hw : 0 < w) (hdim : 2 * w + 1 ≤ dim)
    (hpos : ∀ j, j < W → pos j < dim ∧ 2 * w < pos j) :
    Gate.WellTyped dim (babbushReadInPlaceRev w pos W T) := by
  apply unaryQROMPosRev_wellTyped ulookup_address_idx ulookup_and_idx pos W T dim (by omega)
    ucand_inj'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [ulookup_ctrl_idx]; omega
  · intro i hi; simp only [ulookup_address_idx]; omega
  · intro i hi; simp only [ulookup_and_idx]; omega
  · intro j hj; exact (hpos j hj).1
  · intro i hi; simp only [ulookup_ctrl_idx, ulookup_address_idx]; omega
  · intro i hi; simp only [ulookup_ctrl_idx, ulookup_and_idx]; omega
  · intro j hj; have := (hpos j hj).2; simp only [ulookup_ctrl_idx]; omega
  · intro i i' _ _; simp only [ulookup_address_idx, ulookup_and_idx]; omega
  · intro i j hi hj; have := (hpos j hj).2; simp only [ulookup_address_idx]; omega
  · intro i j hi hj; have := (hpos j hj).2; simp only [ulookup_and_idx]; omega

end

/-! ## §7. Kernel-cleanliness gates (axioms ⊆ {propext, Classical.choice, Quot.sound}). -/

#verify_clean unaryQROMPosRev_agrees
#verify_clean unaryQROMPosCoh_channel
#verify_clean babbushReadInPlace_channel
#verify_clean babbushReadInPlaceRev_agrees
#verify_clean babbushReadInPlaceRev_wellTyped

end FormalRV.Shor.MeasuredBabbushReadChannel
