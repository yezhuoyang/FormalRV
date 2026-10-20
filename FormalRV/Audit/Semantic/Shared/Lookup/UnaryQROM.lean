import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Lookup.QromWords
import FormalRV.QParamSpec.Hoare.RecordCovariance

/-!
# The unary-iteration lookup on a pair of labels

Babbush et al.'s unary iteration with Gidney's measured AND release (the recursion of
`unaryQROMSegCoh` and of Jacinto2026's `jcQROM`), as a command generic in what differs between
papers: the wire `aw i` that holds address bit `i`, the ancilla band `[anc, anc + d)` and the leaf
`leaf ctl base` that writes table entry `base` under the control `ctl`.  Level `d + 1` runs
`CCX(ctl, aw d, anc + d)`, the upper half (entries from `base + 2^d`), `CX(ctl, anc + d)`, the lower
half, `CX(ctl, anc + d)` and the measured release of the ancilla (SegCoh's `blockComg`, phase
`CZ(ctl, aw d)`); its records are SegCoh's `recBand`.

`qrom_pair`: on any pair of labels with a clear ancilla band and clear records, the lookup applies
to each label its leaf write at `base + addr` when the control is set (`qAct`), and leaves its
`2^d - 1` records a uniform mixture.  The leaf enters only through its own pair action (`hleaf`)
and covariance (`hleafX`).  `wordLeaf` is the leaf that writes an entry's low `W` bits into a
contiguous register, ascending (Jacinto2026's); `wordQrom_pair` is the lookup with it.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Shared.UnaryQROM

open FormalRV.Framework FormalRV.Framework.BaseCom Matrix
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf embedU_X_pair)
open FormalRV.QParamSpec.Hoare (embedU_CNOT_pair embedU_CCX_pair XCov_comAsc)
open FormalRV.QParam.ExE (comAsc)
open FormalRV.Examples.Lookup.SegCohGeneric (mix mix_nil mix_append mix_smul XCov XCov_useq
  XCov_CNOT XCov_CCX XCov_skip XCov_X cEval_mix recBand recBand_zero recBand_succ recBand_bounds blockComg
  XCov_blockComg)
open FormalRV.Examples.MeasAdder.Spec (cxA ccxA)
open GEWordContract (relCell_pair)
open GEFullStatePilot (hcxhCom hcxh_outer blockComg_eval)

section Lookup

variable {dim : Nat} (aw : Nat → Nat) (anc : Nat) (leaf : Nat → Nat → BaseCom dim)

/-- ★ **The unary-iteration lookup** at depth `d`, control `ctl`, table base `base`, records from
`cb`. -/
noncomputable def qromCom : Nat → Nat → Nat → Nat → BaseCom dim
  | 0, ctl, base, _ => leaf ctl base
  | d + 1, ctl, base, cb =>
      Com.useq (Com.embedU (BaseUCom.CCX ctl (aw d) (anc + d)))
        (Com.useq (qromCom d (anc + d) (base + 2 ^ d) cb)
          (Com.useq (Com.embedU (BaseUCom.CNOT ctl (anc + d)))
            (Com.useq (qromCom d (anc + d) base (cb + 2 ^ d - 1))
              (Com.useq (Com.embedU (BaseUCom.CNOT ctl (anc + d)))
                (blockComg dim (anc + d) ctl (aw d) (cb + 2 ^ (d + 1) - 2))))))

/-- the address a label holds on the wires `aw 0, …, aw (d - 1)` -/
def addrOf (F : Nat → Bool) : Nat → Nat
  | 0 => 0
  | d + 1 => addrOf F d + if F (aw d) then 2 ^ d else 0

theorem addrOf_congr {F F' : Nat → Bool} : ∀ d, (∀ i, i < d → F (aw i) = F' (aw i)) →
    addrOf aw F d = addrOf aw F' d
  | 0, _ => rfl
  | d + 1, h => by
      simp only [addrOf]
      rw [addrOf_congr d (fun i hi ↦ h i (by omega)), h d (by omega)]

theorem addrOf_lt (F : Nat → Bool) : ∀ d, addrOf aw F d < 2 ^ d
  | 0 => by simp [addrOf]
  | d + 1 => by
      have := addrOf_lt F d
      simp only [addrOf, pow_succ]
      split <;> omega

/-- the lookup's action on a label: the leaf's write at `base + addr` when the control is set -/
def qAct (wr : Nat → (Nat → Bool) → Nat → Bool) (d ctl base : Nat) (F : Nat → Bool) :
    Nat → Bool :=
  if F ctl then wr (base + addrOf aw F d) F else F

/-- The wires of a depth-`d` lookup: address, ancillas, control and records apart from each
other and from the leaf's targets `Tgt`, all below `dim`. -/
structure QGeom (Tgt : Nat → Prop) (d ctl cb : Nat) : Prop where
  ctl_lt : ctl < dim
  ctl_tgt : ¬ Tgt ctl
  anc_lt : anc + d ≤ dim
  aw_lt : ∀ i, i < d → aw i < dim
  aw_ctl : ∀ i, i < d → aw i ≠ ctl
  anc_ctl : ∀ i, i < d → anc + i ≠ ctl
  aw_anc : ∀ i j, i < d → j < d → aw i ≠ anc + j
  aw_tgt : ∀ i, i < d → ¬ Tgt (aw i)
  anc_tgt : ∀ i, i < d → ¬ Tgt (anc + i)
  rec_lt : ∀ w ∈ recBand cb d, w < dim
  rec_ctl : ∀ w ∈ recBand cb d, w ≠ ctl
  rec_tgt : ∀ w ∈ recBand cb d, ¬ Tgt w
  rec_aw : ∀ w ∈ recBand cb d, ∀ i, i < d → w ≠ aw i
  rec_anc : ∀ w ∈ recBand cb d, ∀ i, i < d → w ≠ anc + i

theorem mem_recBand_left {cb d w : Nat} (h : w ∈ recBand cb d) : w ∈ recBand cb (d + 1) := by
  rw [recBand_succ]
  exact List.mem_append_left _ (List.mem_append_left _ h)

theorem mem_recBand_right {cb d w : Nat} (h : w ∈ recBand (cb + 2 ^ d - 1) d) :
    w ∈ recBand cb (d + 1) := by
  rw [recBand_succ]
  exact List.mem_append_left _ (List.mem_append_right _ h)

theorem mem_recBand_top (cb d : Nat) : cb + 2 ^ (d + 1) - 2 ∈ recBand cb (d + 1) := by
  rw [recBand_succ]
  exact List.mem_append_right _ (by simp)

/-- the two halves of a level are lookups of one depth less, controlled by the level's ancilla -/
theorem QGeom.child {Tgt : Nat → Prop} {d ctl cb : Nat} (G : QGeom (dim := dim) aw anc Tgt (d + 1) ctl cb)
    (cb' : Nat) (hcb : ∀ w ∈ recBand cb' d, w ∈ recBand cb (d + 1)) :
    QGeom (dim := dim) aw anc Tgt d (anc + d) cb' where
  ctl_lt := by have := G.anc_lt; omega
  ctl_tgt := G.anc_tgt d (by omega)
  anc_lt := by have := G.anc_lt; omega
  aw_lt := fun i hi ↦ G.aw_lt i (by omega)
  aw_ctl := fun i hi ↦ G.aw_anc i d (by omega) (by omega)
  anc_ctl := fun i hi ↦ by omega
  aw_anc := fun i j hi hj ↦ G.aw_anc i j (by omega) (by omega)
  aw_tgt := fun i hi ↦ G.aw_tgt i (by omega)
  anc_tgt := fun i hi ↦ G.anc_tgt i (by omega)
  rec_lt := fun w hw ↦ G.rec_lt w (hcb w hw)
  rec_ctl := fun w hw ↦ G.rec_anc w (hcb w hw) d (by omega)
  rec_tgt := fun w hw ↦ G.rec_tgt w (hcb w hw)
  rec_aw := fun w hw i hi ↦ G.rec_aw w (hcb w hw) i (by omega)
  rec_anc := fun w hw i hi ↦ G.rec_anc w (hcb w hw) i (by omega)

/-- the two halves' record bands are apart, and apart from the level's own record -/
theorem recBand_halves {cb d w : Nat} :
    (w ∈ recBand cb d → w ∉ recBand (cb + 2 ^ d - 1) d ∧ w ≠ cb + 2 ^ (d + 1) - 2) ∧
    (w ∈ recBand (cb + 2 ^ d - 1) d → w ∉ recBand cb d ∧ w ≠ cb + 2 ^ (d + 1) - 2) := by
  have hp : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have hpp : (2 : Nat) ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
  refine ⟨fun h ↦ ⟨fun h' ↦ ?_, ?_⟩, fun h ↦ ⟨fun h' ↦ ?_, ?_⟩⟩
  · have := recBand_bounds cb d w h; have := recBand_bounds (cb + 2 ^ d - 1) d w h'; omega
  · have := recBand_bounds cb d w h; omega
  · have := recBand_bounds cb d w h'; have := recBand_bounds (cb + 2 ^ d - 1) d w h; omega
  · have := recBand_bounds (cb + 2 ^ d - 1) d w h; omega

variable (Tgt : Nat → Prop)
  (hleafX : ∀ c b w, c < dim → ¬ Tgt c → w < dim → ¬ Tgt w → w ≠ c → XCov dim w (leaf c b))

include hleafX in
/-- ★ a lookup does not see an `X` on a wire it never touches -/
theorem qrom_xcov : ∀ (d ctl base cb w : Nat), QGeom (dim := dim) aw anc Tgt d ctl cb →
    w < dim → ¬ Tgt w → w ≠ ctl → w ∉ recBand cb d → (∀ i, i < d → w ≠ aw i ∧ w ≠ anc + i) →
    XCov dim w (qromCom aw anc leaf d ctl base cb)
  | 0, ctl, base, cb, w, G, hw, hwt, hwc, _, _ => hleafX ctl base w G.ctl_lt G.ctl_tgt hw hwt hwc
  | d + 1, ctl, base, cb, w, G, hw, hwt, hwc, hwr, hwi => by
      have hct := G.ctl_lt
      have haw := G.aw_lt d (by omega)
      have han : anc + d < dim := by have := G.anc_lt; omega
      have h1 : ctl ≠ aw d := (G.aw_ctl d (by omega)).symm
      have h2 : ctl ≠ anc + d := (G.anc_ctl d (by omega)).symm
      have h3 : aw d ≠ anc + d := G.aw_anc d d (by omega) (by omega)
      have hwa := hwi d (by omega)
      have hn1 : w ∉ recBand cb d := fun h ↦ hwr (mem_recBand_left h)
      have hn2 : w ∉ recBand (cb + 2 ^ d - 1) d := fun h ↦ hwr (mem_recBand_right h)
      have hn3 : w ≠ cb + 2 ^ (d + 1) - 2 := fun h ↦ hwr (h ▸ mem_recBand_top cb d)
      have hi : ∀ i, i < d → w ≠ aw i ∧ w ≠ anc + i := fun i hi ↦ hwi i (by omega)
      refine XCov_useq dim w _ _ (XCov_CCX dim w _ _ _ hw hct haw han h1 h2 h3 hwc hwa.1 hwa.2) ?_
      refine XCov_useq dim w _ _ (qrom_xcov d (anc + d) _ cb w (G.child aw anc cb
        (fun _ h ↦ mem_recBand_left h)) hw hwt hwa.2 hn1 hi) ?_
      refine XCov_useq dim w _ _ (XCov_CNOT dim w _ _ hw hct han h2 hwc hwa.2) ?_
      refine XCov_useq dim w _ _ (qrom_xcov d (anc + d) _ (cb + 2 ^ d - 1) w (G.child aw anc _
        (fun _ h ↦ mem_recBand_right h)) hw hwt hwa.2 hn2 hi) ?_
      refine XCov_useq dim w _ _ (XCov_CNOT dim w _ _ hw hct han h2 hwc hwa.2) ?_
      exact XCov_blockComg dim _ _ _ _ w hw hct haw h1 hwa.2 hwc hwa.1 hn3

variable (wr : Nat → (Nat → Bool) → Nat → Bool) (φ : Nat → (Nat → Bool) → ℂ)
  (hleaf : ∀ c b (F G : Nat → Bool), c < dim → ¬ Tgt c →
    c_eval (leaf c b) (outerOf dim F G) =
      ((if F c then φ b F else 1) * star (if G c then φ b G else 1)) •
        outerOf dim (if F c then wr b F else F) (if G c then wr b G else G))
  (hwr_off : ∀ b F w, ¬ Tgt w → wr b F w = F w)
  (hwr_upd : ∀ b F w v, ¬ Tgt w → wr b (update F w v) = update (wr b F) w v)
  (hφ : ∀ b F w v, ¬ Tgt w → φ b (update F w v) = φ b F)

/-- the lookup's phase on a label: the leaf's phase at `base + addr` when the control is set -/
def qPhase (d ctl base : Nat) (F : Nat → Bool) : ℂ :=
  if F ctl then φ (base + addrOf aw F d) F else 1

include hwr_off hwr_upd in
/-- one level on one label: the ancilla holds the release's phase predicate, and the release leaves
the level's action -/
theorem level_label {d ctl base cb : Nat} (G : QGeom (dim := dim) aw anc Tgt (d + 1) ctl cb)
    (F : Nat → Bool) (hF : F (anc + d) = false) :
    let F1 := ccxA ctl (aw d) (anc + d) F
    let F2 := qAct aw wr d (anc + d) (base + 2 ^ d) F1
    let F3 := cxA ctl (anc + d) F2
    let F4 := qAct aw wr d (anc + d) base F3
    let F5 := cxA ctl (anc + d) F4
    (F5 (anc + d) = (F5 ctl && F5 (aw d))) ∧
      update F5 (anc + d) false = qAct aw wr (d + 1) ctl base F ∧
      (∀ w, ¬ Tgt w → w ≠ anc + d → F5 w = F w ∧ F3 w = F w ∧ F1 w = F w) := by
  intro F1 F2 F3 F4 F5
  have h1 : ctl ≠ aw d := (G.aw_ctl d (by omega)).symm
  have h2 : ctl ≠ anc + d := (G.anc_ctl d (by omega)).symm
  have h3 : aw d ≠ anc + d := G.aw_anc d d (by omega) (by omega)
  have htc := G.ctl_tgt
  have hta := G.aw_tgt d (by omega)
  have htn := G.anc_tgt d (by omega)
  have hA1 : addrOf aw F1 d = addrOf aw F d :=
    addrOf_congr aw d (fun i hi ↦ update_neq _ _ _ _ (G.aw_anc i d (by omega) (by omega)))
  have hA3 : ∀ H : Nat → Bool, (∀ i, i < d → H (aw i) = F (aw i)) → addrOf aw H d = addrOf aw F d :=
    fun H h ↦ addrOf_congr aw d h
  have hF1 : ∀ w, w ≠ anc + d → F1 w = F w := fun w hw ↦ update_neq _ _ _ _ hw
  have hF1a : F1 (anc + d) = (F ctl && F (aw d)) := by
    show update F (anc + d) (xor (F (anc + d)) (F ctl && F (aw d))) (anc + d) = _
    rw [update_eq, hF, Bool.false_xor]
  -- the leaf's write touches no wire outside its targets
  have hq : ∀ (H : Nat → Bool) (c b : Nat) (w : Nat), ¬ Tgt w →
      qAct aw wr d c b H w = H w := fun H c b w hw ↦ by
    unfold qAct; split
    · exact hwr_off _ _ _ hw
    · rfl
  have hF2 : ∀ w, ¬ Tgt w → F2 w = F1 w := fun w hw ↦ hq _ _ _ _ hw
  have hF3 : ∀ w, ¬ Tgt w → w ≠ anc + d → F3 w = F w := fun w hw hw' ↦ by
    show update F2 (anc + d) _ w = _
    rw [update_neq _ _ _ _ hw', hF2 w hw, hF1 w hw']
  have hF3a : F3 (anc + d) = (F ctl && !F (aw d)) := by
    show update F2 (anc + d) (xor (F2 (anc + d)) (F2 ctl)) (anc + d) = _
    rw [update_eq, hF2 _ htn, hF2 _ htc, hF1a, hF1 _ h2]
    cases F ctl <;> cases F (aw d) <;> rfl
  have hF4 : ∀ w, ¬ Tgt w → F4 w = F3 w := fun w hw ↦ hq _ _ _ _ hw
  have hF5 : ∀ w, ¬ Tgt w → w ≠ anc + d → F5 w = F w := fun w hw hw' ↦ by
    show update F4 (anc + d) _ w = _
    rw [update_neq _ _ _ _ hw', hF4 w hw, hF3 w hw hw']
  have hF5a : F5 (anc + d) = (F ctl && F (aw d)) := by
    show update F4 (anc + d) (xor (F4 (anc + d)) (F4 ctl)) (anc + d) = _
    rw [update_eq, hF4 _ htn, hF4 _ htc, hF3a, hF3 _ htc h2]
    cases F ctl <;> cases F (aw d) <;> rfl
  refine ⟨?_, ?_, fun w hw hw' ↦ ⟨hF5 w hw hw', hF3 w hw hw', hF1 w hw'⟩⟩
  · rw [hF5a, hF5 _ htc h2, hF5 _ hta h3]
  · -- the three cases of the control and the address bit
    have hupd : ∀ (H : Nat → Bool) (v : Bool), update (update H (anc + d) v) (anc + d) false =
        update H (anc + d) false := fun H v ↦ update_idem _ _ _ _
    have hFF : update F (anc + d) false = F := by
      have := update_self F (anc + d); rwa [hF] at this
    show update (update F4 (anc + d) (xor (F4 (anc + d)) (F4 ctl))) (anc + d) false = _
    rw [hupd]
    unfold qAct at *
    simp only [addrOf]
    cases hc : F ctl <;> cases ha : F (aw d)
    · -- control clear
      simp only [Bool.false_eq_true, if_false]
      have e3 : F3 = F := by
        show update F2 (anc + d) (xor (F2 (anc + d)) (F2 ctl)) = F
        have : F2 = F1 := by
          show (if F1 (anc + d) then _ else F1) = F1
          rw [hF1a, hc, Bool.false_and, if_neg (by simp)]
        rw [this, hF1a, hF1 _ h2, hc, Bool.false_and, Bool.false_xor]
        show update (update F (anc + d) (xor (F (anc + d)) (F ctl && F (aw d)))) (anc + d) false = F
        rw [hupd, hFF]
      show update (if F3 (anc + d) then _ else F3) (anc + d) false = F
      rw [hF3a, hc, Bool.false_and, if_neg (by simp), e3, hFF]
    · simp only [Bool.false_eq_true, if_false]
      have e3 : F3 = F := by
        show update F2 (anc + d) (xor (F2 (anc + d)) (F2 ctl)) = F
        have : F2 = F1 := by
          show (if F1 (anc + d) then _ else F1) = F1
          rw [hF1a, hc, Bool.false_and, if_neg (by simp)]
        rw [this, hF1a, hF1 _ h2, hc, Bool.false_and, Bool.false_xor]
        show update (update F (anc + d) (xor (F (anc + d)) (F ctl && F (aw d)))) (anc + d) false = F
        rw [hupd, hFF]
      show update (if F3 (anc + d) then _ else F3) (anc + d) false = F
      rw [hF3a, hc, Bool.false_and, if_neg (by simp), e3, hFF]
    · -- control set, address bit clear: the lower half writes
      simp only [if_true, if_false, Bool.false_eq_true, Nat.add_zero]
      have e2 : F2 = F1 := by
        show (if F1 (anc + d) then _ else F1) = F1
        rw [hF1a, hc, ha, Bool.true_and, if_neg (by simp)]
      have e1 : F1 = F := by
        show update F (anc + d) (xor (F (anc + d)) (F ctl && F (aw d))) = F
        rw [hF, hc, ha]; exact hFF
      show update (if F3 (anc + d) then wr (base + addrOf aw F3 d) F3 else F3) (anc + d) false = _
      rw [hF3a, hc, ha]
      simp only [Bool.not_false, Bool.and_self, ↓reduceIte]
      have e3 : F3 = update F (anc + d) true := by
        show update F2 (anc + d) (xor (F2 (anc + d)) (F2 ctl)) = _
        rw [e2, e1, hF, hc]; rfl
      rw [hA3 F3 (fun i hi ↦ hF3 _ (G.aw_tgt i (by omega)) (G.aw_anc i d (by omega) (by omega))),
        e3, ← hwr_upd _ _ _ _ htn, hupd, hFF]
    · -- control and address bit set: the upper half writes
      simp only [if_true]
      have e1 : F1 = update F (anc + d) true := by
        show update F (anc + d) (xor (F (anc + d)) (F ctl && F (aw d))) = _
        rw [hF, hc, ha]; rfl
      have e2 : F2 = wr (base + 2 ^ d + addrOf aw F d) (update F (anc + d) true) := by
        show (if F1 (anc + d) then wr (base + 2 ^ d + addrOf aw F1 d) F1 else F1) = _
        rw [hF1a, hc, ha]
        simp only [Bool.and_self, ↓reduceIte]
        rw [hA1, e1]
      have e4 : F4 = F3 := by
        show (if F3 (anc + d) then _ else F3) = F3
        rw [hF3a, hc, ha, if_neg (by simp)]
      rw [e4]
      show update (update F2 (anc + d) (xor (F2 (anc + d)) (F2 ctl))) (anc + d) false = _
      rw [hupd, e2, ← hwr_upd _ _ _ _ htn, hupd, hFF,
        show base + 2 ^ d + addrOf aw F d = base + (addrOf aw F d + 2 ^ d) by omega]

include hwr_off hφ in
/-- one level's phase: the two halves' phases make the level's -/
theorem level_phase {d ctl base cb : Nat} (G : QGeom (dim := dim) aw anc Tgt (d + 1) ctl cb)
    (F : Nat → Bool) (hF : F (anc + d) = false) :
    qPhase aw φ d (anc + d) (base + 2 ^ d) (ccxA ctl (aw d) (anc + d) F) *
      qPhase aw φ d (anc + d) base (cxA ctl (anc + d)
        (qAct aw wr d (anc + d) (base + 2 ^ d) (ccxA ctl (aw d) (anc + d) F))) =
      qPhase aw φ (d + 1) ctl base F := by
  have h2 : ctl ≠ anc + d := (G.anc_ctl d (by omega)).symm
  have htc := G.ctl_tgt
  have htn := G.anc_tgt d (by omega)
  set F1 := ccxA ctl (aw d) (anc + d) F with hF1def
  have hF1a : F1 (anc + d) = (F ctl && F (aw d)) := by
    show update F (anc + d) (xor (F (anc + d)) (F ctl && F (aw d))) (anc + d) = _
    rw [update_eq, hF, Bool.false_xor]
  have hφ1 : ∀ b, φ b F1 = φ b F := fun b ↦ hφ _ _ _ _ htn
  have hA1 : addrOf aw F1 d = addrOf aw F d :=
    addrOf_congr aw d (fun i hi ↦ update_neq _ _ _ _ (G.aw_anc i d (by omega) (by omega)))
  have hq : ∀ (H : Nat → Bool) (c b : Nat) (w : Nat), ¬ Tgt w →
      qAct aw wr d c b H w = H w := fun H c b w hw ↦ by
    unfold qAct; split
    · exact hwr_off _ _ _ hw
    · rfl
  set F2 := qAct aw wr d (anc + d) (base + 2 ^ d) F1 with hF2def
  have hF2c : F2 ctl = F ctl := by rw [hF2def, hq _ _ _ _ htc]; exact update_neq _ _ _ _ h2
  have hF2a : F2 (anc + d) = (F ctl && F (aw d)) := by rw [hF2def, hq _ _ _ _ htn, hF1a]
  have hF3a : cxA ctl (anc + d) F2 (anc + d) = (F ctl && !F (aw d)) := by
    show update F2 (anc + d) (xor (F2 (anc + d)) (F2 ctl)) (anc + d) = _
    rw [update_eq, hF2a, hF2c]
    cases F ctl <;> cases F (aw d) <;> rfl
  unfold qPhase
  rw [hF1a, hF3a]
  simp only [addrOf]
  cases hc : F ctl <;> cases ha : F (aw d)
  · simp
  · simp
  · -- the lower half's phase
    simp only [Bool.true_and, Bool.not_false, if_true, Bool.false_eq_true, if_false, one_mul,
      Nat.add_zero]
    have e2 : F2 = F1 := by
      show (if F1 (anc + d) then _ else F1) = F1
      rw [hF1a, hc, ha]; rfl
    have hA3 : addrOf aw (cxA ctl (anc + d) F2) d = addrOf aw F d := by
      rw [← hA1]
      exact addrOf_congr aw d (fun i hi ↦ by
        show update F2 (anc + d) _ (aw i) = _
        rw [update_neq _ _ _ _ (G.aw_anc i d (by omega) (by omega)), e2])
    rw [hA3]
    show φ _ (update F2 (anc + d) _) = _
    rw [hφ _ _ _ _ htn, e2, hφ1]
  · -- the upper half's phase
    simp only [Bool.true_and, Bool.not_true, if_true, Bool.false_eq_true, if_false, mul_one]
    rw [hA1, hφ1, show base + 2 ^ d + addrOf aw F d = base + (addrOf aw F d + 2 ^ d) by omega]

include hleaf hleafX hwr_off hwr_upd hφ in
/-- ★★ **The unary-iteration lookup on a pair of labels**: with the ancilla band and the records
clear, each label takes the leaf's write and phase at `base + addr` when its control is set, and
the `2^d - 1` records are a uniform mixture. -/
theorem qrom_pair : ∀ (d ctl base cb : Nat) (F G : Nat → Bool),
    QGeom (dim := dim) aw anc Tgt d ctl cb →
    (∀ j, j < d → F (anc + j) = false) → (∀ j, j < d → G (anc + j) = false) →
    (∀ w ∈ recBand cb d, F w = false) → (∀ w ∈ recBand cb d, G w = false) →
    c_eval (qromCom aw anc leaf d ctl base cb) (outerOf dim F G) =
      (1 / 2 : ℂ) ^ (2 ^ d - 1) • ((qPhase aw φ d ctl base F * star (qPhase aw φ d ctl base G)) •
        mix dim (recBand cb d) (outerOf dim (qAct aw wr d ctl base F) (qAct aw wr d ctl base G)))
  | 0, ctl, base, cb, F, G, Q, _, _, _, _ => by
      rw [pow_zero, Nat.sub_self, pow_zero, one_smul, recBand_zero, mix_nil]
      exact hleaf ctl base F G Q.ctl_lt Q.ctl_tgt
  | d + 1, ctl, base, cb, F, G, Q, hFa, hGa, hFr, hGr => by
      have hct := Q.ctl_lt
      have haw := Q.aw_lt d (by omega)
      have han : anc + d < dim := by have := Q.anc_lt; omega
      have h1 : ctl ≠ aw d := (Q.aw_ctl d (by omega)).symm
      have h2 : ctl ≠ anc + d := (Q.anc_ctl d (by omega)).symm
      have h3 : aw d ≠ anc + d := Q.aw_anc d d (by omega) (by omega)
      have Q1 := Q.child aw anc cb (fun _ h ↦ mem_recBand_left h)
      have Q2 := Q.child aw anc (cb + 2 ^ d - 1) (fun _ h ↦ mem_recBand_right h)
      have hLF := level_label aw anc Tgt wr hwr_off hwr_upd (base := base) Q F (hFa d (by omega))
      have hLG := level_label aw anc Tgt wr hwr_off hwr_upd (base := base) Q G (hGa d (by omega))
      dsimp only at hLF hLG
      obtain ⟨hF5a, hFend, hFw⟩ := hLF
      obtain ⟨hG5a, hGend, hGw⟩ := hLG
      have hPF := level_phase aw anc Tgt wr φ hwr_off hφ (base := base) Q F (hFa d (by omega))
      have hPG := level_phase aw anc Tgt wr φ hwr_off hφ (base := base) Q G (hGa d (by omega))
      have cx : ∀ (H K : Nat → Bool), c_eval (Com.embedU (BaseUCom.CNOT ctl (anc + d)))
          (outerOf dim H K) = outerOf dim (cxA ctl (anc + d) H) (cxA ctl (anc + d) K) :=
        fun H K ↦ by rw [embedU_CNOT_pair dim _ _ hct han h2, one_smul]; rfl
      have hR : ∀ w ∈ recBand cb (d + 1), w < dim ∧ ¬ Tgt w ∧ w ≠ ctl ∧ w ≠ anc + d ∧
          w ≠ aw d ∧ ∀ i, i < d → w ≠ aw i ∧ w ≠ anc + i := fun w hw ↦
        ⟨Q.rec_lt w hw, Q.rec_tgt w hw, Q.rec_ctl w hw, Q.rec_anc w hw d (by omega),
          Q.rec_aw w hw d (by omega), fun i hi ↦ ⟨Q.rec_aw w hw i (by omega),
            Q.rec_anc w hw i (by omega)⟩⟩
      have hr := hR _ (mem_recBand_top cb d)
      have hFlab : ∀ (H : Nat → Bool), (∀ j, j < d + 1 → H (anc + j) = false) →
          (∀ w, ¬ Tgt w → w ≠ anc + d → ccxA ctl (aw d) (anc + d) H w = H w) →
          ∀ j, j < d → ccxA ctl (aw d) (anc + d) H (anc + j) = false := fun H hH h j hj ↦ by
        rw [h _ (Q.anc_tgt j (by omega)) (by omega)]; exact hH j (by omega)
      simp only [qromCom, c_eval_useq]
      rw [embedU_CCX_pair dim _ _ _ hct haw han h1 h2 h3]
      change c_eval _ (c_eval _ (c_eval _ (c_eval _ (c_eval (qromCom aw anc leaf d (anc + d)
        (base + 2 ^ d) cb) (outerOf dim (ccxA ctl (aw d) (anc + d) F)
          (ccxA ctl (aw d) (anc + d) G)))))) = _
      rw [qrom_pair d (anc + d) (base + 2 ^ d) cb _ _ Q1
          (hFlab F hFa (fun w hw hw' ↦ (hFw w hw hw').2.2))
          (hFlab G hGa (fun w hw hw' ↦ (hGw w hw hw').2.2))
          (fun w hw ↦ by
            rw [(hFw w (hR w (mem_recBand_left hw)).2.1 (hR w (mem_recBand_left hw)).2.2.2.1).2.2]
            exact hFr w (mem_recBand_left hw))
          (fun w hw ↦ by
            rw [(hGw w (hR w (mem_recBand_left hw)).2.1 (hR w (mem_recBand_left hw)).2.2.2.1).2.2]
            exact hGr w (mem_recBand_left hw))]
      simp only [c_eval_smul]
      rw [cEval_mix dim _ (recBand cb d) _ _ (fun w hw ↦ ?x1) (cx _ _),
        cEval_mix dim _ (recBand cb d) _ _ (fun w hw ↦ ?x2)
          (qrom_pair d (anc + d) base (cb + 2 ^ d - 1) _ _ Q2
            (fun j hj ↦ by
              rw [(hFw _ (Q.anc_tgt j (by omega)) (by omega)).2.1]; exact hFa j (by omega))
            (fun j hj ↦ by
              rw [(hGw _ (Q.anc_tgt j (by omega)) (by omega)).2.1]; exact hGa j (by omega))
            (fun w hw ↦ by
              rw [(hFw w (hR w (mem_recBand_right hw)).2.1
                (hR w (mem_recBand_right hw)).2.2.2.1).2.1]
              exact hFr w (mem_recBand_right hw))
            (fun w hw ↦ by
              rw [(hGw w (hR w (mem_recBand_right hw)).2.1
                (hR w (mem_recBand_right hw)).2.2.2.1).2.1]
              exact hGr w (mem_recBand_right hw)))]
      simp only [mix_smul, c_eval_smul]
      rw [← mix_append,
        cEval_mix dim _ (recBand cb d ++ recBand (cb + 2 ^ d - 1) d) _ _ (fun w hw ↦ ?x3) (cx _ _),
        cEval_mix dim _ (recBand cb d ++ recBand (cb + 2 ^ d - 1) d) _ _ (fun w hw ↦ ?x4)
          ((blockComg_eval dim (anc + d) ctl (aw d) _ _).trans
            (relCell_pair (ω := fun a ↦ if a ctl && a (aw d) then (-1 : ℂ) else 1) han
              hr.1 (Ne.symm hr.2.2.2.1) (hcxh_outer hct haw h1)
              (fun a v ↦ by simp only [update_neq _ _ _ _ h2, update_neq _ _ _ _ h3])
              (fun a v ↦ by simp only [update_neq _ _ _ _ (Ne.symm hr.2.2.1),
                update_neq _ _ _ _ (Ne.symm hr.2.2.2.2.1)]) _ _
              (by rw [(hFw _ hr.2.1 hr.2.2.2.1).1]; exact hFr _ (mem_recBand_top cb d))
              (by rw [(hGw _ hr.2.1 hr.2.2.2.1).1]; exact hGr _ (mem_recBand_top cb d))
              (by rw [hF5a]) (by rw [hG5a])))]
      simp only [mix_smul, smul_smul]
      rw [← mix_append, ← recBand_succ, hFend, hGend, ← hPF, ← hPG]
      · congr 1
        have hp : 1 ≤ 2 ^ d := Nat.one_le_two_pow
        have he : (1 / 2 : ℂ) ^ (2 ^ (d + 1) - 1) =
            (1 / 2 : ℂ) ^ (2 ^ d - 1) * (1 / 2 : ℂ) ^ (2 ^ d - 1) * (1 / 2) := by
          rw [← pow_add, ← pow_succ]
          congr 1
          rw [pow_succ]
          omega
        rw [he, star_mul']
        ring
      case x1 =>
        have h := hR w (mem_recBand_left hw)
        exact XCov_CNOT dim w _ _ h.1 hct han h2 h.2.2.1 h.2.2.2.1
      case x2 =>
        have h := hR w (mem_recBand_left hw)
        exact qrom_xcov aw anc leaf Tgt hleafX d (anc + d) base (cb + 2 ^ d - 1) w Q2 h.1 h.2.1
          h.2.2.2.1 (recBand_halves.1 hw).1 h.2.2.2.2.2
      case x3 =>
        have h := hR w (List.mem_append.mp hw |>.elim mem_recBand_left mem_recBand_right)
        exact XCov_CNOT dim w _ _ h.1 hct han h2 h.2.2.1 h.2.2.2.1
      case x4 =>
        have h := hR w (List.mem_append.mp hw |>.elim mem_recBand_left mem_recBand_right)
        have hne : w ≠ cb + 2 ^ (d + 1) - 2 := by
          rcases List.mem_append.mp hw with hw | hw
          · exact (recBand_halves.1 hw).2
          · exact (recBand_halves.2 hw).2
        exact XCov_blockComg dim _ _ _ _ w h.1 hct haw h1 h.2.2.2.1 h.2.2.1 h.2.2.2.2.1 hne

#verify_clean qrom_xcov
#verify_clean level_label
#verify_clean qrom_pair

/-! ## The uncontrolled lookup, split on the address's top bit -/

/-- ★ the uncontrolled lookup over `D + 1` address bits, the top one on `msb`: the upper half of
the table under `msb`, then (with `msb` flipped) the lower half -/
noncomputable def splitCom (D msb cb : Nat) : BaseCom dim :=
  Com.useq (qromCom aw anc leaf D msb (2 ^ D) cb)
    (Com.useq (Com.embedU (BaseUCom.X msb))
      (Com.useq (qromCom aw anc leaf D msb 0 (cb + 2 ^ D - 1)) (Com.embedU (BaseUCom.X msb))))

/-- the full address: the low `D` bits on `aw`, the top bit on `msb` -/
def splitAddr (D msb : Nat) (F : Nat → Bool) : Nat :=
  (if F msb then 2 ^ D else 0) + addrOf aw F D

include hwr_off hwr_upd in
/-- the split lookup on one label: the entry at the full address -/
theorem split_label {D msb cb : Nat} (Q : QGeom (dim := dim) aw anc Tgt D msb cb) (F : Nat → Bool) :
    let F1 := qAct aw wr D msb (2 ^ D) F
    let F2 := update F1 msb (!F1 msb)
    let F3 := qAct aw wr D msb 0 F2
    update F3 msb (!F3 msb) = wr (splitAddr aw D msb F) F ∧
      (∀ w, ¬ Tgt w → w ≠ msb → F2 w = F w) := by
  intro F1 F2 F3
  have htm := Q.ctl_tgt
  have hq : ∀ (H : Nat → Bool) (b : Nat) (w : Nat), ¬ Tgt w → qAct aw wr D msb b H w = H w :=
    fun H b w hw ↦ by unfold qAct; split; exact hwr_off _ _ _ hw; rfl
  have hF1 : ∀ w, ¬ Tgt w → F1 w = F w := fun w hw ↦ hq _ _ _ hw
  have hF2 : ∀ w, ¬ Tgt w → w ≠ msb → F2 w = F w := fun w hw hw' ↦ by
    show update F1 msb _ w = _
    rw [update_neq _ _ _ _ hw', hF1 w hw]
  have hA : addrOf aw F2 D = addrOf aw F D :=
    addrOf_congr aw D (fun i hi ↦ hF2 _ (Q.aw_tgt i hi) (Q.aw_ctl i hi))
  refine ⟨?_, hF2⟩
  have hF2m : F2 msb = !F msb := by
    show update F1 msb (!F1 msb) msb = _
    rw [update_eq, hF1 _ htm]
  unfold splitAddr
  cases hm : F msb
  · -- the lower half writes
    have e1 : F1 = F := by show (if F msb then _ else F) = F; rw [hm, if_neg (by simp)]
    have e3 : F3 = wr (0 + addrOf aw F D) F2 := by
      show (if F2 msb then wr (0 + addrOf aw F2 D) F2 else F2) = _
      rw [hF2m, hm, Bool.not_false, if_pos rfl, hA]
    have e2 : F2 = update F msb true := by
      show update F1 msb (!F1 msb) = _
      rw [e1, hm]; rfl
    rw [e3, hwr_off _ _ _ htm, e2, update_eq, Bool.not_true, ← hwr_upd _ _ _ _ htm, update_idem]
    simp only [Bool.false_eq_true, if_false]
    rw [show update F msb false = F by have := update_self F msb; rwa [hm] at this]
  · -- the upper half writes
    have e1 : F1 = wr (2 ^ D + addrOf aw F D) F := by
      show (if F msb then _ else F) = _; rw [hm, if_pos rfl]
    have e3 : F3 = F2 := by
      show (if F2 msb then _ else F2) = F2
      rw [hF2m, hm, Bool.not_true, if_neg (by simp)]
    rw [e3]
    show update (update F1 msb (!F1 msb)) msb (!(update F1 msb (!F1 msb) msb)) = _
    rw [update_eq, update_idem, Bool.not_not, update_self, e1]
    simp only [if_true]

include hwr_off hφ in
/-- the split lookup's phase on one label: the leaf's phase at the full address -/
theorem split_phase {D msb cb : Nat} (Q : QGeom (dim := dim) aw anc Tgt D msb cb) (F : Nat → Bool) :
    qPhase aw φ D msb (2 ^ D) F *
      qPhase aw φ D msb 0 (update (qAct aw wr D msb (2 ^ D) F) msb
        (!qAct aw wr D msb (2 ^ D) F msb)) = φ (splitAddr aw D msb F) F := by
  have htm := Q.ctl_tgt
  have hq : ∀ (H : Nat → Bool) (b : Nat) (w : Nat), ¬ Tgt w → qAct aw wr D msb b H w = H w :=
    fun H b w hw ↦ by unfold qAct; split; exact hwr_off _ _ _ hw; rfl
  unfold qPhase splitAddr
  rw [update_eq, hq _ _ _ htm]
  cases hm : F msb
  · simp only [Bool.not_false, if_true, Bool.false_eq_true, if_false, one_mul]
    have e1 : qAct aw wr D msb (2 ^ D) F = F := by unfold qAct; rw [hm]; rfl
    rw [e1, hφ _ _ _ _ htm]
    congr 2
    exact addrOf_congr aw D (fun i hi ↦ update_neq _ _ _ _ (Q.aw_ctl i hi))
  · simp only [Bool.not_true, if_true, Bool.false_eq_true, if_false, mul_one]

include hleaf hleafX hwr_off hwr_upd hφ in
/-- ★★ **The split lookup on a pair of labels**: each label takes the entry at its full address
(write and phase), and the two halves' `2 (2^D - 1)` records are a uniform mixture. -/
theorem split_pair {D msb cb : Nat} (Q1 : QGeom (dim := dim) aw anc Tgt D msb cb)
    (Q2 : QGeom (dim := dim) aw anc Tgt D msb (cb + 2 ^ D - 1)) (F G : Nat → Bool)
    (hFa : ∀ j, j < D → F (anc + j) = false) (hGa : ∀ j, j < D → G (anc + j) = false)
    (hFr : ∀ w ∈ recBand cb D ++ recBand (cb + 2 ^ D - 1) D, F w = false)
    (hGr : ∀ w ∈ recBand cb D ++ recBand (cb + 2 ^ D - 1) D, G w = false) :
    c_eval (splitCom aw anc leaf D msb cb) (outerOf dim F G) =
      (1 / 2 : ℂ) ^ (2 ^ D - 1 + (2 ^ D - 1)) •
        ((φ (splitAddr aw D msb F) F * star (φ (splitAddr aw D msb G) G)) •
          mix dim (recBand cb D ++ recBand (cb + 2 ^ D - 1) D)
            (outerOf dim (wr (splitAddr aw D msb F) F) (wr (splitAddr aw D msb G) G))) := by
  have hm := Q1.ctl_lt
  have htm := Q1.ctl_tgt
  obtain ⟨hFend, hFw⟩ := split_label aw anc Tgt wr hwr_off hwr_upd Q1 F
  obtain ⟨hGend, hGw⟩ := split_label aw anc Tgt wr hwr_off hwr_upd Q1 G
  have hPF := split_phase aw anc Tgt wr φ hwr_off hφ Q1 F
  have hPG := split_phase aw anc Tgt wr φ hwr_off hφ Q1 G
  have xX : ∀ (H K : Nat → Bool), c_eval (Com.embedU (BaseUCom.X msb) : BaseCom dim)
      (outerOf dim H K) = outerOf dim (update H msb (!H msb)) (update K msb (!K msb)) :=
    fun H K ↦ by rw [embedU_X_pair dim msb hm, one_smul]
  simp only [splitCom, c_eval_useq]
  rw [qrom_pair aw anc leaf Tgt hleafX wr φ hleaf hwr_off hwr_upd hφ D msb (2 ^ D) cb F G Q1 hFa
      hGa (fun w hw ↦ hFr w (List.mem_append_left _ hw))
      (fun w hw ↦ hGr w (List.mem_append_left _ hw))]
  simp only [c_eval_smul]
  rw [cEval_mix dim _ (recBand cb D) _ _ (fun w hw ↦ ?x1) (xX _ _),
    cEval_mix dim _ (recBand cb D) _ _ (fun w hw ↦ ?x2)
      (qrom_pair aw anc leaf Tgt hleafX wr φ hleaf hwr_off hwr_upd hφ D msb 0 (cb + 2 ^ D - 1) _ _
        Q2
        (fun j hj ↦ by rw [hFw _ (Q1.anc_tgt j hj) (Q1.anc_ctl j hj)]; exact hFa j hj)
        (fun j hj ↦ by rw [hGw _ (Q1.anc_tgt j hj) (Q1.anc_ctl j hj)]; exact hGa j hj)
        (fun w hw ↦ by
          rw [hFw _ (Q2.rec_tgt w hw) (Q2.rec_ctl w hw)]; exact hFr w (List.mem_append_right _ hw))
        (fun w hw ↦ by
          rw [hGw _ (Q2.rec_tgt w hw) (Q2.rec_ctl w hw)]; exact hGr w (List.mem_append_right _ hw)))]
  simp only [mix_smul, c_eval_smul]
  rw [← mix_append,
    cEval_mix dim _ (recBand cb D ++ recBand (cb + 2 ^ D - 1) D) _ _ (fun w hw ↦ ?x3) (xX _ _)]
  simp only [smul_smul]
  rw [hFend, hGend, ← hPF, ← hPG]
  · congr 1
    rw [pow_add, star_mul']
    ring
  case x1 => exact XCov_X dim w msb (Q1.rec_ctl w hw)
  case x2 =>
    exact qrom_xcov aw anc leaf Tgt hleafX D msb 0 (cb + 2 ^ D - 1) w Q2 (Q1.rec_lt w hw)
      (Q1.rec_tgt w hw) (Q1.rec_ctl w hw) (recBand_halves.1 hw).1
      (fun i hi ↦ ⟨Q1.rec_aw w hw i hi, Q1.rec_anc w hw i hi⟩)
  case x3 =>
    rcases List.mem_append.mp hw with hw | hw
    · exact XCov_X dim w msb (Q1.rec_ctl w hw)
    · exact XCov_X dim w msb (Q2.rec_ctl w hw)

#verify_clean split_pair

end Lookup

/-! ## The word leaf: an entry's bits into a contiguous register -/

section WordLeaf

variable {dim : Nat} (v : Nat → Nat) (W tB : Nat)

/-- the leaf writing entry `b`'s low `W` bits into `[tB, tB + W)`, ascending, under the control
`c` -/
noncomputable def wordLeaf (c b : Nat) : BaseCom dim :=
  comAsc (fun j ↦ if (v b).testBit j then Com.embedU (BaseUCom.CNOT c (tB + j)) else Com.cskip) W

/-- its targets -/
def wordTgt (w : Nat) : Prop := tB ≤ w ∧ w < tB + W

/-- its write: the register `[tB, tB + W)` XORed with entry `b` -/
def wordWr (b : Nat) (F : Nat → Bool) : Nat → Bool := fun w ↦
  if tB ≤ w ∧ w < tB + W then xor (F w) ((v b).testBit (w - tB)) else F w

variable {v W tB}

theorem wordWr_off {b w : Nat} (F : Nat → Bool) (h : ¬ wordTgt W tB w) : wordWr v W tB b F w = F w :=
  if_neg h

theorem wordWr_upd {b w : Nat} (F : Nat → Bool) (u : Bool) (h : ¬ wordTgt W tB w) :
    wordWr v W tB b (update F w u) = update (wordWr v W tB b F) w u := by
  funext q
  unfold wordWr update
  by_cases hq : q = w
  · subst hq; simp only [wordTgt] at h; simp [h]
  · simp only [hq, if_false]

/-- ★ the word leaf on a pair of labels -/
theorem wordLeaf_pair {c b : Nat} (hc : c < dim) (hct : ¬ wordTgt W tB c) (hd : tB + W ≤ dim)
    (F G : Nat → Bool) :
    c_eval (wordLeaf (dim := dim) v W tB c b) (outerOf dim F G) =
      outerOf dim (if F c then wordWr v W tB b F else F) (if G c then wordWr v W tB b G else G) := by
  have key : ∀ m, m ≤ W →
      c_eval (comAsc (fun j ↦ if (v b).testBit j then Com.embedU (BaseUCom.CNOT c (tB + j))
        else (Com.cskip : BaseCom dim)) m) (outerOf dim F G) =
      outerOf dim (if F c then wordWr v m tB b F else F) (if G c then wordWr v m tB b G else G) := by
    intro m
    induction m with
    | zero =>
        intro _
        have h0 : ∀ H : Nat → Bool, wordWr v 0 tB b H = H := fun H ↦ by
          funext q; simp only [wordWr]; rw [if_neg (by omega)]
        show c_eval Com.cskip _ = _
        rw [c_eval_skip, h0, h0]
        split <;> split <;> rfl
    | succ m ih =>
        intro hm
        have hct' : c ≠ tB + m := fun h ↦ hct ⟨by omega, by omega⟩
        have hstep : ∀ H : Nat → Bool, H c = true →
            wordWr v (m + 1) tB b H = if (v b).testBit m then cxA c (tB + m) (wordWr v m tB b H)
              else wordWr v m tB b H := fun H hH ↦ by
          have hHc : wordWr v m tB b H c = H c := if_neg (fun h ↦ hct ⟨h.1, by omega⟩)
          funext q
          by_cases hq : q = tB + m
          · subst hq
            split
            · next hb =>
              show _ = update _ (tB + m) _ (tB + m)
              rw [update_eq, hHc, hH]
              simp only [wordWr, Nat.add_sub_cancel_left, hb]
              rw [if_pos (by omega), if_neg (by omega)]
            · next hb =>
              simp only [wordWr, Nat.add_sub_cancel_left]
              rw [if_pos (by omega), if_neg (by omega)]
              simp [hb]
          · split
            · show _ = update _ (tB + m) _ q
              rw [update_neq _ _ _ _ hq]
              simp only [wordWr]
              by_cases hr : tB ≤ q ∧ q < tB + m
              · rw [if_pos (by omega), if_pos hr]
              · rw [if_neg (by omega), if_neg hr]
            · simp only [wordWr]
              by_cases hr : tB ≤ q ∧ q < tB + m
              · rw [if_pos (by omega), if_pos hr]
              · rw [if_neg (by omega), if_neg hr]
        have hoff : ∀ H : Nat → Bool, H c = false →
            (if (v b).testBit m then cxA c (tB + m) H else H) = H := fun H hH ↦ by
          split
          · show update H (tB + m) (xor (H (tB + m)) (H c)) = H
            rw [hH, Bool.xor_false, update_self]
          · rfl
        show c_eval _ (c_eval (comAsc _ m) _) = _
        rw [ih (by omega)]
        have hcell : ∀ H K : Nat → Bool,
            c_eval (if (v b).testBit m then Com.embedU (BaseUCom.CNOT c (tB + m))
              else (Com.cskip : BaseCom dim)) (outerOf dim H K) =
            outerOf dim (if (v b).testBit m then cxA c (tB + m) H else H)
              (if (v b).testBit m then cxA c (tB + m) K else K) := fun H K ↦ by
          split
          · rw [embedU_CNOT_pair dim _ _ hc (by omega) hct', one_smul]; rfl
          · exact c_eval_skip _
        rw [hcell]
        congr 1
        · cases hF : F c
          · simp only [Bool.false_eq_true, if_false]; exact hoff F hF
          · simp only [if_true]; exact (hstep F hF).symm
        · cases hG : G c
          · simp only [Bool.false_eq_true, if_false]; exact hoff G hG
          · simp only [if_true]; exact (hstep G hG).symm
  exact key W le_rfl

theorem wordLeaf_xcov {c b w : Nat} (hc : c < dim) (hct : ¬ wordTgt W tB c) (hd : tB + W ≤ dim)
    (hw : w < dim) (hwt : ¬ wordTgt W tB w) (hwc : w ≠ c) :
    XCov dim w (wordLeaf (dim := dim) v W tB c b) := by
  refine XCov_comAsc _ W (fun j hj ↦ ?_)
  split
  · exact XCov_CNOT dim w _ _ hw hc (by omega) (fun h ↦ hct ⟨by omega, by omega⟩) hwc
      (fun h ↦ hwt ⟨by omega, by omega⟩)
  · exact XCov_skip dim w

theorem wordLeaf_pair1 {c b : Nat} (hc : c < dim) (hct : ¬ wordTgt W tB c) (hd : tB + W ≤ dim)
    (F G : Nat → Bool) :
    c_eval (wordLeaf (dim := dim) v W tB c b) (outerOf dim F G) =
      ((if F c then (1 : ℂ) else 1) * star (if G c then (1 : ℂ) else 1)) •
        outerOf dim (if F c then wordWr v W tB b F else F) (if G c then wordWr v W tB b G else G) := by
  rw [wordLeaf_pair hc hct hd F G]
  simp

/-- ★★ **The unary-iteration lookup with the word leaf**: each label whose control is set takes
entry `base + addr` XORed into `[tB, tB + W)`. -/
theorem wordQrom_pair (aw : Nat → Nat) (anc : Nat) (hd : tB + W ≤ dim) (d ctl base cb : Nat)
    (F G : Nat → Bool) (Q : QGeom (dim := dim) aw anc (wordTgt W tB) d ctl cb)
    (hFa : ∀ j, j < d → F (anc + j) = false) (hGa : ∀ j, j < d → G (anc + j) = false)
    (hFr : ∀ w ∈ recBand cb d, F w = false) (hGr : ∀ w ∈ recBand cb d, G w = false) :
    c_eval (qromCom aw anc (wordLeaf (dim := dim) v W tB) d ctl base cb) (outerOf dim F G) =
      (1 / 2 : ℂ) ^ (2 ^ d - 1) • mix dim (recBand cb d)
        (outerOf dim (qAct aw (wordWr v W tB) d ctl base F)
          (qAct aw (wordWr v W tB) d ctl base G)) := by
  rw [qrom_pair aw anc _ (wordTgt W tB)
    (fun _ _ _ hc hct hw hwt hwc ↦ wordLeaf_xcov hc hct hd hw hwt hwc) (wordWr v W tB)
    (fun _ _ ↦ (1 : ℂ)) (fun _ _ F G hc hct ↦ wordLeaf_pair1 hc hct hd F G)
    (fun _ F _ h ↦ wordWr_off F h) (fun _ F _ u h ↦ wordWr_upd F u h) (fun _ _ _ _ _ ↦ rfl) d ctl
    base cb F G Q hFa hGa hFr hGr]
  simp [qPhase]

/-- ★★ **The split lookup with the word leaf**: each label takes the entry at its full address
XORed into `[tB, tB + W)`. -/
theorem wordSplit_pair (aw : Nat → Nat) (anc : Nat) (hd : tB + W ≤ dim) {D msb cb : Nat}
    (Q1 : QGeom (dim := dim) aw anc (wordTgt W tB) D msb cb)
    (Q2 : QGeom (dim := dim) aw anc (wordTgt W tB) D msb (cb + 2 ^ D - 1)) (F G : Nat → Bool)
    (hFa : ∀ j, j < D → F (anc + j) = false) (hGa : ∀ j, j < D → G (anc + j) = false)
    (hFr : ∀ w ∈ recBand cb D ++ recBand (cb + 2 ^ D - 1) D, F w = false)
    (hGr : ∀ w ∈ recBand cb D ++ recBand (cb + 2 ^ D - 1) D, G w = false) :
    c_eval (splitCom aw anc (wordLeaf (dim := dim) v W tB) D msb cb) (outerOf dim F G) =
      (1 / 2 : ℂ) ^ (2 ^ D - 1 + (2 ^ D - 1)) • mix dim (recBand cb D ++ recBand (cb + 2 ^ D - 1) D)
        (outerOf dim (wordWr v W tB (splitAddr aw D msb F) F)
          (wordWr v W tB (splitAddr aw D msb G) G)) := by
  rw [split_pair aw anc _ (wordTgt W tB)
    (fun _ _ _ hc hct hw hwt hwc ↦ wordLeaf_xcov hc hct hd hw hwt hwc) (wordWr v W tB)
    (fun _ _ ↦ (1 : ℂ)) (fun _ _ F G hc hct ↦ wordLeaf_pair1 hc hct hd F G)
    (fun _ F _ h ↦ wordWr_off F h) (fun _ F _ u h ↦ wordWr_upd F u h) (fun _ _ _ _ _ ↦ rfl) Q1 Q2
    F G hFa hGa hFr hGr]
  simp

end WordLeaf

#verify_clean wordLeaf_pair
#verify_clean wordQrom_pair
#verify_clean wordSplit_pair

end FormalRV.Audit.Shared.UnaryQROM
