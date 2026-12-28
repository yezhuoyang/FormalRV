import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareAddNoCarryLabels
import FormalRV.Audit.Gidney2025.Semantic.Cleanup.HoareForwardSource
import FormalRV.Audit.Gidney2025.Semantic.Cleanup.HoareReverseSource

/-!
# The measured no-carry adder as a chain of its callees' rows

This module composes the measured no-carry adder from its callees' rows. The forward sweep and the
cascade act on machine words as their full-register rows say; each measured release acts on the
words of its relation class as its relation-class row says, forgetting its fresh record. The words
reaching release `k` are of class `0` (the carry wire holds `read ∧ ¬target`,
`HoareAddNoCarryLabels.rev_release_int`/`rev_release_first`; here `wk_props`), so the chain of
marginals (`WordContract.MargAction.afterS`) carries any superposition of clean input words to the
superposition of their added words, every record forgotten: `chain`. `chainP` is the chain at a
placement, where the label maps are the base-0 maps shifted (`fwdFold_shift`, `casFold_shift`,
`revAct_shift`). No callee body is read: the callees enter only through their word actions.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HoareAddNoCarryChain

open FormalRV.Audit.Shared FormalRV.Audit.SharedGadgets
open scoped BigOperators Matrix ComplexOrder
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.Examples.MeasAdder (vFwdNat vIntNat vCasNat)
open FormalRV.Examples.MeasAdder.Spec (cxA ccxA relA)
open FormalRV.Audit.Shared.WordContract (word wordKet PairAction MargAction)
open HoareRelClassCore (clr1 joinW testBit_joinW testBit_clr1 inpOf testBit_cxNat_fun
  testBit_ccxNat_fun clsL)
open HoareAddNoCarryLabels
open FormalRV.Audit.Shared.ConstCarry (update_at)
open HoareReverseSource (ReverseCell clsVal)
open FormalRV.Examples.MeasAdder.Spec (shiftMap shiftMap_at shiftMap_below
  shiftMap_comp cxA_shift relA_shift)
open FormalRV.Audit.Gidney2025.PlacedWords (placeW testBit_placeW placeW_comp
  placeW_div placeW_mod testBit_placeW_shift)
open FormalRV.QParamSpec.CallFrame (WindowLocal)

/-! ### Words and labels -/

theorem fwd_bits (x : Nat) : ∀ J, Nat.testBit (vFwdNat J x) = fwdFold 0 (J+1) (Nat.testBit x)
  | 0 => by
    simp only [vFwdNat, fwdFold_succ, fwdFold_zero, fwdAct, testBit_cxNat_fun,
      testBit_ccxNat_fun, Nat.zero_add]
  | J+1 => by
    rw [fwdFold_succ, ← fwd_bits x J]
    simp only [vFwdNat, vIntNat, fwdAct, testBit_cxNat_fun, testBit_ccxNat_fun, Nat.zero_add,
      Nat.add_sub_cancel]

theorem cas_bits (x : Nat) : ∀ n, Nat.testBit (vCasNat n x) = casFold 0 n (Nat.testBit x)
  | 0 => rfl
  | n+1 => by
    rw [casFold_succ, ← cas_bits x n]
    simp only [vCasNat, testBit_cxNat_fun, Nat.zero_add]

/-- the release of trip `k` (position `J - k`) -/
def branch (J k : Nat) : ReverseCell := if J - k = 0 then .first else .interior

theorem action_branch (J k : Nat) (_hk : k ≤ J) :
    HoareReverseSource.action (branch J k) (J - k) = revAct 0 J k := by
  funext f
  unfold branch revAct
  by_cases h : J - k = 0
  · rw [ite_eq_left h, ite_eq_left h]
    simp only [HoareReverseSource.action, FormalRV.Examples.MeasAdder.Spec.vMFirst, revAct0,
      revPre0, Nat.zero_add]
  · rw [ite_eq_right h, ite_eq_right h]
    simp only [HoareReverseSource.action, FormalRV.Examples.MeasAdder.Spec.vMInt, revActI,
      revPreI, Nat.zero_add]

/-- the values the source's reverse loop hands its trip-`k` release -/
def vals (dim J cb k : Nat) : String → Nat := fun s ↦
  if s = "dim" then dim else if s = "i" then J - k else if s = "cb" then cb + k else 0

theorem vals_dim (dim J cb k : Nat) : vals dim J cb k "dim" = dim := rfl
theorem vals_i (dim J cb k : Nat) : vals dim J cb k "i" = J - k := by simp [vals]
theorem vals_cb (dim J cb k : Nat) : vals dim J cb k "cb" = cb + k := by simp [vals]

theorem branch_geometry (dim J cb k : Nat) (hk : k < J + 1) (hcb : 3*(J+2) ≤ cb)
    (hd : cb + (J+1) ≤ dim) : HoareReverseSource.Geometry (branch J k) (vals dim J cb k) := by
  unfold HoareReverseSource.Geometry branch
  rw [vals_i, vals_cb, vals_dim]
  by_cases h : J - k = 0
  · rw [ite_eq_left h]; simp [HoareReverseSource.width]; omega
  · rw [ite_eq_right h]; simp [HoareReverseSource.width]; omega

/-- trip `k`'s admitted words: class `0` and a clean record -/
def adm (J cb k : Nat) (x : Nat) : Prop :=
  clsVal (branch J k) (J - k) x = 0 ∧ x.testBit (cb + k) = false

/-- trip `k`'s input map (the admitted words fixed, others sent to `0`) -/
noncomputable def inpK (J cb k : Nat) : Nat → Nat :=
  inpOf (cb + k) 0 (clsVal (branch J k) (J - k)) 0

/-- trip `k`'s output word, as its row states it -/
noncomputable def outK (J cb k : Nat) (z : Nat) : Nat :=
  joinW (cb + k) (HoareReverseSource.word (branch J k) (J - k) (inpK J cb k z)) (inpK J cb k z)

theorem clsVal_zero (k : ReverseCell) (i : Nat) : clsVal k i 0 = 0 := by
  cases k <;> simp [clsVal, HoareRelClassCore.clsN, HoareRelClassCore.clsL,
    FormalRV.Examples.MeasAdder.cxNat]

theorem clsVal_congr (k : ReverseCell) (i x y : Nat) (hk : k = .first ∨ 1 ≤ i)
    (h : ∀ q, q < HoareReverseSource.width k i → x.testBit q = y.testBit q) :
    clsVal k i x = clsVal k i y := by
  rw [HoareReverseSource.clsVal_eq, HoareReverseSource.clsVal_eq]
  cases k with
  | first =>
    simp only [HoareReverseSource.width] at h
    simp only [clsL, h 0 (by omega), h 1 (by omega), h 2 (by omega)]
    rfl
  | interior =>
    have hi : 1 ≤ i := by simpa using hk
    simp only [HoareReverseSource.width] at h
    simp (disch := omega) only [clsL, cxA, update_neq, update_at, h (3*i+2) (by omega),
      h (3*(i-1)+2) (by omega), h (3*i) (by omega), h (3*i+1) (by omega)]
  | last =>
    have hi : 1 ≤ i := by simpa using hk
    simp only [HoareReverseSource.width] at h
    simp (disch := omega) only [clsL, cxA, update_neq, update_at, h (3*i+2) (by omega),
      h (3*(i-1)+2) (by omega), h (3*i) (by omega), h (3*i+1) (by omega)]

theorem branch_ok (J k : Nat) : branch J k = .first ∨ 1 ≤ J - k := by
  unfold branch
  by_cases h0 : J - k = 0
  · rw [ite_eq_left h0]; exact Or.inl rfl
  · rw [ite_eq_right h0]; exact Or.inr (by omega)

theorem branch_width (J k : Nat) (hk : k ≤ J) :
    HoareReverseSource.width (branch J k) (J - k) ≤ 3*(J+2) := by
  unfold branch
  by_cases h0 : J - k = 0
  · rw [ite_eq_left h0]; simp only [HoareReverseSource.width]; omega
  · rw [ite_eq_right h0]; simp only [HoareReverseSource.width]; omega

/-! ### The words reaching each release -/

/-- the clean input words: carries and records zero -/
def Clean (J cb : Nat) (x : Nat) : Prop :=
  (∀ j, j ≤ J + 1 → x.testBit (3*j+2) = false) ∧ (∀ k, k ≤ J → x.testBit (cb + k) = false)

/-- the word after the cascade and the first `k` releases -/
noncomputable def wk (J cb : Nat) : Nat → Nat → Nat
  | 0, x => vCasNat (J+2) (vFwdNat J x)
  | k+1, x => outK J cb k (wk J cb k x)

theorem testBit_word_off (k : ReverseCell) (i x q : Nat) (hq : HoareReverseSource.width k i ≤ q) :
    (HoareReverseSource.word k i x).testBit q = x.testBit q := by
  rw [HoareReverseSource.testBit_word, (HoareReverseSource.action_local k i).2 _ q (by omega)]

/-- on an admitted word the release's output word is its released label -/
theorem outK_bits (J cb k x : Nat) (hk : k ≤ J) (hcb : 3*(J+2) ≤ cb) (hx : adm J cb k x) :
    Nat.testBit (outK J cb k x) = revAct 0 J k (Nat.testBit x) := by
  have hin : inpK J cb k x = x := HoareRelClassCore.inpOf_adm hx.1 hx.2
  have hw : HoareReverseSource.width (branch J k) (J - k) ≤ cb := by
    have := branch_width J k hk; omega
  funext q
  unfold outK
  rw [hin, testBit_joinW, ← action_branch J k hk]
  have hl := HoareReverseSource.action_local (branch J k) (J - k)
  by_cases h1 : q < cb + k
  · rw [ite_eq_left h1, HoareReverseSource.testBit_word]
  · rw [ite_eq_right h1]
    rw [hl.2 _ q (by omega)]
    by_cases h2 : q = cb + k
    · subst h2; rw [ite_eq_left rfl]; exact hx.2.symm
    · rw [ite_eq_right h2]

theorem release_cls (J k : Nat) (hk : k ≤ J) (g : Nat → Bool) (F : Nat → Bool)
    (h : RevProps 0 J k F g) (x : Nat) (hx : Nat.testBit x = g) :
    clsVal (branch J k) (J - k) x = 0 := by
  rw [HoareReverseSource.clsVal_eq]
  unfold branch
  by_cases h0 : J - k = 0
  · have hkJ : k = J := by omega
    have h' : RevProps 0 J J F g := hkJ ▸ h
    rw [ite_eq_left h0]
    have hr := rev_release_first 0 J F g h'
    simp only [revPre0, cxA, Nat.zero_add] at hr
    simp (disch := omega) only [update_neq] at hr
    rw [hx]
    simp only [clsL, hr]
    cases g 0 <;> cases g 1 <;> rfl
  · rw [ite_eq_right h0]
    have hr := rev_release_int 0 J k F g h (by omega)
    obtain ⟨m, hm⟩ : ∃ m, J - k = m + 1 := ⟨J - k - 1, by omega⟩
    rw [hm] at hr ⊢
    simp only [revPreI, cxA, Nat.zero_add, Nat.add_sub_cancel] at hr
    simp (disch := omega) only [update_neq, update_at] at hr
    rw [hx]
    simp (disch := omega) only [clsL, cxA, update_neq, update_at, Nat.add_sub_cancel]
    rw [hr]
    cases g (3 * (m + 1)) <;> cases g (3 * (m + 1) + 1) <;> rfl

/-- the arithmetic invariant: after `k` releases a clean input word is at the labels of
`HoareAddNoCarryLabels`, and it is admitted by release `k` -/
theorem wk_props (dim J cb : Nat) (hcb : 3*(J+2) ≤ cb) (hd : cb + (J+1) ≤ dim)
    (x : Nat) (hx : x < 2 ^ dim) (hc : Clean J cb x) :
    ∀ k, k ≤ J + 1 →
      Nat.testBit (wk J cb k x) =
        revFold 0 J k (casFold 0 (J+2) (fwdFold 0 (J+1) (Nat.testBit x))) ∧
      (k ≤ J → adm J cb k (wk J cb k x)) ∧ wk J cb k x < 2 ^ dim := by
  have hclean : ∀ j, j ≤ J + 1 → Nat.testBit x (0 + 3 * j + 2) = false := by
    intro j hj; rw [Nat.zero_add]; exact hc.1 j hj
  have hcas := cas_props 0 J (Nat.testBit x) hclean
  have hrev := rev_props 0 J (Nat.testBit x) _ hcas
  have hbits : ∀ k, k ≤ J + 1 → Nat.testBit (wk J cb k x) =
      revFold 0 J k (casFold 0 (J+2) (fwdFold 0 (J+1) (Nat.testBit x))) ∧
      (k ≤ J → adm J cb k (wk J cb k x)) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hb : Nat.testBit (wk J cb 0 x) =
          revFold 0 J 0 (casFold 0 (J+2) (fwdFold 0 (J+1) (Nat.testBit x))) := by
        simp only [wk, cas_bits, fwd_bits, revFold_zero]
      refine ⟨hb, fun hk ↦ ⟨release_cls J 0 hk _ _ (hrev 0 (by omega)) _ hb, ?_⟩⟩
      rw [hb, (hrev 0 (by omega)).rest _ (fun j hj ↦ by omega)]
      exact hc.2 0 hk
    | succ k ih =>
      intro hk
      obtain ⟨hb, ha⟩ := ih (by omega)
      have hb' : Nat.testBit (wk J cb (k+1) x) =
          revFold 0 J (k+1) (casFold 0 (J+2) (fwdFold 0 (J+1) (Nat.testBit x))) := by
        simp only [wk]
        rw [outK_bits J cb k _ (by omega) hcb (ha (by omega)), hb, revFold_succ]
      refine ⟨hb', fun hk' ↦ ⟨release_cls J (k+1) hk' _ _ (hrev (k+1) (by omega)) _ hb', ?_⟩⟩
      rw [hb', (hrev (k+1) (by omega)).rest _ (fun j hj ↦ by omega)]
      exact hc.2 (k+1) hk'
  intro k hk
  obtain ⟨hb, ha⟩ := hbits k hk
  refine ⟨hb, ha, FormalRV.Audit.Shared.WordContract.lt_of_bits (fun q hq ↦ ?_)⟩
  rw [hb, (hrev k hk).rest _ (fun j hj ↦ by omega)]
  exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hq))

/-! ### The chain of marginals -/

/-- the forgotten records after `k` releases, latest first -/
def recsD (cb : Nat) : Nat → List Nat
  | 0 => []
  | k+1 => (cb + k) :: recsD cb k

theorem mem_recsD (cb k w : Nat) : w ∈ recsD cb k ↔ cb ≤ w ∧ w < cb + k := by
  induction k with
  | zero => simp [recsD]
  | succ k ih => simp only [recsD, List.mem_cons, ih]; omega

theorem setFrame_adm (J cb k w : Nat) (hk : k ≤ J) (hcb : 3*(J+2) ≤ cb) (hw : cb ≤ w)
    (hwk : w ≠ cb + k) : FormalRV.Audit.Shared.WordContract.SetFrame (adm J cb k) w := by
  intro x y hxy
  have hcl := clsVal_congr (branch J k) (J - k) x y (branch_ok J k)
    (fun q hq ↦ hxy q (by have := branch_width J k hk; omega))
  unfold adm
  rw [hcl, hxy (cb + k) (Ne.symm hwk)]

theorem outK_keep (J cb k x w : Nat) (hk : k ≤ J) (hcb : 3*(J+2) ≤ cb) (hx : adm J cb k x)
    (hw : cb ≤ w) (_hwk : w ≠ cb + k) : (outK J cb k x).testBit w = x.testBit w := by
  rw [outK_bits J cb k x hk hcb hx]
  have hl : WindowLocal (fun q ↦ q < 3*(J+2)) (revAct 0 J k) := by
    rw [← action_branch J k hk]
    exact (HoareReverseSource.action_local _ _).mono (fun q hq ↦ by
      have := branch_width J k hk; omega)
  exact hl.2 _ w (by omega)

theorem outK_clrN (J cb k : Nat) (hk : k ≤ J) (hcb : 3*(J+2) ≤ cb) (B : List Nat)
    (hB : ∀ w ∈ B, cb ≤ w ∧ w ≠ cb + k) (x : Nat) (hx : adm J cb k x) :
    outK J cb k (WordContract.clrN B x) = WordContract.clrN B (outK J cb k x) := by
  have hx' : adm J cb k (FormalRV.Audit.Shared.WordContract.clrN B x) :=
    WordContract.SetFrame.clrN_adm B (fun w hw ↦ setFrame_adm J cb k w hk hcb (hB w hw).1
      (hB w hw).2) x hx
  apply Nat.eq_of_testBit_eq
  intro q
  rw [outK_bits J cb k _ hk hcb hx', WordContract.testBit_clrN, outK_bits J cb k _ hk hcb hx]
  have hloc : WindowLocal (fun q ↦ q < 3*(J+2)) (revAct 0 J k) := by
    rw [← action_branch J k hk]
    exact (HoareReverseSource.action_local _ _).mono (fun q hq ↦ by
      have := branch_width J k hk; omega)
  by_cases hq : q < 3*(J+2)
  · have hqB : q ∉ B := fun h ↦ by have := (hB q h).1; omega
    rw [ite_eq_right hqB]
    exact hloc.1 _ _ (fun r hr ↦ by
      rw [WordContract.testBit_clrN, ite_eq_right (fun h ↦ by have := (hB r h).1; omega)]) q hq
  · rw [hloc.2 _ q hq, hloc.2 _ q hq, FormalRV.Audit.Shared.WordContract.testBit_clrN]

/-- The chain: the cascade and the releases carry any superposition of clean words to the
superposition of their added words, once every record is forgotten. -/
theorem chain (dim J cb : Nat) (hcb : 3*(J+2) ≤ cb) (hd : cb + (J+1) ≤ dim)
    (Cf Cc : BaseCom dim) (Cr : Nat → BaseCom dim)
    (hf : PairAction Cf id (fun z ↦ word dim (vFwdNat J z)))
    (hc : PairAction Cc id (fun z ↦ word dim (vCasNat (J+2) z)))
    (hr : ∀ k, k < J + 1 → MargAction (Cr k) (inpK J cb k) [cb + k] (outK J cb k))
    (β : Nat → ℂ) (u : Nat → Nat) (hu : ∀ z, z < 2 ^ dim → u z < 2 ^ dim ∧ Clean J cb (u z)) :
    forgetRest dim (recsD cb (J+1))
      (c_eval (Com.useq Cf (Com.useq Cc
        ((List.range (J+1)).foldl (fun acc k ↦ Com.useq acc (Cr k)) Com.cskip)))
        (wordKet dim u β * (wordKet dim u β)ᴴ)) =
      wordKet dim (fun z ↦ wk J cb (J+1) (u z)) β *
        (wordKet dim (fun z ↦ wk J cb (J+1) (u z)) β)ᴴ := by
  have hlt : ∀ z, z < 2 ^ dim → vFwdNat J (u z) < 2 ^ dim := by
    intro z hz
    apply FormalRV.Audit.Shared.WordContract.lt_of_bits
    intro q hq
    rw [fwd_bits]
    have hf' := fwd_props 0 (J+1) (Nat.testBit (u z)) (fun j hj ↦ by
      rw [Nat.zero_add]; exact (hu z hz).2.1 j (by omega))
    rw [hf'.rest q (fun j hj ↦ by omega) (fun j hj ↦ by omega)]
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (hu z hz).1 (Nat.pow_le_pow_right (by omega) hq))
  -- the unitary part, exactly
  have h1 := (FormalRV.Audit.Shared.WordContract.MargAction.of_pair hf).on_wordKet (by simp) u β
    (fun z hz ↦ ⟨(hu z hz).1, rfl⟩) (fun _ _ w hw ↦ by simp at hw)
  have h2 := (FormalRV.Audit.Shared.WordContract.MargAction.of_pair hc).on_wordKet (by simp)
    (fun z ↦ vFwdNat J (u z)) β (fun z hz ↦ ⟨hlt z hz, rfl⟩) (fun _ _ w hw ↦ by simp at hw)
  simp only [forgetRest_nil] at h1 h2
  have hpos0 : (c_eval Cc (c_eval Cf (wordKet dim u β * (wordKet dim u β)ᴴ))).PosSemidef := by
    apply FormalRV.Shor.ProgramAdapters.BaseComCPTP.c_eval_psd_preserving
    apply FormalRV.Shor.ProgramAdapters.BaseComCPTP.c_eval_psd_preserving
    exact FormalRV.Audit.SharedGadgets.WordContract.wordKet_posSemidef dim u β
  -- the releases, one marginal at a time
  have hloop : ∀ k, k ≤ J + 1 →
      forgetRest dim (recsD cb k)
        (c_eval ((List.range k).foldl (fun acc k ↦ Com.useq acc (Cr k)) Com.cskip)
          (c_eval Cc (c_eval Cf (wordKet dim u β * (wordKet dim u β)ᴴ)))) =
        wordKet dim (fun z ↦ wk J cb k (u z)) β *
          (wordKet dim (fun z ↦ wk J cb k (u z)) β)ᴴ := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [List.range_zero, List.foldl_nil, recsD, forgetRest_nil]
      show c_eval Com.cskip _ = _
      rw [h1, h2]
      rfl
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hpos : (c_eval ((List.range k).foldl (fun acc k ↦ Com.useq acc (Cr k)) Com.cskip)
          (c_eval Cc (c_eval Cf (wordKet dim u β * (wordKet dim u β)ᴴ)))).PosSemidef :=
        FormalRV.Shor.ProgramAdapters.BaseComCPTP.c_eval_psd_preserving _ _ hpos0
      have hstep := (hr k (by omega)).afterS (adm J cb k) (by simp; omega)
        (fun w hw ↦ by have := (mem_recsD cb k w).mp hw; omega)
        (fun w hw ↦ by
          have := (mem_recsD cb k w).mp hw
          exact setFrame_adm J cb k w (by omega) hcb this.1 (by omega))
        (fun x _ hx ↦ HoareRelClassCore.inpOf_adm hx.1 hx.2)
        (fun x _ hx w hw ↦ by
          have := (mem_recsD cb k w).mp hw
          exact outK_keep J cb k x w (by omega) hcb hx this.1 (by omega))
        (fun x _ hx ↦ outK_clrN J cb k (by omega) hcb (recsD cb k) (fun w hw ↦ by
          have := (mem_recsD cb k w).mp hw; omega) x hx)
        (fun x _ hx w hw ↦ by
          rw [List.mem_singleton.mp hw]
          unfold outK
          exact HoareRelClassCore.joinW_cb _ _ _)
        _ hpos β (fun z ↦ wk J cb k (u z))
        (fun z hz ↦ by
          obtain ⟨_, ha, hl⟩ := wk_props dim J cb hcb hd (u z) (hu z hz).1 (hu z hz).2 k (by omega)
          exact ⟨hl, ha (by omega)⟩)
        hprev
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        c_eval_useq]
      exact hstep
  have := hloop (J+1) le_rfl
  simp only [c_eval_useq]
  exact this

/-! ### Shifts of the label maps -/

theorem ccxA_shift (b x y z : Nat) :
    ccxA (x + b) (y + b) (z + b) = shiftMap b (ccxA x y z) := by
  funext f i
  by_cases hi : b ≤ i
  · obtain ⟨w, rfl⟩ : ∃ w, i = w + b := ⟨i - b, by omega⟩
    rw [shiftMap_at]
    show update f (z + b) (xor (f (z + b)) (f (x + b) && f (y + b))) (w + b) =
      update (fun j => f (j + b)) z (xor ((fun j => f (j + b)) z)
        ((fun j => f (j + b)) x && (fun j => f (j + b)) y)) w
    by_cases hw : w = z
    · subst hw; rw [update_eq, update_eq]
    · rw [update_neq _ _ _ _ (by omega : w + b ≠ z + b), update_neq _ _ _ _ hw]
  · rw [shiftMap_below b _ f i (by omega)]
    show update f (z + b) (xor (f (z + b)) (f (x + b) && f (y + b))) i = f i
    exact update_neq _ _ _ _ (by omega)

theorem shiftMap_id (b : Nat) (f : Nat → Bool) : shiftMap b (fun g ↦ g) f = f := by
  funext i
  by_cases hi : b ≤ i
  · obtain ⟨w, rfl⟩ : ∃ w, i = w + b := ⟨i - b, by omega⟩
    rw [shiftMap_at]
  · rw [shiftMap_below b _ f i (by omega)]

theorem shiftMap_comp' (b : Nat) (F G : (Nat → Bool) → (Nat → Bool)) (f : Nat → Bool) :
    shiftMap b G (shiftMap b F f) = shiftMap b (fun g ↦ G (F g)) f :=
  (congrFun (shiftMap_comp b F G) f).symm

theorem fwdAct_shift (off k : Nat) (f : Nat → Bool) :
    fwdAct off k f = shiftMap off (fwdAct 0 k) f := by
  cases k with
  | zero =>
    show _ = shiftMap off (fun f ↦ cxA (0 + 2) (0 + 4) (cxA (0 + 2) (0 + 3)
      (ccxA (0 + 0) (0 + 1) (0 + 2) f))) f
    rw [← shiftMap_comp' off (fun f ↦ cxA (0 + 2) (0 + 3) (ccxA (0 + 0) (0 + 1) (0 + 2) f)),
      ← shiftMap_comp' off (ccxA (0 + 0) (0 + 1) (0 + 2)),
      ← ccxA_shift, ← cxA_shift, ← cxA_shift]
    simp only [fwdAct, Nat.zero_add, Nat.add_comm]
  | succ J =>
    show _ = shiftMap off (fun f ↦ cxA (0 + (3 * (J + 1) + 2)) (0 + (3 * ((J + 1) + 1) + 1))
      (cxA (0 + (3 * (J + 1) + 2)) (0 + 3 * ((J + 1) + 1))
        (cxA (0 + (3 * J + 2)) (0 + (3 * (J + 1) + 2))
          (ccxA (0 + 3 * (J + 1)) (0 + (3 * (J + 1) + 1)) (0 + (3 * (J + 1) + 2)) f)))) f
    rw [← shiftMap_comp' off (fun f ↦ cxA (0 + (3 * (J + 1) + 2)) (0 + 3 * ((J + 1) + 1))
        (cxA (0 + (3 * J + 2)) (0 + (3 * (J + 1) + 2))
          (ccxA (0 + 3 * (J + 1)) (0 + (3 * (J + 1) + 1)) (0 + (3 * (J + 1) + 2)) f))),
      ← shiftMap_comp' off (fun f ↦ cxA (0 + (3 * J + 2)) (0 + (3 * (J + 1) + 2))
          (ccxA (0 + 3 * (J + 1)) (0 + (3 * (J + 1) + 1)) (0 + (3 * (J + 1) + 2)) f)),
      ← shiftMap_comp' off (ccxA (0 + 3 * (J + 1)) (0 + (3 * (J + 1) + 1))
          (0 + (3 * (J + 1) + 2))),
      ← ccxA_shift, ← cxA_shift, ← cxA_shift, ← cxA_shift]
    simp only [fwdAct, Nat.zero_add, Nat.add_comm]

theorem fwdFold_shift (off n : Nat) (f : Nat → Bool) :
    fwdFold off n f = shiftMap off (fwdFold 0 n) f := by
  induction n with
  | zero => rw [fwdFold_zero]; exact (shiftMap_id off f).symm
  | succ n ih =>
    rw [fwdFold_succ, ih, fwdAct_shift, shiftMap_comp']
    congr 1
    funext g
    rw [fwdFold_succ]

theorem casFold_shift (off n : Nat) (f : Nat → Bool) :
    casFold off n f = shiftMap off (casFold 0 n) f := by
  induction n with
  | zero => exact (shiftMap_id off f).symm
  | succ n ih =>
    rw [casFold_succ, ih, show off + 3 * n = 3 * n + off by omega,
      show off + (3 * n + 1) = (3 * n + 1) + off by omega, cxA_shift, shiftMap_comp']
    congr 1
    funext g
    rw [casFold_succ, Nat.zero_add, Nat.zero_add]

theorem revAct_shift (off J k : Nat) (f : Nat → Bool) :
    revAct off J k f = shiftMap off (revAct 0 J k) f := by
  unfold revAct
  by_cases h : J - k = 0
  · simp only [ite_eq_left h]
    show _ = shiftMap off (fun f ↦ relA (0 + 2) (cxA (0 + 2) (0 + 3) (cxA (0 + 2) (0 + 4) f))) f
    rw [← shiftMap_comp' off (fun f ↦ cxA (0 + 2) (0 + 3) (cxA (0 + 2) (0 + 4) f)),
      ← shiftMap_comp' off (cxA (0 + 2) (0 + 4)), ← relA_shift, ← cxA_shift, ← cxA_shift]
    simp only [revAct0, revPre0, Nat.zero_add, Nat.add_comm]
  · simp only [ite_eq_right h]
    show _ = shiftMap off (fun f ↦ relA (0 + (3 * (J - k) + 2))
      (cxA (0 + (3 * ((J - k) - 1) + 2)) (0 + (3 * (J - k) + 2))
        (cxA (0 + (3 * (J - k) + 2)) (0 + (3 * ((J - k) + 1)))
          (cxA (0 + (3 * (J - k) + 2)) (0 + (3 * ((J - k) + 1) + 1)) f)))) f
    rw [← shiftMap_comp' off (fun f ↦ cxA (0 + (3 * ((J - k) - 1) + 2)) (0 + (3 * (J - k) + 2))
        (cxA (0 + (3 * (J - k) + 2)) (0 + (3 * ((J - k) + 1)))
          (cxA (0 + (3 * (J - k) + 2)) (0 + (3 * ((J - k) + 1) + 1)) f))),
      ← shiftMap_comp' off (fun f ↦ cxA (0 + (3 * (J - k) + 2)) (0 + (3 * ((J - k) + 1)))
          (cxA (0 + (3 * (J - k) + 2)) (0 + (3 * ((J - k) + 1) + 1)) f)),
      ← shiftMap_comp' off (cxA (0 + (3 * (J - k) + 2)) (0 + (3 * ((J - k) + 1) + 1))),
      ← relA_shift, ← cxA_shift, ← cxA_shift, ← cxA_shift]
    simp only [revActI, revPreI, Nat.zero_add, Nat.add_comm]

#verify_clean fwdFold_shift
#verify_clean casFold_shift
#verify_clean revAct_shift

/-! ### The chain at a placement -/

theorem carryOf_down (off : Nat) (f : Nat → Bool) (k : Nat) :
    carryOf 0 (fun j ↦ f (j + off)) k = carryOf off f k := by
  unfold carryOf
  congr 1
  · funext j; show f (0 + 3 * j + off) = f (off + 3 * j); congr 1; omega
  · funext j; show f (0 + 3 * j + 1 + off) = f (off + 3 * j + 1); congr 1; omega

/-- A release's label facts, read above the placement, are the base-0 facts. -/
theorem revProps_down {off J k : Nat} {F g : Nat → Bool} (h : RevProps off J k F g) :
    RevProps 0 J k (fun j ↦ F (j + off)) (fun j ↦ g (j + off)) where
  released I h1 h2 := by
    show g (0 + 3 * I + 2 + off) = false
    rw [show 0 + 3 * I + 2 + off = off + 3 * I + 2 by omega]; exact h.released I h1 h2
  pending I hI := by
    show g (0 + 3 * I + 2 + off) = _
    rw [show 0 + 3 * I + 2 + off = off + 3 * I + 2 by omega, carryOf_down]
    exact h.pending I hI
  top := by
    show g (0 + 3 * (J + 1) + 2 + off) = false
    rw [show 0 + 3 * (J + 1) + 2 + off = off + 3 * (J + 1) + 2 by omega]; exact h.top
  readDone j h1 h2 := by
    show g (0 + 3 * j + off) = F (0 + 3 * j + off)
    rw [show 0 + 3 * j + off = off + 3 * j by omega]; exact h.readDone j h1 h2
  readPend j hj := by
    show g (0 + 3 * j + off) = xor (F (0 + 3 * j + off)) _
    rw [show 0 + 3 * j + off = off + 3 * j by omega, carryOf_down]; exact h.readPend j hj
  targetDone j h1 h2 := by
    show g (0 + 3 * j + 1 + off) = xor (xor (F (0 + 3 * j + off)) (F (0 + 3 * j + 1 + off))) _
    rw [show 0 + 3 * j + 1 + off = off + 3 * j + 1 by omega,
      show 0 + 3 * j + off = off + 3 * j by omega, carryOf_down]
    exact h.targetDone j h1 h2
  targetPend j hj := by
    show g (0 + 3 * j + 1 + off) = xor (F (0 + 3 * j + off)) (F (0 + 3 * j + 1 + off))
    rw [show 0 + 3 * j + 1 + off = off + 3 * j + 1 by omega,
      show 0 + 3 * j + off = off + 3 * j by omega]
    exact h.targetPend j hj
  rest w hw := by
    show g (w + off) = F (w + off)
    exact h.rest (w + off) (fun j hj ↦ by have := hw j hj; omega)

/-- trip `k`'s admitted words at the placement: class `0` above it and a clean record -/
def admP (J cb off k : Nat) (x : Nat) : Prop :=
  clsVal (branch J k) (J - k) (x / 2 ^ off) = 0 ∧ x.testBit (cb + k) = false

noncomputable def inpP (J cb off k : Nat) : Nat → Nat :=
  inpOf (cb + k) 0 (fun x ↦ clsVal (branch J k) (J - k) (x / 2 ^ off)) 0

noncomputable def outP (J cb off k : Nat) (z : Nat) : Nat :=
  joinW (cb + k) (placeW off (HoareReverseSource.word (branch J k) (J - k)) (inpP J cb off k z))
    (inpP J cb off k z)

def CleanP (J cb off : Nat) (x : Nat) : Prop :=
  (∀ j, j ≤ J + 1 → x.testBit (off + 3*j + 2) = false) ∧
    (∀ k, k ≤ J → x.testBit (cb + k) = false)

noncomputable def wkP (J cb off : Nat) : Nat → Nat → Nat
  | 0, x => placeW off (vCasNat (J+2)) (placeW off (vFwdNat J) x)
  | k+1, x => outP J cb off k (wkP J cb off k x)

theorem shift_above (off W : Nat) (F : (Nat → Bool) → Nat → Bool)
    (hl : WindowLocal (fun q ↦ q < W) F) (f : Nat → Bool) (q : Nat) (hq : off + W ≤ q) :
    shiftMap off F f q = f q := by
  obtain ⟨j, rfl⟩ : ∃ j, q = j + off := ⟨q - off, by omega⟩
  rw [shiftMap_at, hl.2 _ j (by omega)]

theorem shift_local (off W : Nat) (F : (Nat → Bool) → Nat → Bool)
    (hl : WindowLocal (fun q ↦ q < W) F) : WindowLocal (fun q ↦ q < off + W) (shiftMap off F) := by
  refine ⟨fun f f' hff q hq ↦ ?_, fun f q hq ↦ shift_above off W F hl f q (by omega)⟩
  by_cases h : off ≤ q
  · obtain ⟨j, rfl⟩ : ∃ j, q = j + off := ⟨q - off, by omega⟩
    rw [shiftMap_at, shiftMap_at]
    exact hl.1 _ _ (fun r hr ↦ hff (r + off) (by omega)) j (by omega)
  · rw [shiftMap_below _ _ _ q (by omega), shiftMap_below _ _ _ q (by omega)]
    exact hff q hq

theorem revAct_localP (off J k : Nat) (hk : k ≤ J) :
    WindowLocal (fun q ↦ q < off + 3*(J+2)) (revAct off J k) := by
  have hl : WindowLocal (fun q ↦ q < 3*(J+2)) (revAct 0 J k) := by
    rw [← action_branch J k hk]
    exact (HoareReverseSource.action_local _ _).mono (fun q hq ↦ by
      have := branch_width J k hk; omega)
  have h := shift_local off _ _ hl
  have he : revAct off J k = shiftMap off (revAct 0 J k) := funext (revAct_shift off J k)
  rw [he]
  exact h

/-- on an admitted word the placed release's output word is its released label -/
theorem outP_bits (J cb off k x : Nat) (hk : k ≤ J) (hcb : off + 3*(J+2) ≤ cb)
    (hx : admP J cb off k x) :
    Nat.testBit (outP J cb off k x) = revAct off J k (Nat.testBit x) := by
  have hin : inpP J cb off k x = x := HoareRelClassCore.inpOf_adm hx.1 hx.2
  have hbits := testBit_placeW_shift off (HoareReverseSource.word (branch J k) (J - k))
    (HoareReverseSource.action (branch J k) (J - k))
    (fun y ↦ HoareReverseSource.testBit_word _ _ y) x
  rw [action_branch J k hk] at hbits
  have hloc := revAct_localP off J k hk
  funext q
  unfold outP
  rw [hin, testBit_joinW]
  by_cases h1 : q < cb + k
  · rw [ite_eq_left h1, hbits, revAct_shift]
  · rw [ite_eq_right h1, hloc.2 _ q (by omega)]
    by_cases h2 : q = cb + k
    · subst h2; rw [ite_eq_left rfl]; exact hx.2.symm
    · rw [ite_eq_right h2]

theorem release_clsP (J off k : Nat) (hk : k ≤ J) (g F : Nat → Bool)
    (h : RevProps off J k F g) (x : Nat) (hx : Nat.testBit x = g) :
    clsVal (branch J k) (J - k) (x / 2 ^ off) = 0 :=
  HoareAddNoCarryChain.release_cls J k hk _ _ (revProps_down h) (x / 2 ^ off)
    (by funext j; rw [Nat.testBit_div_two_pow, hx])

theorem start_bits (J off x : Nat) :
    Nat.testBit (wkP J 0 off 0 x) = casFold off (J+2) (fwdFold off (J+1) (Nat.testBit x)) := by
  show Nat.testBit (placeW off (vCasNat (J+2)) (placeW off (vFwdNat J) x)) = _
  rw [testBit_placeW_shift off _ _ (fun y ↦ cas_bits y (J+2)),
    testBit_placeW_shift off _ _ (fun y ↦ fwd_bits y J), ← fwdFold_shift, ← casFold_shift]

/-- the arithmetic invariant at the placement -/
theorem wk_propsP (dim J cb off : Nat) (hcb : off + 3*(J+2) ≤ cb) (hd : cb + (J+1) ≤ dim)
    (x : Nat) (hx : x < 2 ^ dim) (hc : CleanP J cb off x) :
    ∀ k, k ≤ J + 1 →
      Nat.testBit (wkP J cb off k x) =
        revFold off J k (casFold off (J+2) (fwdFold off (J+1) (Nat.testBit x))) ∧
      (k ≤ J → admP J cb off k (wkP J cb off k x)) ∧ wkP J cb off k x < 2 ^ dim := by
  have hcas := cas_props off J (Nat.testBit x) (fun j hj ↦ hc.1 j hj)
  have hrev := rev_props off J (Nat.testBit x) _ hcas
  have hbits : ∀ k, k ≤ J + 1 → Nat.testBit (wkP J cb off k x) =
      revFold off J k (casFold off (J+2) (fwdFold off (J+1) (Nat.testBit x))) ∧
      (k ≤ J → admP J cb off k (wkP J cb off k x)) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hb : Nat.testBit (wkP J cb off 0 x) =
          revFold off J 0 (casFold off (J+2) (fwdFold off (J+1) (Nat.testBit x))) := by
        rw [revFold_zero]
        exact start_bits J off x
      refine ⟨hb, fun hk ↦ ⟨release_clsP J off 0 hk _ _ (hrev 0 (by omega)) _ hb, ?_⟩⟩
      rw [hb, (hrev 0 (by omega)).rest _ (fun j hj ↦ by omega)]
      exact hc.2 0 hk
    | succ k ih =>
      intro hk
      obtain ⟨hb, ha⟩ := ih (by omega)
      have hb' : Nat.testBit (wkP J cb off (k+1) x) =
          revFold off J (k+1) (casFold off (J+2) (fwdFold off (J+1) (Nat.testBit x))) := by
        simp only [wkP]
        rw [outP_bits J cb off k _ (by omega) hcb (ha (by omega)), hb, revFold_succ]
      refine ⟨hb', fun hk' ↦ ⟨release_clsP J off (k+1) hk' _ _ (hrev (k+1) (by omega)) _ hb',
        ?_⟩⟩
      rw [hb', (hrev (k+1) (by omega)).rest _ (fun j hj ↦ by omega)]
      exact hc.2 (k+1) hk'
  intro k hk
  obtain ⟨hb, ha⟩ := hbits k hk
  refine ⟨hb, ha, FormalRV.Audit.Shared.WordContract.lt_of_bits (fun q hq ↦ ?_)⟩
  rw [hb, (hrev k hk).rest _ (fun j hj ↦ by omega)]
  exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hq))

theorem setFrame_admP (J cb off k w : Nat) (hk : k ≤ J) (hcb : off + 3*(J+2) ≤ cb)
    (hw : cb ≤ w) (hwk : w ≠ cb + k) : WordContract.SetFrame (admP J cb off k) w := by
  intro x y hxy
  have hcl := clsVal_congr (branch J k) (J - k) (x / 2 ^ off) (y / 2 ^ off) (branch_ok J k)
    (fun q hq ↦ by
      rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
      exact hxy (q + off) (by have := branch_width J k hk; omega))
  unfold admP
  rw [hcl, hxy (cb + k) (Ne.symm hwk)]

theorem outK_keepP (J cb off k x w : Nat) (hk : k ≤ J) (hcb : off + 3*(J+2) ≤ cb)
    (hx : admP J cb off k x) (hw : cb ≤ w) (_hwk : w ≠ cb + k) :
    (outP J cb off k x).testBit w = x.testBit w := by
  rw [outP_bits J cb off k x hk hcb hx]
  exact (revAct_localP off J k hk).2 _ w (by omega)

theorem outK_clrNP (J cb off k : Nat) (hk : k ≤ J) (hcb : off + 3*(J+2) ≤ cb) (B : List Nat)
    (hB : ∀ w ∈ B, cb ≤ w ∧ w ≠ cb + k) (x : Nat) (hx : admP J cb off k x) :
    outP J cb off k (WordContract.clrN B x) = WordContract.clrN B (outP J cb off k x) := by
  have hx' : admP J cb off k (FormalRV.Audit.Shared.WordContract.clrN B x) :=
    WordContract.SetFrame.clrN_adm B (fun w hw ↦ setFrame_admP J cb off k w hk hcb (hB w hw).1
      (hB w hw).2) x hx
  apply Nat.eq_of_testBit_eq
  intro q
  rw [outP_bits J cb off k _ hk hcb hx', FormalRV.Audit.Shared.WordContract.testBit_clrN,
    outP_bits J cb off k _ hk hcb hx]
  have hloc := revAct_localP off J k hk
  by_cases hq : q < off + 3*(J+2)
  · have hqB : q ∉ B := fun h ↦ by have := (hB q h).1; omega
    rw [ite_eq_right hqB]
    exact hloc.1 _ _ (fun r hr ↦ by
      rw [WordContract.testBit_clrN, ite_eq_right (fun h ↦ by have := (hB r h).1; omega)]) q hq
  · rw [hloc.2 _ q hq, hloc.2 _ q hq, FormalRV.Audit.Shared.WordContract.testBit_clrN]

/-- The chain at a placement: the placed cascade and releases carry any superposition of
clean words to the superposition of their added words, once every record is forgotten. -/
theorem chainP (dim J cb off : Nat) (hcb : off + 3*(J+2) ≤ cb) (hd : cb + (J+1) ≤ dim)
    (Cf Cc : BaseCom dim) (Cr : Nat → BaseCom dim)
    (hf : PairAction Cf id (fun z ↦ word dim (placeW off (vFwdNat J) z)))
    (hc : PairAction Cc id (fun z ↦ word dim (placeW off (vCasNat (J+2)) z)))
    (hr : ∀ k, k < J + 1 → MargAction (Cr k) (inpP J cb off k) [cb + k] (outP J cb off k))
    (β : Nat → ℂ) (u : Nat → Nat)
    (hu : ∀ z, z < 2 ^ dim → u z < 2 ^ dim ∧ CleanP J cb off (u z)) :
    forgetRest dim (recsD cb (J+1))
      (c_eval (Com.useq Cf (Com.useq Cc
        ((List.range (J+1)).foldl (fun acc k ↦ Com.useq acc (Cr k)) Com.cskip)))
        (wordKet dim u β * (wordKet dim u β)ᴴ)) =
      wordKet dim (fun z ↦ wkP J cb off (J+1) (u z)) β *
        (wordKet dim (fun z ↦ wkP J cb off (J+1) (u z)) β)ᴴ := by
  have hlt : ∀ z, z < 2 ^ dim → placeW off (vFwdNat J) (u z) < 2 ^ dim := by
    intro z hz
    apply FormalRV.Audit.Shared.WordContract.lt_of_bits
    intro q hq
    rw [testBit_placeW_shift off _ _ (fun y ↦ fwd_bits y J), ← fwdFold_shift]
    have hf' := fwd_props off (J+1) (Nat.testBit (u z)) (fun j hj ↦ (hu z hz).2.1 j (by omega))
    rw [hf'.rest q (fun j hj ↦ by omega) (fun j hj ↦ by omega)]
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (hu z hz).1 (Nat.pow_le_pow_right (by omega) hq))
  have h1 := (FormalRV.Audit.Shared.WordContract.MargAction.of_pair hf).on_wordKet (by simp) u β
    (fun z hz ↦ ⟨(hu z hz).1, rfl⟩) (fun _ _ w hw ↦ by simp at hw)
  have h2 := (FormalRV.Audit.Shared.WordContract.MargAction.of_pair hc).on_wordKet (by simp)
    (fun z ↦ placeW off (vFwdNat J) (u z)) β (fun z hz ↦ ⟨hlt z hz, rfl⟩)
    (fun _ _ w hw ↦ by simp at hw)
  simp only [forgetRest_nil] at h1 h2
  have hpos0 : (c_eval Cc (c_eval Cf (wordKet dim u β * (wordKet dim u β)ᴴ))).PosSemidef := by
    apply FormalRV.Shor.ProgramAdapters.BaseComCPTP.c_eval_psd_preserving
    apply FormalRV.Shor.ProgramAdapters.BaseComCPTP.c_eval_psd_preserving
    exact FormalRV.Audit.SharedGadgets.WordContract.wordKet_posSemidef dim u β
  have hloop : ∀ k, k ≤ J + 1 →
      forgetRest dim (recsD cb k)
        (c_eval ((List.range k).foldl (fun acc k ↦ Com.useq acc (Cr k)) Com.cskip)
          (c_eval Cc (c_eval Cf (wordKet dim u β * (wordKet dim u β)ᴴ)))) =
        wordKet dim (fun z ↦ wkP J cb off k (u z)) β *
          (wordKet dim (fun z ↦ wkP J cb off k (u z)) β)ᴴ := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [List.range_zero, List.foldl_nil, recsD, forgetRest_nil]
      show c_eval Com.cskip _ = _
      rw [h1, h2]
      rfl
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hpos : (c_eval ((List.range k).foldl (fun acc k ↦ Com.useq acc (Cr k)) Com.cskip)
          (c_eval Cc (c_eval Cf (wordKet dim u β * (wordKet dim u β)ᴴ)))).PosSemidef :=
        FormalRV.Shor.ProgramAdapters.BaseComCPTP.c_eval_psd_preserving _ _ hpos0
      have hstep := (hr k (by omega)).afterS (admP J cb off k) (by simp; omega)
        (fun w hw ↦ by have := (mem_recsD cb k w).mp hw; omega)
        (fun w hw ↦ by
          have := (mem_recsD cb k w).mp hw
          exact setFrame_admP J cb off k w (by omega) hcb this.1 (by omega))
        (fun x _ hx ↦ HoareRelClassCore.inpOf_adm hx.1 hx.2)
        (fun x _ hx w hw ↦ by
          have := (mem_recsD cb k w).mp hw
          exact outK_keepP J cb off k x w (by omega) hcb hx this.1 (by omega))
        (fun x _ hx ↦ outK_clrNP J cb off k (by omega) hcb (recsD cb k) (fun w hw ↦ by
          have := (mem_recsD cb k w).mp hw; omega) x hx)
        (fun x _ hx w hw ↦ by
          rw [List.mem_singleton.mp hw]
          unfold outP
          exact HoareRelClassCore.joinW_cb _ _ _)
        _ hpos β (fun z ↦ wkP J cb off k (u z))
        (fun z hz ↦ by
          obtain ⟨_, ha, hl⟩ := wk_propsP dim J cb off hcb hd (u z) (hu z hz).1 (hu z hz).2 k
            (by omega)
          exact ⟨hl, ha (by omega)⟩)
        hprev
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        c_eval_useq]
      exact hstep
  have := hloop (J+1) le_rfl
  simp only [c_eval_useq]
  exact this

#verify_clean revProps_down
#verify_clean outP_bits
#verify_clean wk_propsP
#verify_clean chainP


#verify_clean fwd_bits
#verify_clean cas_bits
#verify_clean action_branch
#verify_clean outK_bits
#verify_clean release_cls
#verify_clean wk_props
#verify_clean chain

end FormalRV.Audit.Gidney2025.HoareAddNoCarryChain
