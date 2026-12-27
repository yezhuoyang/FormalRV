import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LaneWindow
import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LaneRest

/-!
# Trips of the lane program's prime loop

A trip is the window-major first loop of `K` primes (`lane_trip`), stated here as a stage of the
branch invariant with no record readings (`trip_stage`), followed by the lanes' rests
(`lane_rests`). Each trip has its own lane system: the lanes share their registers, and differ
from trip to trip only in the tables they read and the record bands they write. After a trip's
`W1` windows the master label is the next trip's master label at window `0`, every lane holding
the dlog word it reached (`mlab_next`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FormalRV.Audit.Gidney2025Fixed.Lanes

open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.HoareLoop1Coherent
open FormalRV.Audit.Gidney2025.OnePrimeFramed
open FormalRV.QParamSpec.BasisRail
open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open HoareLoop1LookupContract (recordStride)
open HoareLoop3Coherent (BrInv)

/-- with no record readings, the branch invariant is the forgotten-records equation -/
theorem brInv_nil_iff {dim : Nat} {ι : Type} (B : List Nat) (S : Finset ι) (a : ι → ℂ)
    (lab : ι → Nat → Bool) (rho : DensityMat dim) :
    BrInv [] B S (fun _ ↦ a) (fun _ ↦ lab) rho ↔
      rho.PosSemidef ∧ forgetRest dim B rho = forgetRest dim B (superOf dim S a lab) := by
  constructor
  · intro I
    refine ⟨I.pos, ?_⟩
    have h := I.br 0 (by simp)
    rwa [HoareLoop3Coherent.keyBranch_nil] at h
  · rintro ⟨hp, he⟩
    refine ⟨hp, ?_, fun m hm ↦ ?_, fun m hm x _ ↦ ?_⟩
    · show _ = ∑ m : Fin (2 ^ ([] : List Nat).length), HoareLoop3Coherent.keyBranch dim [] m.val _
      simp [HoareLoop3Coherent.keyBranch_nil]
    · rw [HoareLoop3Coherent.keyBranch_nil]; exact he
    · simp only [List.length_nil, pow_zero, Nat.lt_one_iff] at hm
      subst hm; rfl

section Trip

variable (L : LaneSys) (LG : LaneGeo L) (buf fb : Nat) (BG : BufGeo L buf fb)
  (hexp : L.v "expBase" + L.v "m" ≤ fb) (hfbd : fb ≤ L.v "dim")
  (F : Nat) (c : Ctx) (hv : ∀ s, c.lookupVar s = (L.v s : ℂ)) (aenv : ArrEnv)
  (hfb : ∀ k, k < L.K → L.pp k + 2 ^ L.v "w1" ≤ fb)
  (hfbc : ∀ k, k < L.K → fb ≤ L.rc k)

include LG BG hexp hfbd F hv hfb hfbc in
/-- a trip's first loop as a stage of the branch invariant: every lane runs all `W1`
windows, and every lane's loop-1 records are forgotten -/
theorem trip_stage (B : List Nat)
    (hB : ∀ w ∈ B, w < L.v "dim" ∧ fb ≤ w ∧
      ∀ k, k < L.K → (w < L.rc k ∨ L.rc k + L.v "W1" * recordStride L.v ≤ w))
    {ι : Type} (S : Finset ι) (a : ι → ℂ) (sp : ι → Nat → Bool) (x0 : ι → Nat → Nat)
    (y : ι → Nat) (hsp : ∀ x ∈ S, ∀ q, L.v "dim" ≤ q → sp x q = false)
    (hbuf : ∀ x ∈ S, ∀ i, i < L.v "w1" → sp x (buf + i) = false)
    (rho : DensityMat (L.v "dim"))
    (I : BrInv [] B S (fun _ ↦ a)
      (fun _ x ↦ L.mlab (arrAt aenv "Tanf") (sp x) (x0 x) (y x) (fun _ ↦ 0) none) rho) :
    BrInv [] (B ++ L.lrecs (L.v "W1") 0) S (fun _ ↦ a)
      (fun _ x ↦ L.mlab (arrAt aenv "Tanf") (sp x) (x0 x) (y x) (fun _ ↦ L.v "W1") none)
      (c_eval (L.tripCmd buf aenv (L.v "W1")) rho) := by
  obtain ⟨hp, he⟩ := (brInv_nil_iff B S a _ rho).mp I
  exact (brInv_nil_iff _ S a _ _).mpr
    (lane_trip L LG buf fb BG hexp hfbd F c hv aenv hfb hfbc B hB S a sp x0 y hsp hbuf rho hp he
      (L.v "W1") le_rfl)

end Trip

/-! ### From one trip to the next -/

section Next

variable (L L' : LaneSys) (LG : LaneGeo L) (LG' : LaneGeo L') (tanf : Nat → Nat)

include LG LG' in
/-- after a trip's `W1` windows the master label is the next trip's master label at window `0`,
every lane holding the dlog word it reached: the two trips' lanes share their registers, and
each trip's record band lies in the prime loop's record band, which the spectator word holds
clean -/
theorem mlab_next (R : RestLay) (t : Nat) (RG : RestGeo L R t)
    (hv : L'.v = L.v) (hK : L'.K = L.K) (hdl : L'.dl = L.dl) (had : L'.ad = L.ad)
    (hpp : L'.pp = L.pp)
    (hrc : ∀ k < L.K, ∀ q, L.rc k ≤ q → q < L.rc k + L.v "W1" * recordStride L.v →
      (L.v "cb" ≤ q ∧ q < L.v "cb" + L.v "P" * pW L.v) ∨ (L.v "recBase" ≤ q ∧ q < L.v "recTop"))
    (hrc' : ∀ k < L.K, ∀ q, L'.rc k ≤ q → q < L'.rc k + L.v "W1" * recordStride L.v →
      (L.v "cb" ≤ q ∧ q < L.v "cb" + L.v "P" * pW L.v) ∨ (L.v "recBase" ≤ q ∧ q < L.v "recTop"))
    (z e : Nat) (x0 : Nat → Nat) (y : Nat) (q : Nat) :
    L.mlab tanf (L.spE z e) x0 y (fun _ ↦ L.v "W1") none q =
      L'.mlab tanf (L'.spE z e) (fun k ↦ dl (L.vk k) tanf (L.v "W1") (x0 k) y) y
        (fun _ ↦ 0) none q := by
  have hsp : L'.spE z e = L.spE z e := by unfold LaneSys.spE; rw [hv]
  rw [hsp]
  have := RG.top_cb; have := RG.cb_rec; have := RG.exp_acc; have := RG.acc_top
  -- a lane wire off its dlog rails is clean in both labels
  have hclean (q : Nat) (hq : (L.v "cb" ≤ q ∧ q < L.v "cb" + L.v "P" * pW L.v) ∨
      (L.v "recBase" ≤ q ∧ q < L.v "recTop")) (he : ¬ L.Exp q) : L.spE z e q = false := by
    unfold LaneSys.spE
    rw [ite_eq_right (show ¬ (L.v "accBase" ≤ q ∧ q < L.v "accBase" + 3 * (L.v "f" + 2)) by omega),
      ite_eq_left (Or.inr (Or.inr hq))]
  by_cases he : L.Exp q
  · rw [mlab_exp L tanf _ x0 y _ q he]
    have he' : L'.Exp q := by unfold LaneSys.Exp at he ⊢; rw [hv]; exact he
    rw [mlab_exp L' tanf _ _ y _ q he']
    rw [hv]
  have he' : ¬ L'.Exp q := by unfold LaneSys.Exp at he ⊢; rw [hv]; exact he
  -- the dlog rails of a lane
  by_cases hd : ∃ k < L.K, L.dl k ≤ q ∧ q < L.dl k + 3 * L.v "D"
  · obtain ⟨k, hk, hq⟩ := hd
    rw [mlab_dlog L LG tanf _ x0 y _ k q hk hq]
    rw [mlab_dlog L' LG' tanf _ _ y _ k q (by rw [hK]; exact hk)
      (by rw [hdl, hv]; exact hq)]
    simp only [hdl, hv]
    rfl
  have hd' : ∀ k < L.K, ¬ (L.dl k ≤ q ∧ q < L.dl k + 3 * L.v "D") := fun k hk h ↦ hd ⟨k, hk, h⟩
  -- a wire of lane `k` in one trip: its address or product wire in the other, or a record wire
  have hReg (k : Nat) (hk : k < L.K) (hr : L.Reg k q) :
      L'.Reg k q ∨ ((L.v "cb" ≤ q ∧ q < L.v "cb" + L.v "P" * pW L.v) ∨
        (L.v "recBase" ≤ q ∧ q < L.v "recTop")) := by
    unfold LaneSys.Reg at hr ⊢
    rw [hdl, had, hpp, hv]
    rcases hr with h | h | h | h
    · exact absurd h (hd' k hk)
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (hrc k hk q h.1 h.2)
  have hReg' (k : Nat) (hk : k < L.K) (hr : L'.Reg k q) :
      L.Reg k q ∨ ((L.v "cb" ≤ q ∧ q < L.v "cb" + L.v "P" * pW L.v) ∨
        (L.v "recBase" ≤ q ∧ q < L.v "recTop")) := by
    unfold LaneSys.Reg at hr ⊢
    rw [hdl, had, hpp, hv] at hr
    rcases hr with h | h | h | h
    · exact absurd h (hd' k hk)
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (hrc' k hk q h.1 h.2)
  have hnd (k : Nat) (hk : k < L.K) : ¬ (L'.dl k ≤ q ∧ q < L'.dl k + 3 * L'.v "D") := by
    rw [hdl, hv]; exact hd' k hk
  cases ho : L.own q with
  | some k =>
    obtain ⟨hk, hr⟩ := (LG.own_some q k).mp ho
    rw [mlab_lane_clean L LG tanf _ x0 y _ k q ho (hd' k hk)]
    cases ho' : L'.own q with
    | some k' =>
      obtain ⟨hk', -⟩ := (LG'.own_some q k').mp ho'
      rw [hK] at hk'
      exact (mlab_lane_clean L' LG' tanf _ _ y _ k' q ho' (hnd k' hk')).symm
    | none =>
      rw [mlab_none L' tanf _ _ y _ q he' ho']
      rcases hReg k hk hr with h | h
      · have := (LG'.own_some q k).mpr ⟨by rw [hK]; exact hk, h⟩
        rw [ho'] at this; exact absurd this (by simp)
      · exact (hclean q h he).symm
  | none =>
    rw [mlab_none L tanf _ x0 y _ q he ho]
    cases ho' : L'.own q with
    | some k' =>
      obtain ⟨hk', hr'⟩ := (LG'.own_some q k').mp ho'
      rw [hK] at hk'
      rw [mlab_lane_clean L' LG' tanf _ _ y _ k' q ho' (hnd k' hk')]
      rcases hReg' k' hk' hr' with h | h
      · have := (LG.own_some q k').mpr ⟨hk', h⟩
        rw [ho] at this; exact absurd this (by simp)
      · exact hclean q h he
    | none => rw [mlab_none L' tanf _ _ y _ q he' ho']

end Next

#verify_clean brInv_nil_iff
#verify_clean trip_stage
#verify_clean mlab_next

end FormalRV.Audit.Gidney2025Fixed.Lanes
