import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LaneTabs
import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LaneRowBasis

/-!
# The lane prime loop's spec row at its command

`gPrimesL`'s parsed row holds at the lane prime loop's command (`p_blockAtL`, `p_rowL`): the
`assumes` family is the first trip's master family with every lane at a fresh register; the trips
and the tail carry it (`Concrete.prime_loop`), each lane's rest at a context built from the row's
`requires` (`laneCs`), the lanes' extra tables read off the `requires` (`tab_first`, `tab_tail`,
`tab_zero`); after the tail the master label is the `ensures` label (`out_lab`), and the records
the loop forgets are the ones the `ensures` leaves unnamed (`B_restL`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FormalRV.Audit.Gidney2025Fixed.Lanes

open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Audit.Gidney2025
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open FormalRV.QParamSpec.BasisForget (mem_restWires)
open ResourceProof (gDefs)
open OnePrimeFramed (conj holds_conj oprow pW rs oR dAf oamp)
open PrimesFramed (pctx pctx_values pval_ne PT mem_PT pfam pfam_vector pfam_wires_sub
  pfam_wires_of pIn_covers pOut_mem PGeo pFuel pFuel_pos mt_at vk pre)
open HoareDlogTables (Tables)
open HoareLoop1LookupContract (recordStride)

namespace Concrete

/-- the serial layout facts the lane layout implies -/
theorem lane_pgeo (u : String → Nat) (L : LaneFacts u) (hM : 1 ≤ u "modN" / 2 ^ u "shT")
    (hMt : u "modN" / 2 ^ u "shT" ≤ u "trunc") : PGeo u := by
  have := L.exp_dlog; have := L.dstride; have := L.dlog_acc; have := L.acc_buf; have := L.buf_res
  have := L.res_help; have := L.help_addr; have := L.addr_pp1; have := L.pp_blk1
  have := L.blocks_top; have := L.top_cb; have := L.cb_rec; have := L.rb3_top
  have := L.recTop_dim; have := L.K_pos
  have hp2 := Nat.two_pow_pos (u "w1")
  have hd := Nat.mul_le_mul_right (u "dlogStride") (show 1 ≤ u "K" from L.K_pos)
  have hr := Nat.mul_le_mul_right (u "restStride") (show 1 ≤ u "K" from L.K_pos)
  have hrb : u "recBase" ≤ rb3 u := by unfold rb3; omega
  exact ⟨L.P_pos, L.exp_dlog, by omega, by omega, by omega, by omega, by omega, L.top_cb,
    L.cb_rec, by omega, L.recTop_dim, L.trunc_f, L.mb_pos, L.mb_trunc, L.mb_f, by omega, by omega,
    by omega, hM, hMt⟩

/-- the row's fuel is a lane prime's unit fuel -/
theorem unit_fuel_L (F : Nat) (u : String → Nat) (k t : Nat) (hi : k * (u "P" / u "K") + t ≤ u "P") :
    OnePrimeFramed.unitFuel (F + 2 * (u "P" - (k * (u "P" / u "K") + t)))
      ((lanes u).vr (rest u) k t) = pFuel F u := by
  have hv (s : String) (h : s ∉ S9) : (lanes u).vr (rest u) k t s = u s :=
    LaneSys.vr_ne _ _ _ _ _ h
  unfold OnePrimeFramed.unitFuel OnePrimeFramed.opFuel pFuel OnePrimeFramed.ovh OnePrimeFramed.o1
    OnePrimeFramed.o2 OnePrimeFramed.o3 OnePrimeFramed.o4 OnePrimeFramed.o5
  rw [LaneSys.vr_i]
  simp (disch := decide) only [hv]
  show _ = _
  have : (rest u).Lp = u "P" / u "K" := rfl
  rw [this]
  omega

/-- the tail's loop-1 records: each lane's band in the tail band -/
theorem mem_tail_lrecs (u : String → Nat) (hu : LaneFacts u) (q : Nat) :
    q ∈ (trips u).tail.lrecs (u "W1") 0 ↔ ∃ k < u "K",
      u "recBase" + k * (u "W1" * recordStride u) ≤ q ∧
        q < u "recBase" + k * (u "W1" * recordStride u) + u "W1" * recordStride u := by
  have LG := tail_geo hu
  unfold LaneSys.lrecs
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨k, hk, hq⟩
    have hk' := List.mem_range.mp hk
    have G := LG.geo k hk'
    rw [show jvAt (u "W1") 0 k = u "W1" by simp [jvAt], HoareLoop1Coherent.mem_allRecs _ G] at hq
    simp only [LaneSys.vk_cb, LaneSys.stride_vk] at hq
    exact ⟨k, hk', hq⟩
  · rintro ⟨k, hk, hq⟩
    have G := LG.geo k hk
    refine ⟨k, List.mem_range.mpr hk, ?_⟩
    rw [show jvAt (u "W1") 0 k = u "W1" by simp [jvAt], HoareLoop1Coherent.mem_allRecs _ G]
    simp only [LaneSys.vk_cb, LaneSys.stride_vk]
    exact hq

/-- every record the lane prime loop forgets lies in the prime records' band or the record band -/
theorem B_band (u : String → Nat) (hu : LaneFacts u) (q : Nat)
    (hq : q ∈ (trips u).Bin (rest u) (u "P" / u "K") ++ (trips u).tail.lrecs (u "W1") 0) :
    q < u "dim" ∧ ((u "cb" ≤ q ∧ q < u "cb" + u "P" * pW u) ∨
      (u "recBase" ≤ q ∧ q < u "recTop")) := by
  have := hu.top_cb; have := hu.cb_rec; have := hu.rb3_top; have := hu.recTop_dim
  have hrb : u "recBase" + u "K" * (u "W1" * recordStride u) ≤ rb3 u := by unfold rb3; omega
  have hw : u "W1" * recordStride u ≤ pW u := by unfold pW; omega
  rcases List.mem_append.mp hq with h | h
  · obtain ⟨t, ht, k, hk, h⟩ := (LaneTrips.mem_Bin (trips u) (rest u) (fun t ht ↦ trip_geo hu t ht) q
      (u "P" / u "K") le_rfl).mp h
    have N := vr_num hu k t hk ht
    have G := N.geo
    have hi : k * (u "P" / u "K") + t < u "P" := by
      have := G.i_lt; rw [LaneSys.vr_i, LaneSys.vr_ne _ _ _ _ _ (by decide)] at this; exact this
    rcases h with h | h
    · have h1 := Nat.mul_le_mul_right (pW u) (show k * (u "P" / u "K") + t + 1 ≤ u "P" by omega)
      rw [Nat.succ_mul] at h1
      change u "cb" + (k * (u "P" / u "K") + t) * pW u ≤ q ∧
        q < u "cb" + (k * (u "P" / u "K") + t) * pW u + u "W1" * recordStride u at h
      exact ⟨by omega, Or.inl ⟨by omega, by omega⟩⟩
    · have hd : q < u "dim" := by
        have := (List.mem_filter.mp h).1; rw [List.mem_range] at this
        rwa [LaneSys.vr_ne _ _ _ _ _ (by decide)] at this
      have hm := (List.mem_filter.mp h).2
      simp only [decide_eq_true_eq] at hm
      have hband := OnePrimeFramed.one_prime_band _ G
      have hrecs := G.recs_fit
      rw [LaneSys.pW_vr, LaneSys.vr_cb] at hm hband hrecs
      rw [LaneSys.vr_recBase] at hrecs
      rw [LaneSys.rb_vr, LaneSys.rs_vr] at hm
      have hX : (rest u).sl k t + pW u ≤ rb3 u := by
        have e1 : pW (lanes u).v = pW u := rfl
        have e3 : (rest u).rb3 = rb3 u := rfl
        rw [e1] at hband hrecs; rw [e3] at hrecs; omega
      have hm' : ((rest u).sl k t ≤ q ∧ q < (rest u).sl k t + pW u) ∨
          (rb3 u + (k * (u "P" / u "K") + t) * rs u ≤ q ∧
            q < rb3 u + (k * (u "P" / u "K") + t) * rs u + rs u) := hm
      have hrs1 := Nat.mul_le_mul_right (rs u) (show k * (u "P" / u "K") + t + 1 ≤ u "P" by omega)
      rw [Nat.succ_mul] at hrs1
      have hsl : u "recBase" ≤ (rest u).sl k t := by
        show u "recBase" ≤ u "recBase" + _ + _; omega
      exact ⟨hd, Or.inr ⟨by omega, by omega⟩⟩
  · obtain ⟨k, hk, h⟩ := (mem_tail_lrecs u hu q).mp h
    have h1 := Nat.mul_le_mul_right (u "W1" * recordStride u) (show k + 1 ≤ u "K" by omega)
    rw [Nat.succ_mul] at h1
    exact ⟨by omega, Or.inr ⟨by omega, by omega⟩⟩

section row
variable (F : Nat) (c : Ctx) (TB : Tables) (u : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat)
  (hu : ∀ s, c.lookupVar s = (u s : ℂ))
  (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
  (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (hT : TB.At c)
  (hr : SProp'.holds gDefs (pFuel F u) c prowL.requires)

include hu ht hb hT hr in
/-- every lane's rest context at every trip, from the row's `requires` -/
noncomputable def laneCs (t : Nat) (htt : t < u "P" / u "K") (k : Nat) (hk : k < u "K") :
    RestCtx TB ((lanes u).vr (rest u) k t) aenv tb :=
  restCtxOf (F + 2 * (u "P" - (k * (u "P" / u "K") + t))) (cL c u k t) TB _ aenv tb
    (cL_values c u hu k t) ht hb hT (by
      have LF := lane_facts (pFuel F u) (pFuel_pos F u) c u hu hr
      have hi := (vr_num LF k t hk htt).geo.i_lt
      rw [LaneSys.vr_i, LaneSys.vr_ne _ _ _ _ _ (by decide)] at hi
      have hi' : k * (u "P" / u "K") + t < u "P" := hi
      rw [unit_fuel_L F u k t hi'.le]
      exact lane_req (pFuel F u) (pFuel_pos F u) c u hu hr k t hk htt)

include hu hr in
theorem row_pgeo : PGeo u := by
  have VC (s : String) (f : Nat) := valN_var gDefs f c s (u s) (hu s)
  have h1 := pFuel_pos F u
  exact lane_pgeo u (lane_facts (pFuel F u) h1 c u hu hr)
    (le_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 1) (mt_at _ h1 c u (hu "modN") (hu "shT"))
      (holds_conj _ _ _ 59 _ hr))
    (le_of_holds _ _ _ _ _ _ _ (mt_at _ h1 c u (hu "modN") (hu "shT")) (VC "trunc" _)
      (holds_conj _ _ _ 60 _ hr))

include hu hr in
/-- the `assumes` column is the first trip's family with clean lanes -/
theorem in_densityL :
    Ket.toVec gDefs (pFuel F u) c (u "dim") (pfam pInL) *
        (Ket.toVec gDefs (pFuel F u) c (u "dim") (pfam pInL))ᴴ =
      superOf (u "dim") (PT u) (oamp c u) (fun x ↦ labL u x.1 x.2.1 0 x.2.2) := by
  have h1 := pFuel_pos F u
  have LF := lane_facts (pFuel F u) h1 c u hu hr
  rw [pfam_vector (pFuel F u) c u hu pInL pInL_basis, ← superOf_eq_ket]
  refine FormalRV.Shor.ProgramAdapters.CircPairRail.superOf_congr _ _ _ _ _ (fun x hx ↦ ?_)
  obtain ⟨hz, -, hs⟩ := (mem_PT u x).mp hx
  exact in_basisL (pFuel F u) h1 c u hu LF x hz hs

include hu hT hr in
/-- the `ensures` column is the row label after the last prime -/
theorem out_densityL :
    Ket.toVec gDefs (pFuel F u) c (u "dim") (pfam pOutL) *
        (Ket.toVec gDefs (pFuel F u) c (u "dim") (pfam pOutL))ᴴ =
      superOf (u "dim") (PT u) (oamp c u) (fun x ↦ labL u x.1 x.2.1
        (dAf TB (vk u (u "P")) x.2.1) ((x.2.2 + pre TB u (u "P") x.2.1) % u "trunc")) := by
  have h1 := pFuel_pos F u
  have LF := lane_facts (pFuel F u) h1 c u hu hr
  rw [pfam_vector (pFuel F u) c u hu pOutL pOutL_basis, ← superOf_eq_ket]
  refine FormalRV.Shor.ProgramAdapters.CircPairRail.superOf_congr _ _ _ _ _ (fun x hx ↦ ?_)
  obtain ⟨hz, -, -⟩ := (mem_PT u x).mp hx
  exact out_basisL (pFuel F u) h1 c u hu LF x TB hT
    (by unfold pFuel OnePrimeFramed.ovh; omega) hz

include hu hr in
/-- the `assumes` names every wire -/
theorem in_names_allL :
    restWires (u "dim") (Ket.wires gDefs (pFuel F u) c (pfam pInL)) = [] := by
  have h1 := pFuel_pos F u
  have G := row_pgeo F c u hu hr
  have LF := lane_facts (pFuel F u) h1 c u hu hr
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro q hq
  obtain ⟨hlt, hno⟩ := mem_restWires _ _ q hq
  exact hno (pfam_wires_of (pFuel F u) c u hu pInL q
    (pIn_covers (pFuel F u) h1 c u hu G LF.D2 LF.clD LF.W3a2 (0, 0, 0) q hlt))

include hu hr in
/-- every record the lane prime loop forgets is unnamed by the `ensures` -/
theorem B_restL (q : Nat)
    (hq : q ∈ (trips u).Bin (rest u) (u "P" / u "K") ++ (trips u).tail.lrecs (u "W1") 0) :
    q < u "dim" ∧ q ∈ restWires (u "dim") (Ket.wires gDefs (pFuel F u) c (pfam pOutL)) := by
  have h1 := pFuel_pos F u
  have G := row_pgeo F c u hu hr
  have LF := lane_facts (pFuel F u) h1 c u hu hr
  obtain ⟨hlt, hb⟩ := B_band u LF q hq
  refine ⟨hlt, ?_⟩
  simp only [restWires, List.mem_filter, List.mem_range, decide_eq_true_eq]
  refine ⟨hlt, fun hn ↦ ?_⟩
  obtain ⟨x, hx⟩ := pfam_wires_sub (pFuel F u) c pOutL q hn
  have := ((pOut_mem (pFuel F u) h1 c u hu G LF.D2 LF.clD LF.W3a2 x q).mp hx).2
  omega

include hu ht hb hT hr in
/-- the lane prime loop's row at one context, from the prime loop -/
theorem p_blockAtL :
    BlockAt prowL gDefs (pFuel F u) c (u "dim")
      ((trips u).primesCmd (rest u) TB (u "bufBase") aenv tb) := by
  have h1 := pFuel_pos F u
  have LF := lane_facts (pFuel F u) h1 c u hu hr
  have hp : ∀ i < u "P", 1 < TB.pr i := by
    intro i hi
    have hLp := Lp_pos LF
    have hKP := LF.KP
    have hk : i / (u "P" / u "K") < u "K" := by
      rw [Nat.div_lt_iff_lt_mul hLp]; omega
    have ht' : i % (u "P" / u "K") < u "P" / u "K" := Nat.mod_lt _ hLp
    have hcl := lane_req (pFuel F u) h1 c u hu hr _ _ hk ht'
    have := (OnePrimeFramed.op_p _ (by unfold pFuel; omega) (cL c u _ _) TB _
      (cL_values c u hu _ _) hT hcl).1
    rw [LaneSys.vr_i] at this
    have hdm : i / (u "P" / u "K") * (rest u).Lp + i % (u "P" / u "K") = i := by
      show i / (u "P" / u "K") * (u "P" / u "K") + i % (u "P" / u "K") = i
      rw [Nat.mul_comm]; exact Nat.div_add_mod i _
    rw [hdm] at this
    omega
  intro ρ hρ
  have hin : ρ = superOf (u "dim") (PT u) (oamp c u) (fun x ↦ labL u x.1 x.2.1 0 x.2.2) := by
    have h' := hρ
    unfold AssertionHolds at h'
    rw [prowL_assumes] at h'
    have e := (satisfiesKetStab_eq_full _ _ _ _ _ ρ (in_names_allL F c u hu hr)).mp h'
    rw [e]
    exact in_densityL F c u hu hr
  show postHolds gDefs (pFuel F u) c (u "dim") prowL.ensures prowL.ensures
    (c_eval ((trips u).primesCmd (rest u) TB (u "bufBase") aenv tb) ρ)
  rw [prowL_ensures]
  change satisfiesKetStab gDefs (pFuel F u) c (u "dim") (pfam pOutL)
    (c_eval ((trips u).primesCmd (rest u) TB (u "bufBase") aenv tb) ρ)
  unfold satisfiesKetStab
  dsimp only
  have hfit : ∀ w ∈ (trips u).Bin (rest u) (u "P" / u "K") ++ (trips u).tail.lrecs (u "W1") 0,
      w < u "dim" := fun w hw ↦ (B_restL F c u hu hr w hw).1
  have hsub : ∀ w ∈ (trips u).Bin (rest u) (u "P" / u "K") ++ (trips u).tail.lrecs (u "W1") 0,
      w ∈ restWires (u "dim") (Ket.wires gDefs (pFuel F u) c (pfam pOutL)) :=
    fun w hw ↦ (B_restL F c u hu hr w hw).2
  have I0 : HoareLoop3Coherent.BrInv [] [] (PT u) (fun _ ↦ oamp c u)
      (fun _ x ↦ ((trips u).trip (rest u) 0).mlab (arrAt aenv "Tanf")
        ((lanes u).spE x.1 x.2.2) (fun _ ↦ 0) x.2.1 (fun _ ↦ 0) none) ρ := by
    rw [hin]
    refine FormalRV.Audit.Gidney2025.HoareLoop3Coherent.brInv_congr (HoareLoop3Coherent.brInv_input _ _ _)
      (fun _ h ↦ absurd h List.not_mem_nil) (fun _ _ _ _ ↦ rfl) (fun _ _ x _ q _ ↦ ?_)
    exact labL_in LF (arrAt aenv "Tanf") x.1 x.2.1 x.2.2 q
  have I := prime_loop LF TB aenv tb (laneCs F c TB u aenv tb hu ht hb hT hr)
    (tab_first F c TB u aenv hu ht hT hr) (tab_tail F c TB u aenv hu ht hT hr)
    (tab_zero F c u aenv hu ht hr) (pFuel F u) c hu (PT u) (oamp c u) (fun x ↦ x.1)
    (fun x ↦ x.2.1) (fun x ↦ x.2.2)
    (fun x hx ↦ by
      obtain ⟨hz, hy, hs⟩ := (mem_PT u x).mp hx
      exact ⟨hz, hy, lt_of_lt_of_le hs LF.mb_trunc⟩) ρ I0
  have hbr := I.br 0 (by simp)
  rw [HoareLoop1Coherent.keyBranch_nil] at hbr
  have hlab : superOf (u "dim") (PT u) (oamp c u) (fun x ↦ (trips u).tail.mlab (arrAt aenv "Tanf")
        ((lanes u).spE x.1 ((trips u).eIn (rest u) TB x.2.1 x.2.2 (u "P" / u "K")))
        ((trips u).x0Out (rest u) TB x.2.1) x.2.1 (fun _ ↦ 0) none) =
      superOf (u "dim") (PT u) (oamp c u) (fun x ↦ labL u x.1 x.2.1
        (dAf TB (vk u (u "P")) x.2.1) ((x.2.2 + pre TB u (u "P") x.2.1) % u "trunc")) :=
    FormalRV.Shor.ProgramAdapters.CircPairRail.superOf_congr _ _ _ _ _ (fun x hx ↦ by
      obtain ⟨-, -, hs⟩ := (mem_PT u x).mp hx
      exact out_lab LF TB (arrAt aenv "Tanf") x.1 x.2.1 x.2.2
        (lt_of_lt_of_le hs LF.mb_trunc) hp)
  rw [out_densityL F c TB u hu hT hr, ← forgetRest_absorb_subset _ _ _ hsub hfit,
    ← forgetRest_absorb_subset _ _ _ hsub hfit (superOf _ _ _ _), ← hlab]
  exact congrArg _ hbr

end row

/-- the lane prime loop's spec block -/
theorem p_blockL (F : Nat) (c : Ctx) (TB : Tables) (u : String → Nat) (aenv : ArrEnv)
    (tb : Nat → Nat) (hu : ∀ s, c.lookupVar s = (u s : ℂ))
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (hT : TB.At c) :
    Block prowL gDefs (pFuel F u) c (u "dim")
      ((trips u).primesCmd (rest u) TB (u "bufBase") aenv tb) := by
  unfold Block
  rw [prowL_binders]
  intro α hr
  exact p_blockAtL F _ TB u aenv tb (fun s ↦ by simpa [Ctx.lookupVar] using! hu s)
    (fun n ↦ by simpa [Ctx.lookupArr] using! ht n) (fun n ↦ by simpa [Ctx.lookupArr] using! hb n) hT hr

/-- the lane prime loop's row at its command -/
theorem p_rowL (F : Nat) (c : Ctx) (TB : Tables) (u : String → Nat) (aenv : ArrEnv)
    (tb : Nat → Nat) (hu : ∀ s, c.lookupVar s = (u s : ℂ))
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (hT : TB.At c) :
    SourceRow prowL gDefs (pFuel F u) c (u "dim")
      ((trips u).primesCmd (rest u) TB (u "bufBase") aenv tb) :=
  (sourceRow_none _ _ _ _ _ _ prowL_given).mpr (p_blockL F c TB u aenv tb hu ht hb hT)

end Concrete

#verify_clean Concrete.p_blockAtL
#verify_clean Concrete.p_rowL

end FormalRV.Audit.Gidney2025Fixed.Lanes
