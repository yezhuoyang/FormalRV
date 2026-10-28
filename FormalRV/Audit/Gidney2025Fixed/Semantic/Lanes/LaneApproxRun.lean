import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LaneApproxBridge

/-!
# The lane approximate run on the input family

The mask (`scatter_stepL`), the lane prime loop (`Concrete.prime_loop`, entered at the first trip's
master label and left at the tail's) and Gidney2025's tail (`t_stage`), on the lane input family:
once every record is forgotten the state is the lane output family (`approx_runL`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000

namespace FormalRV.Audit.Gidney2025Fixed.Lanes

open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.ApproxFramed
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open ResourceProof (gDefs)
open OnePrimeFramed (pW dAf holds_conj)
open PrimesFramed (vk pre PT mem_PT pFuel pFuel_pos)
open TailFramed (tR t_stage tamp)
open ScatterBandFramed (wire)
open FormalRV.QParam.Ex1W (hBandComW)
open HoareDlogTables (Tables)
open HoareTailRow (tailWidth)

section run
variable (F : Nat) (c : Ctx) (TB : Tables) (u : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat)
  (hu : ∀ s, c.lookupVar s = (u s : ℂ))
  (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
  (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (hT : TB.At c)
  (hr : SProp'.holds gDefs (aFuel F u) c arowL.requires)
include hu hr

theorem hrpL : SProp'.holds gDefs (pFuel (F + TailFramed.rowFuel 0 u) u) c prowL.requires := by
  rw [aFuel_p]; exact a_prowL _ (aFuel_two F u) c u hu hr

include hT in
theorem hrtL : SProp'.holds gDefs (TailFramed.rowFuel (F + pFuel 0 u) (tv u)) (ct c u)
    TailFramed.trow.requires := by
  rw [aFuel_t]
  exact a_trowL _ (aFuel_two F u) c u hu hr TB hT (by unfold aFuel pFuel; omega)

/-- the lane facts, from the row's `requires` -/
theorem a_lfL : Concrete.LaneFacts u :=
  lane_facts _ (pFuel_pos _ u) c u hu (hrpL F c u hu hr)

/-- the layout the labels read, from the row's `requires` -/
theorem a_layL : ALay u := by
  have G := Concrete.row_pgeo _ c u hu (hrpL F c u hu hr)
  obtain ⟨-, -, -, -, p38, -, -, p33, -⟩ := a_factsL _ (aFuel_two F u) c u hu hr
  have p31 : u "addrBase" + u "w1" ≤ u "ppBase" :=
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hu "addrBase"))
      (valN_var _ _ _ _ _ (hu "w1"))) (valN_var _ _ _ _ _ (hu "ppBase")) (holds_conj _ _ _ 31 _ hr)
  exact ⟨G, p38, p33, p31⟩

include ht hb hT in
/-- the lane run on the input family -/
theorem approx_runL :
    forgetRest (u "dim") (tR (tv u) ++ ((Concrete.trips u).Bin (Concrete.rest u) (u "P" / u "K") ++
        (Concrete.trips u).tail.lrecs (u "W1") 0))
      (c_eval (HoareTailRow.command (tv u) aenv tb)
        (c_eval ((Concrete.trips u).primesCmd (Concrete.rest u) TB (u "bufBase") aenv tb)
          (c_eval (hBandComW (u "dim") (wire (u "accBase")) (u "maskBits"))
            (superOf (u "dim") (A0 u) (tamp c u) (fun x ↦ labAL u x.1 x.2 0 0))))) =
      forgetRest (u "dim") (tR (tv u) ++ ((Concrete.trips u).Bin (Concrete.rest u) (u "P" / u "K") ++
          (Concrete.trips u).tail.lrecs (u "W1") 0))
        (superOf (u "dim") (PT u) (aoutAmp c u)
          (fun t ↦ labAL u t.1 t.2.1 0 ((t.2.2 + pre TB u (u "P") t.2.1) % u "trunc"))) := by
  have L := a_layL F c u hu hr
  have LF := a_lfL F c u hu hr
  have hp := hrpL F c u hu hr
  have htr := hrtL F c TB u hu hT hr
  have hvt := ct_values c u hu
  have hlay := TailFramed.layout_of_row _ (ct c u) (tv u) hvt htr
  have htab : TailFramed.TableLaw TB (tv u) (arrAt aenv "Tanf") := fun j addr hj ha ↦
    HoareTailRow.tail_table _ (ct c u) (tv u) hvt (TailFramed.req_old _ _ htr) _ ht TB hT j addr hj ha
  have := LF.exp_dlog; have := LF.dlog_acc; have := LF.dstride; have := LF.acc_buf
  have := LF.buf_res; have := LF.res_help; have := LF.top_cb; have := LF.blocks_top
  have := LF.help_addr; have := LF.addr_pp1; have := LF.pp_blk1; have := LF.cb_rec
  have := LF.recTop_dim; have := LF.rb3_top
  have hcrec := L.crec
  have hp2 := Nat.two_pow_pos (u "w1")
  have hd := Nat.mul_le_mul_right (u "dlogStride") (show 1 ≤ u "K" from LF.K_pos)
  have hrs := Nat.mul_le_mul_right (u "restStride") (show 1 ≤ u "K" from LF.K_pos)
  have hrb : u "recBase" ≤ Concrete.rb3 u := by unfold Concrete.rb3; omega
  have heq (z y d e : Nat) (hz : z < 2 ^ u "dim") := labAL_eq u (by omega) LF.exp_dlog
    (by omega) (by omega) (by omega) (by omega) (by omega) z y d e hz
  rw [FormalRV.Shor.ProgramAdapters.CircPairRail.superOf_congr _ _ _ _ (fun x ↦ labA u (zc u x.1) x.2 0 0)
    (fun x hx ↦ heq _ _ _ _ ((mem_A0 u x).mp hx).1), scatter_stepL c u hu L]
  have I0 := HoareLoop3Coherent.brInv_input (dim := u "dim") (PT u) (aoutAmp c u)
    (fun t ↦ labA u (zc u t.1) t.2.1 0 t.2.2)
  have I0' := FormalRV.Audit.Gidney2025.HoareLoop3Coherent.brInv_congr I0 (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ _ _ _ ↦ rfl)
    (lab' := fun _ t ↦ ((Concrete.trips u).trip (Concrete.rest u) 0).mlab (arrAt aenv "Tanf")
      ((Concrete.lanes u).spE (zA u t.1) t.2.2) (fun _ ↦ 0) t.2.1 (fun _ ↦ 0) none)
    (fun _ _ x hx q hq ↦ by
      show labA u (zc u x.1) x.2.1 0 x.2.2 q = _
      rw [labA_labL u LF hcrec _ _ _ _ q hq]
      exact Concrete.labL_in LF (arrAt aenv "Tanf") _ _ _ q)
  have I1 := Concrete.prime_loop LF TB aenv tb
    (Concrete.laneCs (F + TailFramed.rowFuel 0 u) c TB u aenv tb hu ht hb hT hp)
    (tab_first _ c TB u aenv hu ht hT hp) (tab_tail _ c TB u aenv hu ht hT hp)
    (tab_zero _ c u aenv hu ht hp) (aFuel F u) c hu (PT u) (aoutAmp c u) (fun t ↦ zA u t.1)
    (fun t ↦ t.2.1) (fun t ↦ t.2.2)
    (fun x hx ↦ by
      obtain ⟨-, hy, hs⟩ := (mem_PT u x).mp hx
      exact ⟨zA_lt u x.1, hy, lt_of_lt_of_le hs LF.mb_trunc⟩) _ I0'
  have hpr : ∀ i < u "P", 1 < TB.pr i := by
    intro i hi
    have hLp := Concrete.Lp_pos LF
    have hKP := LF.KP
    have hk : i / (u "P" / u "K") < u "K" := by rw [Nat.div_lt_iff_lt_mul hLp]; omega
    have ht' : i % (u "P" / u "K") < u "P" / u "K" := Nat.mod_lt _ hLp
    have hcl := Concrete.lane_req _ (pFuel_pos _ u) c u hu hp _ _ hk ht'
    have := (OnePrimeFramed.op_p _ (by unfold pFuel; omega) (Concrete.cL c u _ _) TB _
      (Concrete.cL_values c u hu _ _) hT hcl).1
    rw [LaneSys.vr_i] at this
    have hdm : i / (u "P" / u "K") * (Concrete.rest u).Lp + i % (u "P" / u "K") = i := by
      show i / (u "P" / u "K") * (u "P" / u "K") + i % (u "P" / u "K") = i
      rw [Nat.mul_comm]; exact Nat.div_add_mod i _
    rw [hdm] at this
    omega
  have I1' := FormalRV.Audit.Gidney2025.HoareLoop3Coherent.brInv_congr I1 (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ _ _ _ ↦ rfl)
    (lab' := fun _ t ↦ labA u (zc u t.1) t.2.1 (dAf TB (vk u (u "P")) t.2.1)
      ((t.2.2 + pre TB u (u "P") t.2.1) % u "trunc"))
    (fun _ _ x hx q hq ↦ by
      obtain ⟨-, -, hs⟩ := (mem_PT u x).mp hx
      show _ = labA u (zc u x.1) x.2.1 (dAf TB (vk u (u "P")) x.2.1)
        ((x.2.2 + pre TB u (u "P") x.2.1) % u "trunc") q
      rw [labA_labL u LF hcrec _ _ _ _ q hq]
      exact congrFun (Concrete.out_lab LF TB (arrAt aenv "Tanf") (zA u x.1) x.2.1 x.2.2
        (lt_of_lt_of_le hs LF.mb_trunc) hpr) q)
  have I2 := t_stage (F + pFuel 0 u) (ct c u) (tv u) TB aenv tb hvt ht hT htr []
    ((Concrete.trips u).Bin (Concrete.rest u) (u "P" / u "K") ++
      (Concrete.trips u).tail.lrecs (u "W1") 0)
    (fun _ h ↦ absurd h List.not_mem_nil)
    (fun q hq ↦ (Concrete.B_band u LF q hq).1)
    (fun _ _ _ h ↦ absurd h List.not_mem_nil)
    (fun q hq hreg ↦ by
      obtain ⟨hlt, hb'⟩ := Concrete.B_band u LF q hq
      unfold TailFramed.RegT at hreg
      rw [tw_tv] at hreg
      simp only [tv_ne u _ (by decide : "expBase" ≠ "cb"), tv_ne u _ (by decide : "m" ≠ "cb"),
        tv_ne u _ (by decide : "dlogBase" ≠ "cb"), tv_ne u _ (by decide : "D" ≠ "cb"),
        tv_ne u _ (by decide : "addrBase" ≠ "cb"), tv_ne u _ (by decide : "w1" ≠ "cb"),
        tv_ne u _ (by decide : "ppBase" ≠ "cb"), tv_cb] at hreg
      omega)
    (fun _ h ↦ absurd h List.not_mem_nil)
    (PT u) _ _ _ I1' (fun _ _ x hx ↦ by
      obtain ⟨-, hy, -⟩ := (mem_PT u x).mp hx
      refine ⟨?_, fun q hq ↦ ?_⟩
      · rw [wordsT_labA u _ _ _ _ hy]
        exact Finset.mem_range.mpr hy
      · rw [wordsT_labA u _ _ _ _ hy]
        exact t_in_labA TB u L _ (zc u x.1) x.2.1 _ q hq)
  have I2' := FormalRV.Audit.Gidney2025.HoareLoop3Coherent.brInv_congr I2 (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ _ _ _ ↦ rfl)
    (lab' := fun _ t ↦ labA u (zc u t.1) t.2.1 0 ((t.2.2 + pre TB u (u "P") t.2.1) % u "trunc"))
    (fun _ _ x hx q hq ↦ by
      obtain ⟨-, hy, -⟩ := (mem_PT u x).mp hx
      show TailFramed.tl TB (tv u) (arrAt aenv "Tanf") (tv u "W1")
        (bitWord (labA u (zc u x.1) x.2.1 (dAf TB (vk u (u "P")) x.2.1)
          ((x.2.2 + pre TB u (u "P") x.2.1) % u "trunc"))
          (u "dim"), TailFramed.wordsT (tv u) (labA u (zc u x.1) x.2.1 (dAf TB (vk u (u "P")) x.2.1)
            ((x.2.2 + pre TB u (u "P") x.2.1) % u "trunc"))) q = _
      rw [wordsT_labA u _ _ _ _ hy]
      exact t_out_labA TB u L _ (zc u x.1) x.2.1 _ q hq
        (TailFramed.dl_zero (ct c u) (tv u) TB aenv hlay hvt ht hT htab 0 x.2.1 hy))
  have hbr := I2'.br 0 (by simp)
  rw [HoareLoop1Coherent.keyBranch_nil] at hbr
  rw [FormalRV.Shor.ProgramAdapters.CircPairRail.superOf_congr _ (PT u) _ _
    (fun t ↦ labA u (zc u t.1) t.2.1 0 ((t.2.2 + pre TB u (u "P") t.2.1) % u "trunc"))
    (fun x hx ↦ heq _ _ _ _ ((mem_PT u x).mp hx).1)]
  exact hbr

end run

#verify_clean approx_runL

end FormalRV.Audit.Gidney2025Fixed.Lanes
