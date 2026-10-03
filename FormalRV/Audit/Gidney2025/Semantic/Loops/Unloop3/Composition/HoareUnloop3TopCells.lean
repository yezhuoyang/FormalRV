import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Composition.HoareUnloop3TopLowering
import FormalRV.Audit.Gidney2025.Semantic.Readout.Outcomes.HoareMzCells

/-! # `gUnloop3`: THE ROW, ON THE CELLS RAIL

The unit's `requires` discharges every round's geometry (§1 — the chain's arithmetic: windows fit
their registers, every slot lies above every band), so the rounds are their parsed ROW
(`HoareUnloop3RoundsCells.rounds_cells`); the dlog word rides through the rounds by a
control-preserving frame of the cascade row (§2 — a cascade never changes its controls) and by
avoidance elsewhere; the tail's ten statements are the Z-readout ROW (`mz_support`, at every
accumulator value by basis support), the X-readout ROW (`mx_support`), the copy ROW (the cascade
row read at the dlog word), GE2021's power-product cells, the closing vent (diagonal), the release
cells and the uncopy ROW, each framed by `ComAvoids`. -/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.HoareUnloop3TopCells

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.QParamSpec.BasisForget FormalRV.Shor.ProgramAdapters.CircPairRail
open ResourceProof (gDefs gGadgets gU3Req)
open HoareUnloop3TopLowering
open HoareUnloop3RoundsLowering (trip trip_cb trip_u2 trip_ne)
open HoareUnloop3RoundsCells (Geometry' no_rounds)
open HoareUnloop3RoundCells (Geometry swap_avoids vent_frame satCells_meas_frame two_mul_band core
  round_layout)
open HoareUnloop3RoundLowering (halfBValues withCb withCb_cb withCb_ne)
open HoareUnloop3HalfCells (StepReq bandWidth_trip)
open HoareUnloop3StepCells (bandWidth Layout addrC ppZ carryZ flagC ppLoZ ppHiZ ppRestZ ppLoP
  ppHiP addrLo addrHi relW widthE relE geo mem_zeroBand_add fit_of_zeroBand addrBand ppBand
  carryBand flagBand exists_word addr_orig triple_conj xorNN_cancel)
open HoareTailRow (triple_lists fit_app satCells_append_iff triple_of_blockAt mem_wordCells
  mem_map_range)
open HoareAddNoCarryAvoids (addNoCarryComAt_avoids)
open HoareLoop1CopyCells (wordCells)
open Matrix
open scoped ComplexOrder

/-! ## §1 THE UNIT'S `requires` DISCHARGES EVERY ROUND -/

/-- the unit's eighteen `requires` conjuncts, as ℕ facts -/
structure TopLayout (v : String → Nat) : Prop where
  ell2 : 2 ≤ v "ell"
  w_pos : 0 < v "w3"
  W3a2 : 2 ≤ v "W3a"
  W3b_pos : 0 < v "W3b"
  mod2 : 2 ≤ v "modulus"
  dlog_res : v "dlogBase" + 3 * (v "D" + 2) ≤ v "resBase"
  res_help : v "resBase" + 3 * (v "ell" + 2) ≤ v "helpBase"
  help_addr : v "helpBase" + 3 * (v "ell" + 2) ≤ v "addrBase"
  addr_pp : v "addrBase" + 2 * v "w3" ≤ v "ppBase"
  pp_dim : v "ppBase" + 2 ^ (2 * v "w3") ≤ v "dim"
  band_rec : v "cb" + (v "W3a" - 2) * (2 * v "W3b" * bandWidth v) + 2 * v "ell" + 2 +
    2 * (2 ^ v "w3" - v "w3" - 1) ≤ v "recBase"
  rec_top : v "recBase" + (v "W3a" - 2) * v "W3b" + 2 ≤ v "recTop"
  rec_dim : v "recTop" ≤ v "dim"
  windows_D : v "W3a" * v "w3" ≤ v "D"
  res_windows : v "resBase" + 3 * (v "W3b" * v "w3") ≤ v "helpBase"
  pp_top : v "ppBase" + 2 ^ (2 * v "w3") ≤ v "top"
  top_cb : v "top" ≤ v "cb"

def bandE : SExpr := ((SExpr.lit 2).mul (.var "W3b")).mul widthE

/-- the power facts every window argument needs -/
theorem pow3 (w : Nat) (hw : 0 < w) :
    w < 2 ^ w ∧ 2 * w < 2 ^ (2 * w) ∧ 2 ^ w + 2 ^ w ≤ 2 ^ (2 * w) := by
  refine ⟨Nat.lt_two_pow_self, Nat.lt_two_pow_self, ?_⟩
  rw [show 2 * w = w + w by omega, pow_add]
  have : 2 ≤ 2 ^ w := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  nlinarith

theorem layout_of_requires (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hr : SProp'.holds gDefs F c gU3Req.requires) : TopLayout v := by
  have vv (s : String) := valN_var gDefs F c s (v s) (hv s)
  have lit (n : Nat) := valN_lit gDefs F c n
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, -⟩ := hr
  have hW3a : 2 ≤ v "W3a" := le_of_holds _ _ _ _ _ _ _ (lit 2) (vv "W3a") h3
  have hp2 := valN_pow gDefs F c _ _ 2 (2 * v "w3") (lit 2)
    (valN_mul _ _ _ _ _ _ _ (lit 2) (vv "w3"))
  have hw3 : v "w3" < 2 ^ v "w3" := Nat.lt_two_pow_self
  have hrelv : SExpr.evalF gDefs F c relE = ((2 * (2 ^ v "w3" - v "w3" - 1) : Nat) : ℂ) :=
    HoareUnloop3HalfCells.rel_at F c (v "w3") (vv "w3")
  exact ⟨le_of_holds _ _ _ _ _ _ _ (lit 2) (vv "ell") h1,
    lt_of_holds _ _ _ _ _ _ _ (lit 0) (vv "w3") h2, hW3a,
    lt_of_holds _ _ _ _ _ _ _ (lit 0) (vv "W3b") h4,
    le_of_holds _ _ _ _ _ _ _ (lit 2) (vv "modulus") h5,
    le_of_holds _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (vv "dlogBase") (valN_mul _ _ _ _ _ _ _
      (lit 3) (valN_add _ _ _ _ _ _ _ (vv "D") (lit 2)))) (vv "resBase") h6,
    le_of_holds _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (vv "resBase") (valN_mul _ _ _ _ _ _ _
      (lit 3) (valN_add _ _ _ _ _ _ _ (vv "ell") (lit 2)))) (vv "helpBase") h7,
    le_of_holds _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (vv "helpBase") (valN_mul _ _ _ _ _ _ _
      (lit 3) (valN_add _ _ _ _ _ _ _ (vv "ell") (lit 2)))) (vv "addrBase") h8,
    le_of_holds _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (vv "addrBase")
      (valN_mul _ _ _ _ _ _ _ (lit 2) (vv "w3"))) (vv "ppBase") h9,
    le_of_holds _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (vv "ppBase") hp2) (vv "dim") h10,
    le_of_holds _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _
      (valN_add _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (vv "cb") (valN_mul _ _ _ _ _ _ _
        (valN_sub _ _ _ _ _ _ _ (vv "W3a") (lit 2) hW3a)
        (valN_mul _ _ _ _ _ _ _ (valN_mul _ _ _ _ _ _ _ (lit 2) (vv "W3b"))
          (HoareUnloop3StepCells.width_value F c v hv))))
        (valN_mul _ _ _ _ _ _ _ (lit 2) (vv "ell"))) (lit 2)) hrelv) (vv "recBase") h11,
    le_of_holds _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (vv "recBase")
      (valN_mul _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ (vv "W3a") (lit 2) hW3a) (vv "W3b")))
      (lit 2)) (vv "recTop") h12,
    le_of_holds _ _ _ _ _ _ _ (vv "recTop") (vv "dim") h13,
    le_of_holds _ _ _ _ _ _ _ (valN_mul _ _ _ _ _ _ _ (vv "W3a") (vv "w3")) (vv "D") h14,
    le_of_holds _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (vv "resBase") (valN_mul _ _ _ _ _ _ _
      (lit 3) (valN_mul _ _ _ _ _ _ _ (vv "W3b") (vv "w3")))) (vv "helpBase") h15,
    le_of_holds _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (vv "ppBase") hp2) (vv "top") h16,
    le_of_holds _ _ _ _ _ _ _ (vv "top") (vv "cb") h17⟩

/-- the round's record consumption -/
def R (v : String → Nat) : Nat := 2 * v "W3b" * bandWidth v

/-- the arithmetic every trip's `requires` reads from the unit's conjuncts -/
theorem step_facts (v : String → Nat) (u2 : Nat) (hu2 : u2 < v "W3a" - 2)
    (k2 : Nat) (hk2 : k2 < v "W3b") :
    2 * v "W3b" * bandWidth v = v "W3b" * bandWidth v + v "W3b" * bandWidth v ∧
    u2 * (2 * v "W3b" * bandWidth v) + 2 * v "W3b" * bandWidth v ≤
      (v "W3a" - 2) * (2 * v "W3b" * bandWidth v) ∧
    k2 * bandWidth v + bandWidth v ≤ v "W3b" * bandWidth v ∧
    (v "W3a" - u2) * v "w3" ≤ v "W3a" * v "w3" ∧
    (v "W3b" - 1 - k2 + 1) * v "w3" ≤ v "W3b" * v "w3" ∧
    (v "W3a" - 2 - u2) * v "W3b" ≤ (v "W3a" - 2) * v "W3b" ∧
    (v "W3a" - 2 - u2) * v "W3b" = (v "W3a" - 3 - u2) * v "W3b" + v "W3b" ∧
    3 * (v "W3a" - 1 - u2 + 1) * v "w3" = 3 * ((v "W3a" - u2) * v "w3") ∧
    3 * (v "W3b" - 1 - k2 + 1) * v "w3" = 3 * ((v "W3b" - 1 - k2 + 1) * v "w3") := by
  have hmR : (u2 + 1) * (2 * v "W3b" * bandWidth v) ≤
      (v "W3a" - 2) * (2 * v "W3b" * bandWidth v) := Nat.mul_le_mul_right _ hu2
  have hmS : (k2 + 1) * bandWidth v ≤ v "W3b" * bandWidth v := Nat.mul_le_mul_right _ hk2
  rw [Nat.succ_mul] at hmR hmS
  refine ⟨two_mul_band v, hmR, hmS, Nat.mul_le_mul_right _ (Nat.sub_le _ _),
    Nat.mul_le_mul_right _ (by omega), Nat.mul_le_mul_right _ (Nat.sub_le _ _), ?_, ?_, ?_⟩
  · rw [show v "W3a" - 2 - u2 = (v "W3a" - 3 - u2) + 1 by omega, Nat.succ_mul]
  · rw [show v "W3a" - 1 - u2 + 1 = v "W3a" - u2 by omega, Nat.mul_assoc]
  · exact Nat.mul_assoc _ _ _

theorem bandWidth_halfB (w : String → Nat) : bandWidth (halfBValues w) = bandWidth w := rfl
theorem bandWidth_withCb (w : String → Nat) (c : Nat) : bandWidth (withCb w c) = bandWidth w := rfl

/-- ★ THE CHAIN'S ARITHMETIC: every trip of HalfA of every round satisfies the step's `requires`,
from the unit's own conjuncts -/
theorem step_req_of_top_A (v : String → Nat) (h : TopLayout v) (u2 : Nat)
    (hu2 : u2 < v "W3a" - 2) (k2 : Nat) (hk2 : k2 < v "W3b") :
    StepReq (HoareUnloop3HalfLowering.trip (trip v u2) false k2) := by
  have hg := pow3 (v "w3") h.w_pos
  obtain ⟨hR, hmR, hmS, hj, hk, hW3b, e1, e2, e3⟩ := step_facts v u2 hu2 k2 hk2
  have hbr := h.band_rec; have hrt := h.rec_top; have hrd := h.rec_dim
  have hwD := h.windows_D; have hrw := h.res_windows
  have hdr := h.dlog_res; have hrh := h.res_help; have hha := h.help_addr; have hap := h.addr_pp
  have hpd := h.pp_dim; have hpt := h.pp_top; have htc := h.top_cb
  have hell := h.ell2; have hw := h.w_pos; have hm := h.mod2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp +decide only [HoareUnloop3HalfLowering.trip_ne, HoareUnloop3HalfLowering.trip_j,
      HoareUnloop3HalfLowering.trip_k, HoareUnloop3HalfLowering.trip_cb,
      HoareUnloop3HalfLowering.trip_rOff_false, bandWidth_trip,
      HoareUnloop3RoundsCells.bandWidth_trip, trip_ne, trip_cb, trip_u2]
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact Nat.le_sub_of_add_le (by omega)
  · omega
  · omega
  · omega
  · omega
  · omega
  · rw [Nat.add_sub_cancel' (show v "cb" + u2 * (2 * v "W3b" * bandWidth v) + k2 * bandWidth v ≤
      v "recBase" + (v "W3a" - 2) * v "W3b" by omega)]
    omega
  · rw [e2]; omega
  · rw [e3]; omega
  · omega
  · omega
  · omega

/-- ★ and every trip of HalfB -/
theorem step_req_of_top_B (v : String → Nat) (h : TopLayout v) (u2 : Nat)
    (hu2 : u2 < v "W3a" - 2) (k2 : Nat) (hk2 : k2 < v "W3b") :
    StepReq (HoareUnloop3HalfLowering.trip (halfBValues (trip v u2)) true k2) := by
  have hg := pow3 (v "w3") h.w_pos
  obtain ⟨hR, hmR, hmS, hj, hk, hW3b, e1, e2, e3⟩ := step_facts v u2 hu2 k2 hk2
  have hbr := h.band_rec; have hrt := h.rec_top; have hrd := h.rec_dim
  have hwD := h.windows_D; have hrw := h.res_windows
  have hdr := h.dlog_res; have hrh := h.res_help; have hha := h.help_addr; have hap := h.addr_pp
  have hpd := h.pp_dim; have hpt := h.pp_top; have htc := h.top_cb
  have hell := h.ell2; have hw := h.w_pos; have hm := h.mod2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp +decide only [HoareUnloop3HalfLowering.trip_ne, HoareUnloop3HalfLowering.trip_j,
      HoareUnloop3HalfLowering.trip_k, HoareUnloop3HalfLowering.trip_cb,
      HoareUnloop3HalfLowering.trip_rOff_true, bandWidth_trip, bandWidth_halfB, bandWidth_withCb,
      HoareUnloop3RoundsCells.bandWidth_trip, halfBValues, withCb_ne, withCb_cb, trip_ne, trip_cb,
      trip_u2]
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact Nat.le_sub_of_add_le (by omega)
  · omega
  · omega
  · omega
  · omega
  · omega
  · rw [Nat.add_sub_cancel' (show v "cb" + u2 * (2 * v "W3b" * bandWidth v) +
      v "W3b" * bandWidth v + k2 * bandWidth v ≤
      v "recBase" + (v "W3a" - 3 - u2) * v "W3b" + v "W3b" - 1 - k2 by omega)]
    omega
  · rw [e2]; omega
  · rw [e3]; omega
  · omega
  · omega
  · omega

theorem geometry_of_top (v : String → Nat) (h : TopLayout v) : Geometry' v := by
  have hg := pow3 (v "w3") h.w_pos
  refine ⟨h.W3a2, fun u2 hu2 ↦ ⟨h.W3b_pos, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact fun k2 hk2 ↦ step_req_of_top_A v h u2 hu2 k2 hk2
  · exact fun k2 hk2 ↦ step_req_of_top_B v h u2 hu2 k2 hk2
  · intro i hi
    have := h.res_help; have := h.help_addr; have := h.addr_pp; have := h.pp_dim
    simp +decide only [trip_ne] at hi ⊢
    constructor <;> omega
  · show v "resBase" + 3 * (v "ell" + 2) ≤ v "helpBase"; exact h.res_help
  · show v "cb" + u2 * (2 * v "W3b" * bandWidth v) + 2 * v "W3b" * bandWidth v ≤ v "recBase"
    have hmR : (u2 + 1) * (2 * v "W3b" * bandWidth v) ≤
        (v "W3a" - 2) * (2 * v "W3b" * bandWidth v) := Nat.mul_le_mul_right _ hu2
    rw [Nat.succ_mul] at hmR
    have := h.band_rec
    omega

/-! ## §2 THE DLOG WORD RIDES THROUGH THE ROUNDS -/

/-- the dlog rail -/
def dlogW (v : String → Nat) (dlog : Nat) : List (Nat × Bool) :=
  wordCells (v "dlogBase" + 1) 3 (v "D") dlog
/-- the residue rail -/
def resW (v : String → Nat) (res : Nat) : List (Nat × Bool) :=
  wordCells (v "resBase" + 1) 3 (v "ell" + 1) res
/-- the helper's accumulator rail -/
def helpW (v : String → Nat) (x : Nat) : List (Nat × Bool) :=
  wordCells (v "helpBase" + 1) 3 (v "ell" + 1) x


/-- a dlog-rail cell is a control of the high copy or lies off both its rails -/
theorem dlog_cell_copy (w : String → Nat) (h : Layout w) (hD : ∀ p ∈ dlogW w 0, p.1 < w "dim")
    (hres : w "dlogBase" + 3 * w "D" + 1 ≤ w "resBase") (dlog : Nat) (p : Nat × Bool)
    (hp : p ∈ dlogW w dlog) :
    (∃ i, i < HoareLoop3CopyContract.values w true "n" ∧
        p.1 = HoareLoop3CopyContract.values w true "cBase" +
          HoareLoop3CopyContract.values w true "cStride" * i) ∨
      ((∀ i, i < HoareLoop3CopyContract.values w true "n" →
          p.1 ≠ HoareLoop3CopyContract.values w true "cBase" +
            HoareLoop3CopyContract.values w true "cStride" * i) ∧
        (∀ i, i < HoareLoop3CopyContract.values w true "n" →
          p.1 ≠ HoareLoop3CopyContract.values w true "tBase" +
            HoareLoop3CopyContract.values w true "tStride" * i)) := by
  have := h.help_addr; have := h.dlog_res; have := h.res_help
  simp only [HoareLoop3CopyContract.values, if_true]
  obtain ⟨k, hk, rfl⟩ := (mem_wordCells _ _ _ _ _).mp hp
  dsimp only
  by_cases hin : w "j" * w "w3" ≤ k ∧ k < w "j" * w "w3" + w "w3"
  · left
    exact ⟨k - w "j" * w "w3", by omega, by omega⟩
  · right
    constructor
    · intro i hi; omega
    · intro i hi; omega

theorem avoids_useq_left {dim q : Nat} {a b : BaseCom dim} (h : ComAvoids q (Com.useq a b)) :
    ComAvoids q a := by
  cases h; assumption
theorem avoids_useq_right {dim q : Nat} {a b : BaseCom dim} (h : ComAvoids q (Com.useq a b)) :
    ComAvoids q b := by
  cases h; assumption


/-! ## §3 THE TAIL'S CELL PIECES -/

/-- one release's record count -/
def relC (v : String → Nat) : Nat := 2 ^ v "w3" - v "w3" - 1
def rBand (v : String → Nat) : List (Nat × Bool) :=
  zeroBandCells (v "cb") ((v "W3a" - 2) * (2 * v "W3b" * bandWidth v))
def mzRec (v : String → Nat) : List (Nat × Bool) := zeroBandCells (base v) (v "ell" + 1)
def mxRec (v : String → Nat) : List (Nat × Bool) :=
  zeroBandCells (base v + v "ell" + 1) (v "ell" + 1)
def relLRec (v : String → Nat) : List (Nat × Bool) :=
  zeroBandCells (base v + 2 * v "ell" + 2) (relC v)
def relHRec (v : String → Nat) : List (Nat × Bool) :=
  zeroBandCells (base v + 2 * v "ell" + 2 + relC v) (relC v)
/-- the unit's whole record band -/
def total (v : String → Nat) : Nat :=
  (v "W3a" - 2) * (2 * v "W3b" * bandWidth v) + 2 * v "ell" + 2 + 2 * (2 ^ v "w3" - v "w3" - 1)
/-- the dlog word's low `2*w3` bits, the copy's controls -/
def dlogWin (v : String → Nat) (dlog : Nat) : List (Nat × Bool) :=
  wordCells (v "dlogBase" + 1) 3 (2 * v "w3") dlog
/-- the rest of the dlog rail -/
def dlogRest (v : String → Nat) (dlog : Nat) : List (Nat × Bool) :=
  wordCells (v "dlogBase" + 1 + 3 * (2 * v "w3")) 3 (v "D" - 2 * v "w3") (dlog >>> (2 * v "w3"))
/-- the address word the copy writes -/
def aW (v : String → Nat) (dlog : Nat) : Nat := dlog % 2 ^ (2 * v "w3")

theorem base_eq (v : String → Nat) :
    base v = v "cb" + (v "W3a" - 2) * (2 * v "W3b" * bandWidth v) := rfl
theorem total_eq (v : String → Nat) : total v = (v "W3a" - 2) * (2 * v "W3b" * bandWidth v) +
    2 * v "ell" + 2 + 2 * (2 ^ v "w3" - v "w3" - 1) := rfl
theorem relC_eq (v : String → Nat) : relC v = 2 ^ v "w3" - v "w3" - 1 := rfl

section geometry
variable (v : String → Nat) (h : TopLayout v)
include h

theorem tgeo : v "w3" < 2 ^ v "w3" ∧ 2 * v "w3" < 2 ^ (2 * v "w3") ∧
    2 ^ v "w3" + 2 ^ v "w3" ≤ 2 ^ (2 * v "w3") ∧ 2 * v "w3" ≤ v "D" ∧
    v "cb" + total v ≤ v "dim" ∧ v "recBase" ≤ v "dim" := by
  obtain ⟨h1, h2, h3⟩ := pow3 (v "w3") h.w_pos
  have h4 : 2 * v "w3" ≤ v "D" := by
    have := h.windows_D
    have : 2 * v "w3" ≤ v "W3a" * v "w3" := Nat.mul_le_mul_right _ h.W3a2
    omega
  have := h.band_rec; have := h.rec_top; have := h.rec_dim
  unfold total
  refine ⟨h1, h2, h3, h4, by omega, by omega⟩

theorem band_split (p : Nat × Bool) :
    p ∈ zeroBandCells (v "cb") (total v) ↔
      p ∈ rBand v ∨ p ∈ mzRec v ∨ p ∈ mxRec v ∨ p ∈ relLRec v ∨ p ∈ relHRec v := by
  have hw := (tgeo v h).1
  obtain ⟨q, b⟩ := p
  simp only [rBand, mzRec, mxRec, relLRec, relHRec, base, total, relC, mem_zeroBandCells,
    Prod.mk.injEq]
  generalize (v "W3a" - 2) * (2 * v "W3b" * bandWidth v) = A
  generalize 2 ^ v "w3" - v "w3" - 1 = C
  constructor
  · rintro ⟨k, hk, rfl, rfl⟩
    by_cases h1 : k < A
    · exact Or.inl ⟨k, h1, rfl, rfl⟩
    by_cases h2 : k < A + (v "ell" + 1)
    · exact Or.inr (Or.inl ⟨k - A, by omega, by omega, rfl⟩)
    by_cases h3 : k < A + 2 * v "ell" + 2
    · exact Or.inr (Or.inr (Or.inl ⟨k - A - (v "ell" + 1), by omega, by omega, rfl⟩))
    by_cases h4 : k < A + 2 * v "ell" + 2 + C
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k - A - 2 * v "ell" - 2, by omega, by omega, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr
        ⟨k - A - 2 * v "ell" - 2 - C, by omega, by omega, rfl⟩)))
  · rintro (⟨k, hk, rfl, rfl⟩ | ⟨k, hk, rfl, rfl⟩ | ⟨k, hk, rfl, rfl⟩ | ⟨k, hk, rfl, rfl⟩ |
      ⟨k, hk, rfl, rfl⟩)
    · exact ⟨k, by omega, rfl, rfl⟩
    · exact ⟨A + k, by omega, by omega, rfl⟩
    · exact ⟨A + (v "ell" + 1) + k, by omega, by omega, rfl⟩
    · exact ⟨A + 2 * v "ell" + 2 + k, by omega, by omega, rfl⟩
    · exact ⟨A + 2 * v "ell" + 2 + C + k, by omega, by omega, rfl⟩

theorem dlogW_split (dlog : Nat) (p : Nat × Bool) :
    p ∈ dlogW v dlog ↔ p ∈ dlogWin v dlog ∨ p ∈ dlogRest v dlog := by
  have h4 := (tgeo v h).2.2.2.1
  simp only [dlogW, dlogWin, dlogRest, mem_wordCells]
  constructor
  · rintro ⟨k, hk, rfl⟩
    by_cases hlt : k < 2 * v "w3"
    · exact Or.inl ⟨k, hlt, rfl⟩
    · right
      refine ⟨k - 2 * v "w3", by omega, ?_⟩
      rw [Nat.testBit_shiftRight, Prod.mk.injEq]
      exact ⟨by omega, by rw [show 2 * v "w3" + (k - 2 * v "w3") = k by omega]⟩
  · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
    · exact ⟨k, by omega, rfl⟩
    · refine ⟨2 * v "w3" + k, by omega, ?_⟩
      rw [Nat.testBit_shiftRight, Prod.mk.injEq]
      exact ⟨by omega, rfl⟩

omit h in
theorem dlogWin_eq (dlog : Nat) : dlogWin v dlog = dlogWin v (aW v dlog) := by
  simp only [dlogWin, wordCells, aW, List.map_inj_left, List.mem_range]
  intro k hk
  rw [Nat.testBit_mod_two_pow]
  simp [hk]

theorem fits (res dlog x lo hi : Nat) :
    (∀ p ∈ addrC v x, p.1 < v "dim") ∧ (∀ p ∈ ppZ v, p.1 < v "dim") ∧
    (∀ p ∈ carryZ v, p.1 < v "dim") ∧ (∀ p ∈ flagC v, p.1 < v "dim") ∧
    (∀ p ∈ resW v res, p.1 < v "dim") ∧ (∀ p ∈ dlogW v dlog, p.1 < v "dim") ∧
    (∀ p ∈ helpW v res, p.1 < v "dim") ∧ (∀ p ∈ rBand v, p.1 < v "dim") ∧
    (∀ p ∈ mzRec v, p.1 < v "dim") ∧ (∀ p ∈ mxRec v, p.1 < v "dim") ∧
    (∀ p ∈ relLRec v, p.1 < v "dim") ∧ (∀ p ∈ relHRec v, p.1 < v "dim") ∧
    (∀ p ∈ dlogWin v dlog, p.1 < v "dim") ∧ (∀ p ∈ dlogRest v dlog, p.1 < v "dim") ∧
    (∀ p ∈ addrLo v lo, p.1 < v "dim") ∧ (∀ p ∈ addrHi v hi, p.1 < v "dim") ∧
    (∀ p ∈ ppLoZ v, p.1 < v "dim") ∧ (∀ p ∈ ppHiZ v, p.1 < v "dim") ∧
    (∀ p ∈ ppRestZ v, p.1 < v "dim") ∧ (∀ p ∈ ppLoP v lo, p.1 < v "dim") ∧
    (∀ p ∈ ppHiP v hi, p.1 < v "dim") := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := tgeo v h
  have := h.dlog_res; have := h.res_help; have := h.help_addr; have := h.addr_pp; have := h.pp_dim
  have := h.band_rec; have := h.rec_top; have := h.rec_dim
  have hb : ∀ q ∈ zeroBandCells (v "cb") (total v), q.1 < v "dim" := fit_of_zeroBand v _ _ h5
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intro p hp <;>
    (try simp only [addrC, carryZ, flagC, resW, dlogW, helpW, dlogWin, dlogRest, addrLo, addrHi,
      ppZ, ppLoZ, ppHiZ, ppRestZ, ppLoP, ppHiP, List.mem_singleton, mem_wordCells,
      mem_zeroBandCells, mem_map_range, HoareUnloop3StepLowering.flag] at hp) <;>
    (try obtain ⟨k, hk, rfl⟩ := hp) <;> (try dsimp only) <;>
    (first
      | omega
      | exact hb p ((band_split v h p).mpr (Or.inl hp))
      | exact hb p ((band_split v h p).mpr (Or.inr (Or.inl hp)))
      | exact hb p ((band_split v h p).mpr (Or.inr (Or.inr (Or.inl hp))))
      | exact hb p ((band_split v h p).mpr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))
      | exact hb p ((band_split v h p).mpr (Or.inr (Or.inr (Or.inr (Or.inr hp))))))

theorem ppZ_split (p : Nat × Bool) : p ∈ ppZ v ↔ p ∈ ppLoZ v ∨ p ∈ ppHiZ v ∨ p ∈ ppRestZ v := by
  have h3 := (tgeo v h).2.2.1
  obtain ⟨q, b⟩ := p
  simp only [ppZ, ppLoZ, ppHiZ, ppRestZ, mem_zeroBandCells, Prod.mk.injEq]
  constructor
  · rintro ⟨k, hk, rfl, rfl⟩
    by_cases h1 : k < 2 ^ v "w3"
    · exact Or.inl ⟨k, h1, rfl, rfl⟩
    by_cases h2 : k < 2 ^ v "w3" + 2 ^ v "w3"
    · exact Or.inr (Or.inl ⟨k - 2 ^ v "w3", by omega, by omega, rfl⟩)
    · exact Or.inr (Or.inr ⟨k - 2 ^ v "w3" - 2 ^ v "w3", by omega, by omega, rfl⟩)
  · rintro (⟨k, hk, rfl, rfl⟩ | ⟨k, hk, rfl, rfl⟩ | ⟨k, hk, rfl, rfl⟩)
    · exact ⟨k, by omega, rfl, rfl⟩
    · exact ⟨2 ^ v "w3" + k, by omega, by omega, rfl⟩
    · exact ⟨2 ^ v "w3" + 2 ^ v "w3" + k, by omega, by omega, rfl⟩

end geometry

/-! ## §4 THE TEN STATEMENTS -/

/-- the unit's own value map satisfies the step's `Layout` at every round's trip: the address
and product geometry the tail's own statements need, read once at trip `(0, 0)` -/
theorem tail_layout (v : String → Nat) (h : TopLayout v) :
    v "helpBase" + 3 * (v "ell" + 2) ≤ v "addrBase" ∧ v "addrBase" + 2 * v "w3" ≤ v "ppBase" ∧
    v "ppBase" + 2 ^ (2 * v "w3") ≤ v "cb" ∧ v "cb" + total v ≤ v "recBase" :=
  ⟨h.help_addr, h.addr_pp, by have := h.pp_top; have := h.top_cb; omega, by
    have := h.band_rec; have := total_eq v; omega⟩


/-- the Z readout's row values -/
def mzV (v : String → Nat) : String → Nat
  | "W" => v "ell" + 1
  | "base" => v "helpBase" + 1
  | "stride" => 3
  | "cb" => base v
  | s => v s

theorem mz_geometry (v : String → Nat) (h : TopLayout v) :
    HoareReadoutContracts.Geometry (mzV v) := by
  obtain ⟨hw, h2w, hcp, -, h5, -⟩ := tgeo v h
  have hb := base_eq v; have htot := total_eq v
  have := h.res_help; have := h.help_addr; have := h.addr_pp; have := h.pp_top; have := h.top_cb
  refine ⟨show 0 < 3 by decide, ?_, ?_, ?_⟩
  · intro k hk
    show v "helpBase" + 1 + 3 * k < v "dim"
    change k < v "ell" + 1 at hk
    omega
  · show base v + (v "ell" + 1) ≤ v "dim"
    omega
  · intro i j hi hj
    show v "helpBase" + 1 + 3 * i ≠ base v + j
    change i < v "ell" + 1 at hi; change j < v "ell" + 1 at hj
    omega

theorem mz_avoids (v : String → Nat) (q : Nat)
    (hq : ∀ k, k < v "ell" + 1 → q ≠ v "helpBase" + 1 + 3 * k ∧ q ≠ base v + k) :
    ComAvoids q (mzCmd v) := by
  unfold mzCmd
  show ComAvoids q (ExE.comAsc (MzOutcomes.mzCell (v "dim") (v "helpBase" + 1) 3 (base v))
    (v "ell" + 1))
  rw [HoarePrimeLoopLowering.comAsc_eq_fold]
  apply ComAvoids.foldl_range
  intro k hk
  exact .useq (ComAvoids.writeCell q _ _ (hq k hk).1 (hq k hk).2)
    (ComAvoids.writeCell q _ _ (hq k hk).2 (hq k hk).1)

/-- 2. the helper's Z readout: the readout ROW at every accumulator value (basis support) -/
theorem t2 (v : String → Nat) (h : TopLayout v) (L : List (Nat × Bool))
    (hL : ∀ p ∈ L, p.1 < v "dim")
    (hoff : ∀ p ∈ L, ∀ k, k < v "ell" + 1 → p.1 ≠ v "helpBase" + 1 + 3 * k ∧ p.1 ≠ base v + k) :
    Triple (satCells (v "dim") (mzRec v ++ L)) (mzCmd v) (satCells (v "dim") (helpW v 0 ++ L)) := by
  have hg := mz_geometry v h
  obtain ⟨-, -, -, -, -, -, fH, -, fMz, -⟩ := fits v h 0 0 0 0 0
  apply triple_of_basis_support _ _ _ (fit_app fMz hL)
  intro f hf
  obtain ⟨x, hx, hxf⟩ := exists_word f (v "helpBase" + 1) 3 (v "ell" + 1)
  have hin : satCells (v "dim") (zeroBandCells (mzV v "cb") (mzV v "W") ++
      HoareReadoutContracts.dataCells (mzV v) x) (outerOf (v "dim") f f) := by
    apply satCells_outerOf
    · intro p hp
      simp only [List.mem_append, HoareReadoutContracts.dataCells, mem_zeroBandCells,
        mem_map_range, mzV] at hp
      rcases hp with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ <;> dsimp only
      · exact fMz (base v + k, false) ((mem_zeroBandCells _ _ _).mpr ⟨k, hk, rfl⟩)
      · exact fH (v "helpBase" + 1 + 3 * k, Nat.testBit 0 k)
          ((mem_wordCells _ _ _ _ _).mpr ⟨k, hk, rfl⟩)
    all_goals
      intro p hp
      simp only [List.mem_append, HoareReadoutContracts.dataCells, mem_zeroBandCells,
        mem_map_range, mzV] at hp
      rcases hp with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
      · exact hf _ (List.mem_append.mpr (Or.inl ((mem_zeroBandCells _ _ _).mpr ⟨k, hk, rfl⟩)))
      · exact (hxf k hk).symm
  have hout := HoareReadoutContracts.mz_support (mzV v) hg x _ hin
  have hL' := satCells_frame_of_avoids L (fun p hp ↦ mz_avoids v p.1 (hoff p hp)) _
    (satCells_outerOf L hL f f (fun p hp ↦ hf p (List.mem_append.mpr (Or.inr hp)))
      (fun p hp ↦ hf p (List.mem_append.mpr (Or.inr hp))))
  change satCells (v "dim") (helpW v 0 ++ L) (c_eval (mzCmd v) (outerOf (v "dim") f f))
  refine satCells_of_sub _ _ _ ?_ ?_ _ (satCells_append hout hL')
  · intro p hp
    simp only [List.mem_append, HoareReadoutContracts.dataCells, wordBandCells,
      mem_map_range, mzV] at hp
    rcases hp with (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | hp
    · exact fH (v "helpBase" + 1 + 3 * k, Nat.testBit 0 k)
        ((mem_wordCells _ _ _ _ _).mpr ⟨k, hk, rfl⟩)
    · exact fMz (base v + k, false) ((mem_zeroBandCells _ _ _).mpr ⟨k, hk, rfl⟩)
    · exact hL p hp
  · intro p hp
    simp only [List.mem_append, helpW, mem_wordCells, HoareReadoutContracts.dataCells,
      mem_map_range, mzV] at hp ⊢
    rcases hp with ⟨k, hk, rfl⟩ | hp
    · exact Or.inl (Or.inl ⟨k, hk, rfl⟩)
    · exact Or.inr hp

/-- the X readout's row values and context -/
def mxV (v : String → Nat) : String → Nat
  | "W" => v "ell" + 1
  | "base" => v "resBase" + 1
  | "stride" => 3
  | "cb" => base v + v "ell" + 1
  | s => v s

def mxCtx (c : Ctx) (v : String → Nat) : Ctx :=
  { vars := HoareReadoutContracts.names.map (fun s ↦ (s, (mxV v s : ℂ))) ++ c.vars,
    arrs := c.arrs, amps := c.amps, regs := c.regs, rbase := 0 }

theorem mx_rowctx (c : Ctx) (v : String → Nat) :
    HoareReadoutContracts.RowCtx (mxV v) (mxCtx c v) := by
  refine ⟨?_, rfl⟩
  intro name hn
  simp only [HoareReadoutContracts.names, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl <;>
    simp [mxCtx, Ctx.lookupVar, HoareReadoutContracts.names]

theorem mx_geometry (v : String → Nat) (h : TopLayout v) :
    HoareReadoutContracts.Geometry (mxV v) := by
  obtain ⟨hw, h2w, hcp, -, h5, -⟩ := tgeo v h
  have hb := base_eq v; have htot := total_eq v
  have := h.res_help; have := h.help_addr; have := h.addr_pp; have := h.pp_top; have := h.top_cb
  refine ⟨show 0 < 3 by decide, ?_, ?_, ?_⟩
  · intro k hk
    show v "resBase" + 1 + 3 * k < v "dim"
    change k < v "ell" + 1 at hk
    omega
  · show base v + v "ell" + 1 + (v "ell" + 1) ≤ v "dim"
    omega
  · intro i j hi hj
    show v "resBase" + 1 + 3 * i ≠ base v + v "ell" + 1 + j
    change i < v "ell" + 1 at hi; change j < v "ell" + 1 at hj
    omega

/-- 3. the residue rail's X readout: the readout ROW -/
theorem t3 (c : Ctx) (v : String → Nat) (h : TopLayout v) (L : List (Nat × Bool))
    (hL : ∀ p ∈ L, p.1 < v "dim")
    (hoff : ∀ p ∈ L, ∀ k, k < v "ell" + 1 →
      p.1 ≠ v "resBase" + 1 + 3 * k ∧ p.1 ≠ base v + v "ell" + 1 + k) :
    Triple (satCells (v "dim") (mxRec v ++ L)) (mxCmd v) (satCells (v "dim") (resW v 0 ++ L)) := by
  obtain ⟨-, -, -, -, fRes, -, -, -, -, fMx, -⟩ := fits v h 0 0 0 0 0
  have core : Triple (satCells (v "dim") (mxRec v)) (mxCmd v) (satCells (v "dim") (resW v 0)) :=
    HoareReadoutContracts.mx_support 0 (mxV v) (mxCtx c v) (mx_rowctx c v) (mx_geometry v h)
  refine triple_lists (R := L) fMx hL fRes ?_ (fit_app fMx hL) ?_ core ?_
  · intro p hp; exact hp
  · intro p hp; exact hp
  · intro p hp
    unfold mxCmd
    exact HoareReadoutFrame.mx_avoids p.1 _ _ _ _ (hoff p hp)

/-- the copy's geometry -/
theorem copy_geometry (v : String → Nat) (h : TopLayout v) :
    HoareCascadeContract.Geometry (copyValues v) := by
  obtain ⟨hw, h2w, hcp, h4, -, -⟩ := tgeo v h
  have := h.dlog_res; have := h.res_help; have := h.help_addr; have := h.addr_pp; have := h.pp_dim
  refine ⟨by change 0 < 3; decide, by change 0 < 1; decide, ?_, ?_, ?_⟩
  · intro i hi
    change i < 2 * v "w3" at hi
    show v "dlogBase" + 1 + 3 * i < v "dim"
    omega
  · intro i hi
    change i < 2 * v "w3" at hi
    show v "addrBase" + 1 * i < v "dim"
    omega
  · intro i j hi hj
    change i < 2 * v "w3" at hi; change j < 2 * v "w3" at hj
    show v "dlogBase" + 1 + 3 * i ≠ v "addrBase" + 1 * j
    omega

theorem xorNN_zero_left (n x : Nat) (hx : x < 2 ^ n) : xorNN n 0 x = x := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < n
  · rw [testBit_xorNN _ _ _ _ hk, Nat.zero_testBit, Bool.false_xor]
  · have h1 := Nat.testBit_lt_two_pow (xorNN_lt n 0 x |>.trans_le (Nat.pow_le_pow_right
      (by norm_num) (le_refl _)))
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (xorNN_lt n 0 x)
      (Nat.pow_le_pow_right (by norm_num) (Nat.not_lt.mp hk))),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num)
        (Nat.not_lt.mp hk)))]

/-- the copy ROW at the dlog word: the address goes from `y` to `y ⊕ a` -/
theorem copy_row (c : Ctx) (v : String → Nat) (h : TopLayout v) (dlog y : Nat)
    (hy : y < 2 ^ (2 * v "w3")) :
    Triple (satCells (v "dim") (dlogWin v dlog ++ addrC v y)) (cxCmd v)
      (satCells (v "dim") (dlogWin v dlog ++ addrC v (xorNN (2 * v "w3") y (aW v dlog)))) := by
  have hg := copy_geometry v h
  have ha : aW v dlog < 2 ^ (2 * v "w3") := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hb := HoareCascadeContract.block 0 c (copyValues v)
  unfold Block at hb
  rw [SemanticProof.cc_binders] at hb
  have hrow := HoareCascadeCells.source_cells 0 c (copyValues v) hg (aW v dlog) y ha hy _
    (fun α ↦ hb α ((HoareCascadeContract.geometry_iff _
        { c with amps := ("α", α) :: c.amps } (copyValues v)).mpr hg))
  rw [dlogWin_eq v dlog]
  exact hrow

/-- 4. the copy of the dlog word into the clean address -/
theorem t4 (c : Ctx) (v : String → Nat) (h : TopLayout v) (dlog : Nat) (L : List (Nat × Bool))
    (hL : ∀ p ∈ L, p.1 < v "dim")
    (hoff : ∀ p ∈ L, (∀ i, i < 2 * v "w3" → p.1 ≠ v "dlogBase" + 1 + 3 * i) ∧
      (∀ i, i < 2 * v "w3" → p.1 ≠ v "addrBase" + 1 * i)) :
    Triple (satCells (v "dim") (addrC v 0 ++ dlogW v dlog ++ L)) (cxCmd v)
      (satCells (v "dim") (addrC v (aW v dlog) ++ dlogW v dlog ++ L)) := by
  obtain ⟨fA0, -, -, -, -, fD, -, -, -, -, -, -, fW, fRest, -⟩ := fits v h 0 dlog 0 0 0
  obtain ⟨fAx, -⟩ := fits v h 0 dlog (aW v dlog) 0 0
  have ha : aW v dlog < 2 ^ (2 * v "w3") := Nat.mod_lt _ (Nat.two_pow_pos _)
  have core := copy_row c v h dlog 0 (Nat.two_pow_pos _)
  rw [xorNN_zero_left _ _ ha] at core
  refine triple_lists (R := dlogRest v dlog ++ L) (fit_app fW fA0) (fit_app fRest hL)
    (fit_app fW fAx) ?_ (fit_app (fit_app fA0 fD) hL) ?_ core ?_
  · intro p hp
    simp only [List.mem_append, dlogW_split v h dlog] at hp ⊢
    tauto
  · intro p hp
    simp only [List.mem_append, dlogW_split v h dlog] at hp ⊢
    tauto
  · intro p hp
    unfold cxCmd
    apply HoareCascadeContract.command_avoids
    · intro i hi
      change i < 2 * v "w3" at hi
      show p.1 ≠ v "dlogBase" + 1 + 3 * i
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨k, hk, rfl⟩ := (mem_wordCells _ _ _ _ _).mp hp; dsimp only; omega
      · exact (hoff p hp).1 i hi
    · intro i hi
      change i < 2 * v "w3" at hi
      show p.1 ≠ v "addrBase" + 1 * i
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨k, hk, rfl⟩ := (mem_wordCells _ _ _ _ _).mp hp
        have := h.dlog_res; have := h.res_help; have := h.help_addr
        dsimp only; omega
      · exact (hoff p hp).2 i hi

/-- 10. the uncopy: the same row, the address back to zero -/
theorem t10 (c : Ctx) (v : String → Nat) (h : TopLayout v) (dlog : Nat) (L : List (Nat × Bool))
    (hL : ∀ p ∈ L, p.1 < v "dim")
    (hoff : ∀ p ∈ L, (∀ i, i < 2 * v "w3" → p.1 ≠ v "dlogBase" + 1 + 3 * i) ∧
      (∀ i, i < 2 * v "w3" → p.1 ≠ v "addrBase" + 1 * i)) :
    Triple (satCells (v "dim") (addrC v (aW v dlog) ++ dlogW v dlog ++ L)) (cxCmd v)
      (satCells (v "dim") (addrC v 0 ++ dlogW v dlog ++ L)) := by
  obtain ⟨fA0, -, -, -, -, fD, -, -, -, -, -, -, fW, fRest, -⟩ := fits v h 0 dlog 0 0 0
  obtain ⟨fAx, -⟩ := fits v h 0 dlog (aW v dlog) 0 0
  have ha : aW v dlog < 2 ^ (2 * v "w3") := Nat.mod_lt _ (Nat.two_pow_pos _)
  have core := copy_row c v h dlog (aW v dlog) ha
  have hz : xorNN (2 * v "w3") (aW v dlog) (aW v dlog) = 0 := by
    have := xorNN_cancel (2 * v "w3") 0 (aW v dlog) (Nat.two_pow_pos _)
    rwa [xorNN_zero_left _ _ ha] at this
  rw [hz] at core
  refine triple_lists (R := dlogRest v dlog ++ L) (fit_app fW fAx) (fit_app fRest hL)
    (fit_app fW fA0) ?_ (fit_app (fit_app fAx fD) hL) ?_ core ?_
  · intro p hp
    simp only [List.mem_append, dlogW_split v h dlog] at hp ⊢
    tauto
  · intro p hp
    simp only [List.mem_append, dlogW_split v h dlog] at hp ⊢
    tauto
  · intro p hp
    unfold cxCmd
    apply HoareCascadeContract.command_avoids
    · intro i hi
      change i < 2 * v "w3" at hi
      show p.1 ≠ v "dlogBase" + 1 + 3 * i
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨k, hk, rfl⟩ := (mem_wordCells _ _ _ _ _).mp hp; dsimp only; omega
      · exact (hoff p hp).1 i hi
    · intro i hi
      change i < 2 * v "w3" at hi
      show p.1 ≠ v "addrBase" + 1 * i
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨k, hk, rfl⟩ := (mem_wordCells _ _ _ _ _).mp hp
        have := h.dlog_res; have := h.res_help; have := h.help_addr
        dsimp only; omega
      · exact (hoff p hp).2 i hi


/-- 7. the closing vent: diagonal, a frame for every cell list -/
theorem t7 (v : String → Nat) (h : TopLayout v) (tb : Nat → Nat) (L : List (Nat × Bool))
    (hL : ∀ p ∈ L, p.1 < v "dim") :
    Triple (satCells (v "dim") L) (ventCmd v tb) (satCells (v "dim") L) := by
  obtain ⟨hw, h2w, hcp, -, h5, -⟩ := tgeo v h
  have := h.pp_dim; have := h.addr_pp
  have hrec : base v + v "ell" + 1 + (v "ell" + 1) ≤ v "dim" := by
    unfold total at h5; unfold base; omega
  apply triple_of_basis_support _ _ _ hL
  intro f hf
  change satCells (v "dim") L (c_eval (ventCmd v tb) (pureOf (v "dim") f))
  have hpure : ∀ n, n ≤ v "ell" + 1 →
      c_eval ((List.range n).foldl (fun acc b ↦ Com.useq acc
        (HoareUnloop3StepLowering.phaseCell v tb (base v + v "ell" + 1) (v "ventC" * 4096) b))
        Com.cskip) (pureOf (v "dim") f) = pureOf (v "dim") f := by
    intro n
    induction n with
    | zero => intro _; exact c_eval_cskip_pure f
    | succ n ih =>
      intro hn
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, c_eval_useq,
        ih (by omega)]
      unfold HoareUnloop3StepLowering.phaseCell
      rw [FormalRV.QParamSpec.BasisMeasBasis.c_eval_meas_pure _ _ (by omega) _ _ f]
      split_ifs
      · have hm := FormalRV.Audit.GidneyEkera2021.SemanticProof.mpf_fixes_smul_pureOf (v "dim")
          (fun i k ↦ Nat.testBit (tb (v "ventC" * 4096 + n * 2 ^ v "w3" + i)) k) (v "ppBase")
          (v "ppBase" + 2 ^ v "w3") (2 ^ v "w3") (2 ^ v "w3") (fun i hi ↦ by omega)
          (fun i hi ↦ by omega) (fun i hi k hk ↦ by omega) (1 : ℂ) f
        rw [one_smul] at hm
        exact hm
      · exact c_eval_cskip_pure f
  unfold ventCmd HoareUnloop3StepLowering.phaseCom
  rw [hpure (v "ell" + 1) le_rfl]
  exact satCells_outerOf L hL f f hf hf


/-! ## §5 THE WHOLE UNIT ON THE CELLS RAIL -/

theorem relH_eq (v : String → Nat) (h : TopLayout v) :
    relHCmd v = PPRelease.ppReleaseCom (v "dim") (v "w3") (v "addrBase" + v "w3")
      (v "ppBase" + 2 ^ v "w3") (base v + 2 * v "ell" + 2 + relC v) PPRelease.lamCZ := by
  have hw := (tgeo v h).1
  have e : base v + 2 * v "ell" + 2 + 2 ^ v "w3" - v "w3" - 1 = base v + 2 * v "ell" + 2 + relC v :=
    by unfold relC; omega
  unfold relHCmd
  rw [e]


/-! ## §6 THE PARSED ROW -/

def resBand : Band :=
  .strided .q ((SExpr.var "resBase").add (.lit 1))
    (((SExpr.var "resBase").add ((SExpr.lit 3).mul ((SExpr.var "ell").add (.lit 1)))).add (.lit 1))
    (.lit 3)
def dlogBand : Band :=
  .strided .q ((SExpr.var "dlogBase").add (.lit 1))
    (((SExpr.var "dlogBase").add ((SExpr.lit 3).mul (.var "D"))).add (.lit 1)) (.lit 3)
def helpBand : Band :=
  .strided .q ((SExpr.var "helpBase").add (.lit 1))
    (((SExpr.var "helpBase").add ((SExpr.lit 3).mul ((SExpr.var "ell").add (.lit 1)))).add (.lit 1))
    (.lit 3)
def recBand : Band :=
  .range .q (.var "cb") (((((SExpr.var "cb").add (((SExpr.var "W3a").sub (.lit 2)).mul bandE)).add
    ((SExpr.lit 2).mul (.var "ell"))).add (.lit 2)).add relE)

/-- the parsed `assumes` -/
def rowInput : Writer :=
  ((((((Writer.ketConst false addrBand).tensor (.ketConst false ppBand)).tensor
    (.ketConst false carryBand)).tensor (.ketConst false flagBand)).tensor
    (.ketE (.var "res") resBand)).tensor (.ketE (.var "dlog") dlogBand)).tensor
    (.ketConst false recBand)
/-- the parsed `ensures` -/
def rowOutput : Writer :=
  ((((((Writer.ketConst false resBand).tensor (.ketE (.var "dlog") dlogBand)).tensor
    (.ketConst false helpBand)).tensor (.ketConst false addrBand)).tensor
    (.ketConst false ppBand)).tensor (.ketConst false carryBand)).tensor (.ketConst false flagBand)

section writers
variable (f : Nat) (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
include hv

theorem strided_wires (baseS : String) (n : Nat) (nE : SExpr)
    (hn : SExpr.evalF gDefs f c nE = (n : ℂ)) :
    Band.wires gDefs f c (.strided .q ((SExpr.var baseS).add (.lit 1))
      (((SExpr.var baseS).add ((SExpr.lit 3).mul nE)).add (.lit 1)) (.lit 3)) =
      strideWires (v baseS + 1) 3 n := by
  have vv (s : String) := valN_var gDefs f c s (v s) (hv s)
  have lit (k : Nat) := valN_lit gDefs f c k
  have hhi : SExpr.evalF gDefs f c (((SExpr.var baseS).add ((SExpr.lit 3).mul nE)).add (.lit 1)) =
      ((v baseS + 1 + 3 * n : Nat) : ℂ) := by
    rw [valN_add _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (vv baseS)
      (valN_mul _ _ _ _ _ _ _ (lit 3) hn)) (lit 1)]
    push_cast; ring
  rw [wires_strided_q _ _ _ _ _ _ (v baseS + 1) (v baseS + 1 + 3 * n) 3
    (valN_add _ _ _ _ _ _ _ (vv baseS) (lit 1)) hhi (lit 3) (by decide),
    Nat.add_sub_cancel_left, stride_cells _ _ (by decide)]

theorem res_cells : writerCells gDefs f c (.ketE (.var "res") resBand) = resW v (v "res") := by
  have vv (s : String) := valN_var gDefs f c s (v s) (hv s)
  have lit (k : Nat) := valN_lit gDefs f c k
  unfold resBand
  rw [cellsEq_ketE_stride _ _ _ _ _ (v "resBase" + 1) 3 (v "ell" + 1) (v "res")
    (strided_wires f c v hv "resBase" (v "ell" + 1) _ (valN_add _ _ _ _ _ _ _ (vv "ell") (lit 1)))
    (valN_toN (vv "res"))]
  rfl

theorem res_zero_cells : writerCells gDefs f c (.ketConst false resBand) = resW v 0 := by
  have vv (s : String) := valN_var gDefs f c s (v s) (hv s)
  have lit (k : Nat) := valN_lit gDefs f c k
  unfold resBand
  rw [cellsEq_ketConst_stride _ _ _ _ _ (v "resBase" + 1) 3 (v "ell" + 1)
    (strided_wires f c v hv "resBase" (v "ell" + 1) _ (valN_add _ _ _ _ _ _ _ (vv "ell") (lit 1)))]
  simp only [resW, wordCells, Nat.zero_testBit]

theorem dlog_cells : writerCells gDefs f c (.ketE (.var "dlog") dlogBand) = dlogW v (v "dlog") := by
  have vv (s : String) := valN_var gDefs f c s (v s) (hv s)
  unfold dlogBand
  rw [cellsEq_ketE_stride _ _ _ _ _ (v "dlogBase" + 1) 3 (v "D") (v "dlog")
    (strided_wires f c v hv "dlogBase" (v "D") _ (vv "D")) (valN_toN (vv "dlog"))]
  rfl

theorem help_cells : writerCells gDefs f c (.ketConst false helpBand) = helpW v 0 := by
  have vv (s : String) := valN_var gDefs f c s (v s) (hv s)
  have lit (k : Nat) := valN_lit gDefs f c k
  unfold helpBand
  rw [cellsEq_ketConst_stride _ _ _ _ _ (v "helpBase" + 1) 3 (v "ell" + 1)
    (strided_wires f c v hv "helpBase" (v "ell" + 1) _ (valN_add _ _ _ _ _ _ _ (vv "ell") (lit 1)))]
  simp only [helpW, wordCells, Nat.zero_testBit]

theorem addr_zero_cells : writerCells gDefs f c (.ketConst false addrBand) =
    zeroBandCells (v "addrBase") (2 * v "w3") := by
  have vv (s : String) := valN_var gDefs f c s (v s) (hv s)
  have lit (n : Nat) := valN_lit gDefs f c n
  unfold addrBand
  rw [HoareLoop1Contract.range_zero f c _ _ (v "addrBase") (v "addrBase" + 2 * v "w3")
    (vv "addrBase") (valN_add _ _ _ _ _ _ _ (vv "addrBase") (valN_mul _ _ _ _ _ _ _ (lit 2)
      (vv "w3"))), Nat.add_sub_cancel_left]

theorem rec_cells (hW : 2 ≤ v "W3a") :
    writerCells gDefs f c (.ketConst false recBand) = zeroBandCells (v "cb") (total v) := by
  have vv (s : String) := valN_var gDefs f c s (v s) (hv s)
  have lit (n : Nat) := valN_lit gDefs f c n
  unfold recBand bandE
  rw [HoareLoop1Contract.range_zero f c _ _ (v "cb") (v "cb" + total v) (vv "cb")
    (by
      unfold total
      have := valN_add _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _
        (valN_add _ _ _ _ _ _ _ (vv "cb") (valN_mul _ _ _ _ _ _ _
          (valN_sub _ _ _ _ _ _ _ (vv "W3a") (lit 2) hW)
          (valN_mul _ _ _ _ _ _ _ (valN_mul _ _ _ _ _ _ _ (lit 2) (vv "W3b"))
            (HoareUnloop3StepCells.width_value f c v hv))))
        (valN_mul _ _ _ _ _ _ _ (lit 2) (vv "ell"))) (lit 2))
        (HoareUnloop3HalfCells.rel_at f c (v "w3") (vv "w3"))
      rw [this]; push_cast; ring), Nat.add_sub_cancel_left]

theorem input_cells (hW : 2 ≤ v "W3a") : writerCells gDefs f c rowInput =
    zeroBandCells (v "addrBase") (2 * v "w3") ++ ppZ v ++ carryZ v ++ flagC v ++ resW v (v "res") ++
      dlogW v (v "dlog") ++ zeroBandCells (v "cb") (total v) := by
  simp only [rowInput, writerCells_tensor, addr_zero_cells f c v hv,
    HoareUnloop3StepCells.pp_cells f c v hv, HoareUnloop3StepCells.carry_cells f c v hv,
    HoareUnloop3StepCells.flag_cells f c v hv, res_cells f c v hv, dlog_cells f c v hv,
    rec_cells f c v hv hW]

theorem output_cells : writerCells gDefs f c rowOutput =
    resW v 0 ++ dlogW v (v "dlog") ++ helpW v 0 ++ zeroBandCells (v "addrBase") (2 * v "w3") ++
      ppZ v ++ carryZ v ++ flagC v := by
  simp only [rowOutput, writerCells_tensor, addr_zero_cells f c v hv,
    HoareUnloop3StepCells.pp_cells f c v hv, HoareUnloop3StepCells.carry_cells f c v hv,
    HoareUnloop3StepCells.flag_cells f c v hv, res_zero_cells f c v hv, dlog_cells f c v hv,
    help_cells f c v hv]

end writers

theorem addr_zero_mem (v : String → Nat) (p : Nat × Bool) :
    p ∈ addrC v 0 ↔ p ∈ zeroBandCells (v "addrBase") (2 * v "w3") := by
  simp only [addrC, mem_wordCells, mem_zeroBandCells, Nat.one_mul, Nat.zero_testBit]


/-- the two binders' values -/
def withRD (v : String → Nat) (r d : Nat) : String → Nat
  | "res" => r
  | "dlog" => d
  | s => v s

theorem rd_values (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (r d : Nat) :
    ∀ s, ((c.withVar "res" (r : ℂ)).withVar "dlog" (d : ℂ)).lookupVar s = (withRD v r d s : ℂ) := by
  intro s
  by_cases hd : s = "dlog"
  · subst s; simp [Ctx.withVar, Ctx.lookupVar, withRD]
  by_cases hs : s = "res"
  · subst s; simp [Ctx.withVar, Ctx.lookupVar, withRD]
  · simpa [Ctx.withVar, Ctx.lookupVar, withRD, hs, hd, Ne.symm hs, Ne.symm hd] using hv s


#verify_clean layout_of_requires
#verify_clean step_req_of_top_A
#verify_clean step_req_of_top_B
#verify_clean geometry_of_top

end FormalRV.Audit.Gidney2025.HoareUnloop3TopCells
