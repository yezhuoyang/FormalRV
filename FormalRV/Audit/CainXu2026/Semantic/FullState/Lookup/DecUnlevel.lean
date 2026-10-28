import FormalRV.Audit.CainXu2026.Semantic.FullState.Lookup.DecWrite
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.ModExp.MarginalLoop

/-!
# Decoded lookup: `decQROMUnlevel`, a level undone by measurement

This module treats `decQROMUnlevel`, which undoes a level of Cain–Xu's decoded lookup by measurement. It
defines the lowered un-level `ulCom` (its CNOTs, then one measured cell per upper flag) and proves the
lowering `ul_lower`. On the lookup's states it proves the cell facts `cell_fix` and `cell_out`, then
`ul_step` (one un-level, after the records before it were forgotten) and `ulAll_step` (all the un-levels,
leaving the flag of the low address bits with their records forgotten), with the record count `ulOff`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! ## `decQROMUnlevel`: a level undone by measurement

Un-level `j` puts every upper flag back into the flag `2^j` places below it (CNOTs), then
measures each upper flag in the X basis and, on outcome one, applies `CZ` between the lower flag
and the level's copy of address bit `j`: GE2021's measure-uncompute cell, one per upper flag,
each with its own record. The upper flags come back clear and the records are fair bits.

This module lowers the parsed call, follows the lookup's states through one un-level after the
records of the un-levels before it were forgotten (`ul_step`), and then through all of them
(`ulAll_step`). -/

namespace FormalRV.Audit.CainXu2026.CxDQ

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisCcxLevel
open FormalRV.Shor.Program.GateLang FormalRV.Arithmetic
open FormalRV.QParam (elabAt unrollAsc)
open FormalRV.Audit.CainXu2026.SemanticProof (cxGadgets)
open FormalRV.Examples.Lookup.SegCohLowering (toBaseCom_seq_some toBaseCom_CX toBaseCom_H
  toBaseCom_X toBaseCom_measure toBaseCom_cif)
open FormalRV.Examples.Lookup.SegCohGeneric (blockComg)
open GEWordContract
open GEFullStatePilot (BandFrame bandFrame_setRegN bandFrame_cellPre cellPreN cell_margAction
  margLoopFrom gate_afterS gapRest_empty)
open Matrix
open scoped ComplexOrder

/-! ### The lowering -/

/-- the lowered un-level: its CNOTs, then one measured cell per upper flag -/
noncomputable def ulCom (dim j fB cB r0 : Nat) : BaseCom dim :=
  Com.useq (gateCom dim (ulGate j fB))
    ((List.range (2 ^ j)).foldl (fun acc k ↦ Com.useq acc
      (blockComg dim (fB + 2 ^ j + k) (fB + k) (cB + 2 ^ j - 1 + k) (r0 + k))) Com.cskip)

/-- the parsed `decQROMUnlevel` call lowers to `ulCom` -/
theorem ul_lower (dim j fB cB r0 F : Nat) (aenv : ArrEnv) (env venv : VarEnv) :
    (elabAt cxGadgets aenv (F + 10) env
        (Circ.call "decQROMUnlevel" [GExpr.lit j, GExpr.lit fB, GExpr.lit cB, GExpr.lit r0]
          MapExpr.idM)).toBaseCom aenv dim venv 0 = some (ulCom dim j fB cB r0) := by
  have hel : elabAt cxGadgets aenv (F + 10) env
      (Circ.call "decQROMUnlevel" [GExpr.lit j, GExpr.lit fB, GExpr.lit cB, GExpr.lit r0]
        MapExpr.idM) =
      Circ.seq
        (unrollAsc (fun k ↦ Circ.CX (GExpr.lit (fB + 2 ^ j + (0 + k)))
          (GExpr.lit (fB + (0 + k)))) (2 ^ j - 0))
        (unrollAsc (fun k ↦
          Circ.seq (Circ.H (GExpr.lit (fB + 2 ^ j + (0 + k))))
            (Circ.seq (Circ.measure (GExpr.lit (fB + 2 ^ j + (0 + k)))
                (GExpr.lit (r0 + (0 + k))))
              (Circ.cif (GExpr.lit (r0 + (0 + k)))
                (Circ.seq (Circ.H (GExpr.lit (cB + 2 ^ j - 1 + (0 + k))))
                  (Circ.seq (Circ.CX (GExpr.lit (fB + (0 + k)))
                      (GExpr.lit (cB + 2 ^ j - 1 + (0 + k))))
                    (Circ.seq (Circ.H (GExpr.lit (cB + 2 ^ j - 1 + (0 + k))))
                      (Circ.X (GExpr.lit (fB + 2 ^ j + (0 + k)))))))))) (2 ^ j - 0)) := rfl
  rw [hel]
  simp only [Nat.zero_add, Nat.sub_zero]
  refine toBaseCom_seq_some aenv dim venv 0 _ _ _ _ ?_ ?_
  · refine toBaseCom_cxLevel aenv venv 0 _ (fB + 2 ^ j) 1 fB 1 (fun k ↦ ?_) _
    show some (Com.embedU (BaseUCom.CNOT (0 + (fB + 2 ^ j + k)) (0 + (fB + k)))) = _
    simp only [Nat.zero_add, cxCell, gateCom, Nat.one_mul]
  · exact toBaseCom_unrollAsc aenv dim venv 0 _ _ (fun k ↦
      toBaseCom_seq_some aenv dim venv 0 _ _ _ _ (toBaseCom_H aenv dim venv _)
        (toBaseCom_seq_some aenv dim venv 0 _ _ _ _ (toBaseCom_measure aenv dim venv _ _)
          (toBaseCom_cif aenv dim venv _ _ _
            (toBaseCom_seq_some aenv dim venv 0 _ _ _ _ (toBaseCom_H aenv dim venv _)
              (toBaseCom_seq_some aenv dim venv 0 _ _ _ _ (toBaseCom_CX aenv dim venv _ _)
                (toBaseCom_seq_some aenv dim venv 0 _ _ _ _ (toBaseCom_H aenv dim venv _)
                  (toBaseCom_X aenv dim venv _))))))) (2 ^ j)

/-! ### The cells, on the states -/

theorem testBit_bitN_mul (x a b : Nat) :
    (bitN x a * bitN x b).testBit 0 = (x.testBit a && x.testBit b) := by
  unfold bitN
  cases x.testBit a <;> cases x.testBit b <;> rfl

/-- after all its cells the un-level has left only the flag of the low `j` address bits -/
theorem fvU_last (d ab ctl j z : Nat) : fvU d ab ctl j (2 ^ j) z = fvJ d ab ctl j z := by
  have he := getRegN_lt z ab j
  unfold fvU fvJ
  congr 1
  funext i
  rw [decide_eq_false (by omega : ¬ 2 ^ j ≤ getRegN z ab j)]
  simp

section States

variable {dim W pb ps sl ss d ab fB ctl cb : Nat}

/-- cell `k` of un-level `j` admits the state before it: its upper flag is its lower flag
under the level's copy of address bit `j`, and its record is clear -/
theorem cell_fix (G : DQGeom dim W pb ps sl ss d ab fB ctl cb) (pv z : Nat) {j k r : Nat}
    (hj : j < d) (hk : k < 2 ^ j) (hr1 : cb ≤ r) (hr2 : r < cb + 2 ^ d - 1) :
    cellPreN (fB + 2 ^ j + k) (fB + k) (fB + 2 ^ d + 2 ^ j - 1 + k) r
        (dqSt W pb ps sl ss fB cb d (fvU d ab ctl j k z) (cvR (d - 1) z ab d) pv z) =
      dqSt W pb ps sl ss fB cb d (fvU d ab ctl j k z) (cvR (d - 1) z ab d) pv z := by
  have hp := Nat.pow_succ 2 j
  have hjd : 2 ^ (j + 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hj
  have he := getRegN_lt z ab j
  have hq : (dqSt W pb ps sl ss fB cb d (fvU d ab ctl j k z) (cvR (d - 1) z ab d) pv z).testBit
      (fB + 2 ^ j + k) =
      (z.testBit ctl && (z.testBit (ab + j) && decide (getRegN z ab j = k))) := by
    have h : (fvU d ab ctl j k z).testBit (2 ^ j + k) =
        (z.testBit ctl && (decide (getRegN z ab j = 2 ^ j + k) ||
          (decide (k ≤ getRegN z ab j) && z.testBit (ab + j) &&
            decide (getRegN z ab j + 2 ^ j = 2 ^ j + k)))) := testBit_fwN d _ (by omega)
    rw [show fB + 2 ^ j + k = fB + (2 ^ j + k) by omega,
      dqSt_flag G _ _ _ _ (by omega : 2 ^ j + k < 2 ^ d), h,
      decide_eq_false (by omega : ¬ getRegN z ab j = 2 ^ j + k),
      show decide (getRegN z ab j + 2 ^ j = 2 ^ j + k) = decide (getRegN z ab j = k) from
        decide_eq_decide.mpr ⟨fun h ↦ by omega, fun h ↦ by omega⟩]
    by_cases hek : getRegN z ab j = k
    · rw [decide_eq_true hek, decide_eq_true (by omega : k ≤ getRegN z ab j)]
      simp
    · rw [decide_eq_false hek]
      simp
  have hct : (dqSt W pb ps sl ss fB cb d (fvU d ab ctl j k z) (cvR (d - 1) z ab d) pv z).testBit
      (fB + k) = (z.testBit ctl && decide (getRegN z ab j = k)) := by
    have h : (fvU d ab ctl j k z).testBit k =
        (z.testBit ctl && (decide (getRegN z ab j = k) ||
          (decide (k ≤ getRegN z ab j) && z.testBit (ab + j) &&
            decide (getRegN z ab j + 2 ^ j = k)))) := testBit_fwN d _ (by omega)
    rw [dqSt_flag G _ _ _ _ (by omega : k < 2 ^ d), h,
      decide_eq_false (by omega : ¬ getRegN z ab j + 2 ^ j = k)]
    simp
  have had : (dqSt W pb ps sl ss fB cb d (fvU d ab ctl j k z) (cvR (d - 1) z ab d) pv z).testBit
      (fB + 2 ^ d + 2 ^ j - 1 + k) = z.testBit (ab + j) := by
    rw [dqSt_slotR G _ _ _ _ hj hk, Nat.min_eq_right (by omega : j ≤ d - 1), decide_eq_true hk,
      Bool.and_true]
  have hrec := dqSt_rec G (fvU d ab ctl j k z) (cvR (d - 1) z ab d) pv z hr1 hr2
  have h1 : setRegN (dqSt W pb ps sl ss fB cb d (fvU d ab ctl j k z) (cvR (d - 1) z ab d) pv z)
      (fB + 2 ^ j + k) 1
      (bitN (dqSt W pb ps sl ss fB cb d (fvU d ab ctl j k z) (cvR (d - 1) z ab d) pv z) (fB + k) *
        bitN (dqSt W pb ps sl ss fB cb d (fvU d ab ctl j k z) (cvR (d - 1) z ab d) pv z)
          (fB + 2 ^ d + 2 ^ j - 1 + k)) =
      dqSt W pb ps sl ss fB cb d (fvU d ab ctl j k z) (cvR (d - 1) z ab d) pv z :=
    setRegN_self (fun S hS ↦ by
      obtain rfl : S = 0 := by omega
      rw [Nat.add_zero, testBit_bitN_mul, hq, hct, had]
      cases z.testBit ctl <;> cases z.testBit (ab + j) <;>
        cases decide (getRegN z ab j = k) <;> rfl)
  unfold cellPreN
  rw [h1]
  exact setRegN_zero_self (fun S hS ↦ by
    obtain rfl : S = 0 := by omega
    rw [Nat.add_zero]
    exact hrec)

/-- cell `k` of un-level `j` clears its upper flag (and its record): the state before the
next cell -/
theorem cell_out (G : DQGeom dim W pb ps sl ss d ab fB ctl cb) (cv pv z : Nat) {j k r : Nat}
    (hj : j < d) (hk : k < 2 ^ j) (hr1 : cb ≤ r) (hr2 : r < cb + 2 ^ d - 1) :
    setRegN (setRegN (dqSt W pb ps sl ss fB cb d (fvU d ab ctl j k z) cv pv z)
        (fB + 2 ^ j + k) 1 0) r 1 0 =
      dqSt W pb ps sl ss fB cb d (fvU d ab ctl j (k + 1) z) cv pv z := by
  have hp := Nat.pow_succ 2 j
  have hpsd := Nat.pow_succ 2 d
  have hpd := Nat.two_pow_pos d
  have hjd : 2 ^ (j + 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hj
  have he := getRegN_lt z ab j
  have hfc := G.hfc
  refine eq_dqSt G (fun i hi ↦ ?_) (fun p hp' ↦ ?_) (fun m hm ↦ ?_) (fun q hq hpos ↦ ?_)
  · have h1 : (fvU d ab ctl j k z).testBit i =
        (z.testBit ctl && (decide (getRegN z ab j = i) ||
          (decide (k ≤ getRegN z ab j) && z.testBit (ab + j) &&
            decide (getRegN z ab j + 2 ^ j = i)))) := testBit_fwN d _ hi
    have h2 : (fvU d ab ctl j (k + 1) z).testBit i =
        (z.testBit ctl && (decide (getRegN z ab j = i) ||
          (decide (k + 1 ≤ getRegN z ab j) && z.testBit (ab + j) &&
            decide (getRegN z ab j + 2 ^ j = i)))) := testBit_fwN d _ hi
    rw [testBit_setRegN_one, if_neg (by omega : ¬ fB + i = r), testBit_setRegN_one, h2]
    by_cases hi' : i = 2 ^ j + k
    · subst hi'
      rw [if_pos (by omega : fB + (2 ^ j + k) = fB + 2 ^ j + k),
        decide_eq_false (by omega : ¬ getRegN z ab j = 2 ^ j + k)]
      by_cases hek : getRegN z ab j = k
      · rw [decide_eq_false (by omega : ¬ k + 1 ≤ getRegN z ab j)]
        simp
      · rw [decide_eq_false (by omega : ¬ getRegN z ab j + 2 ^ j = 2 ^ j + k)]
        simp
    · rw [if_neg (by omega : ¬ fB + i = fB + 2 ^ j + k), dqSt_flag G _ _ _ _ hi, h1]
      by_cases hei : getRegN z ab j + 2 ^ j = i
      · rw [show decide (k ≤ getRegN z ab j) = decide (k + 1 ≤ getRegN z ab j) from
          decide_eq_decide.mpr ⟨fun h ↦ by omega, fun h ↦ by omega⟩]
      · rw [decide_eq_false hei, Bool.and_false, Bool.and_false]
  · rw [testBit_setRegN_one, if_neg (by omega : ¬ fB + 2 ^ d + p = r), testBit_setRegN_one,
      if_neg (by omega : ¬ fB + 2 ^ d + p = fB + 2 ^ j + k), dqSt_copy G _ _ _ _ hp']
  · have h1 := G.hcb m hm
    have h3 := G.pos_off hm
    rw [testBit_setRegN_one, if_neg (by omega : ¬ posWireN pb ps sl ss m = r),
      testBit_setRegN_one, if_neg (by omega : ¬ posWireN pb ps sl ss m = fB + 2 ^ j + k),
      dqSt_pos G _ _ _ _ hm]
  · rw [testBit_setRegN_one]
    by_cases hqr : q = r
    · rw [if_pos hqr, hqr, dqPre_rec hr1 hr2]
    · rw [if_neg hqr, testBit_setRegN_one, if_neg (by omega : ¬ q = fB + 2 ^ j + k),
        dqSt_other _ _ _ _ hq hpos]

/-- **One un-level, after the records before it were forgotten.** The retained state
before is the superposition of the states after level `j`; after the un-level, with its `2^j`
records forgotten too, it is the superposition of the states before level `j`. -/
theorem ul_step (G : DQGeom dim W pb ps sl ss d ab fB ctl cb) (pv : Nat → Nat) {j r0 : Nat}
    (hj : j < d) (hr0 : cb ≤ r0) (hr1 : r0 + 2 ^ j ≤ cb + 2 ^ d - 1)
    (ρ : DensityMat dim) (hρ : ρ.PosSemidef) (α : Nat → ℂ)
    (hret : forgetRest dim (restWires dim (gapWires dim cb r0)) ρ =
      wordKet dim (fun z ↦ dqSt W pb ps sl ss fB cb d (fvJ d ab ctl (j + 1) z)
          (cvR (d - 1) z ab d) (pv z) z) α *
        (wordKet dim (fun z ↦ dqSt W pb ps sl ss fB cb d (fvJ d ab ctl (j + 1) z)
          (cvR (d - 1) z ab d) (pv z) z) α)ᴴ) :
    forgetRest dim (restWires dim (gapWires dim cb (r0 + 2 ^ j)))
        (c_eval (ulCom dim j fB (fB + 2 ^ d) r0) ρ) =
      wordKet dim (fun z ↦ dqSt W pb ps sl ss fB cb d (fvJ d ab ctl j z)
          (cvR (d - 1) z ab d) (pv z) z) α *
        (wordKet dim (fun z ↦ dqSt W pb ps sl ss fB cb d (fvJ d ab ctl j z)
          (cvR (d - 1) z ab d) (pv z) z) α)ᴴ := by
  have hp := Nat.pow_succ 2 j
  have hpsd := Nat.pow_succ 2 d
  have hpd := Nat.two_pow_pos d
  have hpj := Nat.two_pow_pos j
  have hjd : 2 ^ (j + 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hj
  have hfc := G.hfc
  have hcbd := G.hcbd
  have hB : ∀ w ∈ restWires dim (gapWires dim cb r0), cb ≤ w ∧ w < cb + 2 ^ d - 1 :=
    fun w hw ↦ by
      have := (mem_gapRest (show r0 ≤ dim by omega) w).mp hw
      omega
  -- the CNOTs
  have s1 := gate_afterS (ulGate j fB) (ulGate_wt G hj) hcbd (ulGate_gin G hj) _ hB ρ hρ α
    (fun z ↦ dqSt W pb ps sl ss fB cb d (fvJ d ab ctl (j + 1) z) (cvR (d - 1) z ab d) (pv z) z)
    (fun z ↦ dqSt W pb ps sl ss fB cb d (fvU d ab ctl j 0 z) (cvR (d - 1) z ab d) (pv z) z)
    (fun z hz ↦ dqSt_lt G _ _ _ hz) (fun z hz ↦ dqSt_lt G _ _ _ hz)
    (fun z _ ↦ ul_state G _ _ z hj) hret
  have hρ1 := FormalRV.Shor.ProgramAdapters.BaseComCPTP.c_eval_psd_preserving (gateCom dim (ulGate j fB)) _ hρ
  -- the measured cells
  have s2 := margLoopFrom (c0 := cb) (fun k ↦ r0 + k)
    (fun k ↦ blockComg dim (fB + 2 ^ j + k) (fB + k) (fB + 2 ^ d + 2 ^ j - 1 + k) (r0 + k))
    (fun k ↦ cellPreN (fB + 2 ^ j + k) (fB + k) (fB + 2 ^ d + 2 ^ j - 1 + k) (r0 + k))
    (fun k x ↦ setRegN (setRegN x (fB + 2 ^ j + k) 1 0) (r0 + k) 1 0)
    (fun k z ↦ dqSt W pb ps sl ss fB cb d (fvU d ab ctl j k z) (cvR (d - 1) z ab d) (pv z) z)
    (2 ^ j)
    (fun k _ ↦ by show cb ≤ r0 + k; omega)
    (fun k _ ↦ by show r0 + k ≤ r0 + (k + 1); omega)
    (by show r0 + 2 ^ j ≤ dim; omega)
    (fun k hk ↦ by
      have hs := slot_band (fB := fB) hj hk
      exact cell_margAction (dim := dim) (q := fB + 2 ^ j + k) (ct := fB + k)
        (ad := fB + 2 ^ d + 2 ^ j - 1 + k) (r := r0 + k)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega))
    (fun k hk ↦ by
      have hs := slot_band (fB := fB) hj hk
      exact bandFrame_cellPre (fB + 2 ^ j + k) (fB + k) (fB + 2 ^ d + 2 ^ j - 1 + k) (r0 + k) cb
        (r0 + k) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inr le_rfl))
    (fun k hk ↦ (bandFrame_setRegN (fB + 2 ^ j + k) 1 0 cb (r0 + k) (Or.inl (by omega))).comp
      (bandFrame_setRegN (r0 + k) 1 0 cb (r0 + k) (Or.inr le_rfl)))
    (fun k hk x _ _ w h1 h2 ↦ by
      have h1' : r0 + k ≤ w := h1
      have h2' : w < r0 + (k + 1) := h2
      show (setRegN (setRegN x (fB + 2 ^ j + k) 1 0) (r0 + k) 1 0).testBit w = false
      rw [testBit_setRegN_in (by omega) (by omega), Nat.zero_testBit])
    (fun k hk z hz ↦ ⟨dqSt_lt G _ _ _ hz, cell_fix G (pv z) z hj hk (by omega) (by omega)⟩)
    (fun k hk z ↦ (cell_out G _ (pv z) z hj hk (by omega) (by omega)).symm)
    _ hρ1 α s1
  have hfun : (fun z ↦ dqSt W pb ps sl ss fB cb d (fvU d ab ctl j (2 ^ j) z) (cvR (d - 1) z ab d)
      (pv z) z) = (fun z ↦ dqSt W pb ps sl ss fB cb d (fvJ d ab ctl j z) (cvR (d - 1) z ab d)
        (pv z) z) := funext (fun z ↦ by rw [fvU_last])
  have s3 : forgetRest dim (restWires dim (gapWires dim cb (r0 + 2 ^ j)))
      (c_eval ((List.range (2 ^ j)).foldl (fun acc k ↦ Com.useq acc
        (blockComg dim (fB + 2 ^ j + k) (fB + k) (fB + 2 ^ d + 2 ^ j - 1 + k) (r0 + k))) Com.cskip)
        (c_eval (gateCom dim (ulGate j fB)) ρ)) =
      wordKet dim (fun z ↦ dqSt W pb ps sl ss fB cb d (fvU d ab ctl j (2 ^ j) z)
          (cvR (d - 1) z ab d) (pv z) z) α *
        (wordKet dim (fun z ↦ dqSt W pb ps sl ss fB cb d (fvU d ab ctl j (2 ^ j) z)
          (cvR (d - 1) z ab d) (pv z) z) α)ᴴ := s2
  rw [hfun] at s3
  exact s3

/-- the records before un-level `t`: `2^d - 2^(d - t)` of them -/
theorem ulOff (d t : Nat) (ht : t ≤ d) : (2 ^ t - 1) * 2 ^ (d - t) = 2 ^ d - 2 ^ (d - t) := by
  rw [Nat.sub_mul, Nat.one_mul, ← Nat.pow_add, Nat.add_sub_of_le ht]

/-- **All the un-levels.** From the state after the write, the first `n` un-levels leave
the flag of the low `d - n` address bits, their records forgotten. -/
theorem ulAll_step (G : DQGeom dim W pb ps sl ss d ab fB ctl cb) (pv : Nat → Nat)
    (ρ : DensityMat dim) (hρ : ρ.PosSemidef) (α : Nat → ℂ)
    (hret : ρ =
      wordKet dim (fun z ↦ dqSt W pb ps sl ss fB cb d (fvJ d ab ctl d z)
          (cvR (d - 1) z ab d) (pv z) z) α *
        (wordKet dim (fun z ↦ dqSt W pb ps sl ss fB cb d (fvJ d ab ctl d z)
          (cvR (d - 1) z ab d) (pv z) z) α)ᴴ) :
    ∀ n, n ≤ d →
      forgetRest dim (restWires dim (gapWires dim cb (cb + (2 ^ d - 2 ^ (d - n)))))
          (c_eval ((List.range n).foldl (fun acc t ↦ Com.useq acc
            (ulCom dim (d - 1 - t) fB (fB + 2 ^ d) (cb + (2 ^ t - 1) * 2 ^ (d - t)))) Com.cskip)
            ρ) =
        wordKet dim (fun z ↦ dqSt W pb ps sl ss fB cb d (fvJ d ab ctl (d - n) z)
            (cvR (d - 1) z ab d) (pv z) z) α *
          (wordKet dim (fun z ↦ dqSt W pb ps sl ss fB cb d (fvJ d ab ctl (d - n) z)
            (cvR (d - 1) z ab d) (pv z) z) α)ᴴ := by
  have hpd := Nat.two_pow_pos d
  have hcbd := G.hcbd
  intro n
  induction n with
  | zero =>
    intro _
    show forgetRest dim (restWires dim (gapWires dim cb (cb + (2 ^ d - 2 ^ (d - 0))))) ρ = _
    rw [Nat.sub_zero, Nat.sub_self, Nat.add_zero, gapRest_empty dim cb (by omega), forgetRest_nil]
    exact hret
  | succ n ih =>
    intro hn
    have IH := ih (by omega)
    have e1 : d - n = d - 1 - n + 1 := by omega
    have hX : 2 ^ (d - n) = 2 ^ (d - 1 - n) * 2 := by rw [e1, Nat.pow_succ]
    have hle : 2 ^ (d - n) ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) (Nat.sub_le d n)
    have hXpos := Nat.two_pow_pos (d - 1 - n)
    have hr0 : cb + (2 ^ n - 1) * 2 ^ (d - n) = cb + (2 ^ d - 2 ^ (d - n)) := by
      rw [ulOff d n (by omega)]
    have hr1 : cb + (2 ^ d - 2 ^ (d - n)) + 2 ^ (d - 1 - n) =
        cb + (2 ^ d - 2 ^ (d - (n + 1))) := by
      rw [show d - (n + 1) = d - 1 - n by omega]
      omega
    have hρn := FormalRV.Shor.ProgramAdapters.BaseComCPTP.c_eval_psd_preserving ((List.range n).foldl (fun acc t ↦ Com.useq acc
      (ulCom dim (d - 1 - t) fB (fB + 2 ^ d) (cb + (2 ^ t - 1) * 2 ^ (d - t)))) Com.cskip) _ hρ
    have IH' : forgetRest dim (restWires dim (gapWires dim cb (cb + (2 ^ n - 1) * 2 ^ (d - n))))
        (c_eval ((List.range n).foldl (fun acc t ↦ Com.useq acc
          (ulCom dim (d - 1 - t) fB (fB + 2 ^ d) (cb + (2 ^ t - 1) * 2 ^ (d - t)))) Com.cskip)
          ρ) =
        wordKet dim (fun z ↦ dqSt W pb ps sl ss fB cb d (fvJ d ab ctl (d - 1 - n + 1) z)
            (cvR (d - 1) z ab d) (pv z) z) α *
          (wordKet dim (fun z ↦ dqSt W pb ps sl ss fB cb d (fvJ d ab ctl (d - 1 - n + 1) z)
            (cvR (d - 1) z ab d) (pv z) z) α)ᴴ := by
      rw [hr0, ← e1]
      exact IH
    have s := ul_step G pv (j := d - 1 - n) (r0 := cb + (2 ^ n - 1) * 2 ^ (d - n)) (by omega)
      (by rw [hr0]; omega) (by rw [hr0]; omega) _ hρn α IH'
    have hgap : cb + (2 ^ d - 2 ^ (d - (n + 1))) =
        cb + (2 ^ n - 1) * 2 ^ (d - n) + 2 ^ (d - 1 - n) := by rw [hr0, hr1]
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, c_eval_useq, hgap,
      show d - (n + 1) = d - 1 - n by omega]
    exact s

end States

#verify_clean ul_lower
#verify_clean cell_fix
#verify_clean cell_out
#verify_clean ul_step
#verify_clean ulAll_step

end FormalRV.Audit.CainXu2026.CxDQ
