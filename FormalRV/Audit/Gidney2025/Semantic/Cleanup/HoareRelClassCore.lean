import FormalRV.Audit.SharedGadgets.Semantic.FullState.Core.WordContract
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareAddNoCarryCoherent
import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.Adders.HoareSharedRelocChains
import FormalRV.Audit.GidneyEkera2021.Semantic.Lookup.HoarePhaseTableSource
import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareLoadedStateValue
import FormalRV.Audit.SharedGadgets.Semantic.Arithmetic.PhaseProducts.PPReleaseLowering

/-!
# Relation-class rows of the measured adder releases

This module treats the relation-class rows of the three measured releases of Gidney's adder
(`gidneyMeasFirstRev`, `gidneyMeasInteriorRev`, `gidneyMeasLastRev`). A release measures wire `A` in the
`X` basis into a fresh record `cb` and, on outcome `1`, applies the phase fix `(-1)^(Q0 ∧ ¬Q1)` and resets
`A`. On a basis pair the record-`1` branch carries the product of the two labels' signs
`(-1)^(A ⊕ (Q0 ∧ ¬Q1))`, so coherence survives exactly between words of one relation class `s` (`clsL`,
`relCom_pair_cls`). The parsed rows range over `Σ z < 2^dim . α(z)*(1 - (relCls(…) ⊕ s)) * …`
(`clsKet`): the words of class `s`, record `|0⟩` before and unnamed after. The module turns such a row
into its marginal pair action and back (`blockAt_of_clsPairs`, `clsPairs_of_blockAt`), and gives a
caller's cell triple (`cells_of_clsPairs`) and a `MargAction` (`margAction_of_clsPairs`) from the pair
action.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

namespace FormalRV.Audit.Gidney2025.HoareRelClassCore

open scoped BigOperators Matrix ComplexOrder
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.CallFrame
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf)
open FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge (writeCell)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (c_eval_psd_preserving)
open FormalRV.QParamSpec.Basis (mix mix_nil mix_cons)
open FormalRV.Examples.MeasAdder (cxNat ccxNat relNat testBit_cxNat testBit_ccxNat
  testBit_relNat relCom fixCom)
open FormalRV.Examples.MeasAdder.Spec (cxA ccxA relA)
open FormalRV.Audit.Gidney2025.PPRelease (lamCZ)
open GEWordContract (word setRegN testBit_setRegN MargAction ampCtx ampCtx_amp)

/-! ## §1 Words and labels -/

/-- the word with bit `w` cleared -/
def clr1 (w z : Nat) : Nat := setRegN z w 1 0

theorem testBit_clr1 (w z q : Nat) :
    (clr1 w z).testBit q = if q = w then false else z.testBit q :=
  GEWordContract.testBit_setRegN_one z w q

theorem clr1_lt {dim w z : Nat} (hz : z < 2 ^ dim) : clr1 w z < 2 ^ dim :=
  GEWordContract.lt_of_bits (fun q hq ↦ by
    rw [testBit_clr1]
    split
    · rfl
    · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hz (Nat.pow_le_pow_right (by omega) hq)))

theorem clr1_self {w z : Nat} (h : z.testBit w = false) : clr1 w z = z := by
  apply Nat.eq_of_testBit_eq
  intro q
  rw [testBit_clr1]
  split
  · next hq => subst hq; exact h.symm
  · rfl

/-- a release's output word: bits below `cb` from `e`, bit `cb` clear, bits above from `z` -/
def joinW (cb e z : Nat) : Nat := setRegN (setRegN z 0 cb e) cb 1 0

theorem testBit_joinW (cb e z q : Nat) :
    (joinW cb e z).testBit q =
      if q < cb then e.testBit q else if q = cb then false else z.testBit q := by
  unfold joinW
  rw [GEWordContract.testBit_setRegN_one, testBit_setRegN]
  by_cases h1 : q = cb
  · rw [ite_eq_left h1, ite_eq_right (by omega), ite_eq_left h1]
  · rw [ite_eq_right h1]
    by_cases h2 : q < cb
    · rw [ite_eq_left ⟨Nat.zero_le _, by omega⟩, ite_eq_left h2, Nat.sub_zero]
    · rw [ite_eq_right (by omega), ite_eq_right h2, ite_eq_right h1]

theorem testBit_cxNat_fun (u w x : Nat) :
    Nat.testBit (cxNat u w x) = cxA u w (Nat.testBit x) := by
  funext j
  rw [testBit_cxNat]
  show _ = update (Nat.testBit x) w (xor (Nat.testBit x w) (Nat.testBit x u)) j
  by_cases h : j = w
  · subst h
    rw [update_eq]
    cases Nat.testBit x j <;> cases Nat.testBit x u <;> simp
  · rw [update_neq _ _ _ _ h]
    simp [show ¬ (w = j) from fun e ↦ h e.symm]

theorem testBit_ccxNat_fun (u v w x : Nat) :
    Nat.testBit (ccxNat u v w x) = ccxA u v w (Nat.testBit x) := by
  funext j
  rw [testBit_ccxNat]
  show _ = update (Nat.testBit x) w (xor (Nat.testBit x w) (Nat.testBit x u && Nat.testBit x v)) j
  by_cases h : j = w
  · subst h
    rw [update_eq]
    cases Nat.testBit x j <;> cases Nat.testBit x u <;> cases Nat.testBit x v <;> simp
  · rw [update_neq _ _ _ _ h]
    simp [show ¬ (w = j) from fun e ↦ h e.symm]

theorem testBit_relNat_fun (w x : Nat) : Nat.testBit (relNat w x) = relA w (Nat.testBit x) := by
  funext j
  rw [testBit_relNat]
  show _ = update (Nat.testBit x) w false j
  by_cases h : j = w
  · subst h; rw [update_eq, ite_eq_left rfl]
  · rw [update_neq _ _ _ _ h, ite_eq_right h]

/-! ## §2 The relation class and the release on a pair of labels -/

/-- the relation class `A ⊕ (Q0 ∧ ¬Q1)` of a label -/
def clsL (A Q0 Q1 : Nat) (f : Nat → Bool) : Bool := xor (f A) (f Q0 && !f Q1)

/-- the class as the number the parsed `relCls` returns -/
def clsN (A Q0 Q1 x : Nat) : Nat := if clsL A Q0 Q1 (Nat.testBit x) then 1 else 0

theorem clsN_lt (A Q0 Q1 x : Nat) : clsN A Q0 Q1 x < 2 := by
  unfold clsN; split <;> omega

/-- one measured release on a pair of labels of the same relation class: the released wire
is cleared, the record is a fresh fair bit, and no relative phase remains -/
theorem relCom_pair_cls (dim Q0 Q1 A CB : Nat) (h0 : Q0 < dim) (h1 : Q1 < dim) (hA : A < dim)
    (hC : CB < dim) (h01 : Q0 ≠ Q1) (h0A : Q0 ≠ A) (h1A : Q1 ≠ A) (h0C : Q0 ≠ CB)
    (h1C : Q1 ≠ CB) (hAC : A ≠ CB) (f g : Nat → Bool) (hfr : f CB = false)
    (hgr : g CB = false) (hcls : clsL A Q0 Q1 f = clsL A Q0 Q1 g) :
    c_eval (relCom dim Q0 Q1 A CB (-(Real.pi / (2 : ℝ) ^ (0 : Nat)))) (outerOf dim f g) =
      (1 / 2 : ℂ) • mix dim [CB] (outerOf dim (relA A f) (relA A g)) := by
  have hlam : -(Real.pi / (2 : ℝ) ^ (0 : Nat)) = lamCZ := by
    simp [lamCZ]
  rw [hlam]
  have hre : c_eval (relCom dim Q0 Q1 A CB lamCZ) (outerOf dim f g) =
      c_eval (Com.useq (Com.embedU (BaseUCom.H A)) (Com.useq (writeCell dim A CB)
        (Com.meas CB (Com.useq (Com.useq (Com.embedU (BaseUCom.X Q1))
          (Com.useq (Com.embedU (BaseUCom.controlled_Rz Q0 Q1 lamCZ))
            (Com.embedU (BaseUCom.X Q1)))) (Com.embedU (BaseUCom.X A))) Com.cskip)))
        (outerOf dim f g) := by
    simp only [relCom, fixCom, writeCell, c_eval_useq, c_eval_meas]
  rw [hre, phaseRelease_pair_cancel dim A CB hA hC hAC _
    (fun h ↦ if h Q0 && !h Q1 then (-1 : ℂ) else 1)
    (fun a b ↦ HoareAddNoCarryCoherent.fix_phase dim Q0 Q1 h0 h1 h01 a b) f g hfr hgr ?_]
  · have hf' : update f A false CB = false := by rw [update_neq _ _ _ _ hAC.symm]; exact hfr
    have hg' : update g A false CB = false := by rw [update_neq _ _ _ _ hAC.symm]; exact hgr
    exact fresh_record_pair_mix dim CB hC (update f A false) (update g A false) hf' hg'
  · simp only [update_neq _ _ _ _ h0C, update_neq _ _ _ _ h1C, update_neq _ _ _ _ h0A,
      update_neq _ _ _ _ h1A]
    unfold clsL at hcls
    revert hcls
    cases f A <;> cases g A <;> cases f Q0 <;> cases f Q1 <;> cases g Q0 <;> cases g Q1 <;>
      simp

/-! ## §3 The parsed relation-class kets -/

/-- the amplitude `α(z)*(1 - (CLS ⊕ s))` -/
def clsAmp (CLS : SExpr) : SExpr :=
  (SExpr.amp "α" (.var "z")).mul ((SExpr.lit 1).sub (CLS.xor (.var "s")))

/-- `|z⟩_q[0, dim) ⊗ |0⟩_q[cb]` -/
def inWriter : Writer :=
  (Writer.ketE (.var "z") (.range .q (.lit 0) (.var "dim"))).tensor
    (.ketConst false (.one .q (.var "cb")))

/-- `|E⟩_q[0, cb) ⊗ |z >> (cb+1)⟩_q[cb+1, dim)` -/
def outWriter (E : SExpr) : Writer :=
  (Writer.ketE E (.range .q (.lit 0) (.var "cb"))).tensor
    (Writer.ketE ((SExpr.var "z").shr ((SExpr.var "cb").add (.lit 1)))
      (.range .q ((SExpr.var "cb").add (.lit 1)) (.var "dim")))

/-- the family `Σ z < 2^dim . (α(z)*(1 - (CLS ⊕ s))) * W` -/
def clsKet (CLS : SExpr) (W : Writer) : Ket :=
  .sum "z" ((SExpr.lit 2).pow (.var "dim")) (.smul (clsAmp CLS) (.w W))

/-- the amplitude of the member `z`: `α z` on the class `s`, zero off it -/
noncomputable def ampOf (a : Nat → ℂ) (s : Nat) (cls : Nat → Nat) (z : Nat) : ℂ :=
  a z * (1 - ((Nat.xor (cls z) s : Nat) : ℂ))

theorem xor_eq_one {x s : Nat} (hx : x < 2) (hs : s < 2) (h : x ≠ s) : Nat.xor x s = 1 := by
  interval_cases x <;> interval_cases s <;> simp_all <;> decide

theorem ampOf_cls {a : Nat → ℂ} {s : Nat} {cls : Nat → Nat} {z : Nat} (hs : s < 2)
    (hcls : cls z < 2) (h : ampOf a s cls z ≠ 0) : cls z = s := by
  by_contra hne
  apply h
  unfold ampOf
  rw [xor_eq_one hcls hs hne]
  simp

theorem ampOf_eq {a : Nat → ℂ} {s : Nat} {cls : Nat → Nat} {z : Nat} (h : cls z = s) :
    ampOf a s cls z = a z := by
  unfold ampOf
  rw [h, show Nat.xor s s = 0 from Nat.xor_self s]
  simp

theorem clsKet_toVec (de : DefEnv) (fuel dim : Nat) (c : Ctx) (CLS : SExpr) (W : Writer)
    (hW : isBasisWriter W = true) (s : Nat) (cls w : Nat → Nat)
    (hd : c.lookupVar "dim" = (dim : ℂ)) (hs : c.lookupVar "s" = (s : ℂ))
    (hCLS : ∀ z : Nat, SExpr.evalF de fuel (c.withVar "z" (z : ℂ)) CLS = (cls z : ℂ))
    (hWz : ∀ z : Nat, z < 2 ^ dim →
      f_to_vec dim (basisOf de fuel (c.withVar "z" (z : ℂ)) W (fun _ ↦ false)) = word dim (w z)) :
    Ket.toVec de fuel c dim (clsKet CLS W) =
      ∑ z ∈ Finset.range (2 ^ dim), ampOf (c.lookupAmp "α") s cls z • word dim (w z) := by
  rw [clsKet, toVec_sum]
  have hcast : (do let j ← List.range (toN (SExpr.evalF de fuel c
        ((SExpr.lit 2).pow (.var "dim")))); pure ((j : Nat) : ℂ) : List ℂ) =
      (List.range (toN (SExpr.evalF de fuel c ((SExpr.lit 2).pow (.var "dim"))))).map
        (fun j : Nat ↦ ((j : Nat) : ℂ)) :=
    List.flatMap_pure_eq_map _ _
  rw [hcast, List.map_map,
    valN_toN (valN_pow de fuel c _ _ 2 dim (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hd)),
    ← finset_range_sum_eq_list]
  apply Finset.sum_congr rfl
  intro z hz
  show Ket.toVec de fuel (c.withVar "z" (z : ℂ)) dim (.smul (clsAmp CLS) (.w W)) = _
  rw [toVec_smul, toVec_of_isBasis de fuel _ dim _ hW, hWz z (Finset.mem_range.mp hz)]
  congr 1
  have hsz : (c.withVar "z" (z : ℂ)).lookupVar "s" = (s : ℂ) := by
    rw [lookupVar_withVar_ne' _ _ _ _ (by decide)]; exact hs
  simp only [clsAmp, evalF_mul_any, evalF_amp, lookupAmp_withVar, evalF_sub_any,
    evalF_lit_any, evalF_xor_any, hCLS z, evalF_var_any, hsz, lookupVar_withVar_shadows,
    toN_natCast, ampOf]
  push_cast
  ring

theorem basisOf_one_const (de : DefEnv) (fuel : Nat) (c : Ctx) (e : SExpr) (a : Nat)
    (he : SExpr.evalF de fuel c e = (a : ℂ)) (b : Bool) (g : Nat → Bool) (q : Nat) :
    basisOf de fuel c (.ketConst b (.one .q e)) g q = if q = a then b else g q := by
  simp only [basisOf, wires_one_q de fuel c e a he, List.foldl_cons, List.foldl_nil,
    setAt_eq_update]
  by_cases h : q = a
  · subst h; rw [update_eq, ite_eq_left rfl]
  · rw [update_neq _ _ _ _ h, ite_eq_right h]

theorem inWriter_word (de : DefEnv) (fuel dim cb : Nat) (c : Ctx)
    (hd : c.lookupVar "dim" = (dim : ℂ)) (hcb : c.lookupVar "cb" = (cb : ℂ)) (z : Nat) :
    f_to_vec dim (basisOf de fuel (c.withVar "z" (z : ℂ)) inWriter (fun _ ↦ false)) =
      word dim (clr1 cb z) := by
  have hd' : (c.withVar "z" (z : ℂ)).lookupVar "dim" = (dim : ℂ) := by
    rw [lookupVar_withVar_ne' _ _ _ _ (by decide)]; exact hd
  have hcb' : (c.withVar "z" (z : ℂ)).lookupVar "cb" = (cb : ℂ) := by
    rw [lookupVar_withVar_ne' _ _ _ _ (by decide)]; exact hcb
  apply f_to_vec_congr
  intro q hq
  show basisOf de fuel _ (.ketConst false (.one .q (.var "cb")))
    (basisOf de fuel _ (.ketE (.var "z") (.range .q (.lit 0) (.var "dim"))) (fun _ ↦ false)) q = _
  rw [basisOf_one_const de fuel _ _ cb (valN_var _ _ _ _ _ hcb'), testBit_clr1]
  by_cases hqc : q = cb
  · rw [ite_eq_left hqc, ite_eq_left hqc]
  · rw [ite_eq_right hqc, ite_eq_right hqc,
      FormalRV.Audit.GidneyEkera2021.HoareLookupAddWriters.rangeValue_at de fuel _
        (.var "z") (.lit 0) (.var "dim") z 0 dim q _
        (valN_var _ _ _ _ _ (lookupVar_withVar_shadows c "z" (z : ℂ))) (evalF_lit_any _ _ _ _)
        (valN_var _ _ _ _ _ hd'), ite_eq_left ⟨Nat.zero_le _, hq⟩, Nat.sub_zero]

theorem outWriter_word (de : DefEnv) (fuel dim cb : Nat) (c : Ctx) (E : SExpr) (e : Nat → Nat)
    (hd : c.lookupVar "dim" = (dim : ℂ)) (hcb : c.lookupVar "cb" = (cb : ℂ))
    (hE : ∀ z : Nat, SExpr.evalF de fuel (c.withVar "z" (z : ℂ)) E = (e z : ℂ)) (z : Nat) :
    f_to_vec dim (basisOf de fuel (c.withVar "z" (z : ℂ)) (outWriter E) (fun _ ↦ false)) =
      word dim (joinW cb (e z) z) := by
  have hd' : (c.withVar "z" (z : ℂ)).lookupVar "dim" = (dim : ℂ) := by
    rw [lookupVar_withVar_ne' _ _ _ _ (by decide)]; exact hd
  have hcb' : (c.withVar "z" (z : ℂ)).lookupVar "cb" = (cb : ℂ) := by
    rw [lookupVar_withVar_ne' _ _ _ _ (by decide)]; exact hcb
  have hz : SExpr.evalF de fuel (c.withVar "z" (z : ℂ)) (.var "z") = (z : ℂ) :=
    valN_var _ _ _ _ _ (lookupVar_withVar_shadows c "z" (z : ℂ))
  have hc1 : SExpr.evalF de fuel (c.withVar "z" (z : ℂ)) ((SExpr.var "cb").add (.lit 1)) =
      ((cb + 1 : Nat) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hcb') (evalF_lit_any _ _ _ _)
  apply f_to_vec_congr
  intro q hq
  show basisOf de fuel _ (.ketE ((SExpr.var "z").shr ((SExpr.var "cb").add (.lit 1)))
      (.range .q ((SExpr.var "cb").add (.lit 1)) (.var "dim")))
    (basisOf de fuel _ (.ketE E (.range .q (.lit 0) (.var "cb"))) (fun _ ↦ false)) q = _
  rw [FormalRV.Audit.GidneyEkera2021.HoareLookupAddWriters.rangeValue_at de fuel _
      _ _ (.var "dim") (z / 2 ^ (cb + 1)) (cb + 1) dim q _
      (valN_shr _ _ _ _ _ _ _ hz hc1) hc1 (valN_var _ _ _ _ _ hd'),
    FormalRV.Audit.GidneyEkera2021.HoareLookupAddWriters.rangeValue_at de fuel _ E (.lit 0)
      (.var "cb") (e z) 0 cb q _ (hE z) (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hcb'),
    testBit_joinW]
  by_cases h1 : cb + 1 ≤ q ∧ q < dim
  · rw [ite_eq_left h1, ite_eq_right (by omega), ite_eq_right (by omega), ← Nat.shiftRight_eq_div_pow,
      Nat.testBit_shiftRight, show cb + 1 + (q - (cb + 1)) = q by omega]
  · rw [ite_eq_right h1]
    by_cases h2 : 0 ≤ q ∧ q < cb
    · rw [ite_eq_left h2, ite_eq_left h2.2, Nat.sub_zero]
    · rw [ite_eq_right h2, ite_eq_right (by omega), ite_eq_left (by omega)]

/-! ## §4 The wires the two columns name -/

theorem filter_range_eq_single (cb : Nat) : ∀ n, cb < n →
    (List.range n).filter (fun w ↦ decide (w = cb)) = [cb] := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro h
    rw [List.range_succ, List.filter_append]
    by_cases hn : n = cb
    · subst hn
      have h0 : (List.range n).filter (fun w ↦ decide (w = n)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro w hw
        have := List.mem_range.mp hw
        simp; omega
      rw [h0]
      simp
    · rw [ih (by omega)]
      simp [hn]

theorem restWires_single (dim cb : Nat) (ws : List Nat) (hcb : cb < dim)
    (h : ∀ q, q < dim → (q ∉ ws ↔ q = cb)) : restWires dim ws = [cb] := by
  unfold restWires
  rw [← filter_range_eq_single cb dim hcb]
  apply List.filter_congr
  intro w hw
  exact decide_eq_decide.mpr (h w (List.mem_range.mp hw))

theorem clsKet_mem (de : DefEnv) (fuel dim : Nat) (c : Ctx) (CLS : SExpr) (W : Writer)
    (ws : List Nat) (hd : c.lookupVar "dim" = (dim : ℂ))
    (hW : ∀ z : Nat, Writer.wires de fuel (c.withVar "z" (z : ℂ)) W = ws) (q : Nat) :
    q ∈ Ket.wires de fuel c (clsKet CLS W) ↔ q ∈ ws := by
  have hb := valN_pow de fuel c (.lit 2) (.var "dim") 2 dim (evalF_lit_any _ _ _ _)
    (valN_var _ _ _ _ _ hd)
  have hK : ∀ j : Nat, Ket.wires de fuel (c.withVar "z" (j : ℂ))
      (.smul (clsAmp CLS) (.w W)) = ws := by
    intro j; rw [Ket.wires, Ket.wires]; exact hW j
  rw [clsKet, Ket.wires, List.mem_flatMap]
  simp only [valN_toN hb, List.bind_eq_flatMap, List.pure_def, List.mem_flatMap, List.mem_range,
    List.mem_singleton]
  constructor
  · rintro ⟨a, ⟨j, hj, rfl⟩, hq⟩
    rwa [hK j] at hq
  · intro hq
    exact ⟨((0 : Nat) : ℂ), ⟨0, Nat.two_pow_pos _, rfl⟩, by rw [hK 0]; exact hq⟩

theorem inWriter_wires (de : DefEnv) (fuel dim cb : Nat) (c : Ctx)
    (hd : c.lookupVar "dim" = (dim : ℂ)) (hcb : c.lookupVar "cb" = (cb : ℂ)) (z : ℂ) :
    Writer.wires de fuel (c.withVar "z" z) inWriter = strideWires 0 1 dim ++ [cb] := by
  have hd' : (c.withVar "z" z).lookupVar "dim" = (dim : ℂ) := by
    rw [lookupVar_withVar_ne' _ _ _ _ (by decide)]; exact hd
  have hcb' : (c.withVar "z" z).lookupVar "cb" = (cb : ℂ) := by
    rw [lookupVar_withVar_ne' _ _ _ _ (by decide)]; exact hcb
  simp only [inWriter, Writer.wires, wires_range_q de fuel _ _ _ 0 dim (evalF_lit_any _ _ _ _)
    (valN_var _ _ _ _ _ hd'), wires_one_q _ _ _ _ cb (valN_var _ _ _ _ _ hcb'), Nat.sub_zero]

theorem outWriter_wires (de : DefEnv) (fuel dim cb : Nat) (c : Ctx) (E : SExpr)
    (hd : c.lookupVar "dim" = (dim : ℂ)) (hcb : c.lookupVar "cb" = (cb : ℂ)) (z : ℂ) :
    Writer.wires de fuel (c.withVar "z" z) (outWriter E) =
      strideWires 0 1 cb ++ strideWires (cb + 1) 1 (dim - (cb + 1)) := by
  have hd' : (c.withVar "z" z).lookupVar "dim" = (dim : ℂ) := by
    rw [lookupVar_withVar_ne' _ _ _ _ (by decide)]; exact hd
  have hcb' : (c.withVar "z" z).lookupVar "cb" = (cb : ℂ) := by
    rw [lookupVar_withVar_ne' _ _ _ _ (by decide)]; exact hcb
  simp only [outWriter, Writer.wires, wires_range_q de fuel _ _ _ 0 cb (evalF_lit_any _ _ _ _)
      (valN_var _ _ _ _ _ hcb'),
    wires_range_q de fuel _ _ _ (cb + 1) dim
      (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hcb') (evalF_lit_any _ _ _ _))
      (valN_var _ _ _ _ _ hd'), Nat.sub_zero]

theorem inKet_rest (de : DefEnv) (fuel dim cb : Nat) (c : Ctx) (CLS : SExpr)
    (hd : c.lookupVar "dim" = (dim : ℂ)) (hcb : c.lookupVar "cb" = (cb : ℂ)) :
    restWires dim (Ket.wires de fuel c (clsKet CLS inWriter)) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro q hq
  simp only [restWires, List.mem_filter, List.mem_range, decide_eq_true_eq] at hq
  apply hq.2
  rw [clsKet_mem de fuel dim c CLS inWriter _ hd
      (fun z ↦ inWriter_wires de fuel dim cb c hd hcb (z : ℂ)) q,
    List.mem_append, FormalRV.QParamSpec.BasisRail.mem_stride1]
  exact Or.inl ⟨Nat.zero_le _, by omega⟩

theorem outKet_rest (de : DefEnv) (fuel dim cb : Nat) (c : Ctx) (CLS E : SExpr)
    (hd : c.lookupVar "dim" = (dim : ℂ)) (hcb : c.lookupVar "cb" = (cb : ℂ)) (hcbd : cb < dim) :
    restWires dim (Ket.wires de fuel c (clsKet CLS (outWriter E))) = [cb] := by
  apply restWires_single dim cb _ hcbd
  intro q hq
  rw [clsKet_mem de fuel dim c CLS (outWriter E) _ hd
      (fun z ↦ outWriter_wires de fuel dim cb c E hd hcb (z : ℂ)) q,
    List.mem_append, FormalRV.QParamSpec.BasisRail.mem_stride1, FormalRV.QParamSpec.BasisRail.mem_stride1]
  constructor
  · intro h; omega
  · intro h; omega

/-! ## §5 The row from its pair action, and the pair action from the row -/

theorem forgetRest_single_word (dim cb : Nat) (hcb : cb < dim) (x x' : Nat)
    (hx : x.testBit cb = false) (hx' : x'.testBit cb = false) :
    forgetRest dim [cb] (word dim x * (word dim x')ᴴ) = word dim x * (word dim x')ᴴ :=
  GEWordContract.forgetRest_word_pair_clean dim [cb] (by simpa using! hcb)
    (by simpa using! hx) (by simpa using! hx')

theorem joinW_cb (cb e z : Nat) : (joinW cb e z).testBit cb = false := by
  rw [testBit_joinW, ite_eq_right (by omega), ite_eq_left rfl]

theorem sum_outer {dim : Nat} (S : Finset Nat) (a : Nat → ℂ) (v : Nat → GEWordContract.Vec dim) :
    (∑ z ∈ S, a z • v z) * (∑ z ∈ S, a z • v z)ᴴ =
      ∑ z ∈ S, ∑ z' ∈ S, (a z * star (a z')) • (v z * (v z')ᴴ) := by
  rw [Matrix.conjTranspose_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl (fun z _ ↦ ?_)
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl (fun z' _ ↦ ?_)
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

/-- The relation-class row at one amplitude table, from the pair action of its command on the
words of the class. -/
theorem blockAt_of_clsPairs (b : SpecBlock) (de : DefEnv) (fuel dim : Nat) (cc : Ctx)
    (C : BaseCom dim) (CLS E : SExpr) (cb s : Nat) (cls e : Nat → Nat)
    (hA : b.assumes = some { ket := clsKet CLS inWriter })
    (hE : b.ensures = some { ket := clsKet CLS (outWriter E) })
    (hd : cc.lookupVar "dim" = (dim : ℂ)) (hcb : cc.lookupVar "cb" = (cb : ℂ))
    (hs : cc.lookupVar "s" = (s : ℂ)) (hcbd : cb < dim) (hs2 : s < 2)
    (hcls2 : ∀ z, cls z < 2)
    (hCLS : ∀ z : Nat, SExpr.evalF de fuel (cc.withVar "z" (z : ℂ)) CLS = (cls z : ℂ))
    (hEv : ∀ z : Nat, SExpr.evalF de fuel (cc.withVar "z" (z : ℂ)) E = (e z : ℂ))
    (hpair : ∀ z z', z < 2 ^ dim → z' < 2 ^ dim → cls z = s → cls z' = s →
      forgetRest dim [cb] (c_eval C (word dim (clr1 cb z) * (word dim (clr1 cb z'))ᴴ)) =
        forgetRest dim [cb] (word dim (joinW cb (e z) z) * (word dim (joinW cb (e z') z'))ᴴ)) :
    BlockAt b de fuel cc dim C := by
  intro ρ hρ
  have hin := clsKet_toVec de fuel dim cc CLS inWriter rfl s cls (clr1 cb) hd hs hCLS
    (fun z _ ↦ inWriter_word de fuel dim cb cc hd hcb z)
  have hout := clsKet_toVec de fuel dim cc CLS (outWriter E) rfl s cls
    (fun z ↦ joinW cb (e z) z) hd hs hCLS
    (fun z _ ↦ outWriter_word de fuel dim cb cc E e hd hcb hEv z)
  have hs' : satisfiesKetStab de fuel cc dim (clsKet CLS inWriter) ρ := by
    have h := hρ
    unfold AssertionHolds at h
    rw [hA] at h
    exact h
  have hρ' := (satisfiesKetStab_eq_full de fuel _ dim _ ρ
    (inKet_rest de fuel dim cb cc CLS hd hcb)).mp hs'
  show postHolds de fuel cc dim b.ensures b.ensures (c_eval C ρ)
  rw [hE]
  change forgetRest dim (restWires dim (Ket.wires de fuel cc (clsKet CLS (outWriter E))))
      (c_eval C ρ) =
    forgetRest dim (restWires dim (Ket.wires de fuel cc (clsKet CLS (outWriter E))))
      (Ket.toVec de fuel cc dim (clsKet CLS (outWriter E)) *
        (Ket.toVec de fuel cc dim (clsKet CLS (outWriter E)))ᴴ)
  rw [outKet_rest de fuel dim cb cc CLS E hd hcb hcbd, hρ', hin, hout, sum_outer, sum_outer,
    c_eval_finset_sum]
  simp only [c_eval_finset_sum, c_eval_smul, GEWordContract.forgetRest_sum',
    forgetRest_smul]
  refine Finset.sum_congr rfl (fun z hz ↦ Finset.sum_congr rfl (fun z' hz' ↦ ?_))
  by_cases h0 : ampOf (cc.lookupAmp "α") s cls z * star (ampOf (cc.lookupAmp "α") s cls z') = 0
  · rw [h0, zero_smul, zero_smul]
  · have hz0 : ampOf (cc.lookupAmp "α") s cls z ≠ 0 := fun h ↦ h0 (by rw [h, zero_mul])
    have hz0' : ampOf (cc.lookupAmp "α") s cls z' ≠ 0 := fun h ↦ h0 (by rw [h, star_zero, mul_zero])
    rw [hpair z z' (Finset.mem_range.mp hz) (Finset.mem_range.mp hz')
      (ampOf_cls hs2 (hcls2 z) hz0) (ampOf_cls hs2 (hcls2 z') hz0')]

/-- the member vector of a relation-class column, linear in the amplitude table -/
noncomputable def clsVec (dim s : Nat) (cls w : Nat → Nat) :
    (Nat → ℂ) →ₗ[ℂ] GEWordContract.Vec dim where
  toFun a := ∑ z ∈ Finset.range (2 ^ dim), ampOf a s cls z • word dim (w z)
  map_add' a b := by
    simp only [ampOf, Pi.add_apply, add_mul, add_smul, Finset.sum_add_distrib]
  map_smul' r a := by
    simp only [ampOf, Pi.smul_apply, smul_eq_mul, mul_assoc, SemigroupAction.mul_smul,
      Finset.smul_sum, RingHom.id_apply]

theorem clsVec_single (dim s : Nat) (cls w : Nat → Nat) (z : Nat) (hz : z < 2 ^ dim)
    (hc : cls z = s) : clsVec dim s cls w (fun x ↦ if x = z then 1 else 0) = word dim (w z) := by
  show ∑ x ∈ Finset.range (2 ^ dim), ampOf (fun x ↦ if x = z then 1 else 0) s cls x •
    word dim (w x) = _
  rw [Finset.sum_eq_single z (fun x _ hx ↦ by simp [ampOf, hx])
    (fun hz' ↦ absurd (Finset.mem_range.mpr hz) hz'), ampOf_eq hc, ite_eq_left rfl, one_smul]

/-- The pair action of the command on the words of the class, read from the parsed row alone
(polarization at two one-word amplitude tables). -/
theorem clsPairs_of_blockAt (b : SpecBlock) (de : DefEnv) (fuel dim : Nat) (c0 : Ctx)
    (C : BaseCom dim) (CLS E : SExpr) (cb s : Nat) (cls e : Nat → Nat)
    (hA : b.assumes = some { ket := clsKet CLS inWriter })
    (hE : b.ensures = some { ket := clsKet CLS (outWriter E) })
    (hd : c0.lookupVar "dim" = (dim : ℂ)) (hcb : c0.lookupVar "cb" = (cb : ℂ))
    (hs : c0.lookupVar "s" = (s : ℂ)) (hcbd : cb < dim)
    (hCLS : ∀ (g : Nat → ℂ) (z : Nat),
      SExpr.evalF de fuel ((ampCtx c0 g).withVar "z" (z : ℂ)) CLS = (cls z : ℂ))
    (hEv : ∀ (g : Nat → ℂ) (z : Nat),
      SExpr.evalF de fuel ((ampCtx c0 g).withVar "z" (z : ℂ)) E = (e z : ℂ))
    (hrow : ∀ g : Nat → ℂ, BlockAt b de fuel (ampCtx c0 g) dim C) :
    ∀ z z', z < 2 ^ dim → z' < 2 ^ dim → cls z = s → cls z' = s →
      forgetRest dim [cb] (c_eval C (word dim (clr1 cb z) * (word dim (clr1 cb z'))ᴴ)) =
        forgetRest dim [cb] (word dim (joinW cb (e z) z) * (word dim (joinW cb (e z') z'))ᴴ) := by
  intro z z' hz hz' hc hc'
  have hdg : ∀ g, (ampCtx c0 g).lookupVar "dim" = (dim : ℂ) := fun _ ↦ hd
  have hcbg : ∀ g, (ampCtx c0 g).lookupVar "cb" = (cb : ℂ) := fun _ ↦ hcb
  have hsg : ∀ g, (ampCtx c0 g).lookupVar "s" = (s : ℂ) := fun _ ↦ hs
  have hin : ∀ g, Ket.toVec de fuel (ampCtx c0 g) dim (clsKet CLS inWriter) =
      clsVec dim s cls (clr1 cb) g := by
    intro g
    rw [clsKet_toVec de fuel dim (ampCtx c0 g) CLS inWriter rfl s cls (clr1 cb) (hdg g)
      (hsg g) (hCLS g) (fun x _ ↦ inWriter_word de fuel dim cb _ (hdg g) (hcbg g) x)]
    rw [show (ampCtx c0 g).lookupAmp "α" = g from funext (ampCtx_amp c0 g)]
    rfl
  have hout : ∀ g, Ket.toVec de fuel (ampCtx c0 g) dim (clsKet CLS (outWriter E)) =
      clsVec dim s cls (fun x ↦ joinW cb (e x) x) g := by
    intro g
    rw [clsKet_toVec de fuel dim (ampCtx c0 g) CLS (outWriter E) rfl s cls
      (fun x ↦ joinW cb (e x) x) (hdg g) (hsg g) (hCLS g)
      (fun x _ ↦ outWriter_word de fuel dim cb _ E e (hdg g) (hcbg g) (hEv g) x)]
    rw [show (ampCtx c0 g).lookupAmp "α" = g from funext (ampCtx_amp c0 g)]
    rfl
  have h := BlockAt.pair_of_linear_kets b de fuel dim (ampCtx c0) C
    { ket := clsKet CLS inWriter } { ket := clsKet CLS (outWriter E) } [cb] hA hE rfl rfl
    (clsVec dim s cls (clr1 cb)) (clsVec dim s cls (fun x ↦ joinW cb (e x) x)) hin hout
    (fun g ↦ outKet_rest de fuel dim cb _ CLS E (hdg g) (hcbg g) hcbd) hrow
    (fun x ↦ if x = z then 1 else 0) (fun x ↦ if x = z' then 1 else 0)
  rwa [clsVec_single dim s cls _ z hz hc, clsVec_single dim s cls _ z' hz' hc',
    clsVec_single dim s cls _ z hz hc, clsVec_single dim s cls _ z' hz' hc'] at h

/-! ## §6 What a caller reads from the pair action -/

/-- A caller's cell triple from the pair action: every basis input meeting `L` is a word of
the class with a clean record, and its output word meets `M` off the record. -/
theorem cells_of_clsPairs {dim : Nat} (C : BaseCom dim) (cb s : Nat) (cls e : Nat → Nat)
    (hcbd : cb < dim)
    (hpair : ∀ z, z < 2 ^ dim → cls z = s →
      forgetRest dim [cb] (c_eval C (word dim (clr1 cb z) * (word dim (clr1 cb z))ᴴ)) =
        forgetRest dim [cb] (word dim (joinW cb (e z) z) * (word dim (joinW cb (e z) z))ᴴ))
    (L M : List (Nat × Bool)) (hL : ∀ p ∈ L, p.1 < dim) (hM : ∀ p ∈ M, p.1 < dim)
    (hMcb : ∀ p ∈ M, p.1 ≠ cb)
    (hLcls : ∀ f : Nat → Bool, (∀ p ∈ L, f p.1 = p.2) →
      cls (bitWord f dim) = s ∧ f cb = false)
    (hLM : ∀ f : Nat → Bool, (∀ p ∈ L, f p.1 = p.2) →
      ∀ p ∈ M, (joinW cb (e (bitWord f dim)) (bitWord f dim)).testBit p.1 = p.2) :
    Triple (satCells dim L) C (satCells dim M) := by
  apply triple_of_basis_support C L M hL
  intro f hf
  set z := bitWord f dim with hzdef
  have hzlt : z < 2 ^ dim := bitWord_lt f dim
  obtain ⟨hcls, hfcb⟩ := hLcls f hf
  have hzcb : z.testBit cb = false := by rw [hzdef, testBit_bitWord f dim cb hcbd]; exact hfcb
  have hw : outerOf dim f f = word dim (clr1 cb z) * (word dim (clr1 cb z))ᴴ := by
    rw [clr1_self hzcb, GEWordContract.outer_label_word]
  have hpos : (c_eval C (outerOf dim f f)).PosSemidef :=
    c_eval_psd_preserving C _ (Matrix.posSemidef_self_mul_conjTranspose _)
  apply satCells_of_forgetRest M [cb] hM (by simpa using! hcbd)
    (fun p hp w hw ↦ by rw [List.mem_singleton.mp hw]; exact hMcb p hp) _ hpos
  rw [hw, hpair z hzlt hcls, forgetRest_single_word dim cb hcbd _ _ (joinW_cb _ _ _)
    (joinW_cb _ _ _), GEWordContract.word_outer]
  exact satCells_outerOf M hM _ _ (hLM f hf) (hLM f hf)

/-- the admitted input of a release: a word of class `s` with a clean record, else the fallback -/
noncomputable def inpOf (cb s : Nat) (cls : Nat → Nat) (w0 z : Nat) : Nat :=
  if cls z = s ∧ z.testBit cb = false then z else w0

/-- The pair action as a `MargAction` of the full-state calculus (every word is sent to an
admitted one first; on admitted words the input map is the identity). -/
theorem margAction_of_clsPairs {dim : Nat} (C : BaseCom dim) (cb s : Nat) (cls e : Nat → Nat)
    (w0 : Nat) (hw0 : w0 < 2 ^ dim) (hw0c : cls w0 = s ∧ w0.testBit cb = false)
    (hpair : ∀ z z', z < 2 ^ dim → z' < 2 ^ dim → cls z = s → cls z' = s →
      forgetRest dim [cb] (c_eval C (word dim (clr1 cb z) * (word dim (clr1 cb z'))ᴴ)) =
        forgetRest dim [cb] (word dim (joinW cb (e z) z) * (word dim (joinW cb (e z') z'))ᴴ)) :
    MargAction C (inpOf cb s cls w0) [cb]
      (fun z ↦ joinW cb (e (inpOf cb s cls w0 z)) (inpOf cb s cls w0 z)) := by
  have hadm : ∀ z, z < 2 ^ dim → inpOf cb s cls w0 z < 2 ^ dim ∧
      cls (inpOf cb s cls w0 z) = s ∧ (inpOf cb s cls w0 z).testBit cb = false := by
    intro z hz
    unfold inpOf
    split
    · next h => exact ⟨hz, h⟩
    · exact ⟨hw0, hw0c⟩
  intro z z' hz hz'
  obtain ⟨h1, h2, h3⟩ := hadm z hz
  obtain ⟨h1', h2', h3'⟩ := hadm z' hz'
  have hp := hpair _ _ h1 h1' h2 h2'
  rwa [clr1_self h3, clr1_self h3'] at hp

theorem inpOf_adm {cb s : Nat} {cls : Nat → Nat} {w0 z : Nat} (h : cls z = s)
    (hz : z.testBit cb = false) : inpOf cb s cls w0 z = z := by
  unfold inpOf; rw [ite_eq_left ⟨h, hz⟩]

#verify_clean relCom_pair_cls
#verify_clean clsKet_toVec
#verify_clean inKet_rest
#verify_clean outKet_rest
#verify_clean blockAt_of_clsPairs
#verify_clean clsPairs_of_blockAt
#verify_clean cells_of_clsPairs
#verify_clean margAction_of_clsPairs

end FormalRV.Audit.Gidney2025.HoareRelClassCore
