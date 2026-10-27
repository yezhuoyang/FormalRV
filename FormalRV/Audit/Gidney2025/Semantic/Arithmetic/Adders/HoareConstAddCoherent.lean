import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareConstAddChain
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareAddNoCarryCoherent
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareAddNoCarryAvoids
import FormalRV.QParamSpec.Hoare.Frame.PreparedFrame
import FormalRV.QParamSpec.Basis.Probability.MixedEventDistance
import FormalRV.QParamSpec.Basis.ForgetBasis
import FormalRV.QParamSpec.Hoare.Basis.BasisSupport
import FormalRV.QParamSpec.Hoare.PairSupport
import FormalRV.QParamSpec.Hoare.Measure.MeasuringRow
import FormalRV.QParamSpec.Hoare.FiniteFamilyWriter
import FormalRV.QParamSpec.Hoare.GateAvoids

/-!
# The two constant-adder wrappers as coherent rows at their placement

This module proves the rows of `addConstNoCarry` and `conditionalAddPNC`, the arithmetic primitives the
second loop's step calls at `@ shift(dlogBase)`. Their rows are `∀ base < dim . ∀α .` over a
spectator-scoped family in absolute coordinates: `base` is the placement, every wire is named (those outside
the bands as slices of the spectator word `z`), and the `ensures` forgets only the record band. The rows are
proved from the lowered bodies (`prep ; gidneyAddNoCarry ; prep` at the offset): the preparations are
basis-permutation gates, the measured adder is the superposition channel `addNoCarry_superposition`, and the
record mixture commutes with the second preparation (`cEval_mix`). Their callee rows
(`prepConst`/`prepMaskedP`, `gidneyAddNoCarry`) are not consumed here.

## Section map

- §1 the rows (`constRow`, `maskedRow`, `row`, `source_fields`).
- §2 the label algebra of the three gates (`labIn`, `labOut`, `prep_labIn`, `channel_label`).
- §3 the channel (`channel`).
- §4 the family as a density.
- §5 the row at its placement (`placed`, `placed_row`, `parsed_const_at`, `parsed_masked_at`).
- §6 the placed row consumed at one label, the cells triple read from the row alone (`cells_of_placed`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareConstAddCoherent

open scoped BigOperators ComplexOrder
open FormalRV.Framework FormalRV.Framework.BaseCom Matrix FormalRV.Arithmetic FormalRV.Arithmetic
open FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.CallFrame FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf superOf outerOf_self)
open FormalRV.QParamSpec.Basis (mix cEval_mix)
open FormalRV.QParamSpec.Hoare.FiniteFamilyWriter (sum_toVec)
open FormalRV.QParamSpec.BasisMixedEventDistance (forgetRest_normalized_mix)
open FormalRV.QParamSpec.BasisForget (mem_restWires restWires_lt)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (c_eval_psd_preserving)
open ResourceProof (gDefs gGadgets)
open HoarePrepCallCells (prepGate amount)
open HoareAddNoCarryCoherent (recs mem_recs addNoCarry_superposition XCov_of_avoids)
open HoareAddNoCarryLabels (addAct final_read final_target_sum final_carry final_rest)
open ConstAdders (addNoCarryComAt)

/-! ## §1 The rows -/

def baseE : SExpr := .var "base"
def railEnd : SExpr := .add baseE (.mul (.lit 3) (.var "W"))
def flagAt : SExpr := .add baseE (.var "flag")
def recStart : SExpr := .var "cb"
def recEnd : SExpr := .add (.var "cb") (.sub (.var "W") (.lit 1))

/-- rail `r` of the placed register, `|·⟩_q[base+r, base+3*W+r : 3)` -/
def rail (r : Nat) : Band :=
  .strided .q (if r = 0 then baseE else .add baseE (.lit r))
    (if r = 0 then railEnd else .add railEnd (.lit r)) (.lit 3)

def resultExpr (masked : Bool) : SExpr := .mod
  (.add (.var "x") (if masked then .mul (.var "s") (.var "p") else .var "d"))
  (.pow (.lit 2) (.var "W"))

/-- a spectator slice `|z >> lo⟩_q[lo, hi)` -/
def spectW (lo hi : SExpr) : Writer := .ketE ((SExpr.var "z").shr lo) (.range .q lo hi)
def spect0 : Writer := .ketE (.var "z") (.range .q (.lit 0) baseE)
def flagW : Writer := .ketE (.var "s") (.one .q flagAt)

/-- the writers common to both rows, up to the record band (the parser's flat left-nested
tensor: spectator, the three rails, then the slices to the record band) -/
def core (masked : Bool) (d : SExpr) : Writer :=
  if masked then
    (((((spect0.tensor (.ketConst false (rail 0))).tensor (.ketE d (rail 1))).tensor
      (.ketConst false (rail 2))).tensor (spectW railEnd flagAt)).tensor flagW).tensor
      (spectW (.add flagAt (.lit 1)) recStart)
  else
    (((spect0.tensor (.ketConst false (rail 0))).tensor (.ketE d (rail 1))).tensor
      (.ketConst false (rail 2))).tensor (spectW railEnd recStart)

def input (masked : Bool) : Writer :=
  ((core masked (.var "x")).tensor (.ketConst false (.range .q recStart recEnd))).tensor
    (spectW recEnd (.var "dim"))
def output (masked : Bool) : Writer :=
  (core masked (resultExpr masked)).tensor (spectW recEnd (.var "dim"))

def ampIdx (masked : Bool) : SExpr :=
  .add (.var "z") (.mul (.pow (.lit 2) (.var "dim"))
    (if masked then .add (.var "s") (.mul (.lit 2) (.var "x")) else .var "x"))

def family (masked : Bool) (w : Writer) : Ket :=
  .sum "z" (.pow (.lit 2) (.var "dim"))
    (if masked then
      .sum "s" (.lit 2)
        (.sum "x" (.pow (.lit 2) (.var "W")) (.smul (.amp "α" (ampIdx true)) (.w w)))
    else .sum "x" (.pow (.lit 2) (.var "W")) (.smul (.amp "α" (ampIdx false)) (.w w)))

qparmspec_def constRow from "FormalRV/Audit/Gidney2025/Gidney2025.prog" for "addConstNoCarry"
qparmspec_def maskedRow from "FormalRV/Audit/Gidney2025/Gidney2025.prog" for "conditionalAddPNC"

def row (masked : Bool) : SpecBlock := if masked then maskedRow else constRow

theorem source_fields (masked : Bool) :
    (row masked).assumes = some { ket := family masked (input masked) } ∧
    (row masked).ensures = some { ket := family masked (output masked) } := by
  cases masked <;> exact ⟨rfl, rfl⟩

theorem binders_shape (masked : Bool) :
    (row masked).binders = [("base", some (.var "dim")), ("α", none)] := by
  cases masked <;> rfl

theorem outcomes_shape (masked : Bool) : (row masked).outcomes = Outcomes.none := by
  cases masked <;> rfl

/-- the row's geometry at its placement -/
structure LayoutAt (masked : Bool) (dim off W cb flag : Nat) : Prop where
  width : 2 ≤ W
  records_after : off + 3 * W ≤ cb
  records_fit : cb + (W - 1) ≤ dim
  flag_geometry : masked = true → 3 * W ≤ flag ∧ off + flag < cb

/-- the values a context carries; `z`, `s`, `x` are the family's own binders -/
structure Values (c : Ctx) (dim off W cb d flag : Nat) : Prop where
  hdim : c.lookupVar "dim" = (dim : ℂ)
  hW : c.lookupVar "W" = (W : ℂ)
  hcb : c.lookupVar "cb" = (cb : ℂ)
  hd : c.lookupVar "d" = (d : ℂ)
  hp : c.lookupVar "p" = (d : ℂ)
  hflag : c.lookupVar "flag" = (flag : ℂ)
  hbase : c.lookupVar "base" = (off : ℂ)

theorem layout_of_requires (masked : Bool) (F dim off W cb d flag : Nat) (c : Ctx)
    (hv : Values c dim off W cb d flag)
    (hr : SProp'.holds gDefs F c (row masked).requires) :
    LayoutAt masked dim off W cb flag := by
  cases masked
  all_goals
    have hn := le_of_holds _ _ _ _ _ 2 W (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hv.hW) hr.1
    have hs := le_of_holds _ _ _ _ _ (off + 3 * W) cb
      (valN_add _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hv.hbase)
        (valN_mul _ _ _ _ _ 3 W (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hv.hW)))
      (valN_var _ _ _ _ _ hv.hcb) hr.2.1
    have hfit : cb + (W - 1) ≤ dim := le_of_holds _ _ _ _ _ _ _
      (valN_add _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hv.hcb)
        (valN_sub _ _ _ _ _ W 1 (valN_var _ _ _ _ _ hv.hW) (valN_lit _ _ _ _) (by omega)))
      (valN_var _ _ _ _ _ hv.hdim) (by first | exact hr.2.2 | exact hr.2.2.1)
    refine ⟨hn, hs, hfit, ?_⟩
  · intro hm; cases hm
  · intro _
    exact ⟨le_of_holds _ _ _ _ _ (3 * W) flag
        (valN_mul _ _ _ _ _ 3 W (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hv.hW))
        (valN_var _ _ _ _ _ hv.hflag) hr.2.2.2.1,
      lt_of_holds _ _ _ _ _ (off + flag) cb
        (valN_add _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hv.hbase) (valN_var _ _ _ _ _ hv.hflag))
        (valN_var _ _ _ _ _ hv.hcb) hr.2.2.2.2⟩

/-! ## §2 The label algebra of the three gates -/

/-- the family's label before the call: rails `0`/`x`/`0` at the placement, the flag `s`
(masked), clean records, the spectator word everywhere else -/
def labIn (masked : Bool) (off W cb flag z s x : Nat) (q : Nat) : Bool :=
  if off ≤ q ∧ q < off + 3 * W then
    (if (q - off) % 3 = 1 then x.testBit ((q - off) / 3) else false)
  else if masked = true ∧ q = off + flag then s.testBit 0
  else if cb ≤ q ∧ q < cb + (W - 1) then false
  else z.testBit q

/-- … and after: the target rail holds the sum -/
def labOut (masked : Bool) (off W cb flag d z s x : Nat) : Nat → Bool :=
  labIn masked off W cb flag z s ((x + amount masked s d) % 2 ^ W)

/-- the placed preparation gate's basis action -/
def prep (masked : Bool) (off W d flag : Nat) : (Nat → Bool) → Nat → Bool :=
  Gate.applyNat (shiftGate off (prepGate masked W d flag))

theorem read_idx_eq (j : Nat) : read_idx j = 3 * j := rfl

theorem prepGate_wt (masked : Bool) (dim off W cb flag d : Nat)
    (h : LayoutAt masked dim off W cb flag) :
    Gate.WellTyped dim (shiftGate off (prepGate masked W d flag)) := by
  have := h.width; have := h.records_after; have := h.records_fit
  cases masked with
  | false =>
    exact Gate.WellTyped.mono (shiftGate_wellTyped off (3 * W) _
      (prepareConstRead_wt_at (3 * W) W d (by omega) le_rfl)) (by omega)
  | true =>
    obtain ⟨hf, hfc⟩ := h.flag_geometry rfl
    exact Gate.WellTyped.mono (shiftGate_wellTyped off (flag + 1) _
      (prepareMaskedConstRead_wt_at (flag + 1) W d flag (by omega) (by omega) (by omega)
        (fun j hj ↦ by rw [read_idx_eq]; omega))) (by omega)

/-- the preparation writes the read rail only, from the flag and the constant -/
theorem prep_apply (masked : Bool) (off W d flag : Nat) (hf : masked = true → 3 * W ≤ flag)
    (f : Nat → Bool) (q : Nat) :
    prep masked off W d flag f q =
      if off ≤ q ∧ q < off + 3 * W ∧ (q - off) % 3 = 0 then
        xor (f q) ((!masked || f (off + flag)) && d.testBit ((q - off) / 3))
      else f q := by
  unfold prep
  rw [applyNat_shiftGate]
  by_cases hq : off ≤ q
  · rw [if_pos hq]
    set k := (q - off) / 3 with hk
    by_cases hr : q < off + 3 * W ∧ (q - off) % 3 = 0
    · rw [if_pos ⟨hq, hr⟩]
      have hq3 : q - off = 3 * k := by omega
      have hkW : k < W := by omega
      rw [hq3]
      cases masked with
      | false =>
        have h := prepareConstRead_at_read_idx W d (fun j ↦ f (j + off)) k hkW
        rw [read_idx_eq] at h
        rw [prepGate, if_neg (by decide), h]
        simp only [show 3 * k + off = q by omega, Bool.not_false, Bool.true_or, Bool.true_and]
      | true =>
        have h := prepareMaskedConstRead_at_read_idx W d flag (fun j ↦ f (j + off)) k hkW
          (fun i hi ↦ by rw [read_idx_eq]; have := hf rfl; omega)
        rw [read_idx_eq] at h
        rw [prepGate, if_pos rfl, h]
        simp only [show 3 * k + off = q by omega, Nat.add_comm flag off, Bool.not_true,
          Bool.false_or]
    · rw [if_neg (fun h ↦ hr ⟨h.2.1, h.2.2⟩)]
      cases masked with
      | false =>
        rw [prepGate, if_neg (by decide), prepareConstRead_preserves_outside W d _ _
          (fun i hi ↦ by rw [read_idx_eq]; omega)]
        simp only [show q - off + off = q by omega]
      | true =>
        rw [prepGate, if_pos rfl, prepareMaskedConstRead_preserves_outside W d flag _ _
          (fun i hi ↦ by rw [read_idx_eq]; omega)]
        simp only [show q - off + off = q by omega]
  · rw [if_neg hq, if_neg (fun h ↦ hq h.1)]

/-- the read rail after the first preparation holds the amount; nothing else moves -/
theorem prep_labIn (masked : Bool) (dim off W cb flag d z s x : Nat)
    (h : LayoutAt masked dim off W cb flag) (hs : s < 2) (q : Nat) :
    prep masked off W d flag (labIn masked off W cb flag z s x) q =
      if off ≤ q ∧ q < off + 3 * W ∧ (q - off) % 3 = 0 then
        (amount masked s d).testBit ((q - off) / 3)
      else labIn masked off W cb flag z s x q := by
  have hw := h.width; have := h.records_after; have := h.records_fit
  rw [prep_apply masked off W d flag (fun hm ↦ (h.flag_geometry hm).1)]
  split_ifs with hc
  · have hread : labIn masked off W cb flag z s x q = false := by
      unfold labIn; rw [if_pos ⟨hc.1, hc.2.1⟩, if_neg (by omega)]
    rw [hread, Bool.false_xor]
    cases masked with
    | false => simp [amount]
    | true =>
      obtain ⟨hf, hfc⟩ := h.flag_geometry rfl
      have hflag : labIn true off W cb flag z s x (off + flag) = s.testBit 0 := by
        unfold labIn
        rw [if_neg (by omega), if_pos ⟨rfl, rfl⟩]
      rw [hflag]
      simp only [Bool.not_true, Bool.false_or, amount]
      rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl <;> simp
  · rfl

/-- the three gates on the family's label: the target rail ends with the sum, everything else
comes back — the preparation's own read rail included -/
theorem channel_label (masked : Bool) (dim off W cb flag d z s x : Nat)
    (h : LayoutAt masked dim off W cb flag) (hs : s < 2) :
    prep masked off W d flag (addAct off (W - 2)
      (prep masked off W d flag (labIn masked off W cb flag z s x))) =
      labOut masked off W cb flag d z s x := by
  have hw := h.width; have hra := h.records_after; have hrf := h.records_fit
  have hfg := h.flag_geometry
  set g1 := prep masked off W d flag (labIn masked off W cb flag z s x) with hg1
  have hg1q : ∀ q, g1 q =
      if off ≤ q ∧ q < off + 3 * W ∧ (q - off) % 3 = 0 then
        (amount masked s d).testBit ((q - off) / 3)
      else labIn masked off W cb flag z s x q :=
    prep_labIn masked dim off W cb flag d z s x h hs
  have hclean : ∀ j, j ≤ W - 2 + 1 → g1 (off + 3 * j + 2) = false := by
    intro j hj
    rw [hg1q, if_neg (by omega)]
    unfold labIn; rw [if_pos (by omega), if_neg (by omega)]
  have hread : ∀ j, j ≤ W - 2 + 1 → g1 (off + 3 * j) = (amount masked s d).testBit j := by
    intro j hj
    rw [hg1q, if_pos ⟨by omega, by omega, by omega⟩, show (off + 3 * j - off) / 3 = j by omega]
  have htarget : ∀ j, j ≤ W - 2 + 1 → g1 (off + 3 * j + 1) = x.testBit j := by
    intro j hj
    rw [hg1q, if_neg (by omega)]
    unfold labIn
    rw [if_pos (by omega), if_pos (by omega), show (off + 3 * j + 1 - off) / 3 = j by omega]
  set g2 := addAct off (W - 2) g1 with hg2
  have hflagIn : masked = true → labIn masked off W cb flag z s x (off + flag) = s.testBit 0 := by
    intro hm; subst hm
    obtain ⟨hf, hfc⟩ := hfg rfl
    unfold labIn; rw [if_neg (by omega), if_pos ⟨rfl, rfl⟩]
  have hflag2 : masked = true → g2 (off + flag) = s.testBit 0 := by
    intro hm
    obtain ⟨hf, hfc⟩ := hfg hm
    rw [hg2, final_rest off (W - 2) g1 hclean _ (fun j hj ↦ by omega), hg1q, if_neg (by omega),
      hflagIn hm]
  funext q
  rw [prep_apply masked off W d flag (fun hm ↦ (hfg hm).1)]
  unfold labOut
  split_ifs with hc
  · -- a read wire: the amount cancels
    obtain ⟨j, hj, rfl⟩ : ∃ j, j ≤ W - 2 + 1 ∧ q = off + 3 * j :=
      ⟨(q - off) / 3, by omega, by omega⟩
    rw [hg2, final_read off (W - 2) g1 hclean j hj, hread j hj,
      show (off + 3 * j - off) / 3 = j by omega]
    have hamt : ((!masked || g2 (off + flag)) && d.testBit j) = (amount masked s d).testBit j := by
      cases masked with
      | false => simp [amount]
      | true =>
        rw [hflag2 rfl]
        simp only [Bool.not_true, Bool.false_or, amount]
        rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl <;> simp
    rw [hamt, Bool.xor_self]
    unfold labIn; rw [if_pos ⟨by omega, by omega⟩, if_neg (by omega)]
  · rcases (show q < off ∨ (off ≤ q ∧ q < off + 3 * W ∧ (q - off) % 3 = 1) ∨
        (off ≤ q ∧ q < off + 3 * W ∧ (q - off) % 3 = 2) ∨ off + 3 * W ≤ q by omega) with
      hq | hq | hq | hq
    · -- below the placement: nothing moves
      rw [hg2, final_rest off (W - 2) g1 hclean q (fun j hj ↦ by omega), hg1q, if_neg (by omega)]
      unfold labIn
      simp only [if_neg (show ¬ (off ≤ q ∧ q < off + 3 * W) by omega)]
    · -- the target rail: the sum
      obtain ⟨j, hj, rfl⟩ : ∃ j, j ≤ W - 2 + 1 ∧ q = off + 3 * j + 1 :=
        ⟨(q - off) / 3, by omega, by omega⟩
      rw [hg2, final_target_sum off (W - 2) g1 hclean (amount masked s d) x hread htarget j hj]
      unfold labIn
      rw [if_pos (by omega), if_pos (by omega), show (off + 3 * j + 1 - off) / 3 = j by omega,
        Nat.testBit_mod_two_pow, Nat.add_comm x]
      simp [show j < W by omega]
    · -- the carry rail: released
      obtain ⟨j, hj, rfl⟩ : ∃ j, j ≤ W - 2 + 1 ∧ q = off + 3 * j + 2 :=
        ⟨(q - off) / 3, by omega, by omega⟩
      rw [hg2, final_carry off (W - 2) g1 hclean j hj]
      unfold labIn
      rw [if_pos (by omega), if_neg (by omega)]
    · -- above the rails: nothing moves
      rw [hg2, final_rest off (W - 2) g1 hclean q (fun j hj ↦ by omega), hg1q, if_neg (by omega)]
      unfold labIn
      simp only [if_neg (show ¬ (off ≤ q ∧ q < off + 3 * W) by omega)]

/-! ## §3 The channel -/

/-- the placed body: prepare, the measured adder, unprepare (`g_*_lowerAt`) -/
noncomputable def commandAt (masked : Bool) (dim off W cb d flag : Nat) : BaseCom dim :=
  Com.useq (gateCom dim (shiftGate off (prepGate masked W d flag)))
    (Com.useq (addNoCarryComAt dim off W cb)
      (gateCom dim (shiftGate off (prepGate masked W d flag))))

theorem superOf_congr {ι : Type} (dim : Nat) (S : Finset ι) (α : ι → ℂ)
    (F G : ι → Nat → Bool) (h : ∀ i ∈ S, F i = G i) : superOf dim S α F = superOf dim S α G := by
  unfold superOf
  refine Finset.sum_congr rfl (fun x hx ↦ Finset.sum_congr rfl (fun y hy ↦ ?_))
  rw [h x hx, h y hy]

theorem superOf_map {ι : Type} (dim : Nat) (S : Finset ι) (α : ι → ℂ) (F : ι → Nat → Bool)
    (C : BaseCom dim) (π : (Nat → Bool) → Nat → Bool)
    (h : ∀ x ∈ S, ∀ y ∈ S,
      c_eval C (outerOf dim (F x) (F y)) = outerOf dim (π (F x)) (π (F y))) :
    c_eval C (superOf dim S α F) = superOf dim S α (fun x ↦ π (F x)) := by
  unfold superOf
  rw [c_eval_finset_sum]
  refine Finset.sum_congr rfl (fun x hx ↦ ?_)
  rw [c_eval_finset_sum]
  refine Finset.sum_congr rfl (fun y hy ↦ ?_)
  rw [c_eval_smul, h x hx y hy]

theorem gIn_shift_const (off W d : Nat) (P : Nat → Prop)
    (hread : ∀ j, j < W → P (off + 3 * j)) :
    gIn P (shiftGate off (prepareConstRead W d)) := by
  induction W with
  | zero => trivial
  | succ k ih =>
    show gIn P (Gate.seq (shiftGate off (prepareConstRead k d))
      (shiftGate off (if d.testBit k then Gate.X (read_idx k) else Gate.I)))
    refine ⟨ih (fun j hj ↦ hread j (by omega)), ?_⟩
    by_cases hb : d.testBit k = true
    · rw [if_pos hb]
      show P (read_idx k + off)
      rw [read_idx_eq, Nat.add_comm]
      exact hread k (by omega)
    · rw [if_neg hb]; trivial

theorem gIn_shift_masked (off W d flag : Nat) (P : Nat → Prop)
    (hread : ∀ j, j < W → P (off + 3 * j)) (hflag : P (off + flag)) :
    gIn P (shiftGate off (prepareMaskedConstRead W d flag)) := by
  induction W with
  | zero => trivial
  | succ k ih =>
    show gIn P (Gate.seq (shiftGate off (prepareMaskedConstRead k d flag))
      (shiftGate off (if d.testBit k then Gate.CX flag (read_idx k) else Gate.I)))
    refine ⟨ih (fun j hj ↦ hread j (by omega)), ?_⟩
    by_cases hb : d.testBit k = true
    · rw [if_pos hb]
      show P (flag + off) ∧ P (read_idx k + off)
      rw [read_idx_eq, Nat.add_comm flag, Nat.add_comm (3 * k)]
      exact ⟨hflag, hread k (by omega)⟩
    · rw [if_neg hb]; trivial

/-- the preparations avoid the record band -/
theorem prep_avoids_records (masked : Bool) (dim off W cb flag d : Nat)
    (h : LayoutAt masked dim off W cb flag) (w : Nat) (hw : w ∈ recs cb (W - 1)) :
    ComAvoids w (gateCom dim (shiftGate off (prepGate masked W d flag))) := by
  have := h.records_after
  obtain ⟨k, hk, rfl⟩ := (mem_recs cb (W - 1) w).mp hw
  apply ComAvoids.gateCom
  cases masked with
  | false => exact gIn_shift_const off W d _ (fun j hj ↦ by omega)
  | true =>
    obtain ⟨hf, hfc⟩ := h.flag_geometry rfl
    exact gIn_shift_masked off W d flag _ (fun j hj ↦ by omega) (by omega)

/-- the placed body on the family: the output labels with the record band mixed -/
theorem channel {ι : Type} (masked : Bool) (dim off W cb d flag : Nat)
    (h : LayoutAt masked dim off W cb flag) (S : Finset ι) (α : ι → ℂ) (z s x : ι → Nat)
    (hs : ∀ i ∈ S, s i < 2) :
    c_eval (commandAt masked dim off W cb d flag)
        (superOf dim S α (fun i ↦ labIn masked off W cb flag (z i) (s i) (x i))) =
      (1 / 2 : ℂ) ^ (W - 1) • mix dim (recs cb (W - 1))
        (superOf dim S α (fun i ↦ labOut masked off W cb flag d (z i) (s i) (x i))) := by
  have hw := h.width; have hra := h.records_after; have hrf := h.records_fit
  have hwt := prepGate_wt masked dim off W cb flag d h
  have hpair := IsPairChannel.gateCom dim _ hwt
  obtain ⟨J, hJ⟩ : ∃ J, W = J + 2 := ⟨W - 2, by omega⟩
  show c_eval (gateCom dim _) (c_eval (addNoCarryComAt dim off W cb)
    (c_eval (gateCom dim _) _)) = _
  rw [superOf_map dim S α _ _ (prep masked off W d flag) (fun i _ j _ ↦ hpair _ _)]
  have hadd := addNoCarry_superposition dim off J cb (by omega) (by omega) S α
    (fun i ↦ prep masked off W d flag (labIn masked off W cb flag (z i) (s i) (x i)))
    (fun i hi j hj ↦ by
      dsimp only
      rw [prep_labIn masked dim off W cb flag d _ _ _ h (hs i hi), if_neg (by omega)]
      unfold labIn; rw [if_pos (by omega), if_neg (by omega)])
    (fun i hi k hk ↦ by
      dsimp only
      rw [prep_labIn masked dim off W cb flag d _ _ _ h (hs i hi), if_neg (by omega)]
      unfold labIn
      rw [if_neg (by omega), if_neg (fun hm ↦ by have := (h.flag_geometry hm.1).2; omega),
        if_pos (by omega)])
  rw [show J + 2 = W by omega, show J + 1 = W - 1 by omega, show J = W - 2 by omega] at hadd
  rw [hadd, c_eval_smul, cEval_mix dim _ _ _ _
    (fun w hw ↦ XCov_of_avoids (prep_avoids_records masked dim off W cb flag d h w hw))
    (superOf_map dim S α _ _ (prep masked off W d flag) (fun i _ j _ ↦ hpair _ _))]
  rw [superOf_congr dim S α _ _
    (fun i hi ↦ channel_label masked dim off W cb flag d (z i) (s i) (x i) h (hs i hi))]

/-! ## §4 The family as a density -/

abbrev Index := Nat × Nat × Nat

/-- the family's index set: the spectator word, the flag (masked) and the operand -/
def indices (masked : Bool) (dim W : Nat) : Finset Index :=
  (Finset.range (2 ^ dim)).product
    ((if masked then Finset.range 2 else {0}).product (Finset.range (2 ^ W)))

def encode (masked : Bool) (dim : Nat) (p : Index) : Nat :=
  p.1 + 2 ^ dim * (if masked then p.2.1 + 2 * p.2.2 else p.2.2)

def amplitude (masked : Bool) (c : Ctx) (dim : Nat) (p : Index) : ℂ :=
  c.lookupAmp "α" (encode masked dim p)

/-- the member context: the binders the family opens, in its own order -/
def contextI (masked : Bool) (c : Ctx) (p : Index) : Ctx :=
  if masked then ((c.withVar "z" (p.1 : ℂ)).withVar "s" (p.2.1 : ℂ)).withVar "x" (p.2.2 : ℂ)
  else (c.withVar "z" (p.1 : ℂ)).withVar "x" (p.2.2 : ℂ)

theorem mem_indices (masked : Bool) (dim W : Nat) (p : Index) :
    p ∈ indices masked dim W ↔
      p.1 < 2 ^ dim ∧ (if masked then p.2.1 < 2 else p.2.1 = 0) ∧ p.2.2 < 2 ^ W := by
  cases masked <;> simp only [indices, Bool.false_eq_true, if_false, if_true,
    Finset.product_eq_sprod, Finset.mem_product, Finset.mem_range, Finset.mem_singleton]

theorem values_withVar (c : Ctx) (dim off W cb d flag : Nat) (hv : Values c dim off W cb d flag)
    (s : String) (h : s ≠ "dim" ∧ s ≠ "W" ∧ s ≠ "cb" ∧ s ≠ "d" ∧ s ≠ "p" ∧ s ≠ "flag" ∧
      s ≠ "base") (a : ℂ) : Values (c.withVar s a) dim off W cb d flag := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨by simpa [Ctx.withVar, Ctx.lookupVar, h1, Ne.symm h1] using hv.hdim,
    by simpa [Ctx.withVar, Ctx.lookupVar, h2, Ne.symm h2] using hv.hW,
    by simpa [Ctx.withVar, Ctx.lookupVar, h3, Ne.symm h3] using hv.hcb,
    by simpa [Ctx.withVar, Ctx.lookupVar, h4, Ne.symm h4] using hv.hd,
    by simpa [Ctx.withVar, Ctx.lookupVar, h5, Ne.symm h5] using hv.hp,
    by simpa [Ctx.withVar, Ctx.lookupVar, h6, Ne.symm h6] using hv.hflag,
    by simpa [Ctx.withVar, Ctx.lookupVar, h7, Ne.symm h7] using hv.hbase⟩

theorem contextI_values (masked : Bool) (c : Ctx) (dim off W cb d flag : Nat)
    (hv : Values c dim off W cb d flag) (p : Index) :
    Values (contextI masked c p) dim off W cb d flag := by
  cases masked <;> simp only [contextI, Bool.false_eq_true, if_false, if_true]
  · exact values_withVar _ _ _ _ _ _ _ (values_withVar _ _ _ _ _ _ _ hv "z" (by decide) _) "x"
      (by decide) _
  · exact values_withVar _ _ _ _ _ _ _ (values_withVar _ _ _ _ _ _ _
      (values_withVar _ _ _ _ _ _ _ hv "z" (by decide) _) "s" (by decide) _) "x" (by decide) _

theorem contextI_z (masked : Bool) (c : Ctx) (p : Index) :
    (contextI masked c p).lookupVar "z" = (p.1 : ℂ) := by
  cases masked <;> simp [contextI, Ctx.withVar, Ctx.lookupVar]

theorem contextI_x (masked : Bool) (c : Ctx) (p : Index) :
    (contextI masked c p).lookupVar "x" = (p.2.2 : ℂ) := by
  cases masked <;> simp [contextI, Ctx.withVar, Ctx.lookupVar]

theorem contextI_s (c : Ctx) (p : Index) :
    (contextI true c p).lookupVar "s" = (p.2.1 : ℂ) := by
  simp [contextI, Ctx.withVar, Ctx.lookupVar]

theorem family_vector (masked : Bool) (F : Nat) (c : Ctx) (dim off W cb d flag : Nat)
    (hv : Values c dim off W cb d flag) (w : Writer) (hw : isBasisWriter w = true) :
    Ket.toVec gDefs F c dim (family masked w) =
      ∑ p ∈ indices masked dim W, amplitude masked c dim p •
        f_to_vec dim (basisOf gDefs F (contextI masked c p) w (fun _ ↦ false)) := by
  cases masked with
  | false =>
    simp only [family, Bool.false_eq_true, if_false]
    rw [sum_toVec _ _ _ _ _ _ _ _
      (valN_pow _ _ _ _ _ 2 dim (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hv.hdim))]
    simp only [indices, Bool.false_eq_true, if_false, Finset.product_eq_sprod,
      Finset.sum_product, Finset.sum_singleton]
    apply Finset.sum_congr rfl
    intro z _
    have hW : (c.withVar "z" (z : ℂ)).lookupVar "W" = (W : ℂ) := by
      simpa [Ctx.withVar, Ctx.lookupVar] using hv.hW
    rw [sum_toVec _ _ _ _ _ _ _ _
      (valN_pow _ _ _ _ _ 2 W (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hW))]
    apply Finset.sum_congr rfl
    intro x _
    rw [toVec_smul, toVec_of_isBasis _ _ _ _ _ hw]
    have hindex : SExpr.evalF gDefs F ((c.withVar "z" (z : ℂ)).withVar "x" (x : ℂ))
        (ampIdx false) = (encode false dim (z, 0, x) : ℂ) := by
      apply valN_add
      · exact valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar])
      · apply valN_mul
        · exact valN_pow _ _ _ _ _ 2 dim (valN_lit _ _ _ _)
            (valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar] using hv.hdim))
        · exact valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar])
    change SExpr.evalF gDefs F _ (.amp "α" (ampIdx false)) • _ = _
    rw [SExpr.evalF, hindex, toN_natCast]
    rfl
  | true =>
    simp only [family, if_true]
    rw [sum_toVec _ _ _ _ _ _ _ _
      (valN_pow _ _ _ _ _ 2 dim (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hv.hdim))]
    simp only [indices, if_true, Finset.product_eq_sprod, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro z _
    rw [sum_toVec _ _ _ _ _ _ _ _ (valN_lit _ _ _ 2)]
    apply Finset.sum_congr rfl
    intro s _
    have hW : ((c.withVar "z" (z : ℂ)).withVar "s" (s : ℂ)).lookupVar "W" = (W : ℂ) := by
      simpa [Ctx.withVar, Ctx.lookupVar] using hv.hW
    rw [sum_toVec _ _ _ _ _ _ _ _
      (valN_pow _ _ _ _ _ 2 W (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hW))]
    apply Finset.sum_congr rfl
    intro x _
    rw [toVec_smul, toVec_of_isBasis _ _ _ _ _ hw]
    have hindex : SExpr.evalF gDefs F
        (((c.withVar "z" (z : ℂ)).withVar "s" (s : ℂ)).withVar "x" (x : ℂ)) (ampIdx true) =
        (encode true dim (z, s, x) : ℂ) := by
      apply valN_add
      · exact valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar])
      · apply valN_mul
        · exact valN_pow _ _ _ _ _ 2 dim (valN_lit _ _ _ _)
            (valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar] using hv.hdim))
        · apply valN_add
          · exact valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar])
          · exact valN_mul _ _ _ _ _ _ _ (valN_lit _ _ _ _)
              (valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar]))
    change SExpr.evalF gDefs F _ (.amp "α" (ampIdx true)) • _ = _
    rw [SExpr.evalF, hindex, toN_natCast]
    rfl

theorem family_density (masked : Bool) (F : Nat) (c : Ctx) (dim off W cb d flag : Nat)
    (hv : Values c dim off W cb d flag) (w : Writer) (hw : isBasisWriter w = true) :
    PreparedState gDefs F c dim { ket := family masked w } =
      superOf dim (indices masked dim W) (amplitude masked c dim)
        (fun p ↦ basisOf gDefs F (contextI masked c p) w (fun _ ↦ false)) := by
  change Ket.toVec _ _ _ _ _ * (Ket.toVec _ _ _ _ _)ᴴ = _
  rw [family_vector masked F c dim off W cb d flag hv w hw]
  exact (superOf_eq_ket _ _ _ _).symm

/-! ### the writers' wires -/

theorem rail_wires (F : Nat) (c : Ctx) (dim off W cb d flag : Nat)
    (hv : Values c dim off W cb d flag) (r : Nat) :
    Band.wires gDefs F c (rail r) = strideWires (off + r) 3 W := by
  have hlo : SExpr.evalF gDefs F c (if r = 0 then baseE else .add baseE (.lit r)) =
      ((off + r : Nat) : ℂ) := by
    by_cases hr : r = 0
    · subst hr; simpa using valN_var gDefs F c "base" off hv.hbase
    · rw [if_neg hr]; exact valN_add _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hv.hbase) (valN_lit _ _ _ _)
  have hhi : SExpr.evalF gDefs F c (if r = 0 then railEnd else .add railEnd (.lit r)) =
      ((off + 3 * W + r : Nat) : ℂ) := by
    have he : SExpr.evalF gDefs F c railEnd = ((off + 3 * W : Nat) : ℂ) :=
      valN_add _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hv.hbase)
        (valN_mul _ _ _ _ _ 3 W (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hv.hW))
    by_cases hr : r = 0
    · subst hr; simpa using he
    · rw [if_neg hr]; exact valN_add _ _ _ _ _ _ _ he (valN_lit _ _ _ _)
  rw [rail, wires_strided_q _ _ _ _ _ _ (off + r) (off + 3 * W + r) 3 hlo hhi
    (valN_lit _ _ _ _) (by decide), show off + 3 * W + r - (off + r) + 3 - 1 = 3 * W + 3 - 1 by
      omega, stride_cells W 3 (by decide)]

theorem ends_value (F : Nat) (c : Ctx) (dim off W cb d flag : Nat)
    (hv : Values c dim off W cb d flag) (hW : 1 ≤ W) :
    SExpr.evalF gDefs F c baseE = (off : ℂ) ∧
    SExpr.evalF gDefs F c railEnd = ((off + 3 * W : Nat) : ℂ) ∧
    SExpr.evalF gDefs F c flagAt = ((off + flag : Nat) : ℂ) ∧
    SExpr.evalF gDefs F c (.add flagAt (.lit 1)) = ((off + flag + 1 : Nat) : ℂ) ∧
    SExpr.evalF gDefs F c recStart = (cb : ℂ) ∧
    SExpr.evalF gDefs F c recEnd = ((cb + (W - 1) : Nat) : ℂ) := by
  have hb := valN_var gDefs F c "base" off hv.hbase
  refine ⟨hb, valN_add _ _ _ _ _ _ _ hb
      (valN_mul _ _ _ _ _ 3 W (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hv.hW)),
    valN_add _ _ _ _ _ _ _ hb (valN_var _ _ _ _ _ hv.hflag), ?_, valN_var _ _ _ _ _ hv.hcb,
    valN_add _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hv.hcb)
      (valN_sub _ _ _ _ _ W 1 (valN_var _ _ _ _ _ hv.hW) (valN_lit _ _ _ _) ?_)⟩
  · exact valN_add _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ hb (valN_var _ _ _ _ _ hv.hflag))
      (valN_lit _ _ _ _)
  · exact hW

/-- the input writer's wires, in tensor order -/
def inputList (masked : Bool) (dim off W cb flag : Nat) : List Nat :=
  ((((strideWires 0 1 off ++ strideWires (off + 0) 3 W) ++ strideWires (off + 1) 3 W) ++
    strideWires (off + 2) 3 W) ++
    (if masked then
      ((strideWires (off + 3 * W) 1 (off + flag - (off + 3 * W)) ++ [off + flag]) ++
        strideWires (off + flag + 1) 1 (cb - (off + flag + 1)))
    else strideWires (off + 3 * W) 1 (cb - (off + 3 * W))) ++
    strideWires cb 1 (cb + (W - 1) - cb)) ++
    strideWires (cb + (W - 1)) 1 (dim - (cb + (W - 1)))

/-- the output writer's wires: the same without the record band -/
def outputList (masked : Bool) (dim off W cb flag : Nat) : List Nat :=
  (((strideWires 0 1 off ++ strideWires (off + 0) 3 W) ++ strideWires (off + 1) 3 W) ++
    strideWires (off + 2) 3 W) ++
    (if masked then
      ((strideWires (off + 3 * W) 1 (off + flag - (off + 3 * W)) ++ [off + flag]) ++
        strideWires (off + flag + 1) 1 (cb - (off + flag + 1)))
    else strideWires (off + 3 * W) 1 (cb - (off + 3 * W))) ++
    strideWires (cb + (W - 1)) 1 (dim - (cb + (W - 1)))

theorem core_wires (masked : Bool) (F : Nat) (c : Ctx) (dim off W cb d flag : Nat)
    (hv : Values c dim off W cb d flag) (hW : 1 ≤ W) (e : SExpr) :
    Writer.wires gDefs F c (core masked e) =
      (((strideWires 0 1 off ++ strideWires (off + 0) 3 W) ++ strideWires (off + 1) 3 W) ++
        strideWires (off + 2) 3 W) ++
      (if masked then
        ((strideWires (off + 3 * W) 1 (off + flag - (off + 3 * W)) ++ [off + flag]) ++
          strideWires (off + flag + 1) 1 (cb - (off + flag + 1)))
      else strideWires (off + 3 * W) 1 (cb - (off + 3 * W))) := by
  obtain ⟨hb, he, hf, hf1, hc, _⟩ := ends_value F c dim off W cb d flag hv hW
  have s0 := wires_range_q gDefs F c (.lit 0) baseE 0 off (valN_lit _ _ _ _) hb
  have s1 := wires_range_q gDefs F c railEnd recStart (off + 3 * W) cb he hc
  have s1m := wires_range_q gDefs F c railEnd flagAt (off + 3 * W) (off + flag) he hf
  have s2m := wires_range_q gDefs F c (.add flagAt (.lit 1)) recStart (off + flag + 1) cb hf1 hc
  have hfl := wires_one_q gDefs F c flagAt (off + flag) hf
  cases masked <;> simp only [core, Bool.false_eq_true, if_false, if_true, spect0, spectW,
    flagW, Writer.wires, rail_wires F c dim off W cb d flag hv, s0, s1, s1m, s2m, hfl,
    Nat.sub_zero, List.append_assoc]

theorem input_wires (masked : Bool) (F : Nat) (c : Ctx) (dim off W cb d flag : Nat)
    (hv : Values c dim off W cb d flag) (hW : 1 ≤ W) :
    Writer.wires gDefs F c (input masked) = inputList masked dim off W cb flag := by
  obtain ⟨_, _, _, _, hc, hce⟩ := ends_value F c dim off W cb d flag hv hW
  have sr := wires_range_q gDefs F c recStart recEnd cb (cb + (W - 1)) hc hce
  have st := wires_range_q gDefs F c recEnd (.var "dim") (cb + (W - 1)) dim hce
    (valN_var _ _ _ _ _ hv.hdim)
  simp only [input, spectW, Writer.wires, core_wires masked F c dim off W cb d flag hv hW, sr, st,
    inputList, List.append_assoc]

theorem output_wires (masked : Bool) (F : Nat) (c : Ctx) (dim off W cb d flag : Nat)
    (hv : Values c dim off W cb d flag) (hW : 1 ≤ W) :
    Writer.wires gDefs F c (output masked) = outputList masked dim off W cb flag := by
  obtain ⟨_, _, _, _, _, hce⟩ := ends_value F c dim off W cb d flag hv hW
  have st := wires_range_q gDefs F c recEnd (.var "dim") (cb + (W - 1)) dim hce
    (valN_var _ _ _ _ _ hv.hdim)
  simp only [output, spectW, Writer.wires, core_wires masked F c dim off W cb d flag hv hW, st,
    outputList, List.append_assoc]

theorem mem_strideWires (a st n q : Nat) :
    q ∈ strideWires a st n ↔ ∃ j, j < n ∧ q = a + st * j := by
  simp only [strideWires, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩

theorem mem_stride1 (a n q : Nat) : q ∈ strideWires a 1 n ↔ a ≤ q ∧ q < a + n := by
  rw [mem_strideWires]
  constructor
  · rintro ⟨j, hj, rfl⟩; omega
  · intro h; exact ⟨q - a, by omega, by omega⟩

theorem mem_stride3 (a n q : Nat) :
    q ∈ strideWires a 3 n ↔ a ≤ q ∧ q < a + 3 * n ∧ (q - a) % 3 = 0 := by
  rw [mem_strideWires]
  constructor
  · rintro ⟨j, hj, rfl⟩; omega
  · intro h; exact ⟨(q - a) / 3, by omega, by omega⟩

/-- the `assumes` names every wire -/
theorem input_covers (masked : Bool) (dim off W cb flag : Nat)
    (h : LayoutAt masked dim off W cb flag) (q : Nat) (hq : q < dim) :
    q ∈ inputList masked dim off W cb flag := by
  have := h.width; have := h.records_after; have := h.records_fit; have := h.flag_geometry
  cases masked <;> simp only [inputList, Bool.false_eq_true, if_false, if_true,
    List.mem_append, mem_stride1, mem_stride3, List.mem_singleton]
  · omega
  · have := h.flag_geometry rfl; omega

/-- the `ensures` names every wire but the record band … -/
theorem output_covers (masked : Bool) (dim off W cb flag : Nat)
    (h : LayoutAt masked dim off W cb flag) (q : Nat) (hq : q < dim)
    (hrec : ¬ (cb ≤ q ∧ q < cb + (W - 1))) : q ∈ outputList masked dim off W cb flag := by
  have := h.width; have := h.records_after; have := h.records_fit
  cases masked <;> simp only [outputList, Bool.false_eq_true, if_false, if_true,
    List.mem_append, mem_stride1, mem_stride3, List.mem_singleton]
  · omega
  · have := h.flag_geometry rfl; omega

/-- … and no record wire -/
theorem output_no_record (masked : Bool) (dim off W cb flag : Nat)
    (h : LayoutAt masked dim off W cb flag) (q : Nat)
    (hq : q ∈ outputList masked dim off W cb flag) : ¬ (cb ≤ q ∧ q < cb + (W - 1)) := by
  have := h.width; have := h.records_after; have := h.records_fit
  cases masked <;> simp only [outputList, Bool.false_eq_true, if_false, if_true,
    List.mem_append, mem_stride1, mem_stride3, List.mem_singleton] at hq
  · omega
  · have := h.flag_geometry rfl; omega

/-! ### the writers, pointwise: every step is an `if` on the wire -/

theorem writeBits_ite1 (a n x : Nat) (f : Nat → Bool) (q : Nat) :
    writeBits (strideWires a 1 n) x f q =
      if a ≤ q ∧ q < a + n then x.testBit (q - a) else f q := by
  split_ifs with h
  · have := writeBits_stride_at a 1 x (by decide) n f (q - a) (by omega)
    rwa [show a + 1 * (q - a) = q by omega] at this
  · exact writeBits_stride_off a 1 x n f q (fun i hi ↦ by omega)

theorem writeBits_ite3 (a n x : Nat) (f : Nat → Bool) (q : Nat) :
    writeBits (strideWires a 3 n) x f q =
      if a ≤ q ∧ q < a + 3 * n ∧ (q - a) % 3 = 0 then x.testBit ((q - a) / 3) else f q := by
  split_ifs with h
  · have := writeBits_stride_at a 3 x (by decide) n f ((q - a) / 3) (by omega)
    rwa [show a + 3 * ((q - a) / 3) = q by omega] at this
  · exact writeBits_stride_off a 3 x n f q (fun i hi ↦ by omega)

theorem writeBits_one_ite (w x : Nat) (f : Nat → Bool) (q : Nat) :
    writeBits [w] x f q = if q = w then x.testBit 0 else f q := by
  simp only [writeBits, List.zipIdx, List.foldl_cons, List.foldl_nil, setAt]
  by_cases hq : q = w <;> simp [hq]

theorem clear_ite1 (a n : Nat) (g : Nat → Bool) (q : Nat) :
    (strideWires a 1 n).foldl (fun g w ↦ setAt g w false) g q =
      if a ≤ q ∧ q < a + n then false else g q := by
  split_ifs with h
  · exact foldl_setAtBit_mem false _ g q
      ((mem_strideWires a 1 n q).mpr ⟨q - a, by omega, by omega⟩)
  · exact foldl_setAtBit_notMem false _ g q (fun hm ↦ by
      obtain ⟨j, hj, rfl⟩ := (mem_strideWires a 1 n _).mp hm; omega)

theorem clear_ite3 (a n : Nat) (g : Nat → Bool) (q : Nat) :
    (strideWires a 3 n).foldl (fun g w ↦ setAt g w false) g q =
      if a ≤ q ∧ q < a + 3 * n ∧ (q - a) % 3 = 0 then false else g q := by
  split_ifs with h
  · exact foldl_setAtBit_mem false _ g q
      ((mem_strideWires a 3 n q).mpr ⟨(q - a) / 3, by omega, by omega⟩)
  · exact foldl_setAtBit_notMem false _ g q (fun hm ↦ by
      obtain ⟨j, hj, rfl⟩ := (mem_strideWires a 3 n _).mp hm; omega)

theorem testBit_div_pow (z l j : Nat) : (z / 2 ^ l).testBit j = z.testBit (l + j) := by
  rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]

/-- the `assumes` writer on a clean background writes the channel's input label -/
theorem input_basis (masked : Bool) (F : Nat) (c : Ctx) (dim off W cb d flag : Nat)
    (hv : Values c dim off W cb d flag) (h : LayoutAt masked dim off W cb flag)
    (z s x : Nat) (hz : c.lookupVar "z" = (z : ℂ)) (hx : c.lookupVar "x" = (x : ℂ))
    (hs : masked = true → c.lookupVar "s" = (s : ℂ)) (hzlt : z < 2 ^ dim) :
    basisOf gDefs F c (input masked) (fun _ ↦ false) = labIn masked off W cb flag z s x := by
  have := h.width; have := h.records_after; have := h.records_fit
  obtain ⟨hb, he, hf, hf1, hc, hce⟩ := ends_value F c dim off W cb d flag hv (by omega)
  have hR0 := rail_wires F c dim off W cb d flag hv 0
  have hR1 := rail_wires F c dim off W cb d flag hv 1
  have hR2 := rail_wires F c dim off W cb d flag hv 2
  have s0 := wires_range_q gDefs F c (.lit 0) baseE 0 off (valN_lit _ _ _ _) hb
  have s1 := wires_range_q gDefs F c railEnd recStart (off + 3 * W) cb he hc
  have s1m := wires_range_q gDefs F c railEnd flagAt (off + 3 * W) (off + flag) he hf
  have s2m := wires_range_q gDefs F c (.add flagAt (.lit 1)) recStart (off + flag + 1) cb hf1 hc
  have hfl := wires_one_q gDefs F c flagAt (off + flag) hf
  have sr := wires_range_q gDefs F c recStart recEnd cb (cb + (W - 1)) hc hce
  have st := wires_range_q gDefs F c recEnd (.var "dim") (cb + (W - 1)) dim hce
    (valN_var _ _ _ _ _ hv.hdim)
  have vz : toN (SExpr.evalF gDefs F c (.var "z")) = z := valN_toN (valN_var _ _ _ _ _ hz)
  have vx : toN (SExpr.evalF gDefs F c (.var "x")) = x := valN_toN (valN_var _ _ _ _ _ hx)
  have vs (lo : SExpr) (l : Nat) (hl : SExpr.evalF gDefs F c lo = (l : ℂ)) :
      toN (SExpr.evalF gDefs F c ((SExpr.var "z").shr lo)) = z / 2 ^ l :=
    valN_toN (valN_shr _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hz) hl)
  have hhigh : ∀ q, dim ≤ q → z.testBit q = false := fun q hq ↦
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hzlt (Nat.pow_le_pow_right (by norm_num) hq))
  funext q
  cases masked
  · simp only [input, core, Bool.false_eq_true, if_false, spect0, spectW, basisOf]
    simp only [hR0, hR1, hR2, s0, s1, sr, st, vz, vx, vs _ _ he, vs _ _ hce]
    simp only [writeBits_ite1, writeBits_ite3, clear_ite1, clear_ite3, testBit_div_pow]
    simp only [labIn, Bool.false_eq_true, false_and, if_false]
    rcases (show q < off ∨ (off ≤ q ∧ q < off + 3 * W ∧ (q - off) % 3 = 0) ∨
        (off ≤ q ∧ q < off + 3 * W ∧ (q - off) % 3 = 1) ∨
        (off ≤ q ∧ q < off + 3 * W ∧ (q - off) % 3 = 2) ∨
        (off + 3 * W ≤ q ∧ q < cb) ∨ (cb ≤ q ∧ q < cb + (W - 1)) ∨
        (cb + (W - 1) ≤ q ∧ q < dim) ∨ dim ≤ q by omega) with
      h | h | h | h | h | h | h | h <;>
    simp (disch := omega) only [if_pos, if_neg] <;>
    first | rfl | (congr 1; omega) | (rw [hhigh q (by omega)])
  · have hg := h.flag_geometry rfl
    have vsv : toN (SExpr.evalF gDefs F c (.var "s")) = s :=
      valN_toN (valN_var _ _ _ _ _ (hs rfl))
    simp only [input, core, if_true, spect0, spectW, flagW, basisOf]
    simp only [hR0, hR1, hR2, s0, s1m, s2m, hfl, sr, st, vz, vx, vsv, vs _ _ he, vs _ _ hf1,
      vs _ _ hce]
    simp only [writeBits_ite1, writeBits_ite3, writeBits_one_ite, clear_ite1, clear_ite3,
      testBit_div_pow]
    simp only [labIn, true_and]
    rcases (show q < off ∨ (off ≤ q ∧ q < off + 3 * W ∧ (q - off) % 3 = 0) ∨
        (off ≤ q ∧ q < off + 3 * W ∧ (q - off) % 3 = 1) ∨
        (off ≤ q ∧ q < off + 3 * W ∧ (q - off) % 3 = 2) ∨
        (off + 3 * W ≤ q ∧ q < off + flag) ∨ q = off + flag ∨
        (off + flag + 1 ≤ q ∧ q < cb) ∨ (cb ≤ q ∧ q < cb + (W - 1)) ∨
        (cb + (W - 1) ≤ q ∧ q < dim) ∨ dim ≤ q by omega) with
      h | h | h | h | h | h | h | h | h | h <;>
    simp (disch := omega) only [if_pos, if_neg] <;>
    first | rfl | (congr 1; omega) | (rw [hhigh q (by omega)])

/-- the source's result at the member context -/
theorem result_value (masked : Bool) (F : Nat) (c : Ctx) (dim off W cb d flag : Nat)
    (hv : Values c dim off W cb d flag) (s x : Nat) (hx : c.lookupVar "x" = (x : ℂ))
    (hs : masked = true → c.lookupVar "s" = (s : ℂ)) :
    SExpr.evalF gDefs F c (resultExpr masked) =
      (((x + amount masked s d) % 2 ^ W : Nat) : ℂ) := by
  cases masked
  · simp only [resultExpr, Bool.false_eq_true, if_false, amount]
    exact valN_mod _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hx)
      (valN_var _ _ _ _ _ hv.hd))
      (valN_pow _ _ _ _ _ 2 W (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hv.hW)) (by positivity)
  · simp only [resultExpr, if_true, amount]
    exact valN_mod _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hx)
      (valN_mul _ _ _ _ _ s d (valN_var _ _ _ _ _ (hs rfl)) (valN_var _ _ _ _ _ hv.hp)))
      (valN_pow _ _ _ _ _ 2 W (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hv.hW)) (by positivity)

/-- the `ensures` writer on a clean background writes the channel's output label -/
theorem output_basis (masked : Bool) (F : Nat) (c : Ctx) (dim off W cb d flag : Nat)
    (hv : Values c dim off W cb d flag) (h : LayoutAt masked dim off W cb flag)
    (z s x : Nat) (hz : c.lookupVar "z" = (z : ℂ)) (hx : c.lookupVar "x" = (x : ℂ))
    (hs : masked = true → c.lookupVar "s" = (s : ℂ)) (hzlt : z < 2 ^ dim) :
    basisOf gDefs F c (output masked) (fun _ ↦ false) =
      labOut masked off W cb flag d z s x := by
  have := h.width; have := h.records_after; have := h.records_fit
  obtain ⟨hb, he, hf, hf1, hc, hce⟩ := ends_value F c dim off W cb d flag hv (by omega)
  have hR0 := rail_wires F c dim off W cb d flag hv 0
  have hR1 := rail_wires F c dim off W cb d flag hv 1
  have hR2 := rail_wires F c dim off W cb d flag hv 2
  have s0 := wires_range_q gDefs F c (.lit 0) baseE 0 off (valN_lit _ _ _ _) hb
  have s1 := wires_range_q gDefs F c railEnd recStart (off + 3 * W) cb he hc
  have s1m := wires_range_q gDefs F c railEnd flagAt (off + 3 * W) (off + flag) he hf
  have s2m := wires_range_q gDefs F c (.add flagAt (.lit 1)) recStart (off + flag + 1) cb hf1 hc
  have hfl := wires_one_q gDefs F c flagAt (off + flag) hf
  have st := wires_range_q gDefs F c recEnd (.var "dim") (cb + (W - 1)) dim hce
    (valN_var _ _ _ _ _ hv.hdim)
  have vz : toN (SExpr.evalF gDefs F c (.var "z")) = z := valN_toN (valN_var _ _ _ _ _ hz)
  have vr : toN (SExpr.evalF gDefs F c (resultExpr masked)) = (x + amount masked s d) % 2 ^ W :=
    valN_toN (result_value masked F c dim off W cb d flag hv s x hx hs)
  have vs (lo : SExpr) (l : Nat) (hl : SExpr.evalF gDefs F c lo = (l : ℂ)) :
      toN (SExpr.evalF gDefs F c ((SExpr.var "z").shr lo)) = z / 2 ^ l :=
    valN_toN (valN_shr _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hz) hl)
  have hhigh : ∀ q, dim ≤ q → z.testBit q = false := fun q hq ↦
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hzlt (Nat.pow_le_pow_right (by norm_num) hq))
  funext q
  cases masked
  · simp only [output, core, Bool.false_eq_true, if_false, spect0, spectW, basisOf]
    simp only [hR0, hR1, hR2, s0, s1, st, vz, vr, vs _ _ he, vs _ _ hce]
    simp only [writeBits_ite1, writeBits_ite3, clear_ite3, testBit_div_pow]
    simp only [labOut, labIn, Bool.false_eq_true, false_and, if_false]
    rcases (show q < off ∨ (off ≤ q ∧ q < off + 3 * W ∧ (q - off) % 3 = 0) ∨
        (off ≤ q ∧ q < off + 3 * W ∧ (q - off) % 3 = 1) ∨
        (off ≤ q ∧ q < off + 3 * W ∧ (q - off) % 3 = 2) ∨
        (off + 3 * W ≤ q ∧ q < cb) ∨ (cb ≤ q ∧ q < cb + (W - 1)) ∨
        (cb + (W - 1) ≤ q ∧ q < dim) ∨ dim ≤ q by omega) with
      h | h | h | h | h | h | h | h <;>
    simp (disch := omega) only [if_pos, if_neg] <;>
    first | rfl | (congr 1; omega) | (rw [hhigh q (by omega)])
  · have hg := h.flag_geometry rfl
    have vsv : toN (SExpr.evalF gDefs F c (.var "s")) = s :=
      valN_toN (valN_var _ _ _ _ _ (hs rfl))
    simp only [output, core, if_true, spect0, spectW, flagW, basisOf]
    simp only [hR0, hR1, hR2, s0, s1m, s2m, hfl, st, vz, vr, vsv, vs _ _ he, vs _ _ hf1,
      vs _ _ hce]
    simp only [writeBits_ite1, writeBits_ite3, writeBits_one_ite, clear_ite3, testBit_div_pow]
    simp only [labOut, labIn, true_and]
    rcases (show q < off ∨ (off ≤ q ∧ q < off + 3 * W ∧ (q - off) % 3 = 0) ∨
        (off ≤ q ∧ q < off + 3 * W ∧ (q - off) % 3 = 1) ∨
        (off ≤ q ∧ q < off + 3 * W ∧ (q - off) % 3 = 2) ∨
        (off + 3 * W ≤ q ∧ q < off + flag) ∨ q = off + flag ∨
        (off + flag + 1 ≤ q ∧ q < cb) ∨ (cb ≤ q ∧ q < cb + (W - 1)) ∨
        (cb + (W - 1) ≤ q ∧ q < dim) ∨ dim ≤ q by omega) with
      h | h | h | h | h | h | h | h | h | h <;>
    simp (disch := omega) only [if_pos, if_neg] <;>
    first | rfl | (congr 1; omega) | (rw [hhigh q (by omega)])

/-! ## §5 The row: the channel on the parsed family, the prepared row, its placement

The row's first binder is the placement `base`.  `Block` takes ONE command (the language places
circuits, not rows), so a placement-bound row is stated one placement at a time: `PlacedRow`
(`QParamSpec/Hoare/PlacedRow.lean`, re-exported here) is `Block`'s body at `base := off` of the
command placed at `off`, and `placedRow_iff_block` shows it is exactly `Block` when the command does
not depend on the placement. -/

export FormalRV.QParamSpec.Hoare (PlacedRow placedRow_iff_block)

theorem recs_length (cb n : Nat) : (recs cb n).length = n := by simp [recs]

/-- the member context at complex binder values (the family's sums iterate `↑j`) -/
def ctxC (masked : Bool) (c : Ctx) (a b e : ℂ) : Ctx :=
  if masked then ((c.withVar "z" a).withVar "s" b).withVar "x" e
  else (c.withVar "z" a).withVar "x" e

theorem ctxC_values (masked : Bool) (c : Ctx) (dim off W cb d flag : Nat)
    (hv : Values c dim off W cb d flag) (a b e : ℂ) :
    Values (ctxC masked c a b e) dim off W cb d flag := by
  cases masked <;> simp only [ctxC, Bool.false_eq_true, if_false, if_true]
  · exact values_withVar _ _ _ _ _ _ _ (values_withVar _ _ _ _ _ _ _ hv "z" (by decide) _) "x"
      (by decide) _
  · exact values_withVar _ _ _ _ _ _ _ (values_withVar _ _ _ _ _ _ _
      (values_withVar _ _ _ _ _ _ _ hv "z" (by decide) _) "s" (by decide) _) "x" (by decide) _

theorem family_mem (masked : Bool) (F : Nat) (c : Ctx) (dim off W cb d flag : Nat)
    (hv : Values c dim off W cb d flag) (w : Writer) (L : List Nat)
    (hL : ∀ a b e : ℂ, Writer.wires gDefs F (ctxC masked c a b e) w = L) (q : Nat) :
    q ∈ Ket.wires gDefs F c (family masked w) ↔ q ∈ L := by
  have hz : ∀ a : ℂ, (c.withVar "z" a).lookupVar "W" = (W : ℂ) := fun a ↦
    (values_withVar c dim off W cb d flag hv "z" (by decide) a).hW
  have hzs : ∀ a b : ℂ, ((c.withVar "z" a).withVar "s" b).lookupVar "W" = (W : ℂ) := fun a b ↦
    (values_withVar _ dim off W cb d flag
      (values_withVar c dim off W cb d flag hv "z" (by decide) a) "s" (by decide) b).hW
  have hdim := valN_pow gDefs F c (.lit 2) (.var "dim") 2 dim (valN_lit _ _ _ _)
    (valN_var _ _ _ _ _ hv.hdim)
  cases masked
  · simp only [family, Bool.false_eq_true, if_false, Ket.wires, List.mem_flatMap]
    constructor
    · rintro ⟨a, _, e, _, hq⟩
      rwa [show (c.withVar "z" a).withVar "x" e = ctxC false c a 0 e from rfl, hL] at hq
    · intro hq
      refine ⟨0, ?_, 0, ?_, ?_⟩
      · simp only [valN_toN hdim, List.bind_eq_flatMap, List.pure_def, List.mem_flatMap,
          List.mem_range, List.mem_singleton]
        exact ⟨0, Nat.two_pow_pos _, by simp⟩
      · simp only [valN_toN (valN_pow gDefs F _ (.lit 2) (.var "W") 2 W (valN_lit _ _ _ _)
          (valN_var _ _ _ _ _ (hz 0))), List.bind_eq_flatMap, List.pure_def, List.mem_flatMap,
          List.mem_range, List.mem_singleton]
        exact ⟨0, Nat.two_pow_pos _, by simp⟩
      · rwa [show (c.withVar "z" (0 : ℂ)).withVar "x" (0 : ℂ) = ctxC false c 0 0 0 from rfl, hL]
  · simp only [family, if_true, Ket.wires, List.mem_flatMap]
    constructor
    · rintro ⟨a, _, b, _, e, _, hq⟩
      rwa [show ((c.withVar "z" a).withVar "s" b).withVar "x" e = ctxC true c a b e from rfl,
        hL] at hq
    · intro hq
      refine ⟨0, ?_, 0, ?_, 0, ?_, ?_⟩
      · simp only [valN_toN hdim, List.bind_eq_flatMap, List.pure_def, List.mem_flatMap,
          List.mem_range, List.mem_singleton]
        exact ⟨0, Nat.two_pow_pos _, by simp⟩
      · simp only [valN_toN (valN_lit gDefs F _ 2), List.bind_eq_flatMap, List.pure_def,
          List.mem_flatMap, List.mem_range, List.mem_singleton]
        exact ⟨0, by norm_num, by simp⟩
      · simp only [valN_toN (valN_pow gDefs F _ (.lit 2) (.var "W") 2 W (valN_lit _ _ _ _)
          (valN_var _ _ _ _ _ (hzs 0 0))), List.bind_eq_flatMap, List.pure_def,
          List.mem_flatMap, List.mem_range, List.mem_singleton]
        exact ⟨0, Nat.two_pow_pos _, by simp⟩
      · rwa [show ((c.withVar "z" (0 : ℂ)).withVar "s" (0 : ℂ)).withVar "x" (0 : ℂ) =
          ctxC true c 0 0 0 from rfl, hL]

/-- the `assumes` names every wire: nothing is forgotten on the input side -/
theorem input_names_all (masked : Bool) (F : Nat) (c : Ctx) (dim off W cb d flag : Nat)
    (hv : Values c dim off W cb d flag) (h : LayoutAt masked dim off W cb flag) :
    restWires dim (Ket.wires gDefs F c (family masked (input masked))) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro q hq
  obtain ⟨hlt, hno⟩ := mem_restWires _ _ q hq
  apply hno
  have hW : 1 ≤ W := by have := h.width; omega
  rw [family_mem masked F c dim off W cb d flag hv _ _ (fun a b e ↦ input_wires masked F _ dim
    off W cb d flag (ctxC_values masked c dim off W cb d flag hv a b e) hW)]
  exact input_covers masked dim off W cb flag h q hlt

/-- the row's `ensures` names no record wire -/
theorem records_rest (masked : Bool) (F : Nat) (c : Ctx) (dim off W cb d flag : Nat)
    (hv : Values c dim off W cb d flag) (h : LayoutAt masked dim off W cb flag) :
    ∀ q ∈ recs cb (W - 1),
      q ∈ restWires dim (Ket.wires gDefs F c (family masked (output masked))) := by
  have := h.width; have := h.records_after; have := h.records_fit
  intro q hq
  obtain ⟨k, hk, rfl⟩ := (mem_recs cb (W - 1) q).mp hq
  simp only [restWires, List.mem_filter, List.mem_range, decide_eq_true_eq]
  refine ⟨by omega, fun hw ↦ ?_⟩
  rw [family_mem masked F c dim off W cb d flag hv _ _ (fun a b e ↦ output_wires masked F _ dim
    off W cb d flag (ctxC_values masked c dim off W cb d flag hv a b e) (by omega))] at hw
  exact output_no_record masked dim off W cb flag h _ hw ⟨by omega, by omega⟩

/-- the channel on the parsed family: the prepared `assumes` goes to the prepared `ensures`
with the record band in the uniform mixture -/
theorem source_channel (masked : Bool) (F : Nat) (c : Ctx) (dim off W cb d flag : Nat)
    (hv : Values c dim off W cb d flag) (h : LayoutAt masked dim off W cb flag) :
    c_eval (commandAt masked dim off W cb d flag)
        (PreparedState gDefs F c dim { ket := family masked (input masked) }) =
      (1 / 2 : ℂ) ^ (W - 1) • mix dim (recs cb (W - 1))
        (PreparedState gDefs F c dim { ket := family masked (output masked) }) := by
  rw [family_density masked F c dim off W cb d flag hv (input masked) (by cases masked <;> rfl),
    family_density masked F c dim off W cb d flag hv (output masked) (by cases masked <;> rfl)]
  have hin : ∀ p ∈ indices masked dim W,
      basisOf gDefs F (contextI masked c p) (input masked) (fun _ ↦ false) =
        labIn masked off W cb flag p.1 p.2.1 p.2.2 := by
    intro p hp
    rw [mem_indices] at hp
    exact input_basis masked F (contextI masked c p) dim off W cb d flag
      (contextI_values masked c dim off W cb d flag hv p) h p.1 p.2.1 p.2.2
      (contextI_z masked c p) (contextI_x masked c p) (fun hm ↦ by subst hm; exact contextI_s c p)
      hp.1
  have hout : ∀ p ∈ indices masked dim W,
      basisOf gDefs F (contextI masked c p) (output masked) (fun _ ↦ false) =
        labOut masked off W cb flag d p.1 p.2.1 p.2.2 := by
    intro p hp
    rw [mem_indices] at hp
    exact output_basis masked F (contextI masked c p) dim off W cb d flag
      (contextI_values masked c dim off W cb d flag hv p) h p.1 p.2.1 p.2.2
      (contextI_z masked c p) (contextI_x masked c p) (fun hm ↦ by subst hm; exact contextI_s c p)
      hp.1
  rw [superOf_congr dim _ _ _ _ hin, superOf_congr dim _ _ _ _ hout]
  exact channel masked dim off W cb d flag h (indices masked dim W) (amplitude masked c dim)
    (fun p ↦ p.1) (fun p ↦ p.2.1) (fun p ↦ p.2.2) (fun p hp ↦ by
      rw [mem_indices] at hp
      cases masked
      · simp only [Bool.false_eq_true, if_false] at hp; show p.2.1 < 2; omega
      · exact hp.2.1)

theorem prepared (masked : Bool) (F : Nat) (c : Ctx) (dim off W cb d flag : Nat)
    (hv : Values c dim off W cb d flag) (h : LayoutAt masked dim off W cb flag) :
    PreparedAt (row masked) gDefs F c dim (commandAt masked dim off W cb d flag) := by
  intro ρ hρ
  obtain ⟨a, ha, rfl⟩ := hρ
  rw [(source_fields masked).1] at ha
  cases Option.some.inj ha
  rw [(source_fields masked).1, (source_fields masked).2]
  change satisfiesKetStab gDefs F c dim (family masked (output masked)) _
  unfold satisfiesKetStab
  rw [source_channel masked F c dim off W cb d flag hv h]
  have key := forgetRest_normalized_mix dim (recs cb (W - 1)) _
    (records_rest masked F c dim off W cb d flag hv h)
    (PreparedState gDefs F c dim { ket := family masked (output masked) })
  rw [recs_length] at key
  exact key

/-- the amplitude binder does not touch the numeric values -/
theorem values_amps (c : Ctx) (dim off W cb d flag : Nat) (hv : Values c dim off W cb d flag)
    (α : ℕ → ℂ) : Values { c with amps := ("α", α) :: c.amps } dim off W cb d flag :=
  ⟨hv.hdim, hv.hW, hv.hcb, hv.hd, hv.hp, hv.hflag, hv.hbase⟩

/-- the placement binder overrides `base` -/
theorem values_withBase (c : Ctx) (dim off0 W cb d flag : Nat)
    (hv : Values c dim off0 W cb d flag) (off : Nat) :
    Values (c.withVar "base" (off : ℂ)) dim off W cb d flag := by
  have h := values_withVar c dim off0 W cb d flag hv "base"
  exact ⟨by simpa [Ctx.withVar, Ctx.lookupVar] using hv.hdim,
    by simpa [Ctx.withVar, Ctx.lookupVar] using hv.hW,
    by simpa [Ctx.withVar, Ctx.lookupVar] using hv.hcb,
    by simpa [Ctx.withVar, Ctx.lookupVar] using hv.hd,
    by simpa [Ctx.withVar, Ctx.lookupVar] using hv.hp,
    by simpa [Ctx.withVar, Ctx.lookupVar] using hv.hflag,
    by simp [Ctx.withVar, Ctx.lookupVar]⟩

/-- THE ROW'S CLAUSE at one amplitude: the parsed `requires`, `assumes` and `ensures` of
the command placed at `base`, proved from the lowered body (this unit is an arithmetic
primitive; its own callees' rows are the boundary of the coherent chain and are not consumed) -/
theorem block_clause (masked : Bool) (F : Nat) (c : Ctx) (dim off W cb d flag : Nat)
    (hv : Values c dim off W cb d flag) (α : ℕ → ℂ)
    (hr : SProp'.holds gDefs F { c with amps := ("α", α) :: c.amps } (row masked).requires) :
    BlockAt (row masked) gDefs F { c with amps := ("α", α) :: c.amps } dim
      (commandAt masked dim off W cb d flag) := by
  set cc : Ctx := { c with amps := ("α", α) :: c.amps } with hcc
  have hvc : Values cc dim off W cb d flag := values_amps c dim off W cb d flag hv α
  have h := layout_of_requires masked F dim off W cb d flag cc hvc hr
  have hW : 1 ≤ W := by have := h.width; omega
  refine PreparedAt.block_of_avoids (row masked) gDefs F cc _
    { ket := family masked (input masked) } { ket := family masked (output masked) }
    (source_fields masked).1 (source_fields masked).2 rfl rfl (fun q hq ↦ ?_) (fun q hq ↦ ?_)
    (prepared masked F cc dim off W cb d flag hvc h)
  · rw [family_mem masked F cc dim off W cb d flag hvc _ _ (fun a b e ↦ output_wires masked F _
      dim off W cb d flag (ctxC_values masked cc dim off W cb d flag hvc a b e) hW)] at hq
    rw [family_mem masked F cc dim off W cb d flag hvc _ _ (fun a b e ↦ input_wires masked F _
      dim off W cb d flag (ctxC_values masked cc dim off W cb d flag hvc a b e) hW)]
    simp only [inputList, outputList, List.mem_append] at hq ⊢
    tauto
  · rw [input_names_all masked F cc dim off W cb d flag hvc h] at hq
    exact (List.not_mem_nil hq).elim

/-- the row's body at its placement binder: `∀α . requires → BlockAt` at `base := off` -/
theorem placed (masked : Bool) (F : Nat) (c : Ctx) (dim off W cb d flag : Nat)
    (hv : Values c dim off W cb d flag) :
    underBinders gDefs F (row masked).binders.tail c (fun cc ↦
      SProp'.holds gDefs F cc (row masked).requires →
        BlockAt (row masked) gDefs F cc dim (commandAt masked dim off W cb d flag)) := by
  rw [binders_shape]
  intro α hr
  exact block_clause masked F c dim off W cb d flag hv α hr

/-- THE ROW AT EVERY PLACEMENT -/
theorem placed_row (masked : Bool) (F : Nat) (c : Ctx) (dim off0 W cb d flag : Nat)
    (hv : Values c dim off0 W cb d flag) :
    PlacedRow (row masked) gDefs F c dim (fun off ↦ commandAt masked dim off W cb d flag) :=
  fun off _ ↦ placed masked F _ dim off W cb d flag (values_withBase c dim off0 W cb d flag hv off)

/-- the discharged row is bound to the parsed call at accumulator `off`: the lowering of the
placed call `… @ shift(off)` (`toBaseCom`'s `embed` arm adds the placement to the accumulator) -/
theorem parsed_const_at (F G : Nat) (c : Ctx) (dim off W cb d flag : Nat) (env : VarEnv)
    (hv : Values c dim off W cb d flag) :
    ∃ C : BaseCom dim,
      (elabAt gGadgets [] (G + 23) env
        (Circ.call "addConstNoCarry" [.lit W, .lit d, .lit cb] .idM)).toBaseCom [] dim env off
          = some C ∧
      underBinders gDefs F constRow.binders.tail c (fun cc ↦
        SProp'.holds gDefs F cc constRow.requires → BlockAt constRow gDefs F cc dim C) ∧
      constRow.outcomes = Outcomes.none :=
  ⟨commandAt false dim off W cb d flag,
    ConstAdders.g_addConstNoCarry_lowerAt dim off W d cb G env env,
    placed false F c dim off W cb d flag hv, rfl⟩

theorem parsed_masked_at (F G : Nat) (c : Ctx) (dim off W cb d flag : Nat) (env : VarEnv)
    (hv : Values c dim off W cb d flag) :
    ∃ C : BaseCom dim,
      (elabAt gGadgets [] (G + 23) env
        (Circ.call "conditionalAddPNC" [.lit W, .lit flag, .lit d, .lit cb] .idM)).toBaseCom []
          dim env off = some C ∧
      underBinders gDefs F maskedRow.binders.tail c (fun cc ↦
        SProp'.holds gDefs F cc maskedRow.requires → BlockAt maskedRow gDefs F cc dim C) ∧
      maskedRow.outcomes = Outcomes.none :=
  ⟨commandAt true dim off W cb d flag,
    ConstAdders.g_conditionalAddPNC_lowerAt dim off W flag d cb G env env,
    placed true F c dim off W cb d flag hv, rfl⟩

/-! ## §6 The placed row consumed at one label — the cells triple from the row alone

A per-basis consumer takes the row's clause at `base := off` (proved above, or hypothesised),
instantiates the amplitude binder at the one-label amplitude of its basis input (spectator bits
included: the `assumes` names every wire, so the one-label member IS the basis input), and
reads its output cells off the row's `ensures` alone (the record band is what the row forgets —
`satCells_of_forgetRest`).  Were the row wrong, this derivation — and every row above it —
would have nothing to consume. -/

/-- the row's `requires` from the geometry, at any context carrying the values -/
theorem requires_of_layout (masked : Bool) (F : Nat) (c : Ctx) (dim off W cb d flag : Nat)
    (hv : Values c dim off W cb d flag) (h : LayoutAt masked dim off W cb flag) :
    SProp'.holds gDefs F c (row masked).requires := by
  have vw := valN_var gDefs F c "W" W hv.hW
  have vb := valN_var gDefs F c "cb" cb hv.hcb
  have vd := valN_var gDefs F c "dim" dim hv.hdim
  have vf := valN_var gDefs F c "flag" flag hv.hflag
  have vbase := valN_var gDefs F c "base" off hv.hbase
  have v3 := valN_mul gDefs F c (.lit 3) (.var "W") 3 W (valN_lit _ _ _ _) vw
  have vend := valN_add gDefs F c baseE _ off (3 * W) vbase v3
  have vrec := valN_add gDefs F c (.var "cb") _ cb (W - 1) vb
    (valN_sub gDefs F c (.var "W") (.lit 1) W 1 vw (valN_lit _ _ _ _) (by have := h.width; omega))
  have vfl := valN_add gDefs F c baseE (.var "flag") off flag vbase vf
  cases masked
  · exact ⟨holds_le _ _ _ _ _ 2 W (valN_lit _ _ _ _) vw h.width,
      holds_le _ _ _ _ _ _ _ vend vb h.records_after, holds_le _ _ _ _ _ _ _ vrec vd h.records_fit⟩
  · have hg := h.flag_geometry rfl
    exact ⟨holds_le _ _ _ _ _ 2 W (valN_lit _ _ _ _) vw h.width,
      holds_le _ _ _ _ _ _ _ vend vb h.records_after, holds_le _ _ _ _ _ _ _ vrec vd h.records_fit,
      holds_le _ _ _ _ _ _ _ v3 vf hg.1, holds_lt _ _ _ _ _ _ _ vfl vb hg.2⟩

/-- a wire the `ensures` forgets is a record wire -/
theorem rest_is_record (masked : Bool) (F : Nat) (c : Ctx) (dim off W cb d flag : Nat)
    (hv : Values c dim off W cb d flag) (h : LayoutAt masked dim off W cb flag) (w : Nat)
    (hw : w ∈ restWires dim (Ket.wires gDefs F c (family masked (output masked)))) :
    cb ≤ w ∧ w < cb + (W - 1) := by
  obtain ⟨hlt, hno⟩ := mem_restWires _ _ w hw
  by_contra hc
  apply hno
  have hW : 1 ≤ W := by have := h.width; omega
  rw [family_mem masked F c dim off W cb d flag hv _ _ (fun a b e ↦ output_wires masked F _ dim
    off W cb d flag (ctxC_values masked c dim off W cb d flag hv a b e) hW)]
  exact output_covers masked dim off W cb flag h w hlt hc

/-- the row's context at an amplitude `g` -/
def ampCtx (c : Ctx) (g : ℕ → ℂ) : Ctx := { c with amps := ("α", g) :: c.amps }

/-- the one-label amplitude -/
def delta (masked : Bool) (dim : Nat) (p0 : Index) : ℕ → ℂ :=
  fun n ↦ if n = encode masked dim p0 then 1 else 0

theorem encode_injective (masked : Bool) (dim W : Nat) (p q : Index)
    (hp : p ∈ indices masked dim W) (hq : q ∈ indices masked dim W)
    (h : encode masked dim p = encode masked dim q) : p = q := by
  rw [mem_indices] at hp hq
  obtain ⟨hp1, hp2, hp3⟩ := hp
  obtain ⟨hq1, hq2, hq3⟩ := hq
  cases masked
  · simp only [encode, Bool.false_eq_true, if_false] at h hp2 hq2
    have h1 : p.1 = q.1 := by
      have := congrArg (· % 2 ^ dim) h
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp1, Nat.mod_eq_of_lt hq1] using this
    rw [h1] at h
    have h2 := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (Nat.add_left_cancel h)
    exact Prod.ext h1 (Prod.ext (hp2.trans hq2.symm) h2)
  · simp only [encode, if_true] at h hp2 hq2
    have h1 : p.1 = q.1 := by
      have := congrArg (· % 2 ^ dim) h
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp1, Nat.mod_eq_of_lt hq1] using this
    rw [h1] at h
    have h2 := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (Nat.add_left_cancel h)
    have h3 : p.2.1 = q.2.1 := by
      have := congrArg (· % 2) h2
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp2, Nat.mod_eq_of_lt hq2] using this
    rw [h3] at h2
    exact Prod.ext h1 (Prod.ext h3
      (Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) (Nat.add_left_cancel h2)))

theorem delta_amplitude (masked : Bool) (c : Ctx) (dim W : Nat) (p0 : Index)
    (hm : p0 ∈ indices masked dim W) (p : Index) (hp : p ∈ indices masked dim W) :
    amplitude masked (ampCtx c (delta masked dim p0)) dim p = if p = p0 then 1 else 0 := by
  have hamp : amplitude masked (ampCtx c (delta masked dim p0)) dim p =
      delta masked dim p0 (encode masked dim p) := by
    simp [amplitude, ampCtx, Ctx.lookupAmp]
  rw [hamp, delta]
  by_cases h : p = p0
  · rw [if_pos (by rw [h]), if_pos h]
  · rw [if_neg (fun e ↦ h (encode_injective masked dim W p _ hp hm e)), if_neg h]

/-- the family at the one-label amplitude is that label's basis vector -/
theorem family_delta (masked : Bool) (F : Nat) (c : Ctx) (dim off W cb d flag : Nat)
    (hv : Values c dim off W cb d flag) (w : Writer) (hw : isBasisWriter w = true)
    (p0 : Index) (hm : p0 ∈ indices masked dim W) :
    Ket.toVec gDefs F (ampCtx c (delta masked dim p0)) dim (family masked w) =
      f_to_vec dim (basisOf gDefs F (contextI masked (ampCtx c (delta masked dim p0)) p0) w
        (fun _ ↦ false)) := by
  rw [family_vector masked F (ampCtx c (delta masked dim p0)) dim off W cb d flag
    (values_amps c dim off W cb d flag hv _) w hw, Finset.sum_eq_single p0]
  · rw [delta_amplitude masked c dim W p0 hm _ hm, if_pos rfl, one_smul]
  · intro p hp hne
    rw [delta_amplitude masked c dim W p0 hm p hp, if_neg hne, zero_smul]
  · intro h; exact absurd hm h

/-- THE CELLS TRIPLE FROM THE PLACED ROW ALONE: any cell lists `L` (pinning the bands to the
operand `x` and, masked, the flag `s`: every basis input meeting `L` is the row's input label
at its own spectator bits) and `M` (read off the output label, off the record band) -/
theorem cells_of_placed (masked : Bool) (F : Nat) (c : Ctx) (dim off W cb d flag : Nat)
    (hv : Values c dim off W cb d flag) (h : LayoutAt masked dim off W cb flag)
    (s x : Nat) (hs : s < 2) (hs0 : masked = false → s = 0) (hx : x < 2 ^ W)
    (L M : List (Nat × Bool)) (hLd : ∀ p ∈ L, p.1 < dim)
    (hL : ∀ f : Nat → Bool, (∀ p ∈ L, f p.1 = p.2) →
      ∀ q, q < dim → f q = labIn masked off W cb flag (bitWord f dim) s x q)
    (hMd : ∀ p ∈ M, p.1 < dim) (hMrec : ∀ p ∈ M, ¬ (cb ≤ p.1 ∧ p.1 < cb + (W - 1)))
    (hM : ∀ z, z < 2 ^ dim → ∀ p ∈ M, labOut masked off W cb flag d z s x p.1 = p.2)
    (C : BaseCom dim)
    (hB : underBinders gDefs F (row masked).binders.tail c (fun cc ↦
      SProp'.holds gDefs F cc (row masked).requires → BlockAt (row masked) gDefs F cc dim C)) :
    Triple (satCells dim L) C (satCells dim M) := by
  apply triple_of_basis_support _ _ _ hLd
  intro f hf
  set z := bitWord f dim with hz
  have hzlt : z < 2 ^ dim := bitWord_lt f dim
  have hm : (z, s, x) ∈ indices masked dim W := by
    rw [mem_indices]
    refine ⟨hzlt, ?_, hx⟩
    cases masked
    · exact hs0 rfl
    · exact hs
  set cc : Ctx := ampCtx c (delta masked dim (z, s, x)) with hcc
  have hvc : Values cc dim off W cb d flag := values_amps c dim off W cb d flag hv _
  -- the row's clause at the one-label amplitude
  have hBA : BlockAt (row masked) gDefs F cc dim C := by
    rw [binders_shape] at hB
    simp only [List.tail_cons, underBinders] at hB
    exact hB _ (requires_of_layout masked F cc dim off W cb d flag hvc h)
  -- the family's one-label members: the basis input itself, and the output label
  have hin : Ket.toVec gDefs F cc dim (family masked (input masked)) = f_to_vec dim f := by
    rw [family_delta masked F c dim off W cb d flag hv (input masked) (by cases masked <;> rfl)
      (z, s, x) hm,
      input_basis masked F _ dim off W cb d flag (contextI_values masked cc dim off W cb d flag
        hvc (z, s, x)) h z s x (contextI_z _ _ _) (contextI_x _ _ _)
        (fun hmk ↦ by subst hmk; exact contextI_s cc _) hzlt]
    exact (f_to_vec_congr dim _ _ (hL f hf)).symm
  have hout : Ket.toVec gDefs F cc dim (family masked (output masked)) =
      f_to_vec dim (labOut masked off W cb flag d z s x) := by
    rw [family_delta masked F c dim off W cb d flag hv (output masked) (by cases masked <;> rfl)
      (z, s, x) hm,
      output_basis masked F _ dim off W cb d flag (contextI_values masked cc dim off W cb d flag
        hvc (z, s, x)) h z s x (contextI_z _ _ _) (contextI_x _ _ _)
        (fun hmk ↦ by subst hmk; exact contextI_s cc _) hzlt]
  -- the basis input meets the row's `assumes` exactly
  have hA : AssertionHolds gDefs F cc dim (row masked).assumes (outerOf dim f f) := by
    rw [(source_fields masked).1]
    show satisfiesKetStab gDefs F cc dim (family masked (input masked)) (outerOf dim f f)
    unfold satisfiesKetStab
    rw [input_names_all masked F cc dim off W cb d flag hvc h, hin]
    rfl
  have hE := hBA _ hA
  rw [(source_fields masked).2] at hE
  change satisfiesKetStab gDefs F cc dim (family masked (output masked)) _ at hE
  unfold satisfiesKetStab at hE
  rw [hout] at hE
  -- the output marginal pins the output cells
  have hnamed : ∀ p ∈ M, ∀ w ∈ restWires dim
      (Ket.wires gDefs F cc (family masked (output masked))), p.1 ≠ w := by
    intro p hp w hw e
    exact hMrec p hp (e ▸ rest_is_record masked F cc dim off W cb d flag hvc h w hw)
  have hpsd : (c_eval C (outerOf dim f f)).PosSemidef :=
    c_eval_psd_preserving C _ (Matrix.posSemidef_self_mul_conjTranspose _)
  refine satCells_of_forgetRest _ _ hMd (restWires_lt _ _) hnamed _ hpsd ?_
  rw [hE]
  refine satCells_forgetRest _ _ hnamed _ ?_
  exact satCells_outerOf _ hMd _ _ (hM z hzlt) (hM z hzlt)

/-! ### the consumers' side: a value context, the offset-0 command, the labels by wire facts -/

/-- a context carrying the values, with the placement bound -/
def context (c : Ctx) (dim off W cb d flag : Nat) : Ctx :=
  ((((((c.withVar "dim" (dim : ℂ)).withVar "W" (W : ℂ)).withVar "cb" (cb : ℂ)).withVar "d"
    (d : ℂ)).withVar "p" (d : ℂ)).withVar "flag" (flag : ℂ)).withVar "base" (off : ℂ)

theorem context_values (c : Ctx) (dim off W cb d flag : Nat) :
    Values (context c dim off W cb d flag) dim off W cb d flag :=
  ⟨by simp [context, Ctx.withVar, Ctx.lookupVar], by simp [context, Ctx.withVar, Ctx.lookupVar],
    by simp [context, Ctx.withVar, Ctx.lookupVar], by simp [context, Ctx.withVar, Ctx.lookupVar],
    by simp [context, Ctx.withVar, Ctx.lookupVar], by simp [context, Ctx.withVar, Ctx.lookupVar],
    by simp [context, Ctx.withVar, Ctx.lookupVar]⟩

theorem shiftGate_zero : ∀ g : Gate, shiftGate 0 g = g
  | .I => rfl
  | .X _ => rfl
  | .CX _ _ => rfl
  | .CCX _ _ _ => rfl
  | .seq g₁ g₂ => by simp only [shiftGate, shiftGate_zero g₁, shiftGate_zero g₂]

/-- at placement `0` the placed body is the chain module's command -/
theorem commandAt_zero (masked : Bool) (dim W cb d flag : Nat) :
    commandAt masked dim 0 W cb d flag = HoareConstAddChain.command masked dim W cb d flag := by
  simp only [commandAt, HoareConstAddChain.command, shiftGate_zero,
    ConstAdders.addNoCarryComAt_zero]

/-- a basis input pinned on the flag, the three rails and the record band IS the row's input
label at its own spectator bits -/
theorem labIn_of_facts (masked : Bool) (dim off W cb flag s x : Nat) (f : Nat → Bool)
    (hflag : masked = true → f (off + flag) = s.testBit 0)
    (h0 : ∀ i, i < W → f (off + 3 * i) = false)
    (h1 : ∀ i, i < W → f (off + (3 * i + 1)) = x.testBit i)
    (h2 : ∀ i, i < W → f (off + (3 * i + 2)) = false)
    (hrec : ∀ k, k < W - 1 → f (cb + k) = false) :
    ∀ q, q < dim → f q = labIn masked off W cb flag (bitWord f dim) s x q := by
  intro q hq
  unfold labIn
  by_cases hr : off ≤ q ∧ q < off + 3 * W
  · rw [if_pos hr]
    rcases (show (q - off) % 3 = 0 ∨ (q - off) % 3 = 1 ∨ (q - off) % 3 = 2 by omega) with h | h | h
    · rw [if_neg (by omega)]
      have := h0 ((q - off) / 3) (by omega)
      rwa [show off + 3 * ((q - off) / 3) = q by omega] at this
    · rw [if_pos h]
      have := h1 ((q - off) / 3) (by omega)
      rwa [show off + (3 * ((q - off) / 3) + 1) = q by omega] at this
    · rw [if_neg (by omega)]
      have := h2 ((q - off) / 3) (by omega)
      rwa [show off + (3 * ((q - off) / 3) + 2) = q by omega] at this
  · rw [if_neg hr]
    by_cases hfl : masked = true ∧ q = off + flag
    · rw [if_pos hfl, hfl.2]
      exact hflag hfl.1
    · rw [if_neg hfl]
      by_cases hrc : cb ≤ q ∧ q < cb + (W - 1)
      · rw [if_pos hrc]
        have := hrec (q - cb) (by omega)
        rwa [show cb + (q - cb) = q by omega] at this
      · rw [if_neg hrc]
        exact (testBit_bitWord f dim q hq).symm

theorem labOut_flag (off W cb flag d z s x : Nat) (hf : 3 * W ≤ flag) :
    labOut true off W cb flag d z s x (off + flag) = s.testBit 0 := by
  unfold labOut labIn
  rw [if_neg (by omega), if_pos ⟨rfl, rfl⟩]

theorem labOut_rail0 (masked : Bool) (off W cb flag d z s x i : Nat) (hi : i < W) :
    labOut masked off W cb flag d z s x (off + 3 * i) = false := by
  unfold labOut labIn
  rw [if_pos (by omega), if_neg (by omega)]

theorem labOut_rail1 (masked : Bool) (off W cb flag d z s x i : Nat) (hi : i < W) :
    labOut masked off W cb flag d z s x (off + (3 * i + 1)) =
      ((x + amount masked s d) % 2 ^ W).testBit i := by
  unfold labOut labIn
  rw [if_pos (by omega), if_pos (by omega), show (off + (3 * i + 1) - off) / 3 = i by omega]

theorem labOut_rail2 (masked : Bool) (off W cb flag d z s x i : Nat) (hi : i < W) :
    labOut masked off W cb flag d z s x (off + (3 * i + 2)) = false := by
  unfold labOut labIn
  rw [if_pos (by omega), if_neg (by omega)]

end FormalRV.Audit.Gidney2025.HoareConstAddCoherent
