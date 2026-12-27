import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop2.Composition.HoareLoop2StepCoherent
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop2.Composition.Loop2Row
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop2.State.Loop2LoopValue

/-!
# `gLoop2` row: writers, labels and family

This module supplies the source interfaces, geometry and label algebra of the parsed `gLoop2` row
`loopRow`. It reads the row's writers and fields (`source_fields`, `input`, `output`, `family`) and its
layout (`Layout`, `layout_of_requires`); defines the loop's label `labL`, the register value `valT` and
label `labT` after `k` trips, and each trip's record base `cbAt`; shows the family as a density
(`family_vector`, `family_density`) and the writers on a clean background as the labels (`input_basis`,
`output_basis`); and reads the step row on the loop's superposition at the fiber amplitude
(`step_on_superposition`). No callee body or callee-body locality is used here; the loop's row is
composed from the parsed step row in `HoareLoop2Source`.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareLoop2Coherent

open scoped BigOperators ComplexOrder
open FormalRV.Framework FormalRV.Framework.BaseCom Matrix FormalRV.Arithmetic FormalRV.Arithmetic
open FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.CallFrame FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.SeqBasisWriter FormalRV.QParamSpec.BasisMxLCFold
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf superOf)
open FormalRV.QParamSpec.BasisForget (mem_restWires restWires_lt)
open FormalRV.QParamSpec.Hoare.FiniteFamilyWriter (sum_toVec)
open FormalRV.QParam.ExE (comAsc)
open ResourceProof (gDefs gGadgets)
open HoareAddNoCarryCoherent (recs mem_recs)
open HoareConstAddCoherent (ampCtx writeBits_ite1 writeBits_ite3 clear_ite1 clear_ite3 testBit_div_pow)
open HoareConstAddConsume (superOf_reindex)
open HoareLoop2StepCoherent (stepRow labS labSOut)
open Loop2Row (l2Cell l2W gLoop2_lower bandOffset_is_the_prog_layout l2_band_mono)
open Loop2Arith (l2thrNat loop2StepNat loop2Step_is_composite)
open Loop2LoopValue (gPyLoop2_value)
open ConstAdderMaps (testBit_split sub_mod_zero)

/-! ## §1 The row -/

def railEnd : SExpr := .add (.var "dlogBase") (.mul (.lit 3) (.add (.var "D") (.lit 2)))
def recStart : SExpr := .var "cb"
def bandW : SExpr :=
  .mul (.sub (.var "D") (.var "cl")) (.sub (.add (.var "D") (.var "cl")) (.lit 2))
def recEnd : SExpr := .add (.var "cb") bandW

def rail (r : Nat) : Band :=
  .strided .q (if r = 0 then .var "dlogBase" else .add (.var "dlogBase") (.lit r))
    (if r = 0 then railEnd else .add railEnd (.lit r)) (.lit 3)

def resultExpr : SExpr := .app "pyLoop2" [.var "D", .var "cl", .var "modulus", .var "x0"]

def spectW (lo hi : SExpr) : Writer := .ketE ((SExpr.var "z").shr lo) (.range .q lo hi)
def spect0 : Writer := .ketE (.var "z") (.range .q (.lit 0) (.var "dlogBase"))

def core (d : SExpr) : Writer :=
  (((spect0.tensor (.ketConst false (rail 0))).tensor (.ketE d (rail 1))).tensor
    (.ketConst false (rail 2))).tensor (spectW railEnd recStart)

def input : Writer :=
  ((core (.var "x0")).tensor (.ketConst false (.range .q recStart recEnd))).tensor
    (spectW recEnd (.var "dim"))
def output : Writer := (core resultExpr).tensor (spectW recEnd (.var "dim"))

def ampIdx : SExpr := .add (.var "z") (.mul (.pow (.lit 2) (.var "dim")) (.var "x0"))
def x0Bound : SExpr := .mul (.var "modulus") (.pow (.lit 2) (.sub (.var "D") (.var "cl")))

def family (w : Writer) : Ket :=
  .sum "z" (.pow (.lit 2) (.var "dim")) (.sum "x0" x0Bound (.smul (.amp "α" ampIdx) (.w w)))

qparmspec_def loopRow from "FormalRV/Audit/Gidney2025/Gidney2025.prog" for "gLoop2"

theorem source_fields :
    loopRow.assumes = some { ket := family input } ∧
    loopRow.ensures = some { ket := family output } := ⟨rfl, rfl⟩

theorem binders_shape : loopRow.binders = [("α", none)] := rfl

theorem outcomes_shape : loopRow.outcomes = Outcomes.none := rfl

/-- the loop's geometry -/
structure Layout (dim D cl modulus dlogBase cb : Nat) : Prop where
  cl2 : 2 ≤ cl
  clD : cl ≤ D
  md_pos : 0 < modulus
  md_lt : modulus < 2 ^ cl
  records_fit : cb + (D - cl) * (D + cl - 2) ≤ dim
  records_after : dlogBase + 3 * (D + 2) ≤ cb

structure Values (c : Ctx) (dim D cl modulus dlogBase cb : Nat) : Prop where
  hdim : c.lookupVar "dim" = (dim : ℂ)
  hD : c.lookupVar "D" = (D : ℂ)
  hcl : c.lookupVar "cl" = (cl : ℂ)
  hmd : c.lookupVar "modulus" = (modulus : ℂ)
  hdb : c.lookupVar "dlogBase" = (dlogBase : ℂ)
  hcb : c.lookupVar "cb" = (cb : ℂ)

theorem values_withVar (c : Ctx) (dim D cl modulus dlogBase cb : Nat)
    (hv : Values c dim D cl modulus dlogBase cb) (s : String)
    (h : s ≠ "dim" ∧ s ≠ "D" ∧ s ≠ "cl" ∧ s ≠ "modulus" ∧ s ≠ "dlogBase" ∧ s ≠ "cb") (a : ℂ) :
    Values (c.withVar s a) dim D cl modulus dlogBase cb := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨by simpa [Ctx.withVar, Ctx.lookupVar, h1, Ne.symm h1] using! hv.hdim,
    by simpa [Ctx.withVar, Ctx.lookupVar, h2, Ne.symm h2] using! hv.hD,
    by simpa [Ctx.withVar, Ctx.lookupVar, h3, Ne.symm h3] using! hv.hcl,
    by simpa [Ctx.withVar, Ctx.lookupVar, h4, Ne.symm h4] using! hv.hmd,
    by simpa [Ctx.withVar, Ctx.lookupVar, h5, Ne.symm h5] using! hv.hdb,
    by simpa [Ctx.withVar, Ctx.lookupVar, h6, Ne.symm h6] using! hv.hcb⟩

theorem values_amps (c : Ctx) (dim D cl modulus dlogBase cb : Nat)
    (hv : Values c dim D cl modulus dlogBase cb) (α : ℕ → ℂ) :
    Values { c with amps := ("α", α) :: c.amps } dim D cl modulus dlogBase cb :=
  ⟨hv.hdim, hv.hD, hv.hcl, hv.hmd, hv.hdb, hv.hcb⟩

theorem ends_value (F : Nat) (c : Ctx) (dim D cl modulus dlogBase cb : Nat)
    (hv : Values c dim D cl modulus dlogBase cb) (hcl : cl ≤ D) (h2 : 2 ≤ D + cl) :
    SExpr.evalF gDefs F c (.var "dlogBase") = (dlogBase : ℂ) ∧
    SExpr.evalF gDefs F c railEnd = ((dlogBase + 3 * (D + 2) : Nat) : ℂ) ∧
    SExpr.evalF gDefs F c recStart = (cb : ℂ) ∧
    SExpr.evalF gDefs F c recEnd = ((cb + (D - cl) * (D + cl - 2) : Nat) : ℂ) ∧
    SExpr.evalF gDefs F c x0Bound = ((modulus * 2 ^ (D - cl) : Nat) : ℂ) := by
  have hb := valN_var gDefs F c "dlogBase" dlogBase hv.hdb
  have hD := valN_var gDefs F c "D" D hv.hD
  have hc := valN_var gDefs F c "cl" cl hv.hcl
  refine ⟨hb, evalF_add_nat _ _ _ _ _ _ _ hb (evalF_mul_nat _ _ _ _ _ 3 (D + 2) (evalF_lit_any _ _ _ _)
      (evalF_add_nat _ _ _ _ _ _ _ hD (evalF_lit_any _ _ _ _))), valN_var _ _ _ _ _ hv.hcb, ?_, ?_⟩
  · exact evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hv.hcb)
      (evalF_mul_nat _ _ _ _ _ (D - cl) (D + cl - 2) (valN_sub _ _ _ _ _ D cl hD hc hcl)
        (valN_sub _ _ _ _ _ (D + cl) 2 (evalF_add_nat _ _ _ _ _ _ _ hD hc) (evalF_lit_any _ _ _ _) h2))
  · exact evalF_mul_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hv.hmd)
      (valN_pow _ _ _ _ _ 2 (D - cl) (evalF_lit_any _ _ _ _) (valN_sub _ _ _ _ _ D cl hD hc hcl))

theorem layout_of_requires (F : Nat) (c : Ctx) (dim D cl modulus dlogBase cb : Nat)
    (hv : Values c dim D cl modulus dlogBase cb)
    (hr : SProp'.holds gDefs F c loopRow.requires) : Layout dim D cl modulus dlogBase cb := by
  have hD := valN_var gDefs F c "D" D hv.hD
  have hc := valN_var gDefs F c "cl" cl hv.hcl
  have hcl2 : 2 ≤ cl := le_of_holds _ _ _ _ _ 2 cl (evalF_lit_any _ _ _ _) hc hr.1
  have hclD : cl ≤ D := le_of_holds _ _ _ _ _ cl D hc hD hr.2.1
  obtain ⟨_, he, hcb, hce, _⟩ := ends_value F c dim D cl modulus dlogBase cb hv hclD (by omega)
  exact ⟨hcl2, hclD,
    lt_of_holds _ _ _ _ _ 0 modulus (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hv.hmd) hr.2.2.1,
    lt_of_holds _ _ _ _ _ modulus (2 ^ cl) (valN_var _ _ _ _ _ hv.hmd)
      (valN_pow _ _ _ _ _ 2 cl (evalF_lit_any _ _ _ _) hc) hr.2.2.2.1,
    le_of_holds _ _ _ _ _ _ _ hce (valN_var _ _ _ _ _ hv.hdim) hr.2.2.2.2.1,
    le_of_holds _ _ _ _ _ _ _ he hcb hr.2.2.2.2.2⟩

/-! ## §2 The labels: the loop's family and the trip chain -/

/-- the loop's label: rails over the declared `D+2` cells, the whole record band clean, the
spectator word everywhere else -/
def labL (D cl dlogBase cb z x : Nat) (q : Nat) : Bool :=
  if dlogBase ≤ q ∧ q < dlogBase + 3 * (D + 2) then
    (if (q - dlogBase) % 3 = 1 then x.testBit ((q - dlogBase) / 3) else false)
  else if cb ≤ q ∧ q < cb + (D - cl) * (D + cl - 2) then false
  else z.testBit q

/-- the register value after `k` trips -/
def valT (D cl modulus x0 : Nat) : Nat → Nat
  | 0 => x0
  | k + 1 => loop2StepNat cl modulus (valT D cl modulus x0 k) (D - 1 - k)

theorem valT_eq_foldl (D cl modulus x0 : Nat) : ∀ k, valT D cl modulus x0 k =
    (List.range k).foldl (fun x t ↦ loop2StepNat cl modulus x (D - 1 - t)) x0
  | 0 => rfl
  | k + 1 => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← valT_eq_foldl]
    rfl

/-- the label after `k` trips -/
def labT (D cl modulus dlogBase cb : Nat) (k : Nat) (p : Nat × Nat) : Nat → Bool :=
  labL D cl dlogBase cb p.1 (valT D cl modulus p.2 k)

/-- trip `k`'s record base -/
def cbAt (D cb k : Nat) : Nat := cb + bandOffset (l2W D) k

theorem cbAt_succ (D cb k : Nat) : cbAt D cb (k + 1) = cbAt D cb k + (2 * (D - 3 - k) + 3) := by
  unfold cbAt bandOffset l2W
  rw [Finset.sum_range_succ, Nat.add_assoc]

theorem cbAt_layout (D cb k : Nat) (hk : k + 2 ≤ D) : cbAt D cb k = cb + k * (2 * D - 2 - k) := by
  unfold cbAt
  rw [show bandOffset (l2W D) k = bandOffset (fun j ↦ 2 * (D - 3 - j) + 3) k from rfl,
    bandOffset_is_the_prog_layout D k hk]

theorem cbAt_le_band (D cl cb k : Nat) (hcl : 2 ≤ cl) (hclD : cl ≤ D) (hk : k ≤ D - cl) :
    cbAt D cb k ≤ cb + (D - cl) * (D + cl - 2) := by
  rw [cbAt_layout D cb k (by omega)]
  rcases k with _ | k
  · simp
  · have := l2_band_mono D cl k hcl hclD (by omega); omega

/-! ### the step's arithmetic, by bits -/

/-- the low `n+1` bits after the subtraction, from the low `n+1` bits of the operand only -/
def lowY (cl md x n : Nat) : Nat :=
  (x % 2 ^ (n + 1) + (2 ^ (n + 1) - l2thrNat cl md n)) % 2 ^ (n + 1)

theorem lowY_mod (cl md x n : Nat) : lowY cl md (x % 2 ^ (n + 2)) n = lowY cl md x n := by
  unfold lowY
  rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (Nat.le_succ (n + 1)))]

/-- every bit of `loop2Step`: the low `n` from the fix, bit `n` from the subtraction, the rest
from the operand -/
theorem loop2StepNat_testBit (cl md x n : Nat) (hthr : l2thrNat cl md n < 2 ^ n) (i : Nat) :
    (loop2StepNat cl md x n).testBit i =
      if i < n then
        ((lowY cl md x n % 2 ^ n + (if (lowY cl md x n).testBit n then l2thrNat cl md n else 0))
          % 2 ^ n).testBit i
      else if i = n then (lowY cl md x n).testBit n
      else x.testBit i := by
  have hlow : lowY cl md x n < 2 ^ (n + 1) := Nat.mod_lt _ (by positivity)
  set Y := (x - x % 2 ^ (n + 1)) + lowY cl md x n with hY
  have hR : loop2StepNat cl md x n = (Y - Y % 2 ^ n) +
      (Y % 2 ^ n + (if Y.testBit n then l2thrNat cl md n else 0)) % 2 ^ n :=
    (loop2Step_is_composite cl md x n hthr).symm
  have hYlow : ∀ j, j < n + 1 → Y.testBit j = (lowY cl md x n).testBit j := by
    intro j hj
    rw [hY, testBit_split (n + 1) _ _ j (sub_mod_zero x (n + 1)) hlow, ite_eq_left hj]
  have hYhigh : ∀ j, n + 1 ≤ j → Y.testBit j = x.testBit j := by
    intro j hj
    rw [hY, testBit_split (n + 1) _ _ j (sub_mod_zero x (n + 1)) hlow, ite_eq_right (by omega)]
    exact ConstAdderMaps.testBit_sub_low x (n + 1) j hj
  have hYmod : Y % 2 ^ n = lowY cl md x n % 2 ^ n := by
    have hA : (x - x % 2 ^ (n + 1)) % 2 ^ n = 0 :=
      Nat.mod_eq_zero_of_dvd
        (Nat.dvd_trans (pow_dvd_pow 2 (Nat.le_succ n)) (Nat.dvd_sub_mod x))
    rw [hY, Nat.add_mod, hA, Nat.zero_add, Nat.mod_mod]
  rw [hR, testBit_split n _ _ i (sub_mod_zero Y n) (Nat.mod_lt _ (by positivity))]
  by_cases hi : i < n
  · rw [ite_eq_left hi, ite_eq_left hi, hYmod, hYlow n (by omega)]
  · rw [ite_eq_right hi, ite_eq_right hi, ConstAdderMaps.testBit_sub_low Y n i (by omega)]
    by_cases hin : i = n
    · rw [ite_eq_left hin, hin, hYlow n (by omega)]
    · rw [ite_eq_right hin, hYhigh i (by omega)]

theorem loop2StepNat_testBit_high (cl md x n : Nat) (hthr : l2thrNat cl md n < 2 ^ n) (i : Nat)
    (hi : n + 1 ≤ i) : (loop2StepNat cl md x n).testBit i = x.testBit i := by
  rw [loop2StepNat_testBit cl md x n hthr i, ite_eq_right (by omega), ite_eq_right (by omega)]

theorem loop2StepNat_testBit_mod (cl md x n : Nat) (hthr : l2thrNat cl md n < 2 ^ n) (i : Nat)
    (hi : i < n + 2) :
    (loop2StepNat cl md (x % 2 ^ (n + 2)) n).testBit i = (loop2StepNat cl md x n).testBit i := by
  rw [loop2StepNat_testBit cl md _ n hthr i, loop2StepNat_testBit cl md x n hthr i, lowY_mod]
  by_cases hi1 : i < n
  · rw [ite_eq_left hi1, ite_eq_left hi1]
  · rw [ite_eq_right hi1, ite_eq_right hi1]
    by_cases hin : i = n
    · rw [ite_eq_left hin, ite_eq_left hin]
    · rw [ite_eq_right hin, ite_eq_right hin, Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and]

/-! ### the trip chain of labels -/

theorem labL_high (dim D cl modulus dlogBase cb z x : Nat) (h : Layout dim D cl modulus dlogBase cb)
    (hz : z < 2 ^ dim) (q : Nat) (hq : dim ≤ q) : labL D cl dlogBase cb z x q = false := by
  have := h.records_after; have := h.records_fit
  unfold labL
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hz (Nat.pow_le_pow_right (by norm_num) hq))

/-- a basis label pinned on the step's three rails and record band is the step's input label at
its own spectator bits -/
theorem labS_of_facts (dim dlogBase n cb x : Nat) (f : Nat → Bool)
    (hfit : dlogBase + 3 * (n + 2) ≤ cb ∧ cb + (2 * n - 1) ≤ dim)
    (h0 : ∀ i, i < n + 2 → f (dlogBase + 3 * i) = false)
    (h1 : ∀ i, i < n + 2 → f (dlogBase + (3 * i + 1)) = x.testBit i)
    (h2 : ∀ i, i < n + 2 → f (dlogBase + (3 * i + 2)) = false)
    (hrec : ∀ k, k < 2 * n - 1 → f (cb + k) = false)
    (hhigh : ∀ q, dim ≤ q → f q = false) :
    f = labS dlogBase n cb (bitWord f dim) x := by
  funext q
  unfold labS
  by_cases hq : q < dim
  · by_cases hr : dlogBase ≤ q ∧ q < dlogBase + 3 * (n + 2)
    · rw [ite_eq_left hr]
      rcases (show (q - dlogBase) % 3 = 0 ∨ (q - dlogBase) % 3 = 1 ∨ (q - dlogBase) % 3 = 2 by
        omega) with h | h | h
      · rw [ite_eq_right (by omega)]
        have := h0 ((q - dlogBase) / 3) (by omega)
        rwa [show dlogBase + 3 * ((q - dlogBase) / 3) = q by omega] at this
      · rw [ite_eq_left h]
        have := h1 ((q - dlogBase) / 3) (by omega)
        rwa [show dlogBase + (3 * ((q - dlogBase) / 3) + 1) = q by omega] at this
      · rw [ite_eq_right (by omega)]
        have := h2 ((q - dlogBase) / 3) (by omega)
        rwa [show dlogBase + (3 * ((q - dlogBase) / 3) + 2) = q by omega] at this
    · rw [ite_eq_right hr]
      by_cases hc : cb ≤ q ∧ q < cb + (2 * n - 1)
      · rw [ite_eq_left hc]
        have := hrec (q - cb) (by omega)
        rwa [show cb + (q - cb) = q by omega] at this
      · rw [ite_eq_right hc]
        exact (testBit_bitWord f dim q hq).symm
  · rw [hhigh q (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    exact (testBit_bitWord_high _ _ _ (by omega)).symm

/-- trip `k`'s geometry, from the loop's -/
theorem step_layout (dim D cl modulus dlogBase cb k : Nat) (h : Layout dim D cl modulus dlogBase cb)
    (hk : k < D - cl) :
    HoareLoop2StepCoherent.Layout dim (D - 3 - k + 2) cl modulus dlogBase (cbAt D cb k) := by
  have hcl := h.cl2; have hclD := h.clD; have hmd := h.md_lt
  have hra := h.records_after; have hrf := h.records_fit
  have hcb := cbAt_layout D cb k (by omega)
  have hnext := cbAt_le_band D cl cb (k + 1) hcl hclD (by omega)
  have hsucc := cbAt_succ D cb k
  refine ⟨by omega, by omega, hmd, ?_, by omega, by omega⟩
  -- `modulus * 2^(n-cl) < 2^n` from `modulus < 2^cl`
  calc modulus * 2 ^ (D - 3 - k + 2 - cl) < 2 ^ cl * 2 ^ (D - 3 - k + 2 - cl) :=
        Nat.mul_lt_mul_of_pos_right hmd (Nat.two_pow_pos _)
    _ = 2 ^ (D - 3 - k + 2) := by rw [← pow_add]; congr 1; omega

/-- the loop's label after `k` trips is trip `k`'s step input label at its own spectator bits -/
theorem labT_is_step (dim D cl modulus dlogBase cb k z x0 : Nat)
    (h : Layout dim D cl modulus dlogBase cb) (hk : k < D - cl) (hz : z < 2 ^ dim) :
    labT D cl modulus dlogBase cb k (z, x0) =
      labS dlogBase (D - 3 - k + 2) (cbAt D cb k)
        (bitWord (labT D cl modulus dlogBase cb k (z, x0)) dim)
        (valT D cl modulus x0 k % 2 ^ (D - 3 - k + 2 + 2)) := by
  have hcl := h.cl2; have hclD := h.clD; have hra := h.records_after; have hrf := h.records_fit
  have hcb := cbAt_layout D cb k (by omega)
  have hnext := cbAt_le_band D cl cb (k + 1) hcl hclD (by omega)
  have hsucc := cbAt_succ D cb k
  apply labS_of_facts dim dlogBase (D - 3 - k + 2) (cbAt D cb k) _ _ ⟨by omega, by omega⟩
  · intro i hi; unfold labT labL; rw [ite_eq_left (by omega), ite_eq_right (by omega)]
  · intro i hi; unfold labT labL
    rw [ite_eq_left (by omega), ite_eq_left (by omega), show (dlogBase + (3 * i + 1) - dlogBase) / 3 = i by
      omega, Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and]
  · intro i hi; unfold labT labL; rw [ite_eq_left (by omega), ite_eq_right (by omega)]
  · intro j hj; unfold labT labL; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  · intro q hq; exact labL_high dim D cl modulus dlogBase cb z _ h hz q hq

/-- the step's output label at trip `k` is the loop's label after `k+1` trips -/
theorem labSOut_is_next (dim D cl modulus dlogBase cb k z x0 : Nat)
    (h : Layout dim D cl modulus dlogBase cb) (hk : k < D - cl) (hz : z < 2 ^ dim) :
    labSOut (D - 3 - k + 2) cl modulus dlogBase (cbAt D cb k)
        (bitWord (labT D cl modulus dlogBase cb k (z, x0)) dim)
        (valT D cl modulus x0 k % 2 ^ (D - 3 - k + 2 + 2)) =
      labT D cl modulus dlogBase cb (k + 1) (z, x0) := by
  have hcl := h.cl2; have hclD := h.clD; have hra := h.records_after; have hrf := h.records_fit
  have hcb := cbAt_layout D cb k (by omega)
  have hnext := cbAt_le_band D cl cb (k + 1) hcl hclD (by omega)
  have hsucc := cbAt_succ D cb k
  have hthr : l2thrNat cl modulus (D - 3 - k + 2) < 2 ^ (D - 3 - k + 2) :=
    (step_layout dim D cl modulus dlogBase cb k h hk).thr_lt
  set n := D - 3 - k + 2 with hn
  have hval : valT D cl modulus x0 (k + 1) =
      loop2StepNat cl modulus (valT D cl modulus x0 k) n := by
    show loop2StepNat cl modulus (valT D cl modulus x0 k) (D - 1 - k) = _
    rw [hn]; congr 1; omega
  funext q
  unfold labSOut labS
  by_cases hq : q < dim
  · have hz' : (bitWord (labT D cl modulus dlogBase cb k (z, x0)) dim).testBit q =
        labT D cl modulus dlogBase cb k (z, x0) q := testBit_bitWord _ _ _ hq
    rw [hz']
    unfold labT labL
    rw [hval]
    rcases (show q < dlogBase ∨
        (dlogBase ≤ q ∧ q < dlogBase + 3 * (n + 2) ∧ (q - dlogBase) % 3 = 1) ∨
        (dlogBase ≤ q ∧ q < dlogBase + 3 * (n + 2) ∧ (q - dlogBase) % 3 ≠ 1) ∨
        (dlogBase + 3 * (n + 2) ≤ q ∧ q < dlogBase + 3 * (D + 2) ∧ (q - dlogBase) % 3 = 1) ∨
        (dlogBase + 3 * (n + 2) ≤ q ∧ q < dlogBase + 3 * (D + 2) ∧ (q - dlogBase) % 3 ≠ 1) ∨
        (dlogBase + 3 * (D + 2) ≤ q ∧ q < cbAt D cb k) ∨
        (cbAt D cb k ≤ q ∧ q < cbAt D cb k + (2 * n - 1)) ∨
        (cbAt D cb k + (2 * n - 1) ≤ q ∧ q < cb + (D - cl) * (D + cl - 2)) ∨
        (cb + (D - cl) * (D + cl - 2) ≤ q) by omega) with
      hc | hc | hc | hc | hc | hc | hc | hc | hc
    · simp (disch := omega) only [ite_eq_left, ite_eq_right]
    · simp (disch := omega) only [ite_eq_left]
      exact loop2StepNat_testBit_mod cl modulus _ n hthr _ (by omega)
    · simp (disch := omega) only [ite_eq_left, ite_eq_right]
    · simp (disch := omega) only [ite_eq_left, ite_eq_right]
      exact (loop2StepNat_testBit_high cl modulus _ n hthr _ (by omega)).symm
    · simp (disch := omega) only [ite_eq_left, ite_eq_right]
    · simp (disch := omega) only [ite_eq_left, ite_eq_right]
    · simp (disch := omega) only [ite_eq_left, ite_eq_right]
    · simp (disch := omega) only [ite_eq_left, ite_eq_right]
    · simp (disch := omega) only [ite_eq_left, ite_eq_right]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), testBit_bitWord_high _ _ _ (by omega)]
    exact (labL_high dim D cl modulus dlogBase cb z _ h hz q (by omega)).symm

/-! ## §3 The family as a density -/

abbrev Index := Nat × Nat

def indices (dim D cl modulus : Nat) : Finset Index :=
  (Finset.range (2 ^ dim)).product (Finset.range (modulus * 2 ^ (D - cl)))

def encode (dim : Nat) (p : Index) : Nat := p.1 + 2 ^ dim * p.2

def amplitude (c : Ctx) (dim : Nat) (p : Index) : ℂ := c.lookupAmp "α" (encode dim p)

def contextI (c : Ctx) (p : Index) : Ctx := (c.withVar "z" (p.1 : ℂ)).withVar "x0" (p.2 : ℂ)

def ctxC (c : Ctx) (a e : ℂ) : Ctx := (c.withVar "z" a).withVar "x0" e

theorem mem_indices (dim D cl modulus : Nat) (p : Index) :
    p ∈ indices dim D cl modulus ↔ p.1 < 2 ^ dim ∧ p.2 < modulus * 2 ^ (D - cl) := by
  simp only [indices, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_range]

theorem ctxC_values (c : Ctx) (dim D cl modulus dlogBase cb : Nat)
    (hv : Values c dim D cl modulus dlogBase cb) (a e : ℂ) :
    Values (ctxC c a e) dim D cl modulus dlogBase cb :=
  values_withVar _ _ _ _ _ _ _ (values_withVar _ _ _ _ _ _ _ hv "z" (by decide) _) "x0"
    (by decide) _

theorem contextI_values (c : Ctx) (dim D cl modulus dlogBase cb : Nat)
    (hv : Values c dim D cl modulus dlogBase cb) (p : Index) :
    Values (contextI c p) dim D cl modulus dlogBase cb :=
  ctxC_values c dim D cl modulus dlogBase cb hv _ _

theorem contextI_z (c : Ctx) (p : Index) : (contextI c p).lookupVar "z" = (p.1 : ℂ) := by
  simp [contextI, Ctx.withVar, Ctx.lookupVar]

theorem contextI_x0 (c : Ctx) (p : Index) : (contextI c p).lookupVar "x0" = (p.2 : ℂ) := by
  simp [contextI, Ctx.withVar, Ctx.lookupVar]

theorem family_vector (F : Nat) (c : Ctx) (dim D cl modulus dlogBase cb : Nat)
    (hv : Values c dim D cl modulus dlogBase cb) (h : Layout dim D cl modulus dlogBase cb)
    (w : Writer) (hw : isBasisWriter w = true) :
    Ket.toVec gDefs F c dim (family w) =
      ∑ p ∈ indices dim D cl modulus, amplitude c dim p •
        f_to_vec dim (basisOf gDefs F (contextI c p) w (fun _ ↦ false)) := by
  have hcl := h.clD; have h2 : 2 ≤ D + cl := by have := h.cl2; omega
  simp only [family]
  rw [sum_toVec _ _ _ _ _ _ _ _
    (valN_pow _ _ _ _ _ 2 dim (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hv.hdim))]
  simp only [indices, Finset.product_eq_sprod, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro z _
  have hvz := values_withVar c dim D cl modulus dlogBase cb hv "z" (by decide) (z : ℂ)
  rw [sum_toVec _ _ _ _ _ _ _ _ (ends_value F _ dim D cl modulus dlogBase cb hvz hcl h2).2.2.2.2]
  apply Finset.sum_congr rfl
  intro x _
  rw [toVec_smul, toVec_of_isBasis _ _ _ _ _ hw]
  have hindex : SExpr.evalF gDefs F ((c.withVar "z" (z : ℂ)).withVar "x0" (x : ℂ)) ampIdx =
      (encode dim (z, x) : ℂ) := by
    apply evalF_add_nat
    · exact valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar])
    · apply evalF_mul_nat
      · exact valN_pow _ _ _ _ _ 2 dim (evalF_lit_any _ _ _ _)
          (valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar] using! hv.hdim))
      · exact valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar])
  change SExpr.evalF gDefs F _ (.amp "α" ampIdx) • _ = _
  rw [SExpr.evalF, hindex, toN_natCast]
  rfl

theorem family_density (F : Nat) (c : Ctx) (dim D cl modulus dlogBase cb : Nat)
    (hv : Values c dim D cl modulus dlogBase cb) (h : Layout dim D cl modulus dlogBase cb)
    (w : Writer) (hw : isBasisWriter w = true) :
    PreparedState gDefs F c dim { ket := family w } =
      superOf dim (indices dim D cl modulus) (amplitude c dim)
        (fun p ↦ basisOf gDefs F (contextI c p) w (fun _ ↦ false)) := by
  change Ket.toVec _ _ _ _ _ * (Ket.toVec _ _ _ _ _)ᴴ = _
  rw [family_vector F c dim D cl modulus dlogBase cb hv h w hw]
  exact (superOf_eq_ket _ _ _ _).symm

/-! ### the writers' wires -/

theorem rail_wires (F : Nat) (c : Ctx) (dim D cl modulus dlogBase cb : Nat)
    (hv : Values c dim D cl modulus dlogBase cb) (r : Nat) :
    Band.wires gDefs F c (rail r) = strideWires (dlogBase + r) 3 (D + 2) := by
  have hb := valN_var gDefs F c "dlogBase" dlogBase hv.hdb
  have he : SExpr.evalF gDefs F c railEnd = ((dlogBase + 3 * (D + 2) : Nat) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _ hb (evalF_mul_nat _ _ _ _ _ 3 (D + 2) (evalF_lit_any _ _ _ _)
      (evalF_add_nat _ _ _ _ _ D 2 (valN_var _ _ _ _ _ hv.hD) (evalF_lit_any _ _ _ _)))
  have hlo : SExpr.evalF gDefs F c (if r = 0 then .var "dlogBase" else
      .add (.var "dlogBase") (.lit r)) = ((dlogBase + r : Nat) : ℂ) := by
    by_cases hr : r = 0
    · subst hr; simpa using! hb
    · rw [ite_eq_right hr]; exact evalF_add_nat _ _ _ _ _ _ _ hb (evalF_lit_any _ _ _ _)
  have hhi : SExpr.evalF gDefs F c (if r = 0 then railEnd else .add railEnd (.lit r)) =
      ((dlogBase + 3 * (D + 2) + r : Nat) : ℂ) := by
    by_cases hr : r = 0
    · subst hr; simpa using! he
    · rw [ite_eq_right hr]; exact evalF_add_nat _ _ _ _ _ _ _ he (evalF_lit_any _ _ _ _)
  rw [rail, wires_strided_q _ _ _ _ _ _ (dlogBase + r) (dlogBase + 3 * (D + 2) + r) 3 hlo hhi
    (evalF_lit_any _ _ _ _) (by decide),
    show dlogBase + 3 * (D + 2) + r - (dlogBase + r) + 3 - 1 = 3 * (D + 2) + 3 - 1 by omega,
    stride_cells (D + 2) 3 (by decide)]

def inputList (dim D cl dlogBase cb : Nat) : List Nat :=
  (((((strideWires 0 1 dlogBase ++ strideWires (dlogBase + 0) 3 (D + 2)) ++
    strideWires (dlogBase + 1) 3 (D + 2)) ++ strideWires (dlogBase + 2) 3 (D + 2)) ++
    strideWires (dlogBase + 3 * (D + 2)) 1 (cb - (dlogBase + 3 * (D + 2)))) ++
    strideWires cb 1 (cb + (D - cl) * (D + cl - 2) - cb)) ++
    strideWires (cb + (D - cl) * (D + cl - 2)) 1 (dim - (cb + (D - cl) * (D + cl - 2)))

def outputList (dim D cl dlogBase cb : Nat) : List Nat :=
  ((((strideWires 0 1 dlogBase ++ strideWires (dlogBase + 0) 3 (D + 2)) ++
    strideWires (dlogBase + 1) 3 (D + 2)) ++ strideWires (dlogBase + 2) 3 (D + 2)) ++
    strideWires (dlogBase + 3 * (D + 2)) 1 (cb - (dlogBase + 3 * (D + 2)))) ++
    strideWires (cb + (D - cl) * (D + cl - 2)) 1 (dim - (cb + (D - cl) * (D + cl - 2)))

theorem core_wires (F : Nat) (c : Ctx) (dim D cl modulus dlogBase cb : Nat)
    (hv : Values c dim D cl modulus dlogBase cb) (hcl : cl ≤ D) (h2 : 2 ≤ D + cl) (e : SExpr) :
    Writer.wires gDefs F c (core e) =
      (((strideWires 0 1 dlogBase ++ strideWires (dlogBase + 0) 3 (D + 2)) ++
        strideWires (dlogBase + 1) 3 (D + 2)) ++ strideWires (dlogBase + 2) 3 (D + 2)) ++
        strideWires (dlogBase + 3 * (D + 2)) 1 (cb - (dlogBase + 3 * (D + 2))) := by
  obtain ⟨hb, he, hc, _, _⟩ := ends_value F c dim D cl modulus dlogBase cb hv hcl h2
  have s0 := wires_range_q gDefs F c (.lit 0) (.var "dlogBase") 0 dlogBase (evalF_lit_any _ _ _ _) hb
  have s1 := wires_range_q gDefs F c railEnd recStart (dlogBase + 3 * (D + 2)) cb he hc
  simp only [core, spect0, spectW, Writer.wires, rail_wires F c dim D cl modulus dlogBase cb hv,
    s0, s1, Nat.sub_zero, List.append_assoc]

theorem input_wires (F : Nat) (c : Ctx) (dim D cl modulus dlogBase cb : Nat)
    (hv : Values c dim D cl modulus dlogBase cb) (hcl : cl ≤ D) (h2 : 2 ≤ D + cl) :
    Writer.wires gDefs F c input = inputList dim D cl dlogBase cb := by
  obtain ⟨_, _, hc, hce, _⟩ := ends_value F c dim D cl modulus dlogBase cb hv hcl h2
  have sr := wires_range_q gDefs F c recStart recEnd cb (cb + (D - cl) * (D + cl - 2)) hc hce
  have st := wires_range_q gDefs F c recEnd (.var "dim") (cb + (D - cl) * (D + cl - 2)) dim hce
    (valN_var _ _ _ _ _ hv.hdim)
  simp only [input, spectW, Writer.wires, core_wires F c dim D cl modulus dlogBase cb hv hcl h2,
    sr, st, inputList, List.append_assoc]

theorem output_wires (F : Nat) (c : Ctx) (dim D cl modulus dlogBase cb : Nat)
    (hv : Values c dim D cl modulus dlogBase cb) (hcl : cl ≤ D) (h2 : 2 ≤ D + cl) :
    Writer.wires gDefs F c output = outputList dim D cl dlogBase cb := by
  obtain ⟨_, _, _, hce, _⟩ := ends_value F c dim D cl modulus dlogBase cb hv hcl h2
  have st := wires_range_q gDefs F c recEnd (.var "dim") (cb + (D - cl) * (D + cl - 2)) dim hce
    (valN_var _ _ _ _ _ hv.hdim)
  simp only [output, spectW, Writer.wires, core_wires F c dim D cl modulus dlogBase cb hv hcl h2,
    st, outputList, List.append_assoc]

theorem input_covers (dim D cl modulus dlogBase cb : Nat) (h : Layout dim D cl modulus dlogBase cb)
    (q : Nat) (hq : q < dim) : q ∈ inputList dim D cl dlogBase cb := by
  have := h.records_after; have := h.records_fit
  simp only [inputList, List.mem_append, FormalRV.QParamSpec.BasisRail.mem_stride1, mem_stride3]
  omega

theorem output_covers (dim D cl modulus dlogBase cb : Nat)
    (h : Layout dim D cl modulus dlogBase cb) (q : Nat) (hq : q < dim)
    (hrec : ¬ (cb ≤ q ∧ q < cb + (D - cl) * (D + cl - 2))) :
    q ∈ outputList dim D cl dlogBase cb := by
  have := h.records_after; have := h.records_fit
  simp only [outputList, List.mem_append, FormalRV.QParamSpec.BasisRail.mem_stride1, mem_stride3]
  omega

theorem output_no_record (dim D cl modulus dlogBase cb : Nat)
    (h : Layout dim D cl modulus dlogBase cb) (q : Nat) (hq : q ∈ outputList dim D cl dlogBase cb) :
    ¬ (cb ≤ q ∧ q < cb + (D - cl) * (D + cl - 2)) := by
  have := h.records_after; have := h.records_fit
  simp only [outputList, List.mem_append, FormalRV.QParamSpec.BasisRail.mem_stride1, mem_stride3] at hq
  omega

theorem family_mem (F : Nat) (c : Ctx) (dim D cl modulus dlogBase cb : Nat)
    (hv : Values c dim D cl modulus dlogBase cb) (h : Layout dim D cl modulus dlogBase cb)
    (w : Writer) (L : List Nat)
    (hL : ∀ a e : ℂ, Writer.wires gDefs F (ctxC c a e) w = L) (q : Nat) :
    q ∈ Ket.wires gDefs F c (family w) ↔ q ∈ L := by
  have hdim := valN_pow gDefs F c (.lit 2) (.var "dim") 2 dim (evalF_lit_any _ _ _ _)
    (valN_var _ _ _ _ _ hv.hdim)
  simp only [family, Ket.wires, List.mem_flatMap]
  constructor
  · rintro ⟨a, _, e, _, hq⟩
    rwa [show (c.withVar "z" a).withVar "x0" e = ctxC c a e from rfl, hL] at hq
  · intro hq
    refine ⟨0, ?_, 0, ?_, ?_⟩
    · simp only [valN_toN hdim, List.bind_eq_flatMap, List.pure_def, List.mem_flatMap,
        List.mem_range, List.mem_singleton]
      exact ⟨0, Nat.two_pow_pos _, by simp⟩
    · have hvz := values_withVar c dim D cl modulus dlogBase cb hv "z" (by decide) 0
      have h2 : 2 ≤ D + cl := by have := h.cl2; omega
      simp only [valN_toN (ends_value F _ dim D cl modulus dlogBase cb hvz h.clD h2).2.2.2.2,
        List.bind_eq_flatMap, List.pure_def, List.mem_flatMap, List.mem_range, List.mem_singleton]
      exact ⟨0, Nat.mul_pos h.md_pos (Nat.two_pow_pos _), by simp⟩
    · rwa [show (c.withVar "z" (0 : ℂ)).withVar "x0" (0 : ℂ) = ctxC c 0 0 from rfl, hL]

theorem input_names_all (F : Nat) (c : Ctx) (dim D cl modulus dlogBase cb : Nat)
    (hv : Values c dim D cl modulus dlogBase cb) (h : Layout dim D cl modulus dlogBase cb) :
    restWires dim (Ket.wires gDefs F c (family input)) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro q hq
  obtain ⟨hlt, hno⟩ := mem_restWires _ _ q hq
  apply hno
  rw [family_mem F c dim D cl modulus dlogBase cb hv h _ _ (fun a e ↦ input_wires F _
    dim D cl modulus dlogBase cb (ctxC_values c dim D cl modulus dlogBase cb hv a e) h.clD
    (by have := h.cl2; omega))]
  exact input_covers dim D cl modulus dlogBase cb h q hlt

theorem rest_is_record (F : Nat) (c : Ctx) (dim D cl modulus dlogBase cb : Nat)
    (hv : Values c dim D cl modulus dlogBase cb) (h : Layout dim D cl modulus dlogBase cb)
    (w : Nat) (hw : w ∈ restWires dim (Ket.wires gDefs F c (family output))) :
    cb ≤ w ∧ w < cb + (D - cl) * (D + cl - 2) := by
  obtain ⟨hlt, hno⟩ := mem_restWires _ _ w hw
  by_contra hc
  apply hno
  rw [family_mem F c dim D cl modulus dlogBase cb hv h _ _ (fun a e ↦ output_wires F
    _ dim D cl modulus dlogBase cb (ctxC_values c dim D cl modulus dlogBase cb hv a e) h.clD
    (by have := h.cl2; omega))]
  exact output_covers dim D cl modulus dlogBase cb h w hlt hc

theorem records_rest (F : Nat) (c : Ctx) (dim D cl modulus dlogBase cb : Nat)
    (hv : Values c dim D cl modulus dlogBase cb) (h : Layout dim D cl modulus dlogBase cb)
    (w : Nat) (h1 : cb ≤ w) (h2 : w < cb + (D - cl) * (D + cl - 2)) :
    w ∈ restWires dim (Ket.wires gDefs F c (family output)) := by
  have := h.records_fit
  simp only [restWires, List.mem_filter, List.mem_range, decide_eq_true_eq]
  refine ⟨by omega, fun hw ↦ ?_⟩
  rw [family_mem F c dim D cl modulus dlogBase cb hv h _ _ (fun a e ↦ output_wires F
    _ dim D cl modulus dlogBase cb (ctxC_values c dim D cl modulus dlogBase cb hv a e) h.clD
    (by have := h.cl2; omega))] at hw
  exact output_no_record dim D cl modulus dlogBase cb h w hw ⟨h1, h2⟩

/-! ## §4 The writers on a clean background are the labels -/

theorem input_basis (F : Nat) (c : Ctx) (dim D cl modulus dlogBase cb : Nat)
    (hv : Values c dim D cl modulus dlogBase cb) (h : Layout dim D cl modulus dlogBase cb)
    (z x : Nat) (hz : c.lookupVar "z" = (z : ℂ)) (hx : c.lookupVar "x0" = (x : ℂ))
    (hzlt : z < 2 ^ dim) :
    basisOf gDefs F c input (fun _ ↦ false) = labL D cl dlogBase cb z x := by
  have := h.cl2; have := h.clD; have := h.records_after; have := h.records_fit
  obtain ⟨hb, he, hc, hce, _⟩ := ends_value F c dim D cl modulus dlogBase cb hv h.clD (by omega)
  have hR0 := rail_wires F c dim D cl modulus dlogBase cb hv 0
  have hR1 := rail_wires F c dim D cl modulus dlogBase cb hv 1
  have hR2 := rail_wires F c dim D cl modulus dlogBase cb hv 2
  have s0 := wires_range_q gDefs F c (.lit 0) (.var "dlogBase") 0 dlogBase (evalF_lit_any _ _ _ _) hb
  have s1 := wires_range_q gDefs F c railEnd recStart (dlogBase + 3 * (D + 2)) cb he hc
  have sr := wires_range_q gDefs F c recStart recEnd cb (cb + (D - cl) * (D + cl - 2)) hc hce
  have st := wires_range_q gDefs F c recEnd (.var "dim") (cb + (D - cl) * (D + cl - 2)) dim hce
    (valN_var _ _ _ _ _ hv.hdim)
  have vz : toN (SExpr.evalF gDefs F c (.var "z")) = z := valN_toN (valN_var _ _ _ _ _ hz)
  have vx : toN (SExpr.evalF gDefs F c (.var "x0")) = x := valN_toN (valN_var _ _ _ _ _ hx)
  have vs (lo : SExpr) (l : Nat) (hl : SExpr.evalF gDefs F c lo = (l : ℂ)) :
      toN (SExpr.evalF gDefs F c ((SExpr.var "z").shr lo)) = z / 2 ^ l :=
    valN_toN (valN_shr _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hz) hl)
  have hhigh : ∀ q, dim ≤ q → z.testBit q = false := fun q hq ↦
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hzlt (Nat.pow_le_pow_right (by norm_num) hq))
  funext q
  simp only [input, core, spect0, spectW, basisOf]
  simp only [hR0, hR1, hR2, s0, s1, sr, st, vz, vx, vs _ _ he, vs _ _ hce]
  simp only [writeBits_ite1, writeBits_ite3, clear_ite1, clear_ite3, testBit_div_pow]
  simp only [labL]
  rcases (show q < dlogBase ∨
      (dlogBase ≤ q ∧ q < dlogBase + 3 * (D + 2) ∧ (q - dlogBase) % 3 = 0) ∨
      (dlogBase ≤ q ∧ q < dlogBase + 3 * (D + 2) ∧ (q - dlogBase) % 3 = 1) ∨
      (dlogBase ≤ q ∧ q < dlogBase + 3 * (D + 2) ∧ (q - dlogBase) % 3 = 2) ∨
      (dlogBase + 3 * (D + 2) ≤ q ∧ q < cb) ∨ (cb ≤ q ∧ q < cb + (D - cl) * (D + cl - 2)) ∨
      (cb + (D - cl) * (D + cl - 2) ≤ q ∧ q < dim) ∨ dim ≤ q by omega) with
    h | h | h | h | h | h | h | h <;>
  simp (disch := omega) only [ite_eq_left, ite_eq_right] <;>
  first | rfl | (congr 1; omega) | (rw [hhigh q (by omega)])

/-- the row's fuel: the parsed `pyLoop2` unfolds `D - cl` trips -/
def fuel (F D cl : Nat) : Nat := 2 * (D - cl) + F + 6

/-- the parsed `pyLoop2` is the `D - cl`-fold `loop2Step` value -/
theorem result_value (F : Nat) (c : Ctx) (dim D cl modulus dlogBase cb : Nat)
    (hv : Values c dim D cl modulus dlogBase cb) (hcl : cl ≤ D) (x0 : Nat)
    (hx0 : c.lookupVar "x0" = (x0 : ℂ)) :
    SExpr.evalF gDefs (fuel F D cl) c resultExpr = ((valT D cl modulus x0 (D - cl) : Nat) : ℂ) := by
  rw [valT_eq_foldl]
  exact gPyLoop2_value F c _ _ _ _ D cl modulus x0 (valN_var _ _ _ _ _ hv.hD)
    (valN_var _ _ _ _ _ hv.hcl) (valN_var _ _ _ _ _ hv.hmd) (valN_var _ _ _ _ _ hx0) hcl

theorem output_basis (F : Nat) (c : Ctx) (dim D cl modulus dlogBase cb : Nat)
    (hv : Values c dim D cl modulus dlogBase cb) (h : Layout dim D cl modulus dlogBase cb)
    (z x : Nat) (hz : c.lookupVar "z" = (z : ℂ)) (hx : c.lookupVar "x0" = (x : ℂ))
    (hzlt : z < 2 ^ dim) :
    basisOf gDefs (fuel F D cl) c output (fun _ ↦ false) =
      labL D cl dlogBase cb z (valT D cl modulus x (D - cl)) := by
  have := h.cl2; have := h.clD; have := h.records_after; have := h.records_fit
  obtain ⟨hb, he, hc, hce, _⟩ := ends_value (fuel F D cl) c dim D cl modulus dlogBase cb hv h.clD
    (by omega)
  have hR0 := rail_wires (fuel F D cl) c dim D cl modulus dlogBase cb hv 0
  have hR1 := rail_wires (fuel F D cl) c dim D cl modulus dlogBase cb hv 1
  have hR2 := rail_wires (fuel F D cl) c dim D cl modulus dlogBase cb hv 2
  have s0 := wires_range_q gDefs (fuel F D cl) c (.lit 0) (.var "dlogBase") 0 dlogBase
    (evalF_lit_any _ _ _ _) hb
  have s1 := wires_range_q gDefs (fuel F D cl) c railEnd recStart (dlogBase + 3 * (D + 2)) cb he
    hc
  have st := wires_range_q gDefs (fuel F D cl) c recEnd (.var "dim")
    (cb + (D - cl) * (D + cl - 2)) dim hce (valN_var _ _ _ _ _ hv.hdim)
  have vz : toN (SExpr.evalF gDefs (fuel F D cl) c (.var "z")) = z :=
    valN_toN (valN_var _ _ _ _ _ hz)
  have vr : toN (SExpr.evalF gDefs (fuel F D cl) c resultExpr) = valT D cl modulus x (D - cl) :=
    valN_toN (result_value F c dim D cl modulus dlogBase cb hv h.clD x hx)
  have vs (lo : SExpr) (l : Nat) (hl : SExpr.evalF gDefs (fuel F D cl) c lo = (l : ℂ)) :
      toN (SExpr.evalF gDefs (fuel F D cl) c ((SExpr.var "z").shr lo)) = z / 2 ^ l :=
    valN_toN (valN_shr _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hz) hl)
  have hhigh : ∀ q, dim ≤ q → z.testBit q = false := fun q hq ↦
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hzlt (Nat.pow_le_pow_right (by norm_num) hq))
  funext q
  simp only [output, core, spect0, spectW, basisOf]
  simp only [hR0, hR1, hR2, s0, s1, st, vz, vr, vs _ _ he, vs _ _ hce]
  simp only [writeBits_ite1, writeBits_ite3, clear_ite3, testBit_div_pow]
  simp only [labL]
  rcases (show q < dlogBase ∨
      (dlogBase ≤ q ∧ q < dlogBase + 3 * (D + 2) ∧ (q - dlogBase) % 3 = 0) ∨
      (dlogBase ≤ q ∧ q < dlogBase + 3 * (D + 2) ∧ (q - dlogBase) % 3 = 1) ∨
      (dlogBase ≤ q ∧ q < dlogBase + 3 * (D + 2) ∧ (q - dlogBase) % 3 = 2) ∨
      (dlogBase + 3 * (D + 2) ≤ q ∧ q < cb) ∨ (cb ≤ q ∧ q < cb + (D - cl) * (D + cl - 2)) ∨
      (cb + (D - cl) * (D + cl - 2) ≤ q ∧ q < dim) ∨ dim ≤ q by omega) with
    h | h | h | h | h | h | h | h <;>
  simp (disch := omega) only [ite_eq_left, ite_eq_right] <;>
  first | rfl | (congr 1; omega) | (rw [hhigh q (by omega)])

/-! ## §5 The step row on the loop's superposition (at the fiber amplitude) -/

section StepConsume

theorem step_encode_injective (dim n : Nat) (p q : Nat × Nat)
    (hp : p ∈ HoareLoop2StepCoherent.indices dim n) (hq : q ∈ HoareLoop2StepCoherent.indices dim n)
    (h : HoareLoop2StepCoherent.encode dim p = HoareLoop2StepCoherent.encode dim q) : p = q := by
  rw [HoareLoop2StepCoherent.mem_indices] at hp hq
  unfold HoareLoop2StepCoherent.encode at h
  have h1 : p.1 = q.1 := by
    have := congrArg (· % 2 ^ dim) h
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.1, Nat.mod_eq_of_lt hq.1] using! this
  rw [h1] at h
  exact Prod.ext h1 (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (Nat.add_left_cancel h))

noncomputable def stepFiberAmp (dim : Nat) {ι : Type} (S : Finset ι) (α : ι → ℂ)
    (canon : ι → Nat × Nat) : ℕ → ℂ :=
  fun m ↦ ∑ i ∈ S.filter (fun i ↦ HoareLoop2StepCoherent.encode dim (canon i) = m), α i

theorem step_amplitude_fiber (c : Ctx) (dim n : Nat) {ι : Type} (S : Finset ι) (α : ι → ℂ)
    (canon : ι → Nat × Nat) (hcan : ∀ i ∈ S, canon i ∈ HoareLoop2StepCoherent.indices dim n)
    (p : Nat × Nat)
    (hp : p ∈ HoareLoop2StepCoherent.indices dim n) :
    HoareLoop2StepCoherent.amplitude (ampCtx c (stepFiberAmp dim S α canon)) dim p =
      ∑ i ∈ S.filter (fun i ↦ canon i = p), α i := by
  have : HoareLoop2StepCoherent.amplitude (ampCtx c (stepFiberAmp dim S α canon)) dim p =
      stepFiberAmp dim S α canon (HoareLoop2StepCoherent.encode dim p) := by
    simp [HoareLoop2StepCoherent.amplitude, ampCtx, Ctx.lookupAmp]
  rw [this]
  unfold stepFiberAmp
  congr 1
  ext i
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hi, he⟩; exact ⟨hi, step_encode_injective dim n _ _ (hcan i hi) hp he⟩
  · rintro ⟨hi, he⟩; exact ⟨hi, by rw [he]⟩

/-- the step's `requires` from its geometry -/
theorem step_requires_of_layout (F : Nat) (c : Ctx) (dim n cl modulus dlogBase cb : Nat)
    (hv : HoareLoop2StepCoherent.Values c dim n cl modulus dlogBase cb)
    (h : HoareLoop2StepCoherent.Layout dim n cl modulus dlogBase cb) :
    SProp'.holds gDefs F c stepRow.requires := by
  have hn := valN_var gDefs F c "n" n hv.hn
  have hcl := valN_var gDefs F c "cl" cl hv.hcl
  obtain ⟨_, he, hcb, hce, ht⟩ :=
    HoareLoop2StepCoherent.ends_value F c dim n cl modulus dlogBase cb hv
    (by have := h.width; omega) h.cl_le
  exact ⟨holds_le _ _ _ _ _ 2 n (evalF_lit_any _ _ _ _) hn h.width,
    holds_le _ _ _ _ _ cl n hcl hn h.cl_le,
    holds_lt _ _ _ _ _ modulus (2 ^ cl) (valN_var _ _ _ _ _ hv.hmd)
      (valN_pow _ _ _ _ _ 2 cl (evalF_lit_any _ _ _ _) hcl) h.md_lt,
    holds_lt _ _ _ _ _ _ (2 ^ n) ht (valN_pow _ _ _ _ _ 2 n (evalF_lit_any _ _ _ _) hn) h.thr_lt,
    holds_le _ _ _ _ _ _ _ he hcb h.records_after,
    holds_le _ _ _ _ _ _ _ hce (valN_var _ _ _ _ _ hv.hdim) h.records_fit⟩

theorem step_prepared_input (F : Nat) (c : Ctx) (dim n cl modulus dlogBase cb : Nat)
    (hv : HoareLoop2StepCoherent.Values c dim n cl modulus dlogBase cb)
    (h : HoareLoop2StepCoherent.Layout dim n cl modulus dlogBase cb)
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (canon : ι → Nat × Nat)
    (hcan : ∀ i ∈ S, canon i ∈ HoareLoop2StepCoherent.indices dim n) (Fl : ι → Nat → Bool)
    (hF : ∀ i ∈ S, Fl i = labS dlogBase n cb (canon i).1 (canon i).2) :
    PreparedState gDefs (F + 4) (ampCtx c (stepFiberAmp dim S α canon)) dim
      { ket := HoareLoop2StepCoherent.family HoareLoop2StepCoherent.input } =
      superOf dim S α Fl := by
  set g := stepFiberAmp dim S α canon with hg
  have hvc := HoareLoop2StepCoherent.values_amps c dim n cl modulus dlogBase cb hv g
  rw [HoareLoop2StepCoherent.family_density (F + 4) (ampCtx c g) dim n cl modulus dlogBase cb hvc
    HoareLoop2StepCoherent.input rfl]
  rw [superOf_reindex dim S (HoareLoop2StepCoherent.indices dim n) α Fl
    (fun p ↦ basisOf gDefs (F + 4) (HoareLoop2StepCoherent.contextI (ampCtx c g) p)
      HoareLoop2StepCoherent.input (fun _ ↦ false)) canon hcan
    (fun i hi ↦ ?_)]
  · exact FormalRV.Shor.ProgramAdapters.CircPairRail.superOf_congr_amp dim _ _ _ _
      (fun p hp ↦ step_amplitude_fiber c dim n S α canon hcan p hp)
  · have hp := hcan i hi
    rw [HoareLoop2StepCoherent.mem_indices] at hp
    dsimp only
    rw [HoareLoop2StepCoherent.input_basis (F + 4) _ dim n cl modulus dlogBase cb
      (HoareLoop2StepCoherent.contextI_values (ampCtx c g) dim n cl modulus dlogBase cb hvc
        (canon i)) h _ _
      (HoareLoop2StepCoherent.contextI_z _ _) (HoareLoop2StepCoherent.contextI_x _ _) hp.1, hF i hi]

theorem step_prepared_output (F : Nat) (c : Ctx) (dim n cl modulus dlogBase cb : Nat)
    (hv : HoareLoop2StepCoherent.Values c dim n cl modulus dlogBase cb)
    (h : HoareLoop2StepCoherent.Layout dim n cl modulus dlogBase cb)
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (canon : ι → Nat × Nat)
    (hcan : ∀ i ∈ S, canon i ∈ HoareLoop2StepCoherent.indices dim n) :
    PreparedState gDefs (F + 4) (ampCtx c (stepFiberAmp dim S α canon)) dim
      { ket := HoareLoop2StepCoherent.family HoareLoop2StepCoherent.output } =
      superOf dim S α (fun i ↦ labSOut n cl modulus dlogBase cb (canon i).1 (canon i).2) := by
  set g := stepFiberAmp dim S α canon with hg
  have hvc := HoareLoop2StepCoherent.values_amps c dim n cl modulus dlogBase cb hv g
  rw [HoareLoop2StepCoherent.family_density (F + 4) (ampCtx c g) dim n cl modulus dlogBase cb hvc
    HoareLoop2StepCoherent.output rfl]
  rw [superOf_reindex dim S (HoareLoop2StepCoherent.indices dim n) α _
    (fun p ↦ basisOf gDefs (F + 4) (HoareLoop2StepCoherent.contextI (ampCtx c g) p)
      HoareLoop2StepCoherent.output (fun _ ↦ false)) canon hcan
    (fun i hi ↦ ?_)]
  · exact FormalRV.Shor.ProgramAdapters.CircPairRail.superOf_congr_amp dim _ _ _ _
      (fun p hp ↦ step_amplitude_fiber c dim n S α canon hcan p hp)
  · have hp := hcan i hi
    rw [HoareLoop2StepCoherent.mem_indices] at hp
    dsimp only
    rw [HoareLoop2StepCoherent.output_basis F _ dim n cl modulus dlogBase cb
      (HoareLoop2StepCoherent.contextI_values (ampCtx c g) dim n cl modulus dlogBase cb hvc
        (canon i)) h _ _
      (HoareLoop2StepCoherent.contextI_z _ _) (HoareLoop2StepCoherent.contextI_x _ _) hp.1]

/-- the step's `Block` at the fiber amplitude reads the loop's state after the trip off the
step's `ensures`; forgets any list containing the trip's record band -/
theorem step_on_superposition (F : Nat) (c : Ctx) (dim n cl modulus dlogBase cb : Nat)
    (hv : HoareLoop2StepCoherent.Values c dim n cl modulus dlogBase cb)
    (h : HoareLoop2StepCoherent.Layout dim n cl modulus dlogBase cb)
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (canon : ι → Nat × Nat)
    (hcan : ∀ i ∈ S, canon i ∈ HoareLoop2StepCoherent.indices dim n) (Fl : ι → Nat → Bool)
    (hF : ∀ i ∈ S, Fl i = labS dlogBase n cb (canon i).1 (canon i).2)
    (rs : List Nat) (hrs : ∀ w, cb ≤ w → w < cb + 2 * n - 1 → w ∈ rs)
    (C : BaseCom dim) (hB : Block stepRow gDefs (F + 4) c dim C) :
    forgetRest dim rs (c_eval C (superOf dim S α Fl)) =
      forgetRest dim rs (superOf dim S α
        (fun i ↦ labSOut n cl modulus dlogBase cb (canon i).1 (canon i).2)) := by
  set g := stepFiberAmp dim S α canon with hg
  set cc : Ctx := ampCtx c g with hcc
  have hvc : HoareLoop2StepCoherent.Values cc dim n cl modulus dlogBase cb :=
    HoareLoop2StepCoherent.values_amps c dim n cl modulus dlogBase cb hv g
  have hBA : BlockAt stepRow gDefs (F + 4) cc dim C := by
    unfold Block at hB
    rw [HoareLoop2StepCoherent.binders_shape] at hB
    simp only [underBinders] at hB
    exact hB g (step_requires_of_layout (F + 4) cc dim n cl modulus dlogBase cb hvc h)
  have hin := step_prepared_input F c dim n cl modulus dlogBase cb hv h S α canon hcan Fl hF
  have hout := step_prepared_output F c dim n cl modulus dlogBase cb hv h S α canon hcan
  have hA : AssertionHolds gDefs (F + 4) cc dim stepRow.assumes (superOf dim S α Fl) := by
    rw [HoareLoop2StepCoherent.source_fields.1]
    show satisfiesKetStab gDefs (F + 4) cc dim
      (HoareLoop2StepCoherent.family HoareLoop2StepCoherent.input) _
    unfold satisfiesKetStab
    rw [HoareLoop2StepCoherent.input_names_all (F + 4) cc dim n cl modulus dlogBase cb hvc h, ← hin]
    rfl
  have hE := hBA _ hA
  rw [HoareLoop2StepCoherent.source_fields.2] at hE
  change satisfiesKetStab gDefs (F + 4) cc dim
    (HoareLoop2StepCoherent.family HoareLoop2StepCoherent.output) _ at hE
  unfold satisfiesKetStab at hE
  change forgetRest dim _ _ = forgetRest dim _ (PreparedState gDefs (F + 4) cc dim
    { ket := HoareLoop2StepCoherent.family HoareLoop2StepCoherent.output }) at hE
  rw [hout] at hE
  set rsRow := restWires dim (Ket.wires gDefs (F + 4) cc
    (HoareLoop2StepCoherent.family HoareLoop2StepCoherent.output)) with hrow
  have hsub : ∀ w ∈ rsRow, w ∈ rs := fun w hw ↦ by
    obtain ⟨h1, h2⟩ :=
      HoareLoop2StepCoherent.rest_is_record (F + 4) cc dim n cl modulus dlogBase cb hvc h w hw
    exact hrs w h1 h2
  have hfit : ∀ w ∈ rsRow, w < dim := restWires_lt _ _
  rw [← forgetRest_absorb_subset dim rsRow rs hsub hfit, hE,
    forgetRest_absorb_subset dim rsRow rs hsub hfit]

end StepConsume

/-! ## §6 The trips: the step row, one trip at a time -/

/-- the loop's context for trip `k`'s step -/
def stepCtx (c : Ctx) (D cb k : Nat) : Ctx :=
  (c.withVar "n" ((D - 3 - k + 2 : Nat) : ℂ)).withVar "cb" ((cbAt D cb k : Nat) : ℂ)

theorem stepCtx_values (c : Ctx) (dim D cl modulus dlogBase cb k : Nat)
    (hv : Values c dim D cl modulus dlogBase cb) :
    HoareLoop2StepCoherent.Values (stepCtx c D cb k) dim (D - 3 - k + 2) cl modulus dlogBase
      (cbAt D cb k) :=
  ⟨by simpa [stepCtx, Ctx.withVar, Ctx.lookupVar] using! hv.hdim,
    by simp [stepCtx, Ctx.withVar, Ctx.lookupVar],
    by simpa [stepCtx, Ctx.withVar, Ctx.lookupVar] using! hv.hcl,
    by simpa [stepCtx, Ctx.withVar, Ctx.lookupVar] using! hv.hmd,
    by simpa [stepCtx, Ctx.withVar, Ctx.lookupVar] using! hv.hdb,
    by simp [stepCtx, Ctx.withVar, Ctx.lookupVar]⟩

/-- the loop's trip `k` is the step's lowered body at trip `k`'s values -/
theorem cell_eq (dim D cl modulus dlogBase cb k : Nat) :
    l2Cell dim D cl modulus dlogBase cb k =
      HoareLoop2StepCoherent.command dim (D - 3 - k + 2) cl modulus dlogBase (cbAt D cb k) := rfl


/-! ## §7 The prepared row, the block, the parsed contract -/

/-- the lowered body: the chain of the trips (`gLoop2_lower`) -/
noncomputable def command (dim D cl modulus dlogBase cb : Nat) : BaseCom dim :=
  comAsc (l2Cell dim D cl modulus dlogBase cb) (D - cl)


#verify_clean source_fields
#verify_clean binders_shape
#verify_clean loop2StepNat_testBit
#verify_clean labSOut_is_next
#verify_clean step_on_superposition

end FormalRV.Audit.Gidney2025.HoareLoop2Coherent
