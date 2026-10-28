import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop2.Composition.HoareUnloop2StepCoherent
import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop2.Composition.Unloop2Row
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop2.State.Loop2LoopValue
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop2.Composition.Loop2Inverse

/-!
# Coherent gUnloop2 row: fields, labels, family and trips

This module keeps the source interfaces, lowering, geometry and label algebra of the coherent `gUnloop2` row.
It binds the row's fields (`source_fields`, `binders_shape`) and geometry (`Layout`, `layout_of_requires`),
defines the loop's labels and trip chain (`labL`, `labU`, `cbAt`; `valU_last` shows that after every trip the
register is back to `x0`), reads the family as a density (`family_vector`, `family_density`) and the writers
on a clean background as the labels (`input_basis`, `output_basis`), consumes the reverse step row on the
loop's superposition (`step_on_superposition`), and identifies each trip with the reverse step's lowered body
(`cell_eq`). It contains no caller proof that uses a callee body or callee-body locality, and none of the
semantic claims that depended on such proofs; the composition is to be rebuilt through parsed
pre/postconditions.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareUnloop2Coherent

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
open HoareUnloop2StepCoherent (stepRow labS labSOut borrow borrow_testBit x2
  unloop2StepNat_testBit)
open Unloop2Row (u2Cell u2W u2M gUnloop2_lower u2_bandOffset_is_the_prog_layout)
open Loop2Arith (l2thrNat loop2StepNat unloop2StepNat thr_lt_of_modulus_lt)
open Loop2LoopValue (gPyLoop2_value)
open Loop2Inverse (pyUnloop2_inverts_pyLoop2)

/-! ## §1 THE ROW -/

def railEnd : SExpr := .add (.var "dlogBase") (.mul (.lit 3) (.add (.var "D") (.lit 2)))
def recStart : SExpr := .var "cb"
def bandW : SExpr :=
  .mul (.sub (.var "D") (.var "cl")) (.sub (.add (.var "D") (.var "cl")) (.lit 2))
def recEnd : SExpr := .add (.var "cb") bandW

def rail (r : Nat) : Band :=
  .strided .q (if r = 0 then .var "dlogBase" else .add (.var "dlogBase") (.lit r))
    (if r = 0 then railEnd else .add railEnd (.lit r)) (.lit 3)

def pyExpr : SExpr := .app "pyLoop2" [.var "D", .var "cl", .var "modulus", .var "x0"]

def spectW (lo hi : SExpr) : Writer := .ketE ((SExpr.var "z").shr lo) (.range .q lo hi)
def spect0 : Writer := .ketE (.var "z") (.range .q (.lit 0) (.var "dlogBase"))

def core (d : SExpr) : Writer :=
  (((spect0.tensor (.ketConst false (rail 0))).tensor (.ketE d (rail 1))).tensor
    (.ketConst false (rail 2))).tensor (spectW railEnd recStart)

def input : Writer :=
  ((core pyExpr).tensor (.ketConst false (.range .q recStart recEnd))).tensor
    (spectW recEnd (.var "dim"))
def output : Writer := (core (.var "x0")).tensor (spectW recEnd (.var "dim"))

def ampIdx : SExpr := .add (.var "z") (.mul (.pow (.lit 2) (.var "dim")) (.var "x0"))

def family (w : Writer) : Ket :=
  .sum "z" (.pow (.lit 2) (.var "dim"))
    (.sum "x0" (.pow (.lit 2) (.var "D")) (.smul (.amp "α" ampIdx) (.w w)))

qparmspec_def loopRow from "FormalRV/Audit/Gidney2025/Gidney2025.prog" for "gUnloop2"

theorem source_fields :
    loopRow.assumes = some { ket := family input } ∧
    loopRow.ensures = some { ket := family output } := ⟨rfl, rfl⟩

theorem binders_shape : loopRow.binders = [("α", none)] := rfl

theorem outcomes_shape : loopRow.outcomes = Outcomes.none := rfl

structure Layout (dim D cl modulus dlogBase cb : Nat) : Prop where
  cl2 : 2 ≤ cl
  clD : cl ≤ D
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
  exact ⟨by simpa [Ctx.withVar, Ctx.lookupVar, h1, Ne.symm h1] using hv.hdim,
    by simpa [Ctx.withVar, Ctx.lookupVar, h2, Ne.symm h2] using hv.hD,
    by simpa [Ctx.withVar, Ctx.lookupVar, h3, Ne.symm h3] using hv.hcl,
    by simpa [Ctx.withVar, Ctx.lookupVar, h4, Ne.symm h4] using hv.hmd,
    by simpa [Ctx.withVar, Ctx.lookupVar, h5, Ne.symm h5] using hv.hdb,
    by simpa [Ctx.withVar, Ctx.lookupVar, h6, Ne.symm h6] using hv.hcb⟩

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
    SExpr.evalF gDefs F c (.pow (.lit 2) (.var "D")) = ((2 ^ D : Nat) : ℂ) := by
  have hb := valN_var gDefs F c "dlogBase" dlogBase hv.hdb
  have hD := valN_var gDefs F c "D" D hv.hD
  have hc := valN_var gDefs F c "cl" cl hv.hcl
  refine ⟨hb, evalF_add_nat _ _ _ _ _ _ _ hb (evalF_mul_nat _ _ _ _ _ 3 (D + 2) (evalF_lit_any _ _ _ _)
      (evalF_add_nat _ _ _ _ _ _ _ hD (evalF_lit_any _ _ _ _))), valN_var _ _ _ _ _ hv.hcb, ?_,
    valN_pow _ _ _ _ _ 2 D (evalF_lit_any _ _ _ _) hD⟩
  exact evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hv.hcb)
    (evalF_mul_nat _ _ _ _ _ (D - cl) (D + cl - 2) (valN_sub _ _ _ _ _ D cl hD hc hcl)
      (valN_sub _ _ _ _ _ (D + cl) 2 (evalF_add_nat _ _ _ _ _ _ _ hD hc) (evalF_lit_any _ _ _ _) h2))

theorem layout_of_requires (F : Nat) (c : Ctx) (dim D cl modulus dlogBase cb : Nat)
    (hv : Values c dim D cl modulus dlogBase cb)
    (hr : SProp'.holds gDefs F c loopRow.requires) : Layout dim D cl modulus dlogBase cb := by
  have hD := valN_var gDefs F c "D" D hv.hD
  have hc := valN_var gDefs F c "cl" cl hv.hcl
  have hcl2 : 2 ≤ cl := le_of_holds _ _ _ _ _ 2 cl (evalF_lit_any _ _ _ _) hc hr.1
  have hclD : cl ≤ D := le_of_holds _ _ _ _ _ cl D hc hD hr.2.1
  obtain ⟨_, he, hcb, hce, _⟩ := ends_value F c dim D cl modulus dlogBase cb hv hclD (by omega)
  exact ⟨hcl2, hclD,
    lt_of_holds _ _ _ _ _ modulus (2 ^ cl) (valN_var _ _ _ _ _ hv.hmd)
      (valN_pow _ _ _ _ _ 2 cl (evalF_lit_any _ _ _ _) hc) hr.2.2.1,
    le_of_holds _ _ _ _ _ _ _ hce (valN_var _ _ _ _ _ hv.hdim) hr.2.2.2.1,
    le_of_holds _ _ _ _ _ _ _ he hcb hr.2.2.2.2⟩

/-! ## §2 The labels: the loop's family and the trip chain -/

def labL (D cl dlogBase cb z x : Nat) (q : Nat) : Bool :=
  if dlogBase ≤ q ∧ q < dlogBase + 3 * (D + 2) then
    (if (q - dlogBase) % 3 = 1 then x.testBit ((q - dlogBase) / 3) else false)
  else if cb ≤ q ∧ q < cb + (D - cl) * (D + cl - 2) then false
  else z.testBit q

/-- the forward loop's value (the parsed `pyLoop2`), the rail's content on entry -/
def valF (D cl modulus x0 : Nat) : Nat :=
  (List.range (D - cl)).foldl (fun x t ↦ loop2StepNat cl modulus x (D - 1 - t)) x0

/-- the register value after `k` reverse trips -/
def valU (D cl modulus x0 : Nat) : Nat → Nat
  | 0 => valF D cl modulus x0
  | k + 1 => unloop2StepNat cl modulus (valU D cl modulus x0 k) (cl + k)

theorem valU_eq_foldl (D cl modulus x0 : Nat) : ∀ k, valU D cl modulus x0 k =
    (List.range k).foldl (fun y t ↦ unloop2StepNat cl modulus y (cl + t)) (valF D cl modulus x0)
  | 0 => rfl
  | k + 1 => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← valU_eq_foldl]
    rfl

/-- after every trip the register is back to `x0` -/
theorem valU_last (D cl modulus x0 : Nat) (hclD : cl ≤ D) : valU D cl modulus x0 (D - cl) = x0 := by
  rw [valU_eq_foldl, valF]
  exact pyUnloop2_inverts_pyLoop2 D cl modulus x0 hclD

def labU (D cl modulus dlogBase cb : Nat) (k : Nat) (p : Nat × Nat) : Nat → Bool :=
  labL D cl dlogBase cb p.1 (valU D cl modulus p.2 k)

/-- trip `k`'s record base -/
def cbAt (cl cb k : Nat) : Nat := cb + bandOffset (u2W cl) k

theorem cbAt_succ (cl cb k : Nat) : cbAt cl cb (k + 1) = cbAt cl cb k + (2 * (cl + k - 2) + 3) := by
  unfold cbAt bandOffset u2W u2M
  rw [Finset.sum_range_succ, Nat.add_assoc]

theorem cbAt_layout (cl cb k : Nat) (hcl : 2 ≤ cl) : cbAt cl cb k = cb + k * (2 * cl + k - 2) := by
  unfold cbAt
  rw [u2_bandOffset_is_the_prog_layout cl hcl k]

theorem cbAt_le_band (D cl cb k : Nat) (hcl : 2 ≤ cl) (hclD : cl ≤ D) (hk : k ≤ D - cl) :
    cbAt cl cb k ≤ cb + (D - cl) * (D + cl - 2) := by
  rw [cbAt_layout cl cb k hcl]
  have : k * (2 * cl + k - 2) ≤ (D - cl) * (D + cl - 2) :=
    Nat.mul_le_mul hk (by omega)
  omega

/-! ### the reverse step's arithmetic, by bits -/

theorem borrow_testBit_mod (n cl modulus x i : Nat) (hi : i < n + 1) :
    (borrow n cl modulus (x % 2 ^ (n + 2))).testBit i = (borrow n cl modulus x).testBit i := by
  have hbit : (x % 2 ^ (n + 2)).testBit n = x.testBit n := by
    rw [Nat.testBit_mod_two_pow, decide_eq_true (by omega : n < n + 2), Bool.true_and]
  have hbit' : (x % 2 ^ (n + 2)).testBit i = x.testBit i := by
    rw [Nat.testBit_mod_two_pow, decide_eq_true (by omega : i < n + 2), Bool.true_and]
  have hmod : x % 2 ^ (n + 2) % 2 ^ n = x % 2 ^ n :=
    Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega : n ≤ n + 2))
  rw [borrow_testBit, borrow_testBit, hmod, hbit, hbit']

theorem x2_mod (n cl modulus x : Nat) : x2 n cl modulus (x % 2 ^ (n + 2)) = x2 n cl modulus x := by
  unfold x2
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hi : i < n + 1
  · rw [decide_eq_true hi, Bool.true_and, Bool.true_and, borrow_testBit_mod n cl modulus x i hi]
  · rw [decide_eq_false hi, Bool.false_and, Bool.false_and]

theorem unloop2StepNat_testBit_high (n cl modulus x : Nat) (hthr : l2thrNat cl modulus n < 2 ^ n)
    (i : Nat) (hi : n + 1 ≤ i) : (unloop2StepNat cl modulus x n).testBit i = x.testBit i := by
  rw [unloop2StepNat_testBit n cl modulus x hthr i, if_neg (by omega)]

theorem unloop2StepNat_testBit_mod (n cl modulus x : Nat) (hthr : l2thrNat cl modulus n < 2 ^ n)
    (i : Nat) (hi : i < n + 2) :
    (unloop2StepNat cl modulus (x % 2 ^ (n + 2)) n).testBit i =
      (unloop2StepNat cl modulus x n).testBit i := by
  rw [unloop2StepNat_testBit n cl modulus _ hthr i, unloop2StepNat_testBit n cl modulus x hthr i,
    x2_mod]
  by_cases hi1 : i < n + 1
  · rw [if_pos hi1, if_pos hi1]
  · rw [if_neg hi1, if_neg hi1, Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and]

/-! ### the trip chain of labels -/

theorem labL_high (dim D cl modulus dlogBase cb z x : Nat) (h : Layout dim D cl modulus dlogBase cb)
    (hz : z < 2 ^ dim) (q : Nat) (hq : dim ≤ q) : labL D cl dlogBase cb z x q = false := by
  have := h.records_after; have := h.records_fit
  unfold labL
  rw [if_neg (by omega), if_neg (by omega)]
  exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hz (Nat.pow_le_pow_right (by norm_num) hq))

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
    · rw [if_pos hr]
      rcases (show (q - dlogBase) % 3 = 0 ∨ (q - dlogBase) % 3 = 1 ∨ (q - dlogBase) % 3 = 2 by
        omega) with h | h | h
      · rw [if_neg (by omega)]
        have := h0 ((q - dlogBase) / 3) (by omega)
        rwa [show dlogBase + 3 * ((q - dlogBase) / 3) = q by omega] at this
      · rw [if_pos h]
        have := h1 ((q - dlogBase) / 3) (by omega)
        rwa [show dlogBase + (3 * ((q - dlogBase) / 3) + 1) = q by omega] at this
      · rw [if_neg (by omega)]
        have := h2 ((q - dlogBase) / 3) (by omega)
        rwa [show dlogBase + (3 * ((q - dlogBase) / 3) + 2) = q by omega] at this
    · rw [if_neg hr]
      by_cases hc : cb ≤ q ∧ q < cb + (2 * n - 1)
      · rw [if_pos hc]
        have := hrec (q - cb) (by omega)
        rwa [show cb + (q - cb) = q by omega] at this
      · rw [if_neg hc]
        exact (testBit_bitWord f dim q hq).symm
  · rw [hhigh q (by omega), if_neg (by omega), if_neg (by omega)]
    exact (testBit_bitWord_high _ _ _ (by omega)).symm

/-- trip `k`'s geometry, from the loop's -/
theorem step_layout (dim D cl modulus dlogBase cb k : Nat) (h : Layout dim D cl modulus dlogBase cb)
    (hk : k < D - cl) :
    HoareUnloop2StepCoherent.Layout dim (u2M cl k + 2) cl modulus dlogBase (cbAt cl cb k) := by
  have hcl := h.cl2; have hclD := h.clD; have hra := h.records_after; have hrf := h.records_fit
  have hcb := cbAt_layout cl cb k hcl
  have hnext := cbAt_le_band D cl cb (k + 1) hcl hclD (by omega)
  have hsucc := cbAt_succ cl cb k
  simp only [u2M] at hnext hsucc ⊢
  exact ⟨by omega, by omega, h.md_lt, by omega, by omega⟩

theorem labU_is_step (dim D cl modulus dlogBase cb k z x0 : Nat)
    (h : Layout dim D cl modulus dlogBase cb) (hk : k < D - cl) (hz : z < 2 ^ dim) :
    labU D cl modulus dlogBase cb k (z, x0) =
      labS dlogBase (u2M cl k + 2) (cbAt cl cb k)
        (bitWord (labU D cl modulus dlogBase cb k (z, x0)) dim)
        (valU D cl modulus x0 k % 2 ^ (u2M cl k + 2 + 2)) := by
  have hcl := h.cl2; have hclD := h.clD; have hra := h.records_after; have hrf := h.records_fit
  have hcb := cbAt_layout cl cb k hcl
  have hnext := cbAt_le_band D cl cb (k + 1) hcl hclD (by omega)
  have hsucc := cbAt_succ cl cb k
  simp only [u2M] at hnext hsucc ⊢
  apply labS_of_facts dim dlogBase (cl + k - 2 + 2) (cbAt cl cb k) _ _ ⟨by omega, by omega⟩
  · intro i hi; unfold labU labL; rw [if_pos (by omega), if_neg (by omega)]
  · intro i hi; unfold labU labL
    rw [if_pos (by omega), if_pos (by omega), show (dlogBase + (3 * i + 1) - dlogBase) / 3 = i by
      omega, Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and]
  · intro i hi; unfold labU labL; rw [if_pos (by omega), if_neg (by omega)]
  · intro j hj; unfold labU labL; rw [if_neg (by omega), if_pos (by omega)]
  · intro q hq; exact labL_high dim D cl modulus dlogBase cb z _ h hz q hq

theorem labSOut_is_next (dim D cl modulus dlogBase cb k z x0 : Nat)
    (h : Layout dim D cl modulus dlogBase cb) (hk : k < D - cl) (hz : z < 2 ^ dim) :
    labSOut (u2M cl k + 2) cl modulus dlogBase (cbAt cl cb k)
        (bitWord (labU D cl modulus dlogBase cb k (z, x0)) dim)
        (valU D cl modulus x0 k % 2 ^ (u2M cl k + 2 + 2)) =
      labU D cl modulus dlogBase cb (k + 1) (z, x0) := by
  have hcl := h.cl2; have hclD := h.clD; have hra := h.records_after; have hrf := h.records_fit
  have hcb := cbAt_layout cl cb k hcl
  have hnext := cbAt_le_band D cl cb (k + 1) hcl hclD (by omega)
  have hsucc := cbAt_succ cl cb k
  have hthr : l2thrNat cl modulus (u2M cl k + 2) < 2 ^ (u2M cl k + 2) :=
    (step_layout dim D cl modulus dlogBase cb k h hk).thr_lt
  simp only [u2M] at hnext hsucc hthr ⊢
  set n := cl + k - 2 + 2 with hn
  have hval : valU D cl modulus x0 (k + 1) =
      unloop2StepNat cl modulus (valU D cl modulus x0 k) n := by
    show unloop2StepNat cl modulus (valU D cl modulus x0 k) (cl + k) = _
    rw [hn]; congr 1; omega
  funext q
  unfold labSOut labS
  by_cases hq : q < dim
  · have hz' : (bitWord (labU D cl modulus dlogBase cb k (z, x0)) dim).testBit q =
        labU D cl modulus dlogBase cb k (z, x0) q := testBit_bitWord _ _ _ hq
    rw [hz']
    unfold labU labL
    rw [hval]
    rcases (show q < dlogBase ∨
        (dlogBase ≤ q ∧ q < dlogBase + 3 * (n + 2) ∧ (q - dlogBase) % 3 = 1) ∨
        (dlogBase ≤ q ∧ q < dlogBase + 3 * (n + 2) ∧ (q - dlogBase) % 3 ≠ 1) ∨
        (dlogBase + 3 * (n + 2) ≤ q ∧ q < dlogBase + 3 * (D + 2) ∧ (q - dlogBase) % 3 = 1) ∨
        (dlogBase + 3 * (n + 2) ≤ q ∧ q < dlogBase + 3 * (D + 2) ∧ (q - dlogBase) % 3 ≠ 1) ∨
        (dlogBase + 3 * (D + 2) ≤ q ∧ q < cbAt cl cb k) ∨
        (cbAt cl cb k ≤ q ∧ q < cbAt cl cb k + (2 * n - 1)) ∨
        (cbAt cl cb k + (2 * n - 1) ≤ q ∧ q < cb + (D - cl) * (D + cl - 2)) ∨
        (cb + (D - cl) * (D + cl - 2) ≤ q) by omega) with
      hc | hc | hc | hc | hc | hc | hc | hc | hc
    · simp (disch := omega) only [if_pos, if_neg]
    · simp (disch := omega) only [if_pos, if_neg]
      exact unloop2StepNat_testBit_mod n cl modulus _ hthr _ (by omega)
    · simp (disch := omega) only [if_pos, if_neg]
    · simp (disch := omega) only [if_pos, if_neg]
      exact (unloop2StepNat_testBit_high n cl modulus _ hthr _ (by omega)).symm
    · simp (disch := omega) only [if_pos, if_neg]
    · simp (disch := omega) only [if_pos, if_neg]
    · simp (disch := omega) only [if_pos, if_neg]
    · simp (disch := omega) only [if_pos, if_neg]
    · simp (disch := omega) only [if_pos, if_neg]
  · rw [if_neg (by omega), if_neg (by omega), testBit_bitWord_high _ _ _ (by omega)]
    exact (labL_high dim D cl modulus dlogBase cb z _ h hz q (by omega)).symm

/-! ## §3 The family as a density -/

abbrev Index := Nat × Nat

def indices (dim D : Nat) : Finset Index :=
  (Finset.range (2 ^ dim)).product (Finset.range (2 ^ D))

def encode (dim : Nat) (p : Index) : Nat := p.1 + 2 ^ dim * p.2

def amplitude (c : Ctx) (dim : Nat) (p : Index) : ℂ := c.lookupAmp "α" (encode dim p)

def contextI (c : Ctx) (p : Index) : Ctx := (c.withVar "z" (p.1 : ℂ)).withVar "x0" (p.2 : ℂ)

def ctxC (c : Ctx) (a e : ℂ) : Ctx := (c.withVar "z" a).withVar "x0" e

theorem mem_indices (dim D : Nat) (p : Index) :
    p ∈ indices dim D ↔ p.1 < 2 ^ dim ∧ p.2 < 2 ^ D := by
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
    (hv : Values c dim D cl modulus dlogBase cb) (w : Writer) (hw : isBasisWriter w = true) :
    Ket.toVec gDefs F c dim (family w) =
      ∑ p ∈ indices dim D, amplitude c dim p •
        f_to_vec dim (basisOf gDefs F (contextI c p) w (fun _ ↦ false)) := by
  simp only [family]
  rw [sum_toVec _ _ _ _ _ _ _ _
    (valN_pow _ _ _ _ _ 2 dim (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hv.hdim))]
  simp only [indices, Finset.product_eq_sprod, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro z _
  have hD : (c.withVar "z" (z : ℂ)).lookupVar "D" = (D : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using hv.hD
  rw [sum_toVec _ _ _ _ _ _ _ _ (valN_pow _ _ _ _ _ 2 D (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hD))]
  apply Finset.sum_congr rfl
  intro x _
  rw [toVec_smul, toVec_of_isBasis _ _ _ _ _ hw]
  have hindex : SExpr.evalF gDefs F ((c.withVar "z" (z : ℂ)).withVar "x0" (x : ℂ)) ampIdx =
      (encode dim (z, x) : ℂ) := by
    apply evalF_add_nat
    · exact valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar])
    · apply evalF_mul_nat
      · exact valN_pow _ _ _ _ _ 2 dim (evalF_lit_any _ _ _ _)
          (valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar] using hv.hdim))
      · exact valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar])
  change SExpr.evalF gDefs F _ (.amp "α" ampIdx) • _ = _
  rw [SExpr.evalF, hindex, toN_natCast]
  rfl

theorem family_density (F : Nat) (c : Ctx) (dim D cl modulus dlogBase cb : Nat)
    (hv : Values c dim D cl modulus dlogBase cb) (w : Writer) (hw : isBasisWriter w = true) :
    PreparedState gDefs F c dim { ket := family w } =
      superOf dim (indices dim D) (amplitude c dim)
        (fun p ↦ basisOf gDefs F (contextI c p) w (fun _ ↦ false)) := by
  change Ket.toVec _ _ _ _ _ * (Ket.toVec _ _ _ _ _)ᴴ = _
  rw [family_vector F c dim D cl modulus dlogBase cb hv w hw]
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
    · subst hr; simpa using hb
    · rw [if_neg hr]; exact evalF_add_nat _ _ _ _ _ _ _ hb (evalF_lit_any _ _ _ _)
  have hhi : SExpr.evalF gDefs F c (if r = 0 then railEnd else .add railEnd (.lit r)) =
      ((dlogBase + 3 * (D + 2) + r : Nat) : ℂ) := by
    by_cases hr : r = 0
    · subst hr; simpa using he
    · rw [if_neg hr]; exact evalF_add_nat _ _ _ _ _ _ _ he (evalF_lit_any _ _ _ _)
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
    (hv : Values c dim D cl modulus dlogBase cb) (w : Writer) (L : List Nat)
    (hL : ∀ a e : ℂ, Writer.wires gDefs F (ctxC c a e) w = L) (q : Nat) :
    q ∈ Ket.wires gDefs F c (family w) ↔ q ∈ L := by
  have hdim := valN_pow gDefs F c (.lit 2) (.var "dim") 2 dim (evalF_lit_any _ _ _ _)
    (valN_var _ _ _ _ _ hv.hdim)
  have hD : ∀ a : ℂ, (c.withVar "z" a).lookupVar "D" = (D : ℂ) := fun a ↦
    (values_withVar c dim D cl modulus dlogBase cb hv "z" (by decide) a).hD
  simp only [family, Ket.wires, List.mem_flatMap]
  constructor
  · rintro ⟨a, _, e, _, hq⟩
    rwa [show (c.withVar "z" a).withVar "x0" e = ctxC c a e from rfl, hL] at hq
  · intro hq
    refine ⟨0, ?_, 0, ?_, ?_⟩
    · simp only [valN_toN hdim, List.bind_eq_flatMap, List.pure_def, List.mem_flatMap,
        List.mem_range, List.mem_singleton]
      exact ⟨0, Nat.two_pow_pos _, by simp⟩
    · simp only [valN_toN (valN_pow gDefs F _ (.lit 2) (.var "D") 2 D (evalF_lit_any _ _ _ _)
        (valN_var _ _ _ _ _ (hD 0))), List.bind_eq_flatMap, List.pure_def, List.mem_flatMap,
        List.mem_range, List.mem_singleton]
      exact ⟨0, Nat.two_pow_pos _, by simp⟩
    · rwa [show (c.withVar "z" (0 : ℂ)).withVar "x0" (0 : ℂ) = ctxC c 0 0 from rfl, hL]

theorem input_names_all (F : Nat) (c : Ctx) (dim D cl modulus dlogBase cb : Nat)
    (hv : Values c dim D cl modulus dlogBase cb) (h : Layout dim D cl modulus dlogBase cb) :
    restWires dim (Ket.wires gDefs F c (family input)) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro q hq
  obtain ⟨hlt, hno⟩ := mem_restWires _ _ q hq
  apply hno
  rw [family_mem F c dim D cl modulus dlogBase cb hv _ _ (fun a e ↦ input_wires F _ dim D cl
    modulus dlogBase cb (ctxC_values c dim D cl modulus dlogBase cb hv a e) h.clD
    (by have := h.cl2; omega))]
  exact input_covers dim D cl modulus dlogBase cb h q hlt

theorem rest_is_record (F : Nat) (c : Ctx) (dim D cl modulus dlogBase cb : Nat)
    (hv : Values c dim D cl modulus dlogBase cb) (h : Layout dim D cl modulus dlogBase cb)
    (w : Nat) (hw : w ∈ restWires dim (Ket.wires gDefs F c (family output))) :
    cb ≤ w ∧ w < cb + (D - cl) * (D + cl - 2) := by
  obtain ⟨hlt, hno⟩ := mem_restWires _ _ w hw
  by_contra hc
  apply hno
  rw [family_mem F c dim D cl modulus dlogBase cb hv _ _ (fun a e ↦ output_wires F _ dim D cl
    modulus dlogBase cb (ctxC_values c dim D cl modulus dlogBase cb hv a e) h.clD
    (by have := h.cl2; omega))]
  exact output_covers dim D cl modulus dlogBase cb h w hlt hc

theorem records_rest (F : Nat) (c : Ctx) (dim D cl modulus dlogBase cb : Nat)
    (hv : Values c dim D cl modulus dlogBase cb) (h : Layout dim D cl modulus dlogBase cb)
    (w : Nat) (h1 : cb ≤ w) (h2 : w < cb + (D - cl) * (D + cl - 2)) :
    w ∈ restWires dim (Ket.wires gDefs F c (family output)) := by
  have := h.records_fit
  simp only [restWires, List.mem_filter, List.mem_range, decide_eq_true_eq]
  refine ⟨by omega, fun hw ↦ ?_⟩
  rw [family_mem F c dim D cl modulus dlogBase cb hv _ _ (fun a e ↦ output_wires F _ dim D cl
    modulus dlogBase cb (ctxC_values c dim D cl modulus dlogBase cb hv a e) h.clD
    (by have := h.cl2; omega))] at hw
  exact output_no_record dim D cl modulus dlogBase cb h w hw ⟨h1, h2⟩

/-! ## §4 The writers on a clean background are the labels -/

/-- the row's fuel: the parsed `pyLoop2` in the `assumes` unfolds `D - cl` trips -/
def fuel (F D cl : Nat) : Nat := 2 * (D - cl) + F + 6

theorem entry_value (F : Nat) (c : Ctx) (dim D cl modulus dlogBase cb : Nat)
    (hv : Values c dim D cl modulus dlogBase cb) (hcl : cl ≤ D) (x0 : Nat)
    (hx0 : c.lookupVar "x0" = (x0 : ℂ)) :
    SExpr.evalF gDefs (fuel F D cl) c pyExpr = ((valF D cl modulus x0 : Nat) : ℂ) :=
  gPyLoop2_value F c _ _ _ _ D cl modulus x0 (valN_var _ _ _ _ _ hv.hD)
    (valN_var _ _ _ _ _ hv.hcl) (valN_var _ _ _ _ _ hv.hmd) (valN_var _ _ _ _ _ hx0) hcl

theorem input_basis (F : Nat) (c : Ctx) (dim D cl modulus dlogBase cb : Nat)
    (hv : Values c dim D cl modulus dlogBase cb) (h : Layout dim D cl modulus dlogBase cb)
    (z x : Nat) (hz : c.lookupVar "z" = (z : ℂ)) (hx : c.lookupVar "x0" = (x : ℂ))
    (hzlt : z < 2 ^ dim) :
    basisOf gDefs (fuel F D cl) c input (fun _ ↦ false) =
      labL D cl dlogBase cb z (valF D cl modulus x) := by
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
  have sr := wires_range_q gDefs (fuel F D cl) c recStart recEnd cb
    (cb + (D - cl) * (D + cl - 2)) hc hce
  have st := wires_range_q gDefs (fuel F D cl) c recEnd (.var "dim")
    (cb + (D - cl) * (D + cl - 2)) dim hce (valN_var _ _ _ _ _ hv.hdim)
  have vz : toN (SExpr.evalF gDefs (fuel F D cl) c (.var "z")) = z :=
    valN_toN (valN_var _ _ _ _ _ hz)
  have vr : toN (SExpr.evalF gDefs (fuel F D cl) c pyExpr) = valF D cl modulus x :=
    valN_toN (entry_value F c dim D cl modulus dlogBase cb hv h.clD x hx)
  have vs (lo : SExpr) (l : Nat) (hl : SExpr.evalF gDefs (fuel F D cl) c lo = (l : ℂ)) :
      toN (SExpr.evalF gDefs (fuel F D cl) c ((SExpr.var "z").shr lo)) = z / 2 ^ l :=
    valN_toN (valN_shr _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hz) hl)
  have hhigh : ∀ q, dim ≤ q → z.testBit q = false := fun q hq ↦
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hzlt (Nat.pow_le_pow_right (by norm_num) hq))
  funext q
  simp only [input, core, spect0, spectW, basisOf]
  simp only [hR0, hR1, hR2, s0, s1, sr, st, vz, vr, vs _ _ he, vs _ _ hce]
  simp only [writeBits_ite1, writeBits_ite3, clear_ite1, clear_ite3, testBit_div_pow]
  simp only [labL]
  rcases (show q < dlogBase ∨
      (dlogBase ≤ q ∧ q < dlogBase + 3 * (D + 2) ∧ (q - dlogBase) % 3 = 0) ∨
      (dlogBase ≤ q ∧ q < dlogBase + 3 * (D + 2) ∧ (q - dlogBase) % 3 = 1) ∨
      (dlogBase ≤ q ∧ q < dlogBase + 3 * (D + 2) ∧ (q - dlogBase) % 3 = 2) ∨
      (dlogBase + 3 * (D + 2) ≤ q ∧ q < cb) ∨ (cb ≤ q ∧ q < cb + (D - cl) * (D + cl - 2)) ∨
      (cb + (D - cl) * (D + cl - 2) ≤ q ∧ q < dim) ∨ dim ≤ q by omega) with
    h | h | h | h | h | h | h | h <;>
  simp (disch := omega) only [if_pos, if_neg] <;>
  first | rfl | (congr 1; omega) | (rw [hhigh q (by omega)])

theorem output_basis (F : Nat) (c : Ctx) (dim D cl modulus dlogBase cb : Nat)
    (hv : Values c dim D cl modulus dlogBase cb) (h : Layout dim D cl modulus dlogBase cb)
    (z x : Nat) (hz : c.lookupVar "z" = (z : ℂ)) (hx : c.lookupVar "x0" = (x : ℂ))
    (hzlt : z < 2 ^ dim) :
    basisOf gDefs F c output (fun _ ↦ false) = labL D cl dlogBase cb z x := by
  have := h.cl2; have := h.clD; have := h.records_after; have := h.records_fit
  obtain ⟨hb, he, hc, hce, _⟩ := ends_value F c dim D cl modulus dlogBase cb hv h.clD (by omega)
  have hR0 := rail_wires F c dim D cl modulus dlogBase cb hv 0
  have hR1 := rail_wires F c dim D cl modulus dlogBase cb hv 1
  have hR2 := rail_wires F c dim D cl modulus dlogBase cb hv 2
  have s0 := wires_range_q gDefs F c (.lit 0) (.var "dlogBase") 0 dlogBase (evalF_lit_any _ _ _ _) hb
  have s1 := wires_range_q gDefs F c railEnd recStart (dlogBase + 3 * (D + 2)) cb he hc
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
  simp only [output, core, spect0, spectW, basisOf]
  simp only [hR0, hR1, hR2, s0, s1, st, vz, vx, vs _ _ he, vs _ _ hce]
  simp only [writeBits_ite1, writeBits_ite3, clear_ite3, testBit_div_pow]
  simp only [labL]
  rcases (show q < dlogBase ∨
      (dlogBase ≤ q ∧ q < dlogBase + 3 * (D + 2) ∧ (q - dlogBase) % 3 = 0) ∨
      (dlogBase ≤ q ∧ q < dlogBase + 3 * (D + 2) ∧ (q - dlogBase) % 3 = 1) ∨
      (dlogBase ≤ q ∧ q < dlogBase + 3 * (D + 2) ∧ (q - dlogBase) % 3 = 2) ∨
      (dlogBase + 3 * (D + 2) ≤ q ∧ q < cb) ∨ (cb ≤ q ∧ q < cb + (D - cl) * (D + cl - 2)) ∨
      (cb + (D - cl) * (D + cl - 2) ≤ q ∧ q < dim) ∨ dim ≤ q by omega) with
    h | h | h | h | h | h | h | h <;>
  simp (disch := omega) only [if_pos, if_neg] <;>
  first | rfl | (congr 1; omega) | (rw [hhigh q (by omega)])

/-! ## §5 The reverse step row on the loop's superposition (at the fiber amplitude) -/

section StepConsume

theorem step_encode_injective (dim n : Nat) (p q : Nat × Nat)
    (hp : p ∈ HoareUnloop2StepCoherent.indices dim n)
    (hq : q ∈ HoareUnloop2StepCoherent.indices dim n)
    (h : HoareUnloop2StepCoherent.encode dim p = HoareUnloop2StepCoherent.encode dim q) :
    p = q := by
  rw [HoareUnloop2StepCoherent.mem_indices] at hp hq
  unfold HoareUnloop2StepCoherent.encode at h
  have h1 : p.1 = q.1 := by
    have := congrArg (· % 2 ^ dim) h
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.1, Nat.mod_eq_of_lt hq.1] using this
  rw [h1] at h
  exact Prod.ext h1 (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (Nat.add_left_cancel h))

noncomputable def stepFiberAmp (dim : Nat) {ι : Type} (S : Finset ι) (α : ι → ℂ)
    (canon : ι → Nat × Nat) : ℕ → ℂ :=
  fun m ↦ ∑ i ∈ S.filter (fun i ↦ HoareUnloop2StepCoherent.encode dim (canon i) = m), α i

theorem step_amplitude_fiber (c : Ctx) (dim n : Nat) {ι : Type} (S : Finset ι) (α : ι → ℂ)
    (canon : ι → Nat × Nat) (hcan : ∀ i ∈ S, canon i ∈ HoareUnloop2StepCoherent.indices dim n)
    (p : Nat × Nat) (hp : p ∈ HoareUnloop2StepCoherent.indices dim n) :
    HoareUnloop2StepCoherent.amplitude (ampCtx c (stepFiberAmp dim S α canon)) dim p =
      ∑ i ∈ S.filter (fun i ↦ canon i = p), α i := by
  have : HoareUnloop2StepCoherent.amplitude (ampCtx c (stepFiberAmp dim S α canon)) dim p =
      stepFiberAmp dim S α canon (HoareUnloop2StepCoherent.encode dim p) := by
    simp [HoareUnloop2StepCoherent.amplitude, ampCtx, Ctx.lookupAmp]
  rw [this]
  unfold stepFiberAmp
  congr 1
  ext i
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hi, he⟩; exact ⟨hi, step_encode_injective dim n _ _ (hcan i hi) hp he⟩
  · rintro ⟨hi, he⟩; exact ⟨hi, by rw [he]⟩

theorem step_prepared_input (F : Nat) (c : Ctx) (dim n cl modulus dlogBase cb : Nat)
    (hv : HoareUnloop2StepCoherent.Values c dim n cl modulus dlogBase cb)
    (h : HoareUnloop2StepCoherent.Layout dim n cl modulus dlogBase cb)
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (canon : ι → Nat × Nat)
    (hcan : ∀ i ∈ S, canon i ∈ HoareUnloop2StepCoherent.indices dim n) (Fl : ι → Nat → Bool)
    (hF : ∀ i ∈ S, Fl i = labS dlogBase n cb (canon i).1 (canon i).2) :
    PreparedState gDefs (F + 4) (ampCtx c (stepFiberAmp dim S α canon)) dim
      { ket := HoareUnloop2StepCoherent.family HoareUnloop2StepCoherent.input } =
      superOf dim S α Fl := by
  set g := stepFiberAmp dim S α canon with hg
  have hvc := HoareUnloop2StepCoherent.values_amps c dim n cl modulus dlogBase cb hv g
  rw [HoareUnloop2StepCoherent.family_density (F + 4) (ampCtx c g) dim n cl modulus dlogBase cb hvc
    HoareUnloop2StepCoherent.input rfl]
  rw [superOf_reindex dim S (HoareUnloop2StepCoherent.indices dim n) α Fl
    (fun p ↦ basisOf gDefs (F + 4) (HoareUnloop2StepCoherent.contextI (ampCtx c g) p)
      HoareUnloop2StepCoherent.input (fun _ ↦ false))
    canon hcan (fun i hi ↦ ?_)]
  · exact FormalRV.Shor.ProgramAdapters.CircPairRail.superOf_congr_amp dim _ _ _ _
      (fun p hp ↦ step_amplitude_fiber c dim n S α canon hcan p hp)
  · have hp := hcan i hi
    rw [HoareUnloop2StepCoherent.mem_indices] at hp
    dsimp only
    rw [HoareUnloop2StepCoherent.input_basis (F + 4) _ dim n cl modulus dlogBase cb
      (HoareUnloop2StepCoherent.contextI_values (ampCtx c g) dim n cl modulus dlogBase cb hvc
        (canon i)) h _ _ (HoareUnloop2StepCoherent.contextI_z _ _)
      (HoareUnloop2StepCoherent.contextI_x _ _) hp.1, hF i hi]

theorem step_prepared_output (F : Nat) (c : Ctx) (dim n cl modulus dlogBase cb : Nat)
    (hv : HoareUnloop2StepCoherent.Values c dim n cl modulus dlogBase cb)
    (h : HoareUnloop2StepCoherent.Layout dim n cl modulus dlogBase cb)
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (canon : ι → Nat × Nat)
    (hcan : ∀ i ∈ S, canon i ∈ HoareUnloop2StepCoherent.indices dim n) :
    PreparedState gDefs (F + 4) (ampCtx c (stepFiberAmp dim S α canon)) dim
      { ket := HoareUnloop2StepCoherent.family HoareUnloop2StepCoherent.output } =
      superOf dim S α (fun i ↦ labSOut n cl modulus dlogBase cb (canon i).1 (canon i).2) := by
  set g := stepFiberAmp dim S α canon with hg
  have hvc := HoareUnloop2StepCoherent.values_amps c dim n cl modulus dlogBase cb hv g
  rw [HoareUnloop2StepCoherent.family_density (F + 4) (ampCtx c g) dim n cl modulus dlogBase cb hvc
    HoareUnloop2StepCoherent.output rfl]
  rw [superOf_reindex dim S (HoareUnloop2StepCoherent.indices dim n) α _
    (fun p ↦ basisOf gDefs (F + 4) (HoareUnloop2StepCoherent.contextI (ampCtx c g) p)
      HoareUnloop2StepCoherent.output (fun _ ↦ false))
    canon hcan (fun i hi ↦ ?_)]
  · exact FormalRV.Shor.ProgramAdapters.CircPairRail.superOf_congr_amp dim _ _ _ _
      (fun p hp ↦ step_amplitude_fiber c dim n S α canon hcan p hp)
  · have hp := hcan i hi
    rw [HoareUnloop2StepCoherent.mem_indices] at hp
    dsimp only
    rw [HoareUnloop2StepCoherent.output_basis F _ dim n cl modulus dlogBase cb
      (HoareUnloop2StepCoherent.contextI_values (ampCtx c g) dim n cl modulus dlogBase cb hvc
        (canon i)) h _ _ (HoareUnloop2StepCoherent.contextI_z _ _)
      (HoareUnloop2StepCoherent.contextI_x _ _) hp.1]

theorem step_on_superposition (F : Nat) (c : Ctx) (dim n cl modulus dlogBase cb : Nat)
    (hv : HoareUnloop2StepCoherent.Values c dim n cl modulus dlogBase cb)
    (h : HoareUnloop2StepCoherent.Layout dim n cl modulus dlogBase cb)
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (canon : ι → Nat × Nat)
    (hcan : ∀ i ∈ S, canon i ∈ HoareUnloop2StepCoherent.indices dim n) (Fl : ι → Nat → Bool)
    (hF : ∀ i ∈ S, Fl i = labS dlogBase n cb (canon i).1 (canon i).2)
    (rs : List Nat) (hrs : ∀ w, cb ≤ w → w < cb + 2 * n - 1 → w ∈ rs)
    (C : BaseCom dim) (hB : Block stepRow gDefs (F + 4) c dim C) :
    forgetRest dim rs (c_eval C (superOf dim S α Fl)) =
      forgetRest dim rs (superOf dim S α
        (fun i ↦ labSOut n cl modulus dlogBase cb (canon i).1 (canon i).2)) := by
  set g := stepFiberAmp dim S α canon with hg
  set cc : Ctx := ampCtx c g with hcc
  have hvc : HoareUnloop2StepCoherent.Values cc dim n cl modulus dlogBase cb :=
    HoareUnloop2StepCoherent.values_amps c dim n cl modulus dlogBase cb hv g
  have hBA : BlockAt stepRow gDefs (F + 4) cc dim C := by
    unfold Block at hB
    rw [HoareUnloop2StepCoherent.binders_shape] at hB
    simp only [underBinders] at hB
    exact hB g
      (HoareUnloop2StepCoherent.requires_of_layout (F + 4) cc dim n cl modulus dlogBase cb hvc h)
  have hin := step_prepared_input F c dim n cl modulus dlogBase cb hv h S α canon hcan Fl hF
  have hout := step_prepared_output F c dim n cl modulus dlogBase cb hv h S α canon hcan
  have hA : AssertionHolds gDefs (F + 4) cc dim stepRow.assumes (superOf dim S α Fl) := by
    rw [HoareUnloop2StepCoherent.source_fields.1]
    show satisfiesKetStab gDefs (F + 4) cc dim
      (HoareUnloop2StepCoherent.family HoareUnloop2StepCoherent.input) _
    unfold satisfiesKetStab
    rw [HoareUnloop2StepCoherent.input_names_all (F + 4) cc dim n cl modulus dlogBase cb hvc h,
      ← hin]
    rfl
  have hE := hBA _ hA
  rw [HoareUnloop2StepCoherent.source_fields.2] at hE
  change satisfiesKetStab gDefs (F + 4) cc dim
    (HoareUnloop2StepCoherent.family HoareUnloop2StepCoherent.output) _ at hE
  unfold satisfiesKetStab at hE
  change forgetRest dim _ _ = forgetRest dim _ (PreparedState gDefs (F + 4) cc dim
    { ket := HoareUnloop2StepCoherent.family HoareUnloop2StepCoherent.output }) at hE
  rw [hout] at hE
  set rsRow := restWires dim (Ket.wires gDefs (F + 4) cc
    (HoareUnloop2StepCoherent.family HoareUnloop2StepCoherent.output)) with hrow
  have hsub : ∀ w ∈ rsRow, w ∈ rs := fun w hw ↦ by
    obtain ⟨h1, h2⟩ :=
      HoareUnloop2StepCoherent.rest_is_record (F + 4) cc dim n cl modulus dlogBase cb hvc h w hw
    exact hrs w h1 h2
  have hfit : ∀ w ∈ rsRow, w < dim := restWires_lt _ _
  rw [← forgetRest_absorb_subset dim rsRow rs hsub hfit, hE,
    forgetRest_absorb_subset dim rsRow rs hsub hfit]

end StepConsume

/-! ## §6 The trips: the step row, one trip at a time -/

def stepCtx (c : Ctx) (cl cb k : Nat) : Ctx :=
  (c.withVar "n" ((u2M cl k + 2 : Nat) : ℂ)).withVar "cb" ((cbAt cl cb k : Nat) : ℂ)

theorem stepCtx_values (c : Ctx) (dim D cl modulus dlogBase cb k : Nat)
    (hv : Values c dim D cl modulus dlogBase cb) :
    HoareUnloop2StepCoherent.Values (stepCtx c cl cb k) dim (u2M cl k + 2) cl modulus dlogBase
      (cbAt cl cb k) :=
  ⟨by simpa [stepCtx, Ctx.withVar, Ctx.lookupVar] using hv.hdim,
    by simp [stepCtx, Ctx.withVar, Ctx.lookupVar],
    by simpa [stepCtx, Ctx.withVar, Ctx.lookupVar] using hv.hcl,
    by simpa [stepCtx, Ctx.withVar, Ctx.lookupVar] using hv.hmd,
    by simpa [stepCtx, Ctx.withVar, Ctx.lookupVar] using hv.hdb,
    by simp [stepCtx, Ctx.withVar, Ctx.lookupVar]⟩

/-- the loop's trip `k` IS the reverse step's lowered body at trip `k`'s values -/
theorem cell_eq (dim cl modulus dlogBase cb k : Nat) :
    u2Cell dim cl modulus dlogBase cb k =
      HoareUnloop2StepCoherent.command dim (u2M cl k + 2) cl modulus dlogBase (cbAt cl cb k) := rfl


/-! ## §7 The prepared row, the block, the parsed contract -/

noncomputable def command (dim D cl modulus dlogBase cb : Nat) : BaseCom dim :=
  comAsc (u2Cell dim cl modulus dlogBase cb) (D - cl)


#verify_clean source_fields
#verify_clean binders_shape
#verify_clean valU_last
#verify_clean labSOut_is_next
#verify_clean step_on_superposition

end FormalRV.Audit.Gidney2025.HoareUnloop2Coherent
