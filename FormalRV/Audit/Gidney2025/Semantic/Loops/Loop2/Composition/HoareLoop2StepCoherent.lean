import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareConstAddConsume
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop2.State.Loop2Value
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.ConstAdderMaps

/-!
# `gLoop2Step` row: writers, labels and family

This module supplies the source interfaces, geometry and label algebra of the parsed `gLoop2Step` row
`stepRow`: its writers and fields (`source_fields`, `input`, `output`, `family`), its layout (`Layout`,
`layout_of_requires`), the step's input label `labS`, its output label `labSOut` and the two leaf labels
it passes through (`labS_is_leaf1`, `labMid_is_leaf2`, `labFin_eq`), the family as a density
(`family_vector`, `family_density`), the writers on a clean background as the labels (`input_basis`,
`output_basis`), and the lowered body as the two placed leaves in sequence (`command`,
`command_is_lowering`). No callee body or callee-body locality is used here; the step's row is composed
from the two leaf rows in `HoareLoop2StepSource`.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareLoop2StepCoherent

open scoped BigOperators ComplexOrder
open FormalRV.Framework FormalRV.Framework.BaseCom Matrix FormalRV.Arithmetic FormalRV.Arithmetic
open FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.CallFrame FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf superOf)
open FormalRV.QParamSpec.BasisForget (mem_restWires restWires_lt)
open ResourceProof (gDefs gGadgets)
open HoarePrepCallCells (amount)
open HoareAddNoCarryCoherent (recs mem_recs)
open HoareConstAddCoherent (labIn labOut LayoutAt labIn_of_facts labOut_flag labOut_rail0 labOut_rail1 labOut_rail2 commandAt context context_values writeBits_ite1 writeBits_ite3 clear_ite1 clear_ite3 testBit_div_pow)
open HoareConstAddConsume (superOf_reindex row_on_superposition placed_const placed_masked)
open ConstAdders (l2D l2P gLoop2Step_lower)
open Loop2Arith (l2thrNat loop2StepNat loop2Step_is_composite)
open ConstAdderMaps (wideAdd wideCond wideAdd_lowbit wideAdd_highbit wideCond_lowbit
  wideCond_highbit testBit_split sub_mod_zero)
open Loop2Arith (gLoop2Step_value)
open FormalRV.QParamSpec.Hoare.FiniteFamilyWriter (sum_toVec)

/-! ## §1 The row -/

def railEnd : SExpr := .add (.var "dlogBase") (.mul (.lit 3) (.add (.var "n") (.lit 2)))
def recStart : SExpr := .var "cb"
def recEnd : SExpr := .sub (.add (.var "cb") (.mul (.lit 2) (.var "n"))) (.lit 1)

/-- rail `r` of the `n+2`-cell register at `dlogBase` -/
def rail (r : Nat) : Band :=
  .strided .q (if r = 0 then .var "dlogBase" else .add (.var "dlogBase") (.lit r))
    (if r = 0 then railEnd else .add railEnd (.lit r)) (.lit 3)

def resultExpr : SExpr := .app "loop2Step" [.var "cl", .var "modulus", .var "x", .var "n"]

def spectW (lo hi : SExpr) : Writer := .ketE ((SExpr.var "z").shr lo) (.range .q lo hi)
def spect0 : Writer := .ketE (.var "z") (.range .q (.lit 0) (.var "dlogBase"))

/-- the writers up to the record band: spectator, the three rails, the slice to the records -/
def core (d : SExpr) : Writer :=
  (((spect0.tensor (.ketConst false (rail 0))).tensor (.ketE d (rail 1))).tensor
    (.ketConst false (rail 2))).tensor (spectW railEnd recStart)

def input : Writer :=
  ((core (.var "x")).tensor (.ketConst false (.range .q recStart recEnd))).tensor
    (spectW recEnd (.var "dim"))
def output : Writer := (core resultExpr).tensor (spectW recEnd (.var "dim"))

def ampIdx : SExpr := .add (.var "z") (.mul (.pow (.lit 2) (.var "dim")) (.var "x"))

def family (w : Writer) : Ket :=
  .sum "z" (.pow (.lit 2) (.var "dim"))
    (.sum "x" (.pow (.lit 2) (.add (.var "n") (.lit 2))) (.smul (.amp "α" ampIdx) (.w w)))

def thrExpr : SExpr := .mul (.var "modulus") (.pow (.lit 2) (.sub (.var "n") (.var "cl")))

qparmspec_def stepRow from "FormalRV/Audit/Gidney2025/Gidney2025.prog" for "gLoop2Step"

theorem source_fields :
    stepRow.assumes = some { ket := family input } ∧
    stepRow.ensures = some { ket := family output } := ⟨rfl, rfl⟩

theorem binders_shape : stepRow.binders = [("α", none)] := rfl

theorem outcomes_shape : stepRow.outcomes = Outcomes.none := rfl

/-- the step's geometry -/
structure Layout (dim n cl modulus dlogBase cb : Nat) : Prop where
  width : 2 ≤ n
  cl_le : cl ≤ n
  md_lt : modulus < 2 ^ cl
  thr_lt : modulus * 2 ^ (n - cl) < 2 ^ n
  records_after : dlogBase + 3 * (n + 2) ≤ cb
  records_fit : cb + 2 * n - 1 ≤ dim

/-- the values a context carries; `z`, `x` are the family's own binders -/
structure Values (c : Ctx) (dim n cl modulus dlogBase cb : Nat) : Prop where
  hdim : c.lookupVar "dim" = (dim : ℂ)
  hn : c.lookupVar "n" = (n : ℂ)
  hcl : c.lookupVar "cl" = (cl : ℂ)
  hmd : c.lookupVar "modulus" = (modulus : ℂ)
  hdb : c.lookupVar "dlogBase" = (dlogBase : ℂ)
  hcb : c.lookupVar "cb" = (cb : ℂ)

theorem values_withVar (c : Ctx) (dim n cl modulus dlogBase cb : Nat)
    (hv : Values c dim n cl modulus dlogBase cb) (s : String)
    (h : s ≠ "dim" ∧ s ≠ "n" ∧ s ≠ "cl" ∧ s ≠ "modulus" ∧ s ≠ "dlogBase" ∧ s ≠ "cb") (a : ℂ) :
    Values (c.withVar s a) dim n cl modulus dlogBase cb := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨by simpa [Ctx.withVar, Ctx.lookupVar, h1, Ne.symm h1] using! hv.hdim,
    by simpa [Ctx.withVar, Ctx.lookupVar, h2, Ne.symm h2] using! hv.hn,
    by simpa [Ctx.withVar, Ctx.lookupVar, h3, Ne.symm h3] using! hv.hcl,
    by simpa [Ctx.withVar, Ctx.lookupVar, h4, Ne.symm h4] using! hv.hmd,
    by simpa [Ctx.withVar, Ctx.lookupVar, h5, Ne.symm h5] using! hv.hdb,
    by simpa [Ctx.withVar, Ctx.lookupVar, h6, Ne.symm h6] using! hv.hcb⟩

theorem values_amps (c : Ctx) (dim n cl modulus dlogBase cb : Nat)
    (hv : Values c dim n cl modulus dlogBase cb) (α : ℕ → ℂ) :
    Values { c with amps := ("α", α) :: c.amps } dim n cl modulus dlogBase cb :=
  ⟨hv.hdim, hv.hn, hv.hcl, hv.hmd, hv.hdb, hv.hcb⟩

theorem ends_value (F : Nat) (c : Ctx) (dim n cl modulus dlogBase cb : Nat)
    (hv : Values c dim n cl modulus dlogBase cb) (h1 : 1 ≤ cb + 2 * n) (hcln : cl ≤ n) :
    SExpr.evalF gDefs F c (.var "dlogBase") = (dlogBase : ℂ) ∧
    SExpr.evalF gDefs F c railEnd = ((dlogBase + 3 * (n + 2) : Nat) : ℂ) ∧
    SExpr.evalF gDefs F c recStart = (cb : ℂ) ∧
    SExpr.evalF gDefs F c recEnd = ((cb + 2 * n - 1 : Nat) : ℂ) ∧
    SExpr.evalF gDefs F c thrExpr = ((modulus * 2 ^ (n - cl) : Nat) : ℂ) := by
  have hb := valN_var gDefs F c "dlogBase" dlogBase hv.hdb
  have hn := valN_var gDefs F c "n" n hv.hn
  refine ⟨hb, evalF_add_nat _ _ _ _ _ _ _ hb (evalF_mul_nat _ _ _ _ _ 3 (n + 2) (evalF_lit_any _ _ _ _)
      (evalF_add_nat _ _ _ _ _ _ _ hn (evalF_lit_any _ _ _ _))),
    valN_var _ _ _ _ _ hv.hcb, ?_, ?_⟩
  · exact valN_sub _ _ _ _ _ (cb + 2 * n) 1
      (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hv.hcb)
        (evalF_mul_nat _ _ _ _ _ 2 n (evalF_lit_any _ _ _ _) hn)) (evalF_lit_any _ _ _ _) h1
  · exact evalF_mul_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hv.hmd)
      (valN_pow _ _ _ _ _ 2 (n - cl) (evalF_lit_any _ _ _ _)
        (valN_sub _ _ _ _ _ n cl hn (valN_var _ _ _ _ _ hv.hcl) hcln))

theorem layout_of_requires (F : Nat) (c : Ctx) (dim n cl modulus dlogBase cb : Nat)
    (hv : Values c dim n cl modulus dlogBase cb)
    (hr : SProp'.holds gDefs F c stepRow.requires) : Layout dim n cl modulus dlogBase cb := by
  have hn := valN_var gDefs F c "n" n hv.hn
  have hcl := valN_var gDefs F c "cl" cl hv.hcl
  have h2 : 2 ≤ n := le_of_holds _ _ _ _ _ 2 n (evalF_lit_any _ _ _ _) hn hr.1
  have hcln : cl ≤ n := le_of_holds _ _ _ _ _ cl n hcl hn hr.2.1
  obtain ⟨hb, he, hc, hce, ht⟩ := ends_value F c dim n cl modulus dlogBase cb hv (by omega) hcln
  exact ⟨h2, hcln,
    lt_of_holds _ _ _ _ _ modulus (2 ^ cl) (valN_var _ _ _ _ _ hv.hmd)
      (valN_pow _ _ _ _ _ 2 cl (evalF_lit_any _ _ _ _) hcl) hr.2.2.1,
    lt_of_holds _ _ _ _ _ _ (2 ^ n) ht (valN_pow _ _ _ _ _ 2 n (evalF_lit_any _ _ _ _) hn) hr.2.2.2.1,
    le_of_holds _ _ _ _ _ _ _ he hc hr.2.2.2.2.1,
    le_of_holds _ _ _ _ _ _ _ hce (valN_var _ _ _ _ _ hv.hdim) hr.2.2.2.2.2⟩

/-! ## §2 The labels: the step's family, and the two leaf labels it passes through -/

/-- the step's input label: rails `0`/`x`/`0` at `dlogBase` over `n+2` cells, clean records
`[cb, cb+2n-1)`, the spectator word everywhere else -/
def labS (dlogBase n cb z x : Nat) (q : Nat) : Bool :=
  if dlogBase ≤ q ∧ q < dlogBase + 3 * (n + 2) then
    (if (q - dlogBase) % 3 = 1 then x.testBit ((q - dlogBase) / 3) else false)
  else if cb ≤ q ∧ q < cb + (2 * n - 1) then false
  else z.testBit q

/-- the step's output label: the rail holds the parsed `loop2Step` value -/
def labSOut (n cl modulus dlogBase cb z x : Nat) : Nat → Bool :=
  labS dlogBase n cb z (loop2StepNat cl modulus x n)

/-- the first leaf's operand: the low `n+1` bits -/
def x1 (n x : Nat) : Nat := x % 2 ^ (n + 1)
/-- after the first leaf the low `n+1` bits hold the subtraction -/
def y1 (n cl modulus x : Nat) : Nat := (x1 n x + l2D n cl modulus) % 2 ^ (n + 1)
/-- the second leaf's flag: bit `n` of the intermediate -/
def s2 (n cl modulus x : Nat) : Nat := if (y1 n cl modulus x).testBit n then 1 else 0
/-- the second leaf's operand: the low `n` bits of the intermediate -/
def x2 (n cl modulus x : Nat) : Nat := y1 n cl modulus x % 2 ^ n

/-- the first leaf's canonical index for a member of the step's family -/
def canon1 (dim dlogBase n cb : Nat) (p : Nat × Nat) : HoareConstAddCoherent.Index :=
  (bitWord (labS dlogBase n cb p.1 p.2) dim, 0, x1 n p.2)

/-- the label between the two calls (the first leaf's `ensures` label) -/
def labMid (dim n cl modulus dlogBase cb : Nat) (p : Nat × Nat) : Nat → Bool :=
  labOut false dlogBase (n + 1) cb 0 (l2D n cl modulus) (canon1 dim dlogBase n cb p).1 0
    (x1 n p.2)

/-- the second leaf's canonical index -/
def canon2 (dim n cl modulus dlogBase cb : Nat) (p : Nat × Nat) : HoareConstAddCoherent.Index :=
  (bitWord (labMid dim n cl modulus dlogBase cb p) dim, s2 n cl modulus p.2, x2 n cl modulus p.2)

/-- the label after both calls (the second leaf's `ensures` label) -/
def labFin (dim n cl modulus dlogBase cb : Nat) (p : Nat × Nat) : Nat → Bool :=
  labOut true dlogBase n (cb + n) (3 * n + 1) (l2P n cl modulus)
    (canon2 dim n cl modulus dlogBase cb p).1 (s2 n cl modulus p.2) (x2 n cl modulus p.2)

theorem s2_lt (n cl modulus x : Nat) : s2 n cl modulus x < 2 := by
  unfold s2; split_ifs <;> omega

theorem s2_bit (n cl modulus x : Nat) :
    (s2 n cl modulus x).testBit 0 = (y1 n cl modulus x).testBit n := by
  unfold s2; cases (y1 n cl modulus x).testBit n <;> simp

theorem x2_lt (n cl modulus x : Nat) : x2 n cl modulus x < 2 ^ n := Nat.mod_lt _ (by positivity)

theorem x1_lt (n x : Nat) : x1 n x < 2 ^ (n + 1) := Nat.mod_lt _ (by positivity)

theorem labS_high (dim n cl modulus dlogBase cb z x : Nat) (h : Layout dim n cl modulus dlogBase cb)
    (hz : z < 2 ^ dim) (q : Nat) (hq : dim ≤ q) : labS dlogBase n cb z x q = false := by
  have := h.records_after; have := h.records_fit; have := h.width
  unfold labS
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hz (Nat.pow_le_pow_right (by norm_num) hq))

/-- the step's input label is the first leaf's input label at its own spectator bits -/
theorem labS_is_leaf1 (dim n cl modulus dlogBase cb z x : Nat)
    (h : Layout dim n cl modulus dlogBase cb) (hz : z < 2 ^ dim) :
    labS dlogBase n cb z x =
      labIn false dlogBase (n + 1) cb 0 (bitWord (labS dlogBase n cb z x) dim) 0 (x1 n x) := by
  have := h.width; have := h.records_after; have := h.records_fit
  funext q
  by_cases hq : q < dim
  · refine labIn_of_facts false dim dlogBase (n + 1) cb 0 0 (x1 n x) _ (fun e ↦ by cases e)
      ?_ ?_ ?_ ?_ q hq
    · intro i hi; unfold labS; rw [ite_eq_left (by omega), ite_eq_right (by omega)]
    · intro i hi; unfold labS
      rw [ite_eq_left (by omega), ite_eq_left (by omega), show (dlogBase + (3 * i + 1) - dlogBase) / 3 = i
        by omega, x1, Nat.testBit_mod_two_pow, decide_eq_true (by omega : i < n + 1),
        Bool.true_and]
    · intro i hi; unfold labS; rw [ite_eq_left (by omega), ite_eq_right (by omega)]
    · intro k hk; unfold labS; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  · rw [labS_high dim n cl modulus dlogBase cb z x h hz q (by omega)]
    unfold labIn
    rw [ite_eq_right (by omega), ite_eq_right (fun e ↦ by cases e.1), ite_eq_right (by omega)]
    exact (testBit_bitWord_high _ _ _ (by omega)).symm

/-- the label between the calls, read directly -/
theorem labMid_eq (dim n cl modulus dlogBase cb z x : Nat)
    (h : Layout dim n cl modulus dlogBase cb) (hz : z < 2 ^ dim) (q : Nat) :
    labMid dim n cl modulus dlogBase cb (z, x) q =
      if dlogBase ≤ q ∧ q < dlogBase + 3 * (n + 1) then
        (if (q - dlogBase) % 3 = 1 then (y1 n cl modulus x).testBit ((q - dlogBase) / 3)
          else false)
      else if cb ≤ q ∧ q < cb + n then false
      else labS dlogBase n cb z x q := by
  have := h.width; have := h.records_after; have := h.records_fit
  unfold labMid labOut labIn canon1 y1
  simp only [amount, Bool.false_eq_true, ite_false, false_and, show n + 1 - 1 = n by omega]
  by_cases hr : dlogBase ≤ q ∧ q < dlogBase + 3 * (n + 1)
  · rw [ite_eq_left hr, ite_eq_left hr]
  · rw [ite_eq_right hr, ite_eq_right hr]
    by_cases hc : cb ≤ q ∧ q < cb + n
    · rw [ite_eq_left hc, ite_eq_left hc]
    · rw [ite_eq_right hc, ite_eq_right hc]
      by_cases hq : q < dim
      · exact testBit_bitWord _ _ _ hq
      · rw [testBit_bitWord_high _ _ _ (by omega),
          labS_high dim n cl modulus dlogBase cb z x h hz q (by omega)]

/-- the label between the calls is the second leaf's input label at its own spectator bits -/
theorem labMid_is_leaf2 (dim n cl modulus dlogBase cb z x : Nat)
    (h : Layout dim n cl modulus dlogBase cb) (hz : z < 2 ^ dim) :
    labMid dim n cl modulus dlogBase cb (z, x) =
      labIn true dlogBase n (cb + n) (3 * n + 1)
        (bitWord (labMid dim n cl modulus dlogBase cb (z, x)) dim) (s2 n cl modulus x)
        (x2 n cl modulus x) := by
  have := h.width; have := h.records_after; have := h.records_fit
  have hm := labMid_eq dim n cl modulus dlogBase cb z x h hz
  funext q
  by_cases hq : q < dim
  · refine labIn_of_facts true dim dlogBase n (cb + n) (3 * n + 1) (s2 n cl modulus x)
      (x2 n cl modulus x) _ (fun _ ↦ ?_) ?_ ?_ ?_ ?_ q hq
    · rw [hm, ite_eq_left (by omega), ite_eq_left (by omega),
        show (dlogBase + (3 * n + 1) - dlogBase) / 3 = n by omega, s2_bit]
    · intro i hi; rw [hm, ite_eq_left (by omega), ite_eq_right (by omega)]
    · intro i hi
      rw [hm, ite_eq_left (by omega), ite_eq_left (by omega),
        show (dlogBase + (3 * i + 1) - dlogBase) / 3 = i by omega, x2,
        Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and]
    · intro i hi; rw [hm, ite_eq_left (by omega), ite_eq_right (by omega)]
    · intro k hk
      rw [hm, ite_eq_right (by omega), ite_eq_right (by omega)]
      unfold labS; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  · rw [hm, ite_eq_right (by omega), ite_eq_right (by omega),
      labS_high dim n cl modulus dlogBase cb z x h hz q (by omega)]
    unfold labIn
    rw [ite_eq_right (by omega), ite_eq_right (fun e ↦ by omega), ite_eq_right (by omega)]
    exact (testBit_bitWord_high _ _ _ (by omega)).symm

/-- the final label is the parsed `loop2Step` value: the two leaves compose to the define -/
theorem labFin_eq (dim n cl modulus dlogBase cb z x : Nat)
    (h : Layout dim n cl modulus dlogBase cb) (hz : z < 2 ^ dim) :
    labFin dim n cl modulus dlogBase cb (z, x) = labSOut n cl modulus dlogBase cb z x := by
  have hw := h.width; have hra := h.records_after; have hrf := h.records_fit
  have hthr : l2thrNat cl modulus n < 2 ^ n := h.thr_lt
  have hm := labMid_eq dim n cl modulus dlogBase cb z x h hz
  -- the arithmetic: bits of the intermediate `Y` and of the result `R`
  set Y := (x - x % 2 ^ (n + 1)) +
    (x % 2 ^ (n + 1) + (2 ^ (n + 1) - l2thrNat cl modulus n)) % 2 ^ (n + 1) with hY
  have hR : loop2StepNat cl modulus x n = (Y - Y % 2 ^ n) +
      (Y % 2 ^ n + (if Y.testBit n then l2thrNat cl modulus n else 0)) % 2 ^ n :=
    (loop2Step_is_composite cl modulus x n hthr).symm
  have hy1 : y1 n cl modulus x = (x % 2 ^ (n + 1) + (2 ^ (n + 1) - l2thrNat cl modulus n)) %
      2 ^ (n + 1) := rfl
  have hYlow : ∀ i, i < n + 1 → Y.testBit i = (y1 n cl modulus x).testBit i := by
    intro i hi
    rw [hY, testBit_split (n + 1) _ _ i (sub_mod_zero x (n + 1)) (Nat.mod_lt _ (by positivity)),
      ite_eq_left hi, hy1]
  have hYhigh : ∀ i, n + 1 ≤ i → Y.testBit i = x.testBit i := by
    intro i hi
    rw [hY, testBit_split (n + 1) _ _ i (sub_mod_zero x (n + 1)) (Nat.mod_lt _ (by positivity)),
      ite_eq_right (by omega)]
    exact ConstAdderMaps.testBit_sub_low x (n + 1) i hi
  have hYmod : Y % 2 ^ n = x2 n cl modulus x := by
    have hA : (x - x % 2 ^ (n + 1)) % 2 ^ n = 0 :=
      Nat.mod_eq_zero_of_dvd
        (Nat.dvd_trans (pow_dvd_pow 2 (Nat.le_succ n)) (Nat.dvd_sub_mod x))
    rw [hY, Nat.add_mod, hA, Nat.zero_add, Nat.mod_mod, x2, hy1]
  have hcond : (if Y.testBit n then l2thrNat cl modulus n else 0) =
      s2 n cl modulus x * l2P n cl modulus := by
    rw [hYlow n (by omega)]; unfold s2; split_ifs <;> simp [l2P, l2thrNat]
  have hRlow : ∀ i, i < n → (loop2StepNat cl modulus x n).testBit i =
      ((x2 n cl modulus x + s2 n cl modulus x * l2P n cl modulus) % 2 ^ n).testBit i := by
    intro i hi
    rw [hR, testBit_split n _ _ i (sub_mod_zero Y n) (Nat.mod_lt _ (by positivity)), ite_eq_left hi,
      hYmod, hcond]
  have hRhigh : ∀ i, n ≤ i → (loop2StepNat cl modulus x n).testBit i = Y.testBit i := by
    intro i hi
    rw [hR, testBit_split n _ _ i (sub_mod_zero Y n) (Nat.mod_lt _ (by positivity)),
      ite_eq_right (by omega)]
    exact ConstAdderMaps.testBit_sub_low Y n i hi
  -- the second leaf's output label, read directly
  have hfin : ∀ q, labFin dim n cl modulus dlogBase cb (z, x) q =
      if dlogBase ≤ q ∧ q < dlogBase + 3 * n then
        (if (q - dlogBase) % 3 = 1 then
          ((x2 n cl modulus x + s2 n cl modulus x * l2P n cl modulus) % 2 ^ n).testBit
            ((q - dlogBase) / 3) else false)
      else if q = dlogBase + (3 * n + 1) then (s2 n cl modulus x).testBit 0
      else if cb + n ≤ q ∧ q < cb + n + (n - 1) then false
      else (bitWord (labMid dim n cl modulus dlogBase cb (z, x)) dim).testBit q := by
    intro q
    unfold labFin labOut labIn canon2
    simp only [amount, ite_true, true_and]
  funext q
  rw [hfin]
  by_cases hq : q < dim
  · have hz2 : (bitWord (labMid dim n cl modulus dlogBase cb (z, x)) dim).testBit q =
        labMid dim n cl modulus dlogBase cb (z, x) q := testBit_bitWord _ _ _ hq
    rw [hz2, hm]
    unfold labSOut labS
    rcases (show q < dlogBase ∨
        (dlogBase ≤ q ∧ q < dlogBase + 3 * n ∧ (q - dlogBase) % 3 = 1) ∨
        (dlogBase ≤ q ∧ q < dlogBase + 3 * n ∧ (q - dlogBase) % 3 ≠ 1) ∨
        q = dlogBase + (3 * n + 1) ∨
        (dlogBase + 3 * n ≤ q ∧ q < dlogBase + 3 * (n + 1) ∧ (q - dlogBase) % 3 ≠ 1) ∨
        (dlogBase + 3 * (n + 1) ≤ q ∧ q < dlogBase + 3 * (n + 2) ∧ (q - dlogBase) % 3 = 1) ∨
        (dlogBase + 3 * (n + 1) ≤ q ∧ q < dlogBase + 3 * (n + 2) ∧ (q - dlogBase) % 3 ≠ 1) ∨
        (dlogBase + 3 * (n + 2) ≤ q ∧ q < cb) ∨ (cb ≤ q ∧ q < cb + n) ∨
        (cb + n ≤ q ∧ q < cb + n + (n - 1)) ∨ (cb + 2 * n - 1 ≤ q) by omega) with
      hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · simp (disch := omega) only [ite_eq_left, ite_eq_right]
    · simp (disch := omega) only [ite_eq_left, ite_eq_right]
      rw [hRlow ((q - dlogBase) / 3) (by omega)]
    · simp (disch := omega) only [ite_eq_left, ite_eq_right]
    · simp (disch := omega) only [ite_eq_left, ite_eq_right]
      rw [s2_bit, show (q - dlogBase) / 3 = n by omega, hRhigh n le_rfl, hYlow n (by omega)]
    · simp (disch := omega) only [ite_eq_left, ite_eq_right]
    · simp (disch := omega) only [ite_eq_left, ite_eq_right]
      rw [hRhigh ((q - dlogBase) / 3) (by omega), hYhigh ((q - dlogBase) / 3) (by omega)]
    · simp (disch := omega) only [ite_eq_left, ite_eq_right]
    · simp (disch := omega) only [ite_eq_left, ite_eq_right]
    · simp (disch := omega) only [ite_eq_left, ite_eq_right]
    · simp (disch := omega) only [ite_eq_left, ite_eq_right]
    · simp (disch := omega) only [ite_eq_left, ite_eq_right]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      testBit_bitWord_high _ _ _ (by omega)]
    exact (labS_high dim n cl modulus dlogBase cb z _ h hz q (by omega)).symm

/-! ## §3 The family as a density -/

abbrev Index := Nat × Nat

def indices (dim n : Nat) : Finset Index :=
  (Finset.range (2 ^ dim)).product (Finset.range (2 ^ (n + 2)))

def encode (dim : Nat) (p : Index) : Nat := p.1 + 2 ^ dim * p.2

def amplitude (c : Ctx) (dim : Nat) (p : Index) : ℂ := c.lookupAmp "α" (encode dim p)

def contextI (c : Ctx) (p : Index) : Ctx := (c.withVar "z" (p.1 : ℂ)).withVar "x" (p.2 : ℂ)

/-- the member context at complex binder values -/
def ctxC (c : Ctx) (a e : ℂ) : Ctx := (c.withVar "z" a).withVar "x" e

theorem mem_indices (dim n : Nat) (p : Index) :
    p ∈ indices dim n ↔ p.1 < 2 ^ dim ∧ p.2 < 2 ^ (n + 2) := by
  simp only [indices, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_range]

theorem ctxC_values (c : Ctx) (dim n cl modulus dlogBase cb : Nat)
    (hv : Values c dim n cl modulus dlogBase cb) (a e : ℂ) :
    Values (ctxC c a e) dim n cl modulus dlogBase cb :=
  values_withVar _ _ _ _ _ _ _ (values_withVar _ _ _ _ _ _ _ hv "z" (by decide) _) "x" (by decide) _

theorem contextI_values (c : Ctx) (dim n cl modulus dlogBase cb : Nat)
    (hv : Values c dim n cl modulus dlogBase cb) (p : Index) :
    Values (contextI c p) dim n cl modulus dlogBase cb :=
  ctxC_values c dim n cl modulus dlogBase cb hv _ _

theorem contextI_z (c : Ctx) (p : Index) : (contextI c p).lookupVar "z" = (p.1 : ℂ) := by
  simp [contextI, Ctx.withVar, Ctx.lookupVar]

theorem contextI_x (c : Ctx) (p : Index) : (contextI c p).lookupVar "x" = (p.2 : ℂ) := by
  simp [contextI, Ctx.withVar, Ctx.lookupVar]

theorem family_vector (F : Nat) (c : Ctx) (dim n cl modulus dlogBase cb : Nat)
    (hv : Values c dim n cl modulus dlogBase cb) (w : Writer) (hw : isBasisWriter w = true) :
    Ket.toVec gDefs F c dim (family w) =
      ∑ p ∈ indices dim n, amplitude c dim p •
        f_to_vec dim (basisOf gDefs F (contextI c p) w (fun _ ↦ false)) := by
  simp only [family]
  rw [sum_toVec _ _ _ _ _ _ _ _
    (valN_pow _ _ _ _ _ 2 dim (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hv.hdim))]
  simp only [indices, Finset.product_eq_sprod, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro z _
  have hn : (c.withVar "z" (z : ℂ)).lookupVar "n" = (n : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using! hv.hn
  rw [sum_toVec _ _ _ _ _ _ _ _ (valN_pow _ _ _ _ _ 2 (n + 2) (evalF_lit_any _ _ _ _)
    (evalF_add_nat _ _ _ _ _ n 2 (valN_var _ _ _ _ _ hn) (evalF_lit_any _ _ _ _)))]
  apply Finset.sum_congr rfl
  intro x _
  rw [toVec_smul, toVec_of_isBasis _ _ _ _ _ hw]
  have hindex : SExpr.evalF gDefs F ((c.withVar "z" (z : ℂ)).withVar "x" (x : ℂ)) ampIdx =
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

theorem family_density (F : Nat) (c : Ctx) (dim n cl modulus dlogBase cb : Nat)
    (hv : Values c dim n cl modulus dlogBase cb) (w : Writer) (hw : isBasisWriter w = true) :
    PreparedState gDefs F c dim { ket := family w } =
      superOf dim (indices dim n) (amplitude c dim)
        (fun p ↦ basisOf gDefs F (contextI c p) w (fun _ ↦ false)) := by
  change Ket.toVec _ _ _ _ _ * (Ket.toVec _ _ _ _ _)ᴴ = _
  rw [family_vector F c dim n cl modulus dlogBase cb hv w hw]
  exact (superOf_eq_ket _ _ _ _).symm

/-! ### the writers' wires -/

theorem rail_wires (F : Nat) (c : Ctx) (dim n cl modulus dlogBase cb : Nat)
    (hv : Values c dim n cl modulus dlogBase cb) (r : Nat) :
    Band.wires gDefs F c (rail r) = strideWires (dlogBase + r) 3 (n + 2) := by
  have hb := valN_var gDefs F c "dlogBase" dlogBase hv.hdb
  have he : SExpr.evalF gDefs F c railEnd = ((dlogBase + 3 * (n + 2) : Nat) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _ hb (evalF_mul_nat _ _ _ _ _ 3 (n + 2) (evalF_lit_any _ _ _ _)
      (evalF_add_nat _ _ _ _ _ n 2 (valN_var _ _ _ _ _ hv.hn) (evalF_lit_any _ _ _ _)))
  have hlo : SExpr.evalF gDefs F c (if r = 0 then .var "dlogBase" else
      .add (.var "dlogBase") (.lit r)) = ((dlogBase + r : Nat) : ℂ) := by
    by_cases hr : r = 0
    · subst hr; simpa using! hb
    · rw [ite_eq_right hr]; exact evalF_add_nat _ _ _ _ _ _ _ hb (evalF_lit_any _ _ _ _)
  have hhi : SExpr.evalF gDefs F c (if r = 0 then railEnd else .add railEnd (.lit r)) =
      ((dlogBase + 3 * (n + 2) + r : Nat) : ℂ) := by
    by_cases hr : r = 0
    · subst hr; simpa using! he
    · rw [ite_eq_right hr]; exact evalF_add_nat _ _ _ _ _ _ _ he (evalF_lit_any _ _ _ _)
  rw [rail, wires_strided_q _ _ _ _ _ _ (dlogBase + r) (dlogBase + 3 * (n + 2) + r) 3 hlo hhi
    (evalF_lit_any _ _ _ _) (by decide),
    show dlogBase + 3 * (n + 2) + r - (dlogBase + r) + 3 - 1 = 3 * (n + 2) + 3 - 1 by omega,
    stride_cells (n + 2) 3 (by decide)]

def inputList (dim n dlogBase cb : Nat) : List Nat :=
  (((((strideWires 0 1 dlogBase ++ strideWires (dlogBase + 0) 3 (n + 2)) ++
    strideWires (dlogBase + 1) 3 (n + 2)) ++ strideWires (dlogBase + 2) 3 (n + 2)) ++
    strideWires (dlogBase + 3 * (n + 2)) 1 (cb - (dlogBase + 3 * (n + 2)))) ++
    strideWires cb 1 (cb + 2 * n - 1 - cb)) ++
    strideWires (cb + 2 * n - 1) 1 (dim - (cb + 2 * n - 1))

def outputList (dim n dlogBase cb : Nat) : List Nat :=
  ((((strideWires 0 1 dlogBase ++ strideWires (dlogBase + 0) 3 (n + 2)) ++
    strideWires (dlogBase + 1) 3 (n + 2)) ++ strideWires (dlogBase + 2) 3 (n + 2)) ++
    strideWires (dlogBase + 3 * (n + 2)) 1 (cb - (dlogBase + 3 * (n + 2)))) ++
    strideWires (cb + 2 * n - 1) 1 (dim - (cb + 2 * n - 1))

theorem core_wires (F : Nat) (c : Ctx) (dim n cl modulus dlogBase cb : Nat)
    (hv : Values c dim n cl modulus dlogBase cb) (hcln : cl ≤ n) (hn : 1 ≤ cb + 2 * n)
    (e : SExpr) :
    Writer.wires gDefs F c (core e) =
      (((strideWires 0 1 dlogBase ++ strideWires (dlogBase + 0) 3 (n + 2)) ++
        strideWires (dlogBase + 1) 3 (n + 2)) ++ strideWires (dlogBase + 2) 3 (n + 2)) ++
        strideWires (dlogBase + 3 * (n + 2)) 1 (cb - (dlogBase + 3 * (n + 2))) := by
  obtain ⟨hb, he, hc, _, _⟩ := ends_value F c dim n cl modulus dlogBase cb hv hn hcln
  have s0 := wires_range_q gDefs F c (.lit 0) (.var "dlogBase") 0 dlogBase (evalF_lit_any _ _ _ _) hb
  have s1 := wires_range_q gDefs F c railEnd recStart (dlogBase + 3 * (n + 2)) cb he hc
  simp only [core, spect0, spectW, Writer.wires, rail_wires F c dim n cl modulus dlogBase cb hv,
    s0, s1, Nat.sub_zero, List.append_assoc]

theorem input_wires (F : Nat) (c : Ctx) (dim n cl modulus dlogBase cb : Nat)
    (hv : Values c dim n cl modulus dlogBase cb) (hcln : cl ≤ n) (hn : 1 ≤ cb + 2 * n) :
    Writer.wires gDefs F c input = inputList dim n dlogBase cb := by
  obtain ⟨_, _, hc, hce, _⟩ := ends_value F c dim n cl modulus dlogBase cb hv hn hcln
  have sr := wires_range_q gDefs F c recStart recEnd cb (cb + 2 * n - 1) hc hce
  have st := wires_range_q gDefs F c recEnd (.var "dim") (cb + 2 * n - 1) dim hce
    (valN_var _ _ _ _ _ hv.hdim)
  simp only [input, spectW, Writer.wires, core_wires F c dim n cl modulus dlogBase cb hv hcln hn,
    sr, st, inputList, List.append_assoc]

theorem output_wires (F : Nat) (c : Ctx) (dim n cl modulus dlogBase cb : Nat)
    (hv : Values c dim n cl modulus dlogBase cb) (hcln : cl ≤ n) (hn : 1 ≤ cb + 2 * n) :
    Writer.wires gDefs F c output = outputList dim n dlogBase cb := by
  obtain ⟨_, _, _, hce, _⟩ := ends_value F c dim n cl modulus dlogBase cb hv hn hcln
  have st := wires_range_q gDefs F c recEnd (.var "dim") (cb + 2 * n - 1) dim hce
    (valN_var _ _ _ _ _ hv.hdim)
  simp only [output, spectW, Writer.wires, core_wires F c dim n cl modulus dlogBase cb hv hcln hn,
    st, outputList, List.append_assoc]

theorem input_covers (dim n cl modulus dlogBase cb : Nat) (h : Layout dim n cl modulus dlogBase cb)
    (q : Nat) (hq : q < dim) : q ∈ inputList dim n dlogBase cb := by
  have := h.width; have := h.records_after; have := h.records_fit
  simp only [inputList, List.mem_append, FormalRV.QParamSpec.BasisRail.mem_stride1, mem_stride3]
  omega

theorem output_covers (dim n cl modulus dlogBase cb : Nat)
    (h : Layout dim n cl modulus dlogBase cb) (q : Nat) (hq : q < dim)
    (hrec : ¬ (cb ≤ q ∧ q < cb + 2 * n - 1)) : q ∈ outputList dim n dlogBase cb := by
  have := h.width; have := h.records_after; have := h.records_fit
  simp only [outputList, List.mem_append, FormalRV.QParamSpec.BasisRail.mem_stride1, mem_stride3]
  omega

theorem output_no_record (dim n cl modulus dlogBase cb : Nat)
    (h : Layout dim n cl modulus dlogBase cb) (q : Nat) (hq : q ∈ outputList dim n dlogBase cb) :
    ¬ (cb ≤ q ∧ q < cb + 2 * n - 1) := by
  have := h.width; have := h.records_after; have := h.records_fit
  simp only [outputList, List.mem_append, FormalRV.QParamSpec.BasisRail.mem_stride1, mem_stride3] at hq
  omega

theorem family_mem (F : Nat) (c : Ctx) (dim n cl modulus dlogBase cb : Nat)
    (hv : Values c dim n cl modulus dlogBase cb) (w : Writer) (L : List Nat)
    (hL : ∀ a e : ℂ, Writer.wires gDefs F (ctxC c a e) w = L) (q : Nat) :
    q ∈ Ket.wires gDefs F c (family w) ↔ q ∈ L := by
  have hn : ∀ a : ℂ, (c.withVar "z" a).lookupVar "n" = (n : ℂ) := fun a ↦
    (values_withVar c dim n cl modulus dlogBase cb hv "z" (by decide) a).hn
  have hdim := valN_pow gDefs F c (.lit 2) (.var "dim") 2 dim (evalF_lit_any _ _ _ _)
    (valN_var _ _ _ _ _ hv.hdim)
  simp only [family, Ket.wires, List.mem_flatMap]
  constructor
  · rintro ⟨a, _, e, _, hq⟩
    rwa [show (c.withVar "z" a).withVar "x" e = ctxC c a e from rfl, hL] at hq
  · intro hq
    refine ⟨0, ?_, 0, ?_, ?_⟩
    · simp only [valN_toN hdim, List.bind_eq_flatMap, List.pure_def, List.mem_flatMap,
        List.mem_range, List.mem_singleton]
      exact ⟨0, Nat.two_pow_pos _, by simp⟩
    · simp only [valN_toN (valN_pow gDefs F _ (.lit 2) (.add (.var "n") (.lit 2)) 2 (n + 2)
        (evalF_lit_any _ _ _ _) (evalF_add_nat _ _ _ _ _ n 2 (valN_var _ _ _ _ _ (hn 0)) (evalF_lit_any _ _ _ _))),
        List.bind_eq_flatMap, List.pure_def, List.mem_flatMap, List.mem_range, List.mem_singleton]
      exact ⟨0, Nat.two_pow_pos _, by simp⟩
    · rwa [show (c.withVar "z" (0 : ℂ)).withVar "x" (0 : ℂ) = ctxC c 0 0 from rfl, hL]

theorem input_names_all (F : Nat) (c : Ctx) (dim n cl modulus dlogBase cb : Nat)
    (hv : Values c dim n cl modulus dlogBase cb) (h : Layout dim n cl modulus dlogBase cb) :
    restWires dim (Ket.wires gDefs F c (family input)) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro q hq
  obtain ⟨hlt, hno⟩ := mem_restWires _ _ q hq
  apply hno
  rw [family_mem F c dim n cl modulus dlogBase cb hv _ _ (fun a e ↦ input_wires F _ dim n cl
    modulus dlogBase cb (ctxC_values c dim n cl modulus dlogBase cb hv a e) h.cl_le
    (by have := h.width; omega))]
  exact input_covers dim n cl modulus dlogBase cb h q hlt

theorem rest_is_record (F : Nat) (c : Ctx) (dim n cl modulus dlogBase cb : Nat)
    (hv : Values c dim n cl modulus dlogBase cb) (h : Layout dim n cl modulus dlogBase cb)
    (w : Nat) (hw : w ∈ restWires dim (Ket.wires gDefs F c (family output))) :
    cb ≤ w ∧ w < cb + 2 * n - 1 := by
  obtain ⟨hlt, hno⟩ := mem_restWires _ _ w hw
  by_contra hc
  apply hno
  rw [family_mem F c dim n cl modulus dlogBase cb hv _ _ (fun a e ↦ output_wires F _ dim n cl
    modulus dlogBase cb (ctxC_values c dim n cl modulus dlogBase cb hv a e) h.cl_le
    (by have := h.width; omega))]
  exact output_covers dim n cl modulus dlogBase cb h w hlt hc

theorem records_rest (F : Nat) (c : Ctx) (dim n cl modulus dlogBase cb : Nat)
    (hv : Values c dim n cl modulus dlogBase cb) (h : Layout dim n cl modulus dlogBase cb)
    (w : Nat) (h1 : cb ≤ w) (h2 : w < cb + 2 * n - 1) :
    w ∈ restWires dim (Ket.wires gDefs F c (family output)) := by
  have := h.records_fit
  simp only [restWires, List.mem_filter, List.mem_range, decide_eq_true_eq]
  refine ⟨by omega, fun hw ↦ ?_⟩
  rw [family_mem F c dim n cl modulus dlogBase cb hv _ _ (fun a e ↦ output_wires F _ dim n cl
    modulus dlogBase cb (ctxC_values c dim n cl modulus dlogBase cb hv a e) h.cl_le
    (by have := h.width; omega))] at hw
  exact output_no_record dim n cl modulus dlogBase cb h w hw ⟨h1, h2⟩

/-! ## §4 The writers on a clean background are the labels -/

theorem input_basis (F : Nat) (c : Ctx) (dim n cl modulus dlogBase cb : Nat)
    (hv : Values c dim n cl modulus dlogBase cb) (h : Layout dim n cl modulus dlogBase cb)
    (z x : Nat) (hz : c.lookupVar "z" = (z : ℂ)) (hx : c.lookupVar "x" = (x : ℂ))
    (hzlt : z < 2 ^ dim) :
    basisOf gDefs F c input (fun _ ↦ false) = labS dlogBase n cb z x := by
  have := h.width; have := h.records_after; have := h.records_fit
  obtain ⟨hb, he, hc, hce, _⟩ := ends_value F c dim n cl modulus dlogBase cb hv (by omega) h.cl_le
  have hR0 := rail_wires F c dim n cl modulus dlogBase cb hv 0
  have hR1 := rail_wires F c dim n cl modulus dlogBase cb hv 1
  have hR2 := rail_wires F c dim n cl modulus dlogBase cb hv 2
  have s0 := wires_range_q gDefs F c (.lit 0) (.var "dlogBase") 0 dlogBase (evalF_lit_any _ _ _ _) hb
  have s1 := wires_range_q gDefs F c railEnd recStart (dlogBase + 3 * (n + 2)) cb he hc
  have sr := wires_range_q gDefs F c recStart recEnd cb (cb + 2 * n - 1) hc hce
  have st := wires_range_q gDefs F c recEnd (.var "dim") (cb + 2 * n - 1) dim hce
    (valN_var _ _ _ _ _ hv.hdim)
  have vz : toN (SExpr.evalF gDefs F c (.var "z")) = z := valN_toN (valN_var _ _ _ _ _ hz)
  have vx : toN (SExpr.evalF gDefs F c (.var "x")) = x := valN_toN (valN_var _ _ _ _ _ hx)
  have vs (lo : SExpr) (l : Nat) (hl : SExpr.evalF gDefs F c lo = (l : ℂ)) :
      toN (SExpr.evalF gDefs F c ((SExpr.var "z").shr lo)) = z / 2 ^ l :=
    valN_toN (valN_shr _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hz) hl)
  have hhigh : ∀ q, dim ≤ q → z.testBit q = false := fun q hq ↦
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hzlt (Nat.pow_le_pow_right (by norm_num) hq))
  funext q
  simp only [input, core, spect0, spectW, basisOf]
  simp only [hR0, hR1, hR2, s0, s1, sr, st, vz, vx, vs _ _ he, vs _ _ hce]
  simp only [writeBits_ite1, writeBits_ite3, clear_ite1, clear_ite3, testBit_div_pow]
  simp only [labS]
  rcases (show q < dlogBase ∨
      (dlogBase ≤ q ∧ q < dlogBase + 3 * (n + 2) ∧ (q - dlogBase) % 3 = 0) ∨
      (dlogBase ≤ q ∧ q < dlogBase + 3 * (n + 2) ∧ (q - dlogBase) % 3 = 1) ∨
      (dlogBase ≤ q ∧ q < dlogBase + 3 * (n + 2) ∧ (q - dlogBase) % 3 = 2) ∨
      (dlogBase + 3 * (n + 2) ≤ q ∧ q < cb) ∨ (cb ≤ q ∧ q < cb + (2 * n - 1)) ∨
      (cb + (2 * n - 1) ≤ q ∧ q < dim) ∨ dim ≤ q by omega) with
    h | h | h | h | h | h | h | h <;>
  simp (disch := omega) only [ite_eq_left, ite_eq_right] <;>
  first | rfl | (congr 1; omega) | (rw [hhigh q (by omega)])

/-- the source's result at the member context -/
theorem result_value (F : Nat) (c : Ctx) (dim n cl modulus dlogBase cb : Nat)
    (hv : Values c dim n cl modulus dlogBase cb) (hcln : cl ≤ n) (x : Nat)
    (hx : c.lookupVar "x" = (x : ℂ)) :
    SExpr.evalF gDefs (F + 4) c resultExpr = ((loop2StepNat cl modulus x n : Nat) : ℂ) :=
  gLoop2Step_value F c _ _ _ _ cl modulus x n (valN_var _ _ _ _ _ hv.hcl)
    (valN_var _ _ _ _ _ hv.hmd) (valN_var _ _ _ _ _ hx) (valN_var _ _ _ _ _ hv.hn) hcln

theorem output_basis (F : Nat) (c : Ctx) (dim n cl modulus dlogBase cb : Nat)
    (hv : Values c dim n cl modulus dlogBase cb) (h : Layout dim n cl modulus dlogBase cb)
    (z x : Nat) (hz : c.lookupVar "z" = (z : ℂ)) (hx : c.lookupVar "x" = (x : ℂ))
    (hzlt : z < 2 ^ dim) :
    basisOf gDefs (F + 4) c output (fun _ ↦ false) = labSOut n cl modulus dlogBase cb z x := by
  have := h.width; have := h.records_after; have := h.records_fit
  obtain ⟨hb, he, hc, hce, _⟩ := ends_value (F + 4) c dim n cl modulus dlogBase cb hv (by omega)
    h.cl_le
  have hR0 := rail_wires (F + 4) c dim n cl modulus dlogBase cb hv 0
  have hR1 := rail_wires (F + 4) c dim n cl modulus dlogBase cb hv 1
  have hR2 := rail_wires (F + 4) c dim n cl modulus dlogBase cb hv 2
  have s0 := wires_range_q gDefs (F + 4) c (.lit 0) (.var "dlogBase") 0 dlogBase
    (evalF_lit_any _ _ _ _) hb
  have s1 := wires_range_q gDefs (F + 4) c railEnd recStart (dlogBase + 3 * (n + 2)) cb he hc
  have st := wires_range_q gDefs (F + 4) c recEnd (.var "dim") (cb + 2 * n - 1) dim hce
    (valN_var _ _ _ _ _ hv.hdim)
  have vz : toN (SExpr.evalF gDefs (F + 4) c (.var "z")) = z :=
    valN_toN (valN_var _ _ _ _ _ hz)
  have vr : toN (SExpr.evalF gDefs (F + 4) c resultExpr) = loop2StepNat cl modulus x n :=
    valN_toN (result_value F c dim n cl modulus dlogBase cb hv h.cl_le x hx)
  have vs (lo : SExpr) (l : Nat) (hl : SExpr.evalF gDefs (F + 4) c lo = (l : ℂ)) :
      toN (SExpr.evalF gDefs (F + 4) c ((SExpr.var "z").shr lo)) = z / 2 ^ l :=
    valN_toN (valN_shr _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hz) hl)
  have hhigh : ∀ q, dim ≤ q → z.testBit q = false := fun q hq ↦
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hzlt (Nat.pow_le_pow_right (by norm_num) hq))
  funext q
  simp only [output, core, spect0, spectW, basisOf]
  simp only [hR0, hR1, hR2, s0, s1, st, vz, vr, vs _ _ he, vs _ _ hce]
  simp only [writeBits_ite1, writeBits_ite3, clear_ite3, testBit_div_pow]
  simp only [labSOut, labS]
  rcases (show q < dlogBase ∨
      (dlogBase ≤ q ∧ q < dlogBase + 3 * (n + 2) ∧ (q - dlogBase) % 3 = 0) ∨
      (dlogBase ≤ q ∧ q < dlogBase + 3 * (n + 2) ∧ (q - dlogBase) % 3 = 1) ∨
      (dlogBase ≤ q ∧ q < dlogBase + 3 * (n + 2) ∧ (q - dlogBase) % 3 = 2) ∨
      (dlogBase + 3 * (n + 2) ≤ q ∧ q < cb) ∨ (cb ≤ q ∧ q < cb + (2 * n - 1)) ∨
      (cb + (2 * n - 1) ≤ q ∧ q < dim) ∨ dim ≤ q by omega) with
    h | h | h | h | h | h | h | h <;>
  simp (disch := omega) only [ite_eq_left, ite_eq_right] <;>
  first | rfl | (congr 1; omega) | (rw [hhigh q (by omega)])

/-! ## §5 The channel through the two leaf rows -/

/-- the lowered body: the two placed leaves in sequence (`gLoop2Step_lower`) -/
noncomputable def command (dim n cl modulus dlogBase cb : Nat) : BaseCom dim :=
  Com.useq (commandAt false dim dlogBase (n + 1) cb (l2D n cl modulus) 0)
    (commandAt true dim dlogBase n (cb + n) (l2P n cl modulus) (3 * n + 1))

theorem command_is_lowering (dim n cl modulus dlogBase cb G : Nat) (env : VarEnv) :
    (elabAt gGadgets [] (G + 26) env
        (Circ.call "gLoop2Step"
          [.lit n, .lit cl, .lit modulus, .lit dlogBase, .lit cb] .idM)).toBaseCom [] dim env 0
      = some (command dim n cl modulus dlogBase cb) :=
  gLoop2Step_lower dim n cl modulus dlogBase cb G env env


/-! ## §6 The prepared row, the block, the parsed contract -/


#verify_clean source_fields
#verify_clean binders_shape
#verify_clean labFin_eq

end FormalRV.Audit.Gidney2025.HoareLoop2StepCoherent
