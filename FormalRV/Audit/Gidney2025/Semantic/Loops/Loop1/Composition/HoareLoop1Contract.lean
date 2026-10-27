import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop1.Composition.HoareLoop1MarginalRows
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop1.Composition.HoareLoop1Coherent
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop1.Locality.HoareLoop1Frame
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop1.State.HoareLoop1Value
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop1.Composition.HoareLoop1LookupAgreement
import FormalRV.QParamSpec.Hoare.Frame.PreparedFrame
import FormalRV.QParamSpec.Basis.Probability.MixedEventDistance
import FormalRV.QParamSpec.Hoare.Basis.BasisSupport
import FormalRV.QParamSpec.Hoare.PairSupport
import FormalRV.QParamSpec.Hoare.FiniteFamilyWriter

/-! # The coherent `gLoop1` row: parsed family and cells

The parsed first-loop spec is `∀ i < P + 1 . ∀α .` over the family
`Σ y < 2^m . Σ x0 < 2^D . α(y + 2^m·x0) · |…⟩`.  This module states its parts: the source's
window lookups and accumulated value (`increment`, `accumulator`, `dl_eq_accumulator`, §1; their
sum is the source's `pyLoop1` through the parsed table law
`HoareLoop1LookupAgreement.table_agreement`), the parsed writers and family (`input`, `output`,
`family`, §2), the writers' cells, wires and basis functions (§3, §4), the family as a density
(`family_density`, §5), the lowered body's locality (`command_avoids_outside`, §6), and the
basis cells triple the tail row consumes, read off the parsed row at one label
(`cells_of_block`, §7, §8).  The row itself, a `Block` bound to the parsed body, is
`HoareLoop1Coherent.l1_block` (`Coherent/HoareLoop1CohRow`). -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

namespace FormalRV.Audit.Gidney2025.HoareLoop1Contract

open scoped BigOperators ComplexOrder
open FormalRV.Framework FormalRV.Framework.BaseCom Matrix
open FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.CallFrame FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf superOf outerOf_self superOf_singleton)
open FormalRV.QParamSpec.BasisForget (forgetRest_pure clearOn mem_restWires restWires_lt)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (c_eval_psd_preserving)
open FormalRV.QParamSpec.Basis (mix mix_cons mix_nil)
open FormalRV.QParamSpec.Basis (xConj σx_conjTranspose uc_eval_X_eq)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.QParamSpec.Hoare.FiniteFamilyWriter (sum_toVec)
open FormalRV.QParamSpec.BasisMixedEventDistance (forgetRest_normalized_mix)
open ResourceProof (gDefs gGadgets gL1Req)
open HoareLoop1LookupContract (LoopLayout recordStride loop_layout_of_requires)
open HoareLoop1CopyCells (wordCells window)
open HoareLoop1Frame (products futureRecords recordStart)
open HoareLoop1Coherent
open HoareLoop1Lowering (command iterationCommand)
open HoareAddNoCarryCoherent (recs mem_recs)
open HoareDlogTables (Tables)

/-! ## §1 The arithmetic: the window words are the source's lookups -/

/-- the source's lookup for window `j` -/
def increment (T : Tables) (v : String → Nat) (j y : Nat) : Nat :=
  HoareLoop1Lookup.delta T (v "P") (v "W1") (v "D") (v "w1") (v "i") j (window v j y)

/-- the source's accumulated value after `j` windows (the value `pyLoop1` computes) -/
def accumulator (T : Tables) (v : String → Nat) (j y x : Nat) : Nat :=
  (x + HoareLoop1Value.windowSum T j (v "P") (v "W1") (v "D") (v "w1") (v "i") y) %
    2 ^ v "D"

theorem accumulator_zero (T : Tables) (v : String → Nat) (y x : Nat) (hx : x < 2 ^ v "D") :
    accumulator T v 0 y x = x := by
  simp [accumulator, HoareLoop1Value.windowSum, Nat.mod_eq_of_lt hx]

theorem accumulator_succ (T : Tables) (v : String → Nat) (j y x : Nat) :
    (increment T v j y + accumulator T v j y x) % 2 ^ v "D" = accumulator T v (j + 1) y x := by
  unfold accumulator increment HoareLoop1Value.windowSum
  rw [Finset.sum_range_succ, Nat.add_comm _ ((x + _) % _), Nat.mod_add_mod]
  congr 1
  simp only [window]
  omega

/-- the copied slice is the source's window word (the last window is padded by `y < 2^m`) -/
theorem slice_eq_window (v : String → Nat) (G : Geo v) (j y : Nat) (hj : j < v "W1")
    (hy : y < 2 ^ v "m") : slice v j y = window v j y := by
  have hsl := slice_bound v j G hj
  have hW := G.W1w
  have hmul : (j + 1) * v "w1" ≤ v "W1" * v "w1" := Nat.mul_le_mul_right _ hj
  rw [Nat.add_mul, Nat.one_mul] at hmul
  unfold slice window
  rw [Nat.shiftRight_eq_div_pow]
  by_cases h : v "w1" ≤ v "m" - j * v "w1"
  · rw [show HoareLoop1CopyContract.width v j = v "w1" from Nat.min_eq_left h]
  · have hwj : HoareLoop1CopyContract.width v j = v "m" - j * v "w1" :=
      Nat.min_eq_right (by omega)
    rw [hwj]
    have hlt : y / 2 ^ (j * v "w1") < 2 ^ (v "m" - j * v "w1") := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add,
        show v "m" - j * v "w1" + j * v "w1" = v "m" by omega]
      exact hy
    rw [Nat.mod_eq_of_lt hlt,
      Nat.mod_eq_of_lt (hlt.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))]

/-- the record-stride fuel of the row (the lookup agreement's, at the loop's own offset) -/
def fuel (F : Nat) (v : String → Nat) := HoareLoop1LookupAgreement.fuel (F + v "W1" + 2) v

/-- the window word the table writes IS the source's lookup (mod `2^D`), by the parsed law -/
theorem tv_eq_increment (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hr : SProp'.holds gDefs (fuel F v) c gL1Req.requires) (aenv : ArrEnv)
    (ht : ∀ k, c.lookupArr "Tanf" k = (arrAt aenv "Tanf" k : ℂ)) (T : Tables) (hT : T.At c)
    (j y : Nat) (hj : j < v "W1")
    (hy : y < 2 ^ v "m") :
    tv v (arrAt aenv "Tanf") j y = increment T v j y % 2 ^ v "D" := by
  have G := geo_of v (loop_layout_of_requires _ c v hv hr)
  unfold tv
  rw [slice_eq_window v G j y hj hy]
  exact HoareLoop1LookupAgreement.table_agreement (F + v "W1" + 2) c v hv hr _ ht T hT j
    (window v j y) hj (Nat.mod_lt _ (Nat.two_pow_pos _))

/-- the dlog rail after `n` windows is the source's accumulator -/
theorem dl_eq_accumulator (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hr : SProp'.holds gDefs (fuel F v) c gL1Req.requires) (aenv : ArrEnv)
    (ht : ∀ k, c.lookupArr "Tanf" k = (arrAt aenv "Tanf" k : ℂ)) (T : Tables) (hT : T.At c)
    (y x0 : Nat)
    (hy : y < 2 ^ v "m") (hx : x0 < 2 ^ v "D") :
    ∀ n, n ≤ v "W1" → dl v (arrAt aenv "Tanf") n x0 y = accumulator T v n y x0 := by
  intro n
  induction n with
  | zero => intro _; exact (accumulator_zero T v y x0 hx).symm
  | succ n ih =>
    intro hn
    show (dl v (arrAt aenv "Tanf") n x0 y + tv v (arrAt aenv "Tanf") n y) % 2 ^ v "D" = _
    rw [ih (by omega), tv_eq_increment F c v hv hr aenv ht T hT n y (by omega) hy, Nat.add_mod_mod,
      Nat.add_comm, accumulator_succ]

/-! ## §2 The parsed writers and the family -/

def addressBand : Band := .range .q (.var "addrBase") (.add (.var "addrBase") (.var "w1"))
def productBand : Band := .range .q (.var "ppBase")
  (.add (.var "ppBase") (.pow (.lit 2) (.var "w1")))
def exponentBand : Band := .range .q (.var "expBase") (.add (.var "expBase") (.var "m"))
def dataBand (r : Nat) : Band :=
  .strided .q (if r = 0 then .var "dlogBase" else .add (.var "dlogBase") (.lit r))
    (if r = 0 then .add (.var "dlogBase") (.mul (.lit 3) (.var "D")) else
      .add (.add (.var "dlogBase") (.mul (.lit 3) (.var "D"))) (.lit r)) (.lit 3)
def strideExpr : SExpr := .sub
  (.add (.sub (.pow (.lit 2) (.var "w1")) (.var "w1")) (.mul (.lit 2) (.var "D"))) (.lit 2)
def recordBand : Band := .range .q (.var "cb")
  (.add (.var "cb") (.mul (.var "W1") strideExpr))
def resultExpr : SExpr := .app "pyLoop1"
  [.var "P", .var "mx", .var "D", .var "w1", .var "W1", .var "i", .var "x0", .var "y"]

/-- the band ends the spectator slices start at -/
def expEnd : SExpr := .add (.var "expBase") (.var "m")
def dlogEnd : SExpr := .add (.var "dlogBase") (.mul (.lit 3) (.var "D"))
def addrEnd : SExpr := .add (.var "addrBase") (.var "w1")
def ppEnd : SExpr := .add (.var "ppBase") (.pow (.lit 2) (.var "w1"))
def recEnd : SExpr := .add (.var "cb") (.mul (.var "W1") strideExpr)

/-- a spectator slice `|z >> lo⟩_q[lo, hi)`: the wires between two bands keep their bits -/
def spectW (lo hi : SExpr) : Writer := .ketE ((SExpr.var "z").shr lo) (.range .q lo hi)
/-- the lowest slice, `|z⟩_q[0, expBase)` -/
def spect0 : Writer := .ketE (.var "z") (.range .q (.lit 0) (.var "expBase"))
def spect1 : Writer := spectW expEnd (.var "dlogBase")
def spect2 : Writer := spectW dlogEnd (.var "addrBase")
def spect3 : Writer := spectW addrEnd (.var "ppBase")
def spect4 : Writer := spectW ppEnd (.var "cb")
def spect5 : Writer := spectW recEnd (.var "dim")

def addressW : Writer := .ketConst false addressBand
def productW : Writer := .ketConst false productBand
def exponentW : Writer := .ketE (.var "y") exponentBand
def operandW : Writer := .ketConst false (dataBand 0)
def carryW : Writer := .ketConst false (dataBand 2)
/-- the writers common to both rows, in wire order, through the dlog register (`d` is the
rail-1 word) … -/
def head (d : SExpr) : Writer :=
  ((((spect0.tensor exponentW).tensor spect1).tensor operandW).tensor
    (.ketE d (dataBand 1))).tensor carryW
/-- … and on to the power-product workspace -/
def middle (d : SExpr) : Writer :=
  ((((head d).tensor spect2).tensor addressW).tensor spect3).tensor productW
def input : Writer := (((middle (.var "x0")).tensor spect4).tensor
  (.ketConst false recordBand)).tensor spect5
def output : Writer := ((middle resultExpr).tensor spect4).tensor spect5

/-- the amplitude index `z + 2^dim·(y + 2^m·x0)` -/
def ampIdx : SExpr := .add (.var "z") (.mul (.pow (.lit 2) (.var "dim"))
  (.add (.var "y") (.mul (.pow (.lit 2) (.var "m")) (.var "x0"))))

/-- the row's family: `Σ z < 2^dim . Σ y < 2^m . Σ x0 < 2^D . α(z + 2^dim·(y + 2^m·x0)) · |w⟩`
— every wire is named, the ones outside the row's bands as spectator slices of `z` -/
def family (w : Writer) : Ket :=
  .sum "z" (.pow (.lit 2) (.var "dim"))
    (.sum "y" (.pow (.lit 2) (.var "m"))
      (.sum "x0" (.pow (.lit 2) (.var "D")) (.smul (.amp "α" ampIdx) (.w w))))

theorem assumes_shape : gL1Req.assumes = some { ket := family input } := rfl
theorem ensures_shape : gL1Req.ensures = some { ket := family output } := rfl
theorem binders_shape : gL1Req.binders = [("i", some (.add (.var "P") (.lit 1))),
  ("α", none)] := rfl

/-! ## §3 THE WRITERS' CELLS (the tail row reads these) -/

theorem range_zero (F : Nat) (c : Ctx) (L H : SExpr) (lo hi : Nat)
    (hL : SExpr.evalF gDefs F c L = (lo : ℂ)) (hH : SExpr.evalF gDefs F c H = (hi : ℂ)) :
    writerCells gDefs F c (.ketConst false (.range .q L H)) = zeroBandCells lo (hi - lo) := by
  rw [cellsEq_ketConst_stride _ _ _ _ _ lo 1 (hi - lo)
    (wires_range_q _ _ _ _ _ _ _ hL hH)]
  simp only [zeroBandCells, Nat.one_mul]

theorem range_word (F : Nat) (c : Ctx) (E L H : SExpr) (x lo hi : Nat)
    (hE : SExpr.evalF gDefs F c E = (x : ℂ))
    (hL : SExpr.evalF gDefs F c L = (lo : ℂ)) (hH : SExpr.evalF gDefs F c H = (hi : ℂ)) :
    writerCells gDefs F c (.ketE E (.range .q L H)) = wordCells lo 1 (hi - lo) x :=
  cellsEq_ketE_stride _ _ _ _ _ _ _ _ _
    (wires_range_q _ _ _ _ _ _ _ hL hH) (valN_toN hE)

/-- the values the writers read; `z`, `y` and `x0` are the family's own binders -/
abbrev Values (c : Ctx) (v : String → Nat) : Prop :=
  ∀ s, s ≠ "z" → s ≠ "y" → s ≠ "x0" → c.lookupVar s = (v s : ℂ)

theorem values_of (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ)) :
    Values c v := fun s _ _ _ ↦ hv s

theorem data_wires (F : Nat) (c : Ctx) (v : String → Nat) (hv : Values c v) (r : Nat) :
    Band.wires gDefs F c (dataBand r) = strideWires (v "dlogBase" + r) 3 (v "D") := by
  have hd := hv "dlogBase" (by decide) (by decide) (by decide)
  have hD := hv "D" (by decide) (by decide) (by decide)
  have hlo : SExpr.evalF gDefs F c
      (if r = 0 then .var "dlogBase" else .add (.var "dlogBase") (.lit r)) =
        ((v "dlogBase" + r : Nat) : ℂ) := by
    by_cases hr : r = 0 <;>
      simp [hr, evalF_var_any, evalF_lit_any, evalF_add_any, hd, Nat.cast_add]
  have hhi : SExpr.evalF gDefs F c
      (if r = 0 then .add (.var "dlogBase") (.mul (.lit 3) (.var "D")) else
        .add (.add (.var "dlogBase") (.mul (.lit 3) (.var "D"))) (.lit r)) =
          ((v "dlogBase" + r + 3 * v "D" : Nat) : ℂ) := by
    by_cases hr : r = 0 <;> simp [hr, evalF_var_any, evalF_lit_any, evalF_add_any,
      evalF_mul_any, hd, hD, Nat.cast_add, Nat.cast_mul, add_assoc, add_comm]
  rw [dataBand, wires_strided_q _ _ _ _ _ _ (v "dlogBase" + r)
    (v "dlogBase" + r + 3 * v "D") 3 hlo hhi (valN_lit _ _ _ _) (by decide),
    Nat.add_sub_cancel_left, stride_cells _ _ (by decide)]

theorem data_word (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (r x : Nat) (E : SExpr)
    (hE : SExpr.evalF gDefs F c E = (x : ℂ)) :
    writerCells gDefs F c (.ketE E (dataBand r)) = wordCells (v "dlogBase" + r) 3 (v "D") x :=
  cellsEq_ketE_stride _ _ _ _ _ _ _ _ _ (data_wires F c v (values_of c v hv) r) (valN_toN hE)

theorem data_zero (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (r : Nat) :
    writerCells gDefs F c (.ketConst false (dataBand r)) =
      wordCells (v "dlogBase" + r) 3 (v "D") 0 := by
  rw [cellsEq_ketConst_stride _ _ _ _ _ _ _ _ (data_wires F c v (values_of c v hv) r)]
  simp only [wordCells, Nat.zero_testBit]

theorem band_cells (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) :
    writerCells gDefs F c addressW = zeroBandCells (v "addrBase") (v "w1") ∧
      writerCells gDefs F c productW = products v ∧
      writerCells gDefs F c exponentW = wordCells (v "expBase") 1 (v "m") (v "y") := by
  have vv (s : String) := valN_var gDefs F c s (v s) (hv s)
  constructor
  · simpa only [Nat.add_sub_cancel_left] using range_zero F c _ _ _ _ (vv "addrBase")
      (valN_add _ _ _ _ _ _ _ (vv "addrBase") (vv "w1"))
  · constructor
    · simpa only [Nat.add_sub_cancel_left] using range_zero F c _ _ _ _ (vv "ppBase")
        (valN_add _ _ _ _ _ _ _ (vv "ppBase")
          (valN_pow _ _ _ _ _ 2 (v "w1") (valN_lit _ _ _ _) (vv "w1")))
    · simpa only [Nat.add_sub_cancel_left] using range_word F c _ _ _ _ _ _ (vv "y")
        (vv "expBase") (valN_add _ _ _ _ _ _ _ (vv "expBase") (vv "m"))

theorem stride_value (F : Nat) (c : Ctx) (v : String → Nat) (hv : Values c v)
    (hD : 2 ≤ v "D") : SExpr.evalF gDefs F c strideExpr = (recordStride v : ℂ) := by
  have vv (s : String) (h0 : s ≠ "z") (h1 : s ≠ "y") (h2 : s ≠ "x0") :=
    valN_var gDefs F c s (v s) (hv s h0 h1 h2)
  have hw : v "w1" ≤ 2 ^ v "w1" := Nat.le_of_lt Nat.lt_two_pow_self
  exact valN_sub _ _ _ _ _ _ 2 (valN_add _ _ _ _ _ _ _
    (valN_sub _ _ _ _ _ _ _ (valN_pow _ _ _ _ _ 2 (v "w1")
      (valN_lit _ _ _ _) (vv "w1" (by decide) (by decide) (by decide)))
      (vv "w1" (by decide) (by decide) (by decide)) hw)
    (valN_mul _ _ _ _ _ _ _ (valN_lit _ _ _ _) (vv "D" (by decide) (by decide) (by decide))))
    (valN_lit _ _ _ _) (by omega)

theorem records_cells (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (h : LoopLayout v) :
    writerCells gDefs F c (.ketConst false recordBand) = futureRecords v 0 := by
  have vv (s : String) := valN_var gDefs F c s (v s) (hv s)
  have hh := range_zero F c _ _ (v "cb") (v "cb" + v "W1" * recordStride v) (vv "cb")
    (valN_add _ _ _ _ _ _ _ (vv "cb")
      (valN_mul _ _ _ _ _ _ _ (vv "W1") (stride_value F c v (values_of c v hv) h.adder_width)))
  simpa only [Nat.add_sub_cancel_left, futureRecords, recordStart, Nat.zero_mul,
    Nat.add_zero, Nat.sub_zero] using hh

/-! ## §4 The WRITERS' wires and basis functions -/

theorem mem_strideWires (a st n q : Nat) :
    q ∈ strideWires a st n ↔ ∃ j, j < n ∧ q = a + st * j := by
  simp only [strideWires, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩

/-- membership in a stride-1 band is a linear condition -/
theorem mem_stride1 (a n q : Nat) : q ∈ strideWires a 1 n ↔ a ≤ q ∧ q < a + n := by
  rw [mem_strideWires]
  constructor
  · rintro ⟨j, hj, rfl⟩; omega
  · intro h; exact ⟨q - a, by omega, by omega⟩

/-- … and in a stride-3 band -/
theorem mem_stride3 (a n q : Nat) :
    q ∈ strideWires a 3 n ↔ a ≤ q ∧ q < a + 3 * n ∧ (q - a) % 3 = 0 := by
  rw [mem_strideWires]
  constructor
  · rintro ⟨j, hj, rfl⟩; omega
  · intro h; exact ⟨(q - a) / 3, by omega, by omega⟩

/-- the five band ends, evaluated -/
theorem ends_value (F : Nat) (c : Ctx) (v : String → Nat) (hv : Values c v) (hD : 2 ≤ v "D") :
    SExpr.evalF gDefs F c expEnd = ((v "expBase" + v "m" : Nat) : ℂ) ∧
    SExpr.evalF gDefs F c dlogEnd = ((v "dlogBase" + 3 * v "D" : Nat) : ℂ) ∧
    SExpr.evalF gDefs F c addrEnd = ((v "addrBase" + v "w1" : Nat) : ℂ) ∧
    SExpr.evalF gDefs F c ppEnd = ((v "ppBase" + 2 ^ v "w1" : Nat) : ℂ) ∧
    SExpr.evalF gDefs F c recEnd = ((v "cb" + v "W1" * recordStride v : Nat) : ℂ) := by
  have vv (s : String) (h0 : s ≠ "z") (h1 : s ≠ "y") (h2 : s ≠ "x0") :=
    valN_var gDefs F c s (v s) (hv s h0 h1 h2)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact valN_add _ _ _ _ _ _ _ (vv _ (by decide) (by decide) (by decide))
      (vv _ (by decide) (by decide) (by decide))
  · exact valN_add _ _ _ _ _ _ _ (vv _ (by decide) (by decide) (by decide))
      (valN_mul _ _ _ _ _ _ _ (valN_lit _ _ _ _) (vv _ (by decide) (by decide) (by decide)))
  · exact valN_add _ _ _ _ _ _ _ (vv _ (by decide) (by decide) (by decide))
      (vv _ (by decide) (by decide) (by decide))
  · exact valN_add _ _ _ _ _ _ _ (vv _ (by decide) (by decide) (by decide))
      (valN_pow _ _ _ _ _ 2 (v "w1") (valN_lit _ _ _ _)
        (vv _ (by decide) (by decide) (by decide)))
  · exact valN_add _ _ _ _ _ _ _ (vv _ (by decide) (by decide) (by decide))
      (valN_mul _ _ _ _ _ _ _ (vv _ (by decide) (by decide) (by decide))
        (stride_value F c v hv hD))

theorem band_wires (F : Nat) (c : Ctx) (v : String → Nat) (hv : Values c v) (hD : 2 ≤ v "D") :
    Band.wires gDefs F c addressBand = strideWires (v "addrBase") 1 (v "w1") ∧
    Band.wires gDefs F c productBand = strideWires (v "ppBase") 1 (2 ^ v "w1") ∧
    Band.wires gDefs F c exponentBand = strideWires (v "expBase") 1 (v "m") ∧
    Band.wires gDefs F c recordBand = strideWires (v "cb") 1 (v "W1" * recordStride v) := by
  have vv (s : String) (h0 : s ≠ "z") (h1 : s ≠ "y") (h2 : s ≠ "x0") :=
    valN_var gDefs F c s (v s) (hv s h0 h1 h2)
  obtain ⟨-, -, e3, e4, e5⟩ := ends_value F c v hv hD
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [Nat.add_sub_cancel_left] using wires_range_q gDefs F c _ _
      (v "addrBase") (v "addrBase" + v "w1") (vv _ (by decide) (by decide) (by decide)) e3
  · simpa only [Nat.add_sub_cancel_left] using wires_range_q gDefs F c _ _
      (v "ppBase") (v "ppBase" + 2 ^ v "w1") (vv _ (by decide) (by decide) (by decide)) e4
  · simpa only [Nat.add_sub_cancel_left] using wires_range_q gDefs F c _ _
      (v "expBase") (v "expBase" + v "m") (vv _ (by decide) (by decide) (by decide))
      (valN_add _ _ _ _ _ _ _ (vv _ (by decide) (by decide) (by decide))
        (vv _ (by decide) (by decide) (by decide)))
  · simpa only [Nat.add_sub_cancel_left] using wires_range_q gDefs F c _ _
      (v "cb") (v "cb" + v "W1" * recordStride v) (vv _ (by decide) (by decide) (by decide)) e5

/-- the six spectator slices' wires -/
theorem spect_wires (F : Nat) (c : Ctx) (v : String → Nat) (hv : Values c v)
    (hD : 2 ≤ v "D") :
    Band.wires gDefs F c (.range .q (.lit 0) (.var "expBase")) = strideWires 0 1 (v "expBase") ∧
    Band.wires gDefs F c (.range .q expEnd (.var "dlogBase")) =
      strideWires (v "expBase" + v "m") 1 (v "dlogBase" - (v "expBase" + v "m")) ∧
    Band.wires gDefs F c (.range .q dlogEnd (.var "addrBase")) =
      strideWires (v "dlogBase" + 3 * v "D") 1 (v "addrBase" - (v "dlogBase" + 3 * v "D")) ∧
    Band.wires gDefs F c (.range .q addrEnd (.var "ppBase")) =
      strideWires (v "addrBase" + v "w1") 1 (v "ppBase" - (v "addrBase" + v "w1")) ∧
    Band.wires gDefs F c (.range .q ppEnd (.var "cb")) =
      strideWires (v "ppBase" + 2 ^ v "w1") 1 (v "cb" - (v "ppBase" + 2 ^ v "w1")) ∧
    Band.wires gDefs F c (.range .q recEnd (.var "dim")) =
      strideWires (v "cb" + v "W1" * recordStride v) 1
        (v "dim" - (v "cb" + v "W1" * recordStride v)) := by
  have vv (s : String) (h0 : s ≠ "z") (h1 : s ≠ "y") (h2 : s ≠ "x0") :=
    valN_var gDefs F c s (v s) (hv s h0 h1 h2)
  obtain ⟨e1, e2, e3, e4, e5⟩ := ends_value F c v hv hD
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [Nat.sub_zero] using wires_range_q gDefs F c _ _ 0 (v "expBase")
      (valN_lit _ _ _ _) (vv _ (by decide) (by decide) (by decide))
  · exact wires_range_q gDefs F c _ _ _ _ e1 (vv _ (by decide) (by decide) (by decide))
  · exact wires_range_q gDefs F c _ _ _ _ e2 (vv _ (by decide) (by decide) (by decide))
  · exact wires_range_q gDefs F c _ _ _ _ e3 (vv _ (by decide) (by decide) (by decide))
  · exact wires_range_q gDefs F c _ _ _ _ e4 (vv _ (by decide) (by decide) (by decide))
  · exact wires_range_q gDefs F c _ _ _ _ e5 (vv _ (by decide) (by decide) (by decide))

/-- the input writer's wires, in its tensor order: thirteen bands covering `[0, dim)` -/
def inputList (v : String → Nat) : List Nat :=
  (((((((((((strideWires 0 1 (v "expBase") ++ strideWires (v "expBase") 1 (v "m")) ++
    strideWires (v "expBase" + v "m") 1 (v "dlogBase" - (v "expBase" + v "m"))) ++
    strideWires (v "dlogBase" + 0) 3 (v "D")) ++ strideWires (v "dlogBase" + 1) 3 (v "D")) ++
    strideWires (v "dlogBase" + 2) 3 (v "D")) ++
    strideWires (v "dlogBase" + 3 * v "D") 1 (v "addrBase" - (v "dlogBase" + 3 * v "D"))) ++
    strideWires (v "addrBase") 1 (v "w1")) ++
    strideWires (v "addrBase" + v "w1") 1 (v "ppBase" - (v "addrBase" + v "w1"))) ++
    strideWires (v "ppBase") 1 (2 ^ v "w1")) ++
    strideWires (v "ppBase" + 2 ^ v "w1") 1 (v "cb" - (v "ppBase" + 2 ^ v "w1"))) ++
    strideWires (v "cb") 1 (v "W1" * recordStride v)) ++
    strideWires (v "cb" + v "W1" * recordStride v) 1
      (v "dim" - (v "cb" + v "W1" * recordStride v))

/-- the output writer's wires: the same bands without the record band -/
def outputList (v : String → Nat) : List Nat :=
  ((((((((((strideWires 0 1 (v "expBase") ++ strideWires (v "expBase") 1 (v "m")) ++
    strideWires (v "expBase" + v "m") 1 (v "dlogBase" - (v "expBase" + v "m"))) ++
    strideWires (v "dlogBase" + 0) 3 (v "D")) ++ strideWires (v "dlogBase" + 1) 3 (v "D")) ++
    strideWires (v "dlogBase" + 2) 3 (v "D")) ++
    strideWires (v "dlogBase" + 3 * v "D") 1 (v "addrBase" - (v "dlogBase" + 3 * v "D"))) ++
    strideWires (v "addrBase") 1 (v "w1")) ++
    strideWires (v "addrBase" + v "w1") 1 (v "ppBase" - (v "addrBase" + v "w1"))) ++
    strideWires (v "ppBase") 1 (2 ^ v "w1")) ++
    strideWires (v "ppBase" + 2 ^ v "w1") 1 (v "cb" - (v "ppBase" + 2 ^ v "w1"))) ++
    strideWires (v "cb" + v "W1" * recordStride v) 1
      (v "dim" - (v "cb" + v "W1" * recordStride v))

theorem input_wires (F : Nat) (c : Ctx) (v : String → Nat) (hv : Values c v)
    (hD : 2 ≤ v "D") : Writer.wires gDefs F c input = inputList v := by
  obtain ⟨hA, hP, hE, hR⟩ := band_wires F c v hv hD
  obtain ⟨s0, s1, s2, s3, s4, s5⟩ := spect_wires F c v hv hD
  simp only [input, middle, head, spect0, spect1, spect2, spect3, spect4, spect5, spectW,
    Writer.wires, addressW, productW, exponentW, operandW, carryW, hA, hP, hE, hR, s0, s1, s2,
    s3, s4, s5, data_wires F c v hv, inputList]

theorem output_wires (F : Nat) (c : Ctx) (v : String → Nat) (hv : Values c v)
    (hD : 2 ≤ v "D") : Writer.wires gDefs F c output = outputList v := by
  obtain ⟨hA, hP, hE, _⟩ := band_wires F c v hv hD
  obtain ⟨s0, s1, s2, s3, s4, s5⟩ := spect_wires F c v hv hD
  simp only [output, middle, head, spect0, spect1, spect2, spect3, spect4, spect5, spectW,
    Writer.wires, addressW, productW, exponentW, operandW, carryW, hA, hP, hE, s0, s1, s2,
    s3, s4, s5, data_wires F c v hv, outputList]

/-- the `assumes` names every wire -/
theorem input_covers (v : String → Nat) (G : Geo v) (q : Nat) (hq : q < v "dim") :
    q ∈ inputList v := by
  have := G.exp_dlog; have := G.dlog_addr; have := G.addr_pp; have := G.pp_cb
  have := G.w1_pow; have := G.cb_dim
  simp only [inputList, List.mem_append, mem_stride1, mem_stride3]
  omega

/-- the `ensures` names every wire but the record band -/
theorem output_covers (v : String → Nat) (G : Geo v) (q : Nat) (hq : q < v "dim")
    (hrec : ¬ (v "cb" ≤ q ∧ q < v "cb" + v "W1" * recordStride v)) : q ∈ outputList v := by
  have := G.exp_dlog; have := G.dlog_addr; have := G.addr_pp; have := G.pp_cb
  have := G.w1_pow; have := G.cb_dim
  simp only [outputList, List.mem_append, mem_stride1, mem_stride3]
  omega

/-- … and no record wire -/
theorem output_no_record (v : String → Nat) (G : Geo v) (q : Nat) (hq : q ∈ outputList v) :
    ¬ (v "cb" ≤ q ∧ q < v "cb" + v "W1" * recordStride v) := by
  have := G.exp_dlog; have := G.dlog_addr; have := G.addr_pp; have := G.pp_cb
  have := G.w1_pow; have := G.cb_dim
  simp only [outputList, List.mem_append, mem_stride1, mem_stride3] at hq
  omega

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

/-- the input writer on a clean background writes the coherent lane's label at the spectator
background `z` -/
theorem input_basis (F : Nat) (c : Ctx) (v : String → Nat) (hv : Values c v) (G : Geo v)
    (tanf : Nat → Nat) (z y x0 : Nat) (hz : c.lookupVar "z" = (z : ℂ))
    (hy : c.lookupVar "y" = (y : ℂ)) (hx0 : c.lookupVar "x0" = (x0 : ℂ))
    (hzlt : z < 2 ^ v "dim") :
    basisOf gDefs F c input (fun _ ↦ false) = lab v tanf (fun q ↦ z.testBit q) x0 y 0 := by
  have := G.exp_dlog; have := G.dlog_addr; have := G.addr_pp; have := G.pp_cb
  have := G.w1_pow; have := G.cb_dim; have := G.D2
  obtain ⟨hA, hP, hE, hR⟩ := band_wires F c v hv G.D2
  obtain ⟨s0, s1, s2, s3, s4, s5⟩ := spect_wires F c v hv G.D2
  obtain ⟨e1, e2, e3, e4, e5⟩ := ends_value F c v hv G.D2
  have hD0 := data_wires F c v hv 0
  have hD1 := data_wires F c v hv 1
  have hD2 := data_wires F c v hv 2
  have vz : toN (SExpr.evalF gDefs F c (.var "z")) = z := valN_toN (valN_var _ _ _ _ _ hz)
  have vy : toN (SExpr.evalF gDefs F c (.var "y")) = y := valN_toN (valN_var _ _ _ _ _ hy)
  have vx : toN (SExpr.evalF gDefs F c (.var "x0")) = x0 := valN_toN (valN_var _ _ _ _ _ hx0)
  have vs (lo : SExpr) (l : Nat) (hl : SExpr.evalF gDefs F c lo = (l : ℂ)) :
      toN (SExpr.evalF gDefs F c ((SExpr.var "z").shr lo)) = z / 2 ^ l :=
    valN_toN (valN_shr _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hz) hl)
  have hhigh : ∀ q, v "dim" ≤ q → z.testBit q = false := fun q hq ↦
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hzlt (Nat.pow_le_pow_right (by norm_num) hq))
  funext q
  simp only [input, middle, head, spect0, spect1, spect2, spect3, spect4, spect5, spectW,
    exponentW, operandW, carryW, addressW, productW, basisOf]
  simp only [hA, hP, hE, hR, s0, s1, s2, s3, s4, s5, hD0, hD1, hD2, vz, vy, vx, vs _ _ e1,
    vs _ _ e2, vs _ _ e3, vs _ _ e4, vs _ _ e5]
  simp (config := { maxSteps := 4000000 }) only [writeBits_ite1, writeBits_ite3, clear_ite1,
    clear_ite3, testBit_div_pow]
  simp only [lab, dl]
  rcases (show q < v "expBase" ∨ (v "expBase" ≤ q ∧ q < v "expBase" + v "m") ∨
      (v "expBase" + v "m" ≤ q ∧ q < v "dlogBase") ∨
      (v "dlogBase" ≤ q ∧ q < v "dlogBase" + 3 * v "D" ∧ (q - v "dlogBase") % 3 = 0) ∨
      (v "dlogBase" ≤ q ∧ q < v "dlogBase" + 3 * v "D" ∧ (q - v "dlogBase") % 3 = 1) ∨
      (v "dlogBase" ≤ q ∧ q < v "dlogBase" + 3 * v "D" ∧ (q - v "dlogBase") % 3 = 2) ∨
      (v "dlogBase" + 3 * v "D" ≤ q ∧ q < v "addrBase") ∨
      (v "addrBase" ≤ q ∧ q < v "addrBase" + v "w1") ∨
      (v "addrBase" + v "w1" ≤ q ∧ q < v "ppBase") ∨
      (v "ppBase" ≤ q ∧ q < v "ppBase" + 2 ^ v "w1") ∨
      (v "ppBase" + 2 ^ v "w1" ≤ q ∧ q < v "cb") ∨
      (v "cb" ≤ q ∧ q < v "cb" + v "W1" * recordStride v) ∨
      (v "cb" + v "W1" * recordStride v ≤ q ∧ q < v "dim") ∨ v "dim" ≤ q by omega) with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
  simp (disch := omega) only [if_pos, if_neg] <;>
  first | rfl | (congr 1; omega) | (rw [hhigh q (by omega)])

/-- the source's result at the family context -/
theorem result_value (F : Nat) (c : Ctx) (v : String → Nat) (hv : Values c v)
    (T : Tables) (hT : T.At c) (y x0 : Nat) (hy : c.lookupVar "y" = (y : ℂ)) (hx0 : c.lookupVar "x0" = (x0 : ℂ))
    (hx : x0 < 2 ^ v "D") :
    SExpr.evalF gDefs (fuel F v) c resultExpr = (accumulator T v (v "W1") y x0 : ℂ) := by
  have hh := HoareLoop1Value.pyLoop1_app_value
    (F + AnfFold.anfFuel (v "w1") (v "D") (2 ^ v "w1") + 2) c
    (.var "P") (.var "mx") (.var "D") (.var "w1") (.var "W1") (.var "i") (.var "x0") (.var "y")
    (v "P") (v "mx") (v "D") (v "w1") (v "W1") (v "i") x0 y T hT (v "W1")
    (hv "W1" (by decide) (by decide) (by decide))
    (valN_var _ _ _ _ _ (hv "P" (by decide) (by decide) (by decide)))
    (valN_var _ _ _ _ _ (hv "mx" (by decide) (by decide) (by decide)))
    (valN_var _ _ _ _ _ (hv "D" (by decide) (by decide) (by decide)))
    (valN_var _ _ _ _ _ (hv "w1" (by decide) (by decide) (by decide)))
    (valN_var _ _ _ _ _ (hv "W1" (by decide) (by decide) (by decide)))
    (valN_var _ _ _ _ _ (hv "i" (by decide) (by decide) (by decide)))
    (valN_var _ _ _ _ _ hx0) (valN_var _ _ _ _ _ hy) hx
  have hf : F + AnfFold.anfFuel (v "w1") (v "D") (2 ^ v "w1") + 2 + v "W1" +
      v "w1" + 9 = fuel F v := by unfold fuel HoareLoop1LookupAgreement.fuel; omega
  rw [hf] at hh
  exact hh

/-- the output writer on a clean background writes the label after all windows -/
theorem output_basis (F : Nat) (c : Ctx) (v : String → Nat) (hv : Values c v) (G : Geo v)
    (T : Tables) (hT : T.At c) (tanf : Nat → Nat) (z y x0 : Nat) (hz : c.lookupVar "z" = (z : ℂ))
    (hy : c.lookupVar "y" = (y : ℂ)) (hx0 : c.lookupVar "x0" = (x0 : ℂ))
    (hzlt : z < 2 ^ v "dim") (hx : x0 < 2 ^ v "D")
    (hs : dl v tanf (v "W1") x0 y = accumulator T v (v "W1") y x0) :
    basisOf gDefs (fuel F v) c output (fun _ ↦ false) =
      lab v tanf (fun q ↦ z.testBit q) x0 y (v "W1") := by
  have := G.exp_dlog; have := G.dlog_addr; have := G.addr_pp; have := G.pp_cb
  have := G.w1_pow; have := G.cb_dim; have := G.D2
  obtain ⟨hA, hP, hE, hR⟩ := band_wires (fuel F v) c v hv G.D2
  obtain ⟨s0, s1, s2, s3, s4, s5⟩ := spect_wires (fuel F v) c v hv G.D2
  obtain ⟨e1, e2, e3, e4, e5⟩ := ends_value (fuel F v) c v hv G.D2
  have hD0 := data_wires (fuel F v) c v hv 0
  have hD1 := data_wires (fuel F v) c v hv 1
  have hD2 := data_wires (fuel F v) c v hv 2
  have vz : toN (SExpr.evalF gDefs (fuel F v) c (.var "z")) = z :=
    valN_toN (valN_var _ _ _ _ _ hz)
  have vy : toN (SExpr.evalF gDefs (fuel F v) c (.var "y")) = y :=
    valN_toN (valN_var _ _ _ _ _ hy)
  have vr : toN (SExpr.evalF gDefs (fuel F v) c resultExpr) = accumulator T v (v "W1") y x0 :=
    valN_toN (result_value F c v hv T hT y x0 hy hx0 hx)
  have vs (lo : SExpr) (l : Nat) (hl : SExpr.evalF gDefs (fuel F v) c lo = (l : ℂ)) :
      toN (SExpr.evalF gDefs (fuel F v) c ((SExpr.var "z").shr lo)) = z / 2 ^ l :=
    valN_toN (valN_shr _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hz) hl)
  have hhigh : ∀ q, v "dim" ≤ q → z.testBit q = false := fun q hq ↦
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hzlt (Nat.pow_le_pow_right (by norm_num) hq))
  funext q
  simp only [output, middle, head, spect0, spect1, spect2, spect3, spect4, spect5, spectW,
    exponentW, operandW, carryW, addressW, productW, basisOf]
  simp only [hA, hP, hE, hR, s0, s1, s2, s3, s4, s5, hD0, hD1, hD2, vz, vy, vr, vs _ _ e1,
    vs _ _ e2, vs _ _ e3, vs _ _ e4, vs _ _ e5]
  simp (config := { maxSteps := 4000000 }) only [writeBits_ite1, writeBits_ite3, clear_ite1,
    clear_ite3, testBit_div_pow]
  simp only [lab, hs]
  rcases (show q < v "expBase" ∨ (v "expBase" ≤ q ∧ q < v "expBase" + v "m") ∨
      (v "expBase" + v "m" ≤ q ∧ q < v "dlogBase") ∨
      (v "dlogBase" ≤ q ∧ q < v "dlogBase" + 3 * v "D" ∧ (q - v "dlogBase") % 3 = 0) ∨
      (v "dlogBase" ≤ q ∧ q < v "dlogBase" + 3 * v "D" ∧ (q - v "dlogBase") % 3 = 1) ∨
      (v "dlogBase" ≤ q ∧ q < v "dlogBase" + 3 * v "D" ∧ (q - v "dlogBase") % 3 = 2) ∨
      (v "dlogBase" + 3 * v "D" ≤ q ∧ q < v "addrBase") ∨
      (v "addrBase" ≤ q ∧ q < v "addrBase" + v "w1") ∨
      (v "addrBase" + v "w1" ≤ q ∧ q < v "ppBase") ∨
      (v "ppBase" ≤ q ∧ q < v "ppBase" + 2 ^ v "w1") ∨
      (v "ppBase" + 2 ^ v "w1" ≤ q ∧ q < v "cb") ∨
      (v "cb" ≤ q ∧ q < v "cb" + v "W1" * recordStride v) ∨
      (v "cb" + v "W1" * recordStride v ≤ q ∧ q < v "dim") ∨ v "dim" ≤ q by omega) with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
  simp (disch := omega) only [if_pos, if_neg] <;>
  first | rfl | (congr 1; omega) | (rw [hhigh q (by omega)])

/-! ## §5 The family as a density -/

abbrev Index := Nat × Nat × Nat

def context (c : Ctx) (p : Index) : Ctx :=
  ((c.withVar "z" (p.1 : ℂ)).withVar "y" (p.2.1 : ℂ)).withVar "x0" (p.2.2 : ℂ)

def indices (v : String → Nat) : Finset Index :=
  (Finset.range (2 ^ v "dim")).product
    ((Finset.range (2 ^ v "m")).product (Finset.range (2 ^ v "D")))

/-- the amplitude index `z + 2^dim·(y + 2^m·x0)` -/
def encode (v : String → Nat) (p : Index) : Nat :=
  p.1 + 2 ^ v "dim" * (p.2.1 + 2 ^ v "m" * p.2.2)

def amplitude (c : Ctx) (v : String → Nat) (p : Index) : ℂ := c.lookupAmp "α" (encode v p)

theorem mem_indices (v : String → Nat) (p : Index) :
    p ∈ indices v ↔ p.1 < 2 ^ v "dim" ∧ p.2.1 < 2 ^ v "m" ∧ p.2.2 < 2 ^ v "D" := by
  simp only [indices, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_range]

theorem context_values (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (p : Index) : Values (context c p) v := by
  intro s h0 h1 h2
  simpa [context, Ctx.withVar, Ctx.lookupVar, h0, h1, h2, Ne.symm h0, Ne.symm h1, Ne.symm h2]
    using hv s

/-- the writers read no `z`/`y`/`x0` value, so any member context has the same values -/
theorem valuesC (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (a b d : ℂ) : Values (((c.withVar "z" a).withVar "y" b).withVar "x0" d) v := by
  intro s h0 h1 h2
  simpa [Ctx.withVar, Ctx.lookupVar, h0, h1, h2, Ne.symm h0, Ne.symm h1, Ne.symm h2] using hv s

theorem context_z (c : Ctx) (p : Index) : (context c p).lookupVar "z" = (p.1 : ℂ) := by
  simp [context, Ctx.withVar, Ctx.lookupVar]

theorem context_y (c : Ctx) (p : Index) : (context c p).lookupVar "y" = (p.2.1 : ℂ) := by
  simp [context, Ctx.withVar, Ctx.lookupVar]

theorem context_x0 (c : Ctx) (p : Index) : (context c p).lookupVar "x0" = (p.2.2 : ℂ) := by
  simp [context, Ctx.withVar, Ctx.lookupVar]

theorem family_vector (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (w : Writer) (hw : isBasisWriter w = true) :
    Ket.toVec gDefs F c (v "dim") (family w) =
      ∑ p ∈ indices v, amplitude c v p •
        f_to_vec (v "dim") (basisOf gDefs F (context c p) w (fun _ ↦ false)) := by
  rw [family, sum_toVec _ _ _ _ _ _ _ _
    (valN_pow _ _ _ _ _ 2 (v "dim") (valN_lit _ _ _ _) (valN_var _ _ _ _ _ (hv "dim")))]
  simp only [indices, Finset.product_eq_sprod, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro z _
  have hm : (c.withVar "z" (z : ℂ)).lookupVar "m" = (v "m" : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using hv "m"
  rw [sum_toVec _ _ _ _ _ _ _ _
    (valN_pow _ _ _ _ _ 2 (v "m") (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hm))]
  apply Finset.sum_congr rfl
  intro y _
  have hD : ((c.withVar "z" (z : ℂ)).withVar "y" (y : ℂ)).lookupVar "D" = (v "D" : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using hv "D"
  rw [sum_toVec _ _ _ _ _ _ _ _
    (valN_pow _ _ _ _ _ 2 (v "D") (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hD))]
  apply Finset.sum_congr rfl
  intro x _
  rw [toVec_smul, toVec_of_isBasis _ _ _ _ _ hw]
  congr 1
  have hindex : SExpr.evalF gDefs F
      (((c.withVar "z" (z : ℂ)).withVar "y" (y : ℂ)).withVar "x0" (x : ℂ)) ampIdx =
      (encode v (z, y, x) : ℂ) := by
    apply valN_add
    · exact valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar])
    · apply valN_mul
      · exact valN_pow _ _ _ _ _ 2 (v "dim") (valN_lit _ _ _ _)
          (valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar] using hv "dim"))
      · apply valN_add
        · exact valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar])
        · apply valN_mul
          · exact valN_pow _ _ _ _ _ 2 (v "m") (valN_lit _ _ _ _)
              (valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar] using hv "m"))
          · exact valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar])
  rw [SExpr.evalF, hindex, toN_natCast]
  rfl

theorem family_density (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (w : Writer) (hw : isBasisWriter w = true) :
    PreparedState gDefs F c (v "dim") { ket := family w } =
      superOf (v "dim") (indices v) (amplitude c v)
        (fun p ↦ basisOf gDefs F (context c p) w (fun _ ↦ false)) := by
  change Ket.toVec _ _ _ _ _ * (Ket.toVec _ _ _ _ _)ᴴ = _
  rw [family_vector F c v hv w hw]
  exact (superOf_eq_ket _ _ _ _).symm

/-- the wires a family names are its writer's at any member context -/
theorem family_mem (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (w : Writer) (L : List Nat)
    (hL : ∀ a b d : ℂ,
      Writer.wires gDefs F (((c.withVar "z" a).withVar "y" b).withVar "x0" d) w = L)
    (q : Nat) : q ∈ Ket.wires gDefs F c (family w) ↔ q ∈ L := by
  simp only [family, Ket.wires, List.mem_flatMap]
  constructor
  · rintro ⟨a, _, b, _, d, _, hq⟩
    rwa [hL a b d] at hq
  · intro hq
    refine ⟨0, ?_, 0, ?_, 0, ?_, ?_⟩
    · have hb := valN_pow gDefs F c (.lit 2) (.var "dim") 2 (v "dim")
        (valN_lit _ _ _ _) (valN_var _ _ _ _ _ (hv "dim"))
      simp only [valN_toN hb, List.bind_eq_flatMap, List.pure_def, List.mem_flatMap,
        List.mem_range, List.mem_singleton]
      exact ⟨0, Nat.two_pow_pos _, by simp⟩
    · have hm : (c.withVar "z" (0 : ℂ)).lookupVar "m" = (v "m" : ℂ) := by
        simpa [Ctx.withVar, Ctx.lookupVar] using hv "m"
      have hb := valN_pow gDefs F (c.withVar "z" 0) (.lit 2) (.var "m") 2 (v "m")
        (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hm)
      simp only [valN_toN hb, List.bind_eq_flatMap, List.pure_def, List.mem_flatMap,
        List.mem_range, List.mem_singleton]
      exact ⟨0, Nat.two_pow_pos _, by simp⟩
    · have hD : ((c.withVar "z" (0 : ℂ)).withVar "y" (0 : ℂ)).lookupVar "D" = (v "D" : ℂ) := by
        simpa [Ctx.withVar, Ctx.lookupVar] using hv "D"
      have hb := valN_pow gDefs F ((c.withVar "z" 0).withVar "y" 0) (.lit 2) (.var "D") 2
        (v "D") (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hD)
      simp only [valN_toN hb, List.bind_eq_flatMap, List.pure_def, List.mem_flatMap,
        List.mem_range, List.mem_singleton]
      exact ⟨0, Nat.two_pow_pos _, by simp⟩
    · rwa [hL 0 0 0]

/-- the `assumes` names every wire: nothing is forgotten on the input side -/
theorem input_names_all (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (G : Geo v) :
    restWires (v "dim") (Ket.wires gDefs F c (family input)) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro q hq
  obtain ⟨hlt, hno⟩ := mem_restWires _ _ q hq
  apply hno
  rw [family_mem F c v hv input _ (fun a b d ↦ input_wires F _ v (valuesC c v hv a b d) G.D2)]
  exact input_covers v G q hlt

/-- a wire the `ensures` forgets is a record wire -/
theorem rest_is_record (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (G : Geo v) (w : Nat)
    (hw : w ∈ restWires (v "dim") (Ket.wires gDefs F c (family output))) :
    v "cb" ≤ w ∧ w < v "cb" + v "W1" * recordStride v := by
  obtain ⟨hlt, hno⟩ := mem_restWires _ _ w hw
  by_contra hc
  apply hno
  rw [family_mem F c v hv output _ (fun a b d ↦ output_wires F _ v (valuesC c v hv a b d) G.D2)]
  exact output_covers v G w hlt hc

/-! ## §6 The channel on the parsed family, the prepared row, the block -/

theorem winRecs_length (v : String → Nat) (G : Geo v) (j : Nat) :
    (winRecs v j).length = recordStride v := by
  have := G.stride
  simp only [winRecs, recs, List.length_append, List.length_map, List.length_range]
  omega

theorem allRecs_length (v : String → Nat) (G : Geo v) :
    ∀ n, (allRecs v n).length = n * recordStride v
  | 0 => by simp [allRecs]
  | n + 1 => by
    simp only [allRecs, List.length_append, allRecs_length v G n, winRecs_length v G]
    ring


/-- the row's `ensures` names no record wire -/
theorem records_rest (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (G : Geo v) :
    ∀ q ∈ allRecs v (v "W1"),
      q ∈ restWires (v "dim") (Ket.wires gDefs F c (family output)) := by
  have := G.exp_dlog; have := G.dlog_addr; have := G.addr_pp; have := G.pp_cb
  have := G.w1_pow; have := G.cb_dim
  intro q hq
  have hq' := (mem_allRecs v G _ q).mp hq
  simp only [restWires, List.mem_filter, List.mem_range, decide_eq_true_eq]
  refine ⟨by omega, fun hw ↦ ?_⟩
  rw [family_mem F c v hv output _ (fun a b d ↦ output_wires F _ v (valuesC c v hv a b d) G.D2)
    q] at hw
  exact output_no_record v G q hw ⟨by omega, by omega⟩


/-- every wire outside the input's bands is avoided by the whole body -/
theorem command_avoids_outside (v : String → Nat) (G : Geo v) (aenv : ArrEnv) (q : Nat)
    (hq : Outside v q) : ComAvoids q (command v aenv) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hq
  have := G.exp_dlog; have := G.dlog_addr; have := G.addr_pp; have := G.pp_cb
  have := G.w1_pow; have := G.stride; have := G.D2; have := G.m_cov
  have hlk : lk v = 2 ^ v "w1" - v "w1" - 1 := rfl
  unfold command
  refine ComAvoids.foldl_range q (v "W1") _ (fun j hj ↦ ?_)
  have hmul : (j + 1) * recordStride v ≤ v "W1" * recordStride v := Nat.mul_le_mul_right _ hj
  rw [Nat.add_mul, Nat.one_mul] at hmul
  have hcopy : ComAvoids q (HoareLoop1Lowering.copyCommand v j) := by
    unfold HoareLoop1Lowering.copyCommand
    apply HoareCascadeContract.command_avoids
    · intro i hi
      simp only [HoareLoop1CopyContract.values, HoareLoop1CopyContract.width] at hi ⊢
      have := Nat.min_le_right (v "w1") (v "m" - j * v "w1")
      omega
    · intro i hi
      simp only [HoareLoop1CopyContract.values, HoareLoop1CopyContract.width] at hi ⊢
      have := Nat.min_le_left (v "w1") (v "m" - j * v "w1")
      omega
  unfold iterationCommand
  refine .useq hcopy (.useq ?_ (.useq ?_ (.useq ?_ (.useq ?_ (.useq ?_ (.useq ?_ hcopy))))))
  · exact pp_avoids v G q (fun i hi ↦ by omega) (fun s hs ↦ by omega)
  · exact table_avoids v j aenv q (fun s hs ↦ by omega) (fun k hk ↦ by omega)
  · exact adder_avoids v j q (fun i hi ↦ by omega) (fun i hi ↦ by rw [recordBase_eq]; omega)
  · exact mx_avoids v j q (fun k hk ↦ by omega) (fun k hk ↦ by rw [mxBase_eq]; omega)
  · exact vent_avoids v j aenv q (fun s hs ↦ by omega) (fun b hb ↦ by rw [mxBase_eq]; omega)
  · exact release_avoids v j q (fun i hi ↦ by omega) (fun s hs ↦ by omega)
      (fun i hi ↦ by rw [relBase_eq]; omega)

/-- every wire at or above the whole record band is avoided by the whole body (the tail's
own record bands ride along) -/
theorem command_avoids_above (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hr : SProp'.holds gDefs F c gL1Req.requires) (aenv : ArrEnv) (q : Nat)
    (hq : v "cb" + v "W1" * recordStride v ≤ q) :
    ComAvoids q (command v aenv) := by
  have G := geo_of v (loop_layout_of_requires F c v hv hr)
  have := G.exp_dlog; have := G.dlog_addr; have := G.addr_pp; have := G.pp_cb; have := G.w1_pow
  exact command_avoids_outside v G aenv q ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- the loop variable `i`, bound by the row's first binder -/
def withI (v : String → Nat) (i : Nat) : String → Nat
  | "i" => i
  | s => v s

theorem withI_values (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (i : Nat) (α : Nat → ℂ) :
    ∀ s, ({ c.withVar "i" (i : ℂ) with
      amps := ("α", α) :: (c.withVar "i" (i : ℂ)).amps } : Ctx).lookupVar s =
        (withI v i s : ℂ) := by
  intro s
  by_cases hi : s = "i"
  · subst s; simp [Ctx.withVar, Ctx.lookupVar, withI]
  · simpa [Ctx.withVar, Ctx.lookupVar, withI, hi, Ne.symm hi] using hv s


/-! ## §7 The same channel at one label: the cells triple the tail row consumes -/

/-- the row's `assumes`, as a cell list (the writer's own tensor order) -/
def inCells (v : String → Nat) (y x0 : Nat) : List (Nat × Bool) :=
  (((((zeroBandCells (v "addrBase") (v "w1") ++ products v) ++
    wordCells (v "expBase") 1 (v "m") y) ++
    wordCells (v "dlogBase" + 1) 3 (v "D") x0) ++
    wordCells (v "dlogBase" + 0) 3 (v "D") 0) ++
    wordCells (v "dlogBase" + 2) 3 (v "D") 0) ++ futureRecords v 0

/-- the row's `ensures`, as a cell list -/
def outCells (v : String → Nat) (y sum : Nat) : List (Nat × Bool) :=
  (((wordCells (v "expBase") 1 (v "m") y ++ wordCells (v "dlogBase" + 1) 3 (v "D") sum) ++
    wordCells (v "dlogBase" + 0) 3 (v "D") 0) ++ zeroBandCells (v "addrBase") (v "w1")) ++
    products v

theorem mem_wordCells (base stride n x : Nat) (p : Nat × Bool) :
    p ∈ wordCells base stride n x ↔ ∃ k, k < n ∧ p = (base + stride * k, x.testBit k) := by
  simp only [wordCells, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, rfl⟩
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, rfl⟩

theorem inCells_fit (v : String → Nat) (G : Geo v) (y x0 : Nat) :
    ∀ p ∈ inCells v y x0, p.1 < v "dim" := by
  have := G.exp_dlog; have := G.dlog_addr; have := G.addr_pp; have := G.pp_cb
  have := G.w1_pow; have := G.cb_dim
  intro p hp
  simp only [inCells, List.mem_append, mem_zeroBandCells, mem_wordCells, products,
    futureRecords, recordStart, Nat.sub_zero, Nat.zero_mul, Nat.add_zero] at hp
  rcases hp with ((((((⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) |
    ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) <;> dsimp only <;> omega

theorem outCells_fit (v : String → Nat) (G : Geo v) (y sum : Nat) :
    ∀ p ∈ outCells v y sum, p.1 < v "dim" := by
  have := G.exp_dlog; have := G.dlog_addr; have := G.addr_pp; have := G.pp_cb
  have := G.w1_pow; have := G.cb_dim
  intro p hp
  simp only [outCells, List.mem_append, mem_zeroBandCells, mem_wordCells, products] at hp
  rcases hp with ((((⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) |
    ⟨k, hk, rfl⟩) <;> dsimp only <;> omega

/-- a label satisfying the input cells IS the family's label over itself -/
theorem lab_of_cells (v : String → Nat) (G : Geo v) (tanf : Nat → Nat) (y x0 : Nat)
    (f : Nat → Bool) (hf : ∀ p ∈ inCells v y x0, f p.1 = p.2) :
    lab v tanf f x0 y 0 = f := by
  have := G.exp_dlog; have := G.dlog_addr; have := G.addr_pp; have := G.pp_cb
  have := G.w1_pow; have := G.D2
  have hcell : ∀ p, p ∈ inCells v y x0 → f p.1 = p.2 := hf
  simp only [inCells, List.mem_append, mem_zeroBandCells, mem_wordCells, products,
    futureRecords, recordStart, Nat.sub_zero, Nat.zero_mul, Nat.add_zero,
    Nat.zero_testBit] at hcell
  funext q
  rcases classify v G q with ⟨i, hi, rfl⟩ | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ |
    ⟨i, hi, rfl⟩ | ⟨s, hs, rfl⟩ | hrec | hout
  · rw [lab_exp v tanf f x0 y 0 i hi]
    have := hcell (v "expBase" + 1 * i, y.testBit i)
      (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨i, hi, rfl⟩)))))
    simpa only [Nat.one_mul] using this.symm
  · rw [lab_rail0 v tanf f x0 y 0 G k hk]
    have := hcell (v "dlogBase" + 3 * k, false) (Or.inl (Or.inl (Or.inr ⟨k, hk, rfl⟩)))
    exact this.symm
  · rw [lab_rail1 v tanf f x0 y 0 G k hk]
    have := hcell (v "dlogBase" + 1 + 3 * k, x0.testBit k)
      (Or.inl (Or.inl (Or.inl (Or.inr ⟨k, hk, rfl⟩))))
    rw [show v "dlogBase" + 3 * k + 1 = v "dlogBase" + 1 + 3 * k by ring]
    exact this.symm
  · rw [lab_rail2 v tanf f x0 y 0 G k hk]
    have := hcell (v "dlogBase" + 2 + 3 * k, false) (Or.inl (Or.inr ⟨k, hk, rfl⟩))
    rw [show v "dlogBase" + 3 * k + 2 = v "dlogBase" + 2 + 3 * k by ring]
    exact this.symm
  · rw [lab_addr v tanf f x0 y 0 G i hi]
    have := hcell (v "addrBase" + i, false)
      (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨i, hi, rfl⟩))))))
    exact this.symm
  · rw [lab_pp v tanf f x0 y 0 G s hs]
    have := hcell (v "ppBase" + s, false)
      (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨s, hs, rfl⟩))))))
    exact this.symm
  · rw [lab_rec v tanf f x0 y 0 G q hrec]
    have := hcell (v "cb" + (q - v "cb"), false) (Or.inr ⟨q - v "cb", by omega, rfl⟩)
    rw [show v "cb" + (q - v "cb") = q by omega] at this
    exact this.symm
  · exact lab_out v tanf f x0 y 0 q hout

/-- the family's final label satisfies the output cells -/
theorem cells_of_lab (v : String → Nat) (G : Geo v) (tanf : Nat → Nat) (y x0 sum : Nat)
    (f : Nat → Bool) (hs : dl v tanf (v "W1") x0 y = sum) :
    ∀ p ∈ outCells v y sum, lab v tanf f x0 y (v "W1") p.1 = p.2 := by
  have := G.exp_dlog; have := G.dlog_addr; have := G.addr_pp; have := G.pp_cb
  have := G.w1_pow; have := G.D2
  intro p hp
  simp only [outCells, List.mem_append, mem_zeroBandCells, mem_wordCells, products,
    Nat.zero_testBit, Nat.add_zero] at hp
  rcases hp with ((((⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) |
    ⟨k, hk, rfl⟩) <;> dsimp only
  · rw [Nat.one_mul, lab_exp v tanf f x0 y _ k hk]
  · rw [show v "dlogBase" + 1 + 3 * k = v "dlogBase" + 3 * k + 1 by ring,
      lab_rail1 v tanf f x0 y _ G k hk, hs]
  · exact lab_rail0 v tanf f x0 y _ G k hk
  · exact lab_addr v tanf f x0 y _ G k hk
  · exact lab_pp v tanf f x0 y _ G k hk

theorem satCells_add' {dim : Nat} {L : List (Nat × Bool)} {ρ σ : DensityMat dim}
    (hρ : satCells dim L ρ) (hσ : satCells dim L σ) : satCells dim L (ρ + σ) := by
  unfold satCells at hρ hσ ⊢
  rw [Matrix.mul_add, Matrix.add_mul, hρ, hσ]

/-- a record mixture keeps every cell off its wires -/
theorem satCells_mix {dim : Nat} (L : List (Nat × Bool)) :
    ∀ (R : List Nat), (∀ p ∈ L, ∀ w ∈ R, p.1 ≠ w) → ∀ ρ : DensityMat dim,
      satCells dim L ρ → satCells dim L (mix dim R ρ)
  | [], _, ρ, h => by rw [mix_nil]; exact h
  | w :: t, hd, ρ, h => by
    rw [mix_cons]
    have ht := satCells_mix L t (fun p hp w' hw' ↦ hd p hp w' (List.mem_cons_of_mem _ hw')) ρ h
    refine satCells_add' ht ?_
    have hx := satCells_frame_of_avoids L
      (fun p hp ↦ ComAvoids.embedU (BaseUCom.X w) (hd p hp w List.mem_cons_self)) _ ht
    simpa only [c_eval_embedU, uc_eval_X_eq, pad_u_conjTranspose, σx_conjTranspose, xConj]
      using hx

/-! ## §8 The parsed row consumed at one label — the cells triple from the `Block` alone

A consumer that must go through the parsed row takes the `Block` — proved above, or
hypothesised — instantiates the prime binder at the caller's index and the amplitude binder at
the one-label amplitude of the basis input (spectator bits included: the `assumes` names every
wire, so the one-label member IS the basis input), and reads the output cells off the row's
`ensures` alone (the record band is what it forgets — `satCells_of_forgetRest`).  Were the row
wrong, this derivation — and every row above it — would have nothing to consume. -/

/-- the row's context at the caller's prime index and an amplitude `g` -/
def ampCtx (c : Ctx) (v : String → Nat) (g : ℕ → ℂ) : Ctx :=
  { c.withVar "i" (v "i" : ℂ) with amps := ("α", g) :: (c.withVar "i" (v "i" : ℂ)).amps }

/-- the one-label amplitude -/
def delta (v : String → Nat) (z y x0 : Nat) : ℕ → ℂ :=
  fun n ↦ if n = encode v (z, y, x0) then 1 else 0

def deltaCtx (c : Ctx) (v : String → Nat) (z y x0 : Nat) : Ctx := ampCtx c v (delta v z y x0)

theorem withI_self (v : String → Nat) (s : String) : withI v (v "i") s = v s := by
  by_cases hi : s = "i"
  · subst hi; rfl
  · simp [withI]

theorem ampCtx_values (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (g : ℕ → ℂ) : ∀ s, (ampCtx c v g).lookupVar s = (v s : ℂ) := by
  intro s
  rw [ampCtx, withI_values c v hv (v "i") g s, withI_self]

theorem encode_injective (v : String → Nat) (p q : Index) (hp : p ∈ indices v)
    (hq : q ∈ indices v) (h : encode v p = encode v q) : p = q := by
  rw [mem_indices] at hp hq
  obtain ⟨hp1, hp2, hp3⟩ := hp
  obtain ⟨hq1, hq2, hq3⟩ := hq
  unfold encode at h
  have h1 : p.1 = q.1 := by
    have := congrArg (· % 2 ^ v "dim") h
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp1, Nat.mod_eq_of_lt hq1] using this
  have h2 : p.2.1 + 2 ^ v "m" * p.2.2 = q.2.1 + 2 ^ v "m" * q.2.2 := by
    rw [h1] at h
    exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (Nat.add_left_cancel h)
  have h3 : p.2.1 = q.2.1 := by
    have := congrArg (· % 2 ^ v "m") h2
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp2, Nat.mod_eq_of_lt hq2] using this
  have h4 : p.2.2 = q.2.2 := by
    rw [h3] at h2
    exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (Nat.add_left_cancel h2)
  exact Prod.ext h1 (Prod.ext h3 h4)

theorem delta_amplitude (c : Ctx) (v : String → Nat) (z y x0 : Nat)
    (hm : (z, y, x0) ∈ indices v) (p : Index) (hp : p ∈ indices v) :
    amplitude (deltaCtx c v z y x0) v p = if p = (z, y, x0) then 1 else 0 := by
  have hamp : amplitude (deltaCtx c v z y x0) v p = delta v z y x0 (encode v p) := by
    simp [amplitude, deltaCtx, ampCtx, Ctx.lookupAmp]
  rw [hamp, delta]
  by_cases h : p = (z, y, x0)
  · rw [if_pos (by rw [h]), if_pos h]
  · rw [if_neg (fun e ↦ h (encode_injective v p _ hp hm e)), if_neg h]

/-- the family at the one-label amplitude is that label's basis vector -/
theorem family_delta (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (w : Writer) (hw : isBasisWriter w = true)
    (z y x0 : Nat) (hm : (z, y, x0) ∈ indices v) :
    Ket.toVec gDefs F (deltaCtx c v z y x0) (v "dim") (family w) =
      f_to_vec (v "dim")
        (basisOf gDefs F (context (deltaCtx c v z y x0) (z, y, x0)) w (fun _ ↦ false)) := by
  rw [family_vector F (deltaCtx c v z y x0) v (ampCtx_values c v hv _) w hw,
    Finset.sum_eq_single (z, y, x0)]
  · rw [delta_amplitude c v z y x0 hm _ hm, if_pos rfl, one_smul]
  · intro p hp hne
    rw [delta_amplitude c v z y x0 hm p hp, if_neg hne, zero_smul]
  · intro h; exact absurd hm h

/-- a basis input agreeing with the `assumes` cells IS the one-label member of the family at
its own spectator bits -/
theorem input_exact (v : String → Nat) (G : Geo v) (tanf : Nat → Nat) (y x0 : Nat)
    (f : Nat → Bool) (hf : ∀ p ∈ inCells v y x0, f p.1 = p.2) :
    f_to_vec (v "dim") f =
      f_to_vec (v "dim") (lab v tanf (fun q ↦ (bitWord f (v "dim")).testBit q) x0 y 0) := by
  apply f_to_vec_congr
  intro q hq
  have h1 : lab v tanf f x0 y 0 q = f q := congrFun (lab_of_cells v G tanf y x0 f hf) q
  rw [← h1]
  unfold lab
  split_ifs <;> first | rfl | exact (testBit_bitWord f (v "dim") q hq).symm

/-- the output cells lie off the wires the `ensures` forgets -/
theorem outCells_named (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (G : Geo v) (z y x0 sum : Nat) :
    ∀ p ∈ outCells v y sum, ∀ w ∈ restWires (v "dim")
      (Ket.wires gDefs F (deltaCtx c v z y x0) (family output)), p.1 ≠ w := by
  have := G.exp_dlog; have := G.dlog_addr; have := G.addr_pp; have := G.pp_cb
  have := G.w1_pow; have := G.cb_dim
  intro p hp w hw
  have hrec := rest_is_record F _ v (ampCtx_values c v hv _) G w hw
  simp only [outCells, List.mem_append, mem_zeroBandCells, mem_wordCells, products] at hp
  rcases hp with ((((⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) |
    ⟨k, hk, rfl⟩) <;> dsimp only <;> omega

/-- THE CELLS TRIPLE FROM THE PARSED ROW ALONE: the `Block` (proved here or hypothesised),
at the caller's prime index and the one-label amplitude, gives the basis reading the tail row
consumes — through the row's own `assumes` and `ensures`, never through the channel -/
theorem cells_of_block (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (hi : v "i" < v "P" + 1)
    (hpre : ∀ g : ℕ → ℂ, SProp'.holds gDefs (fuel F v) (ampCtx c v g) gL1Req.requires)
    (aenv : ArrEnv) (ht : ∀ k, c.lookupArr "Tanf" k = (arrAt aenv "Tanf" k : ℂ))
    (T : Tables) (hT : T.At c)
    (y x0 : Nat) (hy : y < 2 ^ v "m") (hx : x0 < 2 ^ v "D")
    (C : BaseCom (v "dim")) (hB : Block gL1Req gDefs (fuel F v) c (v "dim") C) :
    Triple (satCells (v "dim") (inCells v y x0)) C
      (satCells (v "dim") (outCells v y (accumulator T v (v "W1") y x0))) := by
  have G := geo_of v (loop_layout_of_requires _ _ v (ampCtx_values c v hv 0) (hpre 0))
  apply triple_of_basis_support _ _ _ (inCells_fit v G y x0)
  intro f hf
  set z := bitWord f (v "dim") with hz
  have hzlt : z < 2 ^ v "dim" := bitWord_lt f (v "dim")
  have hm : (z, y, x0) ∈ indices v := (mem_indices v _).mpr ⟨hzlt, hy, hx⟩
  set cc := deltaCtx c v z y x0 with hcc
  have hvδ : ∀ s, cc.lookupVar s = (v s : ℂ) := ampCtx_values c v hv _
  have htδ : ∀ k, cc.lookupArr "Tanf" k = (arrAt aenv "Tanf" k : ℂ) := ht
  have hdl := dl_eq_accumulator F cc v hvδ (hpre _) aenv htδ T hT y x0 hy hx (v "W1") le_rfl
  -- the row at the caller's prime index and the one-label amplitude
  have hBA : BlockAt gL1Req gDefs (fuel F v) cc (v "dim") C := by
    unfold Block at hB
    rw [binders_shape] at hB
    refine hB (v "i") ?_ (delta v z y x0) (hpre _)
    rw [valN_toN (valN_add gDefs (fuel F v) c _ _ (v "P") 1
      (valN_var _ _ _ _ _ (hv "P")) (valN_lit _ _ _ _))]
    exact hi
  -- the family's one-label members: the basis input itself, and the output label
  have hin : Ket.toVec gDefs (fuel F v) cc (v "dim") (family input) = f_to_vec (v "dim") f := by
    rw [family_delta (fuel F v) c v hv input rfl z y x0 hm,
      input_basis (fuel F v) _ v (context_values cc v hvδ (z, y, x0)) G (arrAt aenv "Tanf")
        z y x0 (context_z _ _) (context_y _ _) (context_x0 _ _) hzlt]
    exact (input_exact v G _ y x0 f hf).symm
  have hout : Ket.toVec gDefs (fuel F v) cc (v "dim") (family output) =
      f_to_vec (v "dim") (lab v (arrAt aenv "Tanf") (fun q ↦ z.testBit q) x0 y (v "W1")) := by
    rw [family_delta (fuel F v) c v hv output rfl z y x0 hm,
      output_basis F _ v (context_values cc v hvδ (z, y, x0)) G T hT (arrAt aenv "Tanf") z y x0
        (context_z _ _) (context_y _ _) (context_x0 _ _) hzlt hx hdl]
  -- the basis input meets the row's `assumes` exactly
  have hA : AssertionHolds gDefs (fuel F v) cc (v "dim") gL1Req.assumes
      (outerOf (v "dim") f f) := by
    rw [assumes_shape]
    show satisfiesKetStab gDefs (fuel F v) cc (v "dim") (family input) (outerOf (v "dim") f f)
    unfold satisfiesKetStab
    rw [input_names_all (fuel F v) cc v hvδ G, hin]
    rfl
  have hE := hBA _ hA
  rw [ensures_shape] at hE
  change satisfiesKetStab gDefs (fuel F v) cc (v "dim") (family output) _ at hE
  unfold satisfiesKetStab at hE
  rw [hout] at hE
  -- the output marginal pins the output cells
  have hnamed := outCells_named (fuel F v) c v hv G z y x0 (accumulator T v (v "W1") y x0)
  have hpsd : (c_eval C (outerOf (v "dim") f f)).PosSemidef :=
    c_eval_psd_preserving C _ (Matrix.posSemidef_self_mul_conjTranspose _)
  refine satCells_of_forgetRest _ _ (outCells_fit v G y _) (restWires_lt _ _) hnamed _ hpsd ?_
  rw [hE]
  refine satCells_forgetRest _ _ hnamed _ ?_
  exact satCells_outerOf _ (outCells_fit v G y _) _ _
    (cells_of_lab v G _ y x0 _ _ hdl) (cells_of_lab v G _ y x0 _ _ hdl)

#verify_clean assumes_shape
#verify_clean ensures_shape
#verify_clean binders_shape
#verify_clean dl_eq_accumulator
#verify_clean cells_of_block

end FormalRV.Audit.Gidney2025.HoareLoop1Contract
