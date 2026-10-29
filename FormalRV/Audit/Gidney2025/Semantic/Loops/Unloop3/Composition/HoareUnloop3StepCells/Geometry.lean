import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Composition.HoareLoop3AddBackFamily
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Composition.HoareLoop3CoherentCopies
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.ModAddSub.HoareModAddSubActionConsume
import FormalRV.Audit.Gidney2025.Semantic.Readout.Graph.HoareReadoutGraphSupport
import FormalRV.Audit.Gidney2025.Semantic.Readout.Graph.HoareReadoutGraphCaller
import FormalRV.Audit.Gidney2025.Semantic.Readout.Graph.HoareReadoutGraphCells
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.PhaseProducts.HoareProductActionConsume
import FormalRV.QParamSpec.Hoare.PairRange
import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Composition.HoareUnloop3StepLowering
import FormalRV.Audit.Gidney2025.Semantic.Lookup.HoareLookupCells
import FormalRV.Audit.Gidney2025.Semantic.Lookup.HoareLookupConsume
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareCascadeCells
import FormalRV.Audit.Gidney2025.Semantic.Readout.Outcomes.HoareAdderReadoutChain
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.AddBack.HoareModAddBackPlacement
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.Compare.HoareCompareCoherentUse
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.Compare.HoareCompareCoherent
import FormalRV.QParamSpec.Hoare.Coherent.CoherentCells

/-!
# `gUnloop3Step`: the row's geometry and its cell pieces

The row's geometry from its own `requires` (`Layout`, `layout_of_requires`, with the width
expressions `lkE`, `widthE`, `cbWidthE` and their values), and the cell pieces the rows speak
about (`winD`, `addrC`, `ppZ`, `helper`, `carryZ`, the record bands `recL1`, ..., `band`), each
shown to fit below `dim` (`band_split`, `band_fit`, `winD_fit`, ...).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.HoareUnloop3StepCells

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.QParamSpec.BasisForget FormalRV.Shor.ProgramAdapters.CircPairRail
open ResourceProof (gDefs gGadgets gU3SReq)
open HoareUnloop3StepLowering
open HoareTailRow (triple_lists satCells_append_iff triple_of_blockAt)
open FormalRV.QParamSpec.Hoare (fit_app)
open HoareAddNoCarryAvoids (addNoCarryComAt_avoids)
open HoareLoop1CopyCells (wordCells)
open Matrix
open scoped ComplexOrder BigOperators

/-! ## §1 The row's geometry, from its own `requires` -/

/-- the unit's declared record consumption -/
def bandWidth (v : String → Nat) : Nat :=
  2 * (2 ^ (2 * v "w3") - 2 * v "w3" - 1) + 5 * v "ell" + 5 + 2 * (2 ^ v "w3" - v "w3" - 1)

/-- one lookup's record count -/
def lkRecords (v : String → Nat) : Nat := 2 ^ (2 * v "w3") - 2 * v "w3" - 1

structure Layout (v : String → Nat) : Prop where
  ell2 : 2 ≤ v "ell"
  w_pos : 0 < v "w3"
  slot_above : bandWidth v ≤ v "rOff"
  help_addr : v "helpBase" + 3 * (v "ell" + 2) ≤ v "addrBase"
  addr_pp : v "addrBase" + 2 * v "w3" ≤ v "ppBase"
  pp_dim : v "ppBase" + 2 ^ (2 * v "w3") ≤ v "dim"
  band_top : v "cb" + bandWidth v ≤ v "recTop"
  slot_top : v "cb" + v "rOff" < v "recTop"
  dlog_res : v "dlogBase" + 3 * (v "j" + 1) * v "w3" ≤ v "resBase"
  res_help : v "resBase" + 3 * (v "k" + 1) * v "w3" ≤ v "helpBase"
  pp_top : v "ppBase" + 2 ^ (2 * v "w3") ≤ v "top"
  top_cb : v "top" ≤ v "cb"
  rec_dim : v "recTop" ≤ v "dim"

/-- the pieces of the band-width expression of the parsed row -/
def lkE : SExpr := (SExpr.lit 2).mul ((((SExpr.lit 2).pow ((SExpr.lit 2).mul (.var "w3"))).sub
  ((SExpr.lit 2).mul (.var "w3"))).sub (.lit 1))
def ellE : SExpr := (SExpr.lit 5).mul (.var "ell")
def relE : SExpr := (SExpr.lit 2).mul ((((SExpr.lit 2).pow (.var "w3")).sub (.var "w3")).sub (.lit
    1))
/-- the band-width expression of the parsed row -/
def widthE : SExpr := ((lkE.add ellE).add (.lit 5)).add relE
/-- the band top as the parsed row writes it, with `cb` inside the sum -/
def cbWidthE : SExpr := ((((SExpr.var "cb").add lkE).add ellE).add (.lit 5)).add relE

theorem lk_value (f : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) :
    SExpr.evalF gDefs f c lkE = ((2 * (2 ^ (2 * v "w3") - 2 * v "w3" - 1) : Nat) : ℂ) := by
  have vv (s : String) := valN_var gDefs f c s (v s) (hv s)
  have lit (n : Nat) := evalF_lit_any gDefs f c n
  have h1 : 2 * v "w3" < 2 ^ (2 * v "w3") := Nat.lt_two_pow_self
  exact evalF_mul_nat _ _ _ _ _ _ _ (lit 2) (valN_sub _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _
    (valN_pow gDefs f c _ _ 2 (2 * v "w3") (lit 2) (evalF_mul_nat _ _ _ _ _ _ _ (lit 2) (vv "w3")))
    (evalF_mul_nat _ _ _ _ _ _ _ (lit 2) (vv "w3")) (by omega)) (lit 1) (by omega))

theorem rel_value (f : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) :
    SExpr.evalF gDefs f c relE = ((2 * (2 ^ v "w3" - v "w3" - 1) : Nat) : ℂ) := by
  have vv (s : String) := valN_var gDefs f c s (v s) (hv s)
  have lit (n : Nat) := evalF_lit_any gDefs f c n
  have h2 : v "w3" < 2 ^ v "w3" := Nat.lt_two_pow_self
  exact evalF_mul_nat _ _ _ _ _ _ _ (lit 2) (valN_sub _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _
    (valN_pow gDefs f c _ _ 2 (v "w3") (lit 2) (vv "w3")) (vv "w3") (by omega)) (lit 1)
    (by omega))

theorem width_value (f : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) :
    SExpr.evalF gDefs f c widthE = ((bandWidth v : Nat) : ℂ) := by
  have vv (s : String) := valN_var gDefs f c s (v s) (hv s)
  have lit (n : Nat) := evalF_lit_any gDefs f c n
  exact evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (lk_value f c v hv)
    (evalF_mul_nat _ _ _ _ _ _ _ (lit 5) (vv "ell"))) (lit 5)) (rel_value f c v hv)

theorem cb_width_value (f : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) :
    SExpr.evalF gDefs f c cbWidthE = ((v "cb" + bandWidth v : Nat) : ℂ) := by
  have vv (s : String) := valN_var gDefs f c s (v s) (hv s)
  have lit (n : Nat) := evalF_lit_any gDefs f c n
  have := evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
    (evalF_add_nat _ _ _ _ _ _ _ (vv "cb") (lk_value f c v hv))
    (evalF_mul_nat _ _ _ _ _ _ _ (lit 5) (vv "ell"))) (lit 5)) (rel_value f c v hv)
  unfold cbWidthE ellE
  rw [this]
  unfold bandWidth
  push_cast
  ring

theorem layout_of_requires (f : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hr : SProp'.holds gDefs f c gU3SReq.requires) : Layout v := by
  have vv (s : String) := valN_var gDefs f c s (v s) (hv s)
  have lit (n : Nat) := evalF_lit_any gDefs f c n
  obtain ⟨h1, h2, -, -, -, h6, -, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, -⟩ := hr
  have hp2 := valN_pow gDefs f c _ _ 2 (2 * v "w3") (lit 2)
    (evalF_mul_nat _ _ _ _ _ _ _ (lit 2) (vv "w3"))
  exact ⟨le_of_holds _ _ _ _ _ _ _ (lit 2) (vv "ell") h1,
    lt_of_holds _ _ _ _ _ _ _ (lit 0) (vv "w3") h2,
    le_of_holds _ _ _ _ _ _ _ (width_value f c v hv) (vv "rOff") h6,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "helpBase")
      (evalF_mul_nat _ _ _ _ _ _ _ (lit 3) (evalF_add_nat _ _ _ _ _ _ _ (vv "ell") (lit 2))))
      (vv "addrBase") h8,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "addrBase")
      (evalF_mul_nat _ _ _ _ _ _ _ (lit 2) (vv "w3"))) (vv "ppBase") h9,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "ppBase") hp2) (vv "dim") h10,
    le_of_holds _ _ _ _ _ _ _ (cb_width_value f c v hv) (vv "recTop") h11,
    lt_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "cb") (vv "rOff")) (vv "recTop") h12,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "dlogBase")
      (evalF_mul_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (lit 3)
        (evalF_add_nat _ _ _ _ _ _ _ (vv "j") (lit 1))) (vv "w3"))) (vv "resBase") h13,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "resBase")
      (evalF_mul_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (lit 3)
        (evalF_add_nat _ _ _ _ _ _ _ (vv "k") (lit 1))) (vv "w3"))) (vv "helpBase") h14,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "ppBase") hp2) (vv "top") h15,
    le_of_holds _ _ _ _ _ _ _ (vv "top") (vv "cb") h16,
    le_of_holds _ _ _ _ _ _ _ (vv "recTop") (vv "dim") h17⟩


/-! ## §2 The cell pieces -/

/-- the dlog window `j` (the high copy's controls) -/
def winD (v : String → Nat) (x : Nat) : List (Nat × Bool) :=
  wordCells (v "dlogBase" + 3 * (v "j" * v "w3") + 1) 3 (v "w3") x
/-- the residue window `k` (the low copy's controls) -/
def winR (v : String → Nat) (y : Nat) : List (Nat × Bool) :=
  wordCells (v "resBase" + 3 * (v "k" * v "w3") + 1) 3 (v "w3") y
def addrC (v : String → Nat) (a : Nat) : List (Nat × Bool) :=
  wordCells (v "addrBase") 1 (2 * v "w3") a
def addrLo (v : String → Nat) (lo : Nat) : List (Nat × Bool) := wordCells (v "addrBase") 1 (v "w3")
    lo
def addrHi (v : String → Nat) (hi : Nat) : List (Nat × Bool) :=
  wordCells (v "addrBase" + v "w3") 1 (v "w3") hi
def ppZ (v : String → Nat) : List (Nat × Bool) := zeroBandCells (v "ppBase") (2 ^ (2 * v "w3"))
def ppLoZ (v : String → Nat) : List (Nat × Bool) := zeroBandCells (v "ppBase") (2 ^ v "w3")
def ppHiZ (v : String → Nat) : List (Nat × Bool) :=
  zeroBandCells (v "ppBase" + 2 ^ v "w3") (2 ^ v "w3")
def ppRestZ (v : String → Nat) : List (Nat × Bool) :=
  zeroBandCells (v "ppBase" + 2 ^ v "w3" + 2 ^ v "w3") (2 ^ (2 * v "w3") - 2 ^ v "w3" - 2 ^ v "w3")
def ppLoP (v : String → Nat) (a : Nat) : List (Nat × Bool) :=
  (List.range (2 ^ v "w3")).map (fun S ↦ (v "ppBase" + S,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.ppUpto a S (v "w3")))
def ppHiP (v : String → Nat) (a : Nat) : List (Nat × Bool) :=
  (List.range (2 ^ v "w3")).map (fun S ↦ (v "ppBase" + 2 ^ v "w3" + S,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.ppUpto a S (v "w3")))
/-- the helper's three rails: rail 0 `r0`, rail 1 `r1`, rail 2 clean -/
def helper (v : String → Nat) (r0 r1 : Nat) : List (Nat × Bool) :=
  HoareAddNoCarry.dataCellsAt (v "helpBase") (v "ell" + 1) r0 r1
def rail0 (v : String → Nat) (x : Nat) : List (Nat × Bool) :=
  wordCells (v "helpBase") 3 (v "ell" + 1) x
def rail1 (v : String → Nat) (x : Nat) : List (Nat × Bool) :=
  wordCells (v "helpBase" + 1) 3 (v "ell" + 1) x
def carryZ (v : String → Nat) : List (Nat × Bool) := wordCells (v "helpBase" + 2) 3 (v "ell" + 1) 0
def flagC (v : String → Nat) : List (Nat × Bool) := [(flag v, false)]
def recL1 (v : String → Nat) : List (Nat × Bool) := zeroBandCells (v "cb") (lkRecords v)
def recSub (v : String → Nat) : List (Nat × Bool) := zeroBandCells (release v) (v "ell")
def recMx1 (v : String → Nat) : List (Nat × Bool) :=
  zeroBandCells (release v + v "ell") (v "ell" + 1)
def recAB (v : String → Nat) : List (Nat × Bool) :=
  zeroBandCells (release v + 2 * v "ell" + 1) (v "ell")
def recFix (v : String → Nat) : List (Nat × Bool) := [(fixup v, false)]
def recFix2 (v : String → Nat) : List (Nat × Bool) := [(fixup v + 1, false)]
def recL2 (v : String → Nat) : List (Nat × Bool) :=
  zeroBandCells (release v + 3 * v "ell" + 3) (lkRecords v)
def recCmp (v : String → Nat) : List (Nat × Bool) :=
  zeroBandCells (records v + 3 * v "ell" + 3) (v "ell" + 1)
def recMx2 (v : String → Nat) : List (Nat × Bool) :=
  zeroBandCells (records v + 4 * v "ell" + 4) (v "ell" + 1)
def relW (v : String → Nat) : Nat := 2 ^ v "w3" - v "w3" - 1
def recRelL (v : String → Nat) : List (Nat × Bool) :=
  zeroBandCells (records v + 5 * v "ell" + 5) (relW v)
def recRelH (v : String → Nat) : List (Nat × Bool) :=
  zeroBandCells (records v + 5 * v "ell" + 5 + relW v) (relW v)
def band (v : String → Nat) : List (Nat × Bool) := zeroBandCells (v "cb") (bandWidth v)

/-- the numeric facts every membership argument needs -/
theorem geo (v : String → Nat) (h : Layout v) :
    v "w3" < 2 ^ v "w3" ∧ 2 * v "w3" < 2 ^ (2 * v "w3") ∧
    2 ^ v "w3" + 2 ^ v "w3" ≤ 2 ^ (2 * v "w3") ∧ v "cb" + bandWidth v ≤ v "dim" ∧
    v "cb" + v "rOff" < v "dim" ∧ v "ppBase" + 2 ^ (2 * v "w3") ≤ v "cb" ∧
    v "helpBase" + 3 * (v "ell" + 2) ≤ v "addrBase" := by
  have hw : v "w3" < 2 ^ v "w3" := Nat.lt_two_pow_self
  have h2w : 2 * v "w3" < 2 ^ (2 * v "w3") := Nat.lt_two_pow_self
  have hpow : 2 ^ v "w3" + 2 ^ v "w3" ≤ 2 ^ (2 * v "w3") := by
    rw [show 2 * v "w3" = v "w3" + v "w3" by omega, pow_add]
    have : 2 ≤ 2 ^ v "w3" := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ v "w3" := Nat.pow_le_pow_right (by omega) h.w_pos
    nlinarith
  have := h.band_top; have := h.rec_dim; have := h.slot_top; have := h.pp_top; have := h.top_cb
  exact ⟨hw, h2w, hpow, by omega, by omega, by omega, h.help_addr⟩

/-! membership of the band pieces -/

theorem mem_zeroBand_add (a m n : Nat) (p : Nat × Bool) :
    p ∈ zeroBandCells a (m + n) ↔ p ∈ zeroBandCells a m ∨ p ∈ zeroBandCells (a + m) n := by
  simp only [mem_zeroBandCells]
  constructor
  · rintro ⟨k, hk, rfl⟩
    by_cases hkm : k < m
    · exact Or.inl ⟨k, hkm, rfl⟩
    · exact Or.inr ⟨k - m, by omega, by simp only [Prod.mk.injEq, and_true]; omega⟩
  · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
    · exact ⟨k, by omega, rfl⟩
    · exact ⟨m + k, by omega, by simp only [Prod.mk.injEq, and_true]; omega⟩

theorem zeroBand_one (a : Nat) : zeroBandCells a 1 = [(a, false)] := by
  simp [zeroBandCells]

/-- the record band, cut into the eleven sub-bands the statements consume -/
theorem band_split (v : String → Nat) (h : Layout v) (p : Nat × Bool) :
    p ∈ band v ↔ p ∈ recL1 v ∨ p ∈ recSub v ∨ p ∈ recMx1 v ∨ p ∈ recAB v ∨ p ∈ recFix v ∨
      p ∈ recFix2 v ∨ p ∈ recL2 v ∨ p ∈ recCmp v ∨ p ∈ recMx2 v ∨ p ∈ recRelL v ∨
      p ∈ recRelH v := by
  obtain ⟨hw, h2w, -, -, -, -, -⟩ := geo v h
  have hsplit : band v = zeroBandCells (v "cb") (lkRecords v + (v "ell" + ((v "ell" + 1) +
      (v "ell" + (1 + (1 + (lkRecords v + ((v "ell" + 1) + ((v "ell" + 1) +
        (relW v + relW v)))))))))) := by
    unfold band bandWidth lkRecords relW
    congr 1
    omega
  have hb1 : release v = v "cb" + lkRecords v := by unfold release lkRecords; omega
  have hb2 : release v + v "ell" = v "cb" + lkRecords v + v "ell" := by omega
  have hb3 : release v + 2 * v "ell" + 1 = v "cb" + lkRecords v + v "ell" + (v "ell" + 1) := by
    omega
  have hb4 : fixup v = v "cb" + lkRecords v + v "ell" + (v "ell" + 1) + v "ell" := by
    unfold fixup; omega
  have hb5 : fixup v + 1 = v "cb" + lkRecords v + v "ell" + (v "ell" + 1) + v "ell" + 1 := by
    omega
  have hb6 : release v + 3 * v "ell" + 3 =
      v "cb" + lkRecords v + v "ell" + (v "ell" + 1) + v "ell" + 1 + 1 := by omega
  have hb7 : records v + 3 * v "ell" + 3 =
      v "cb" + lkRecords v + v "ell" + (v "ell" + 1) + v "ell" + 1 + 1 + lkRecords v := by
    unfold records lkRecords; omega
  have hb8 : records v + 4 * v "ell" + 4 = v "cb" + lkRecords v + v "ell" + (v "ell" + 1) +
      v "ell" + 1 + 1 + lkRecords v + (v "ell" + 1) := by unfold records lkRecords; omega
  have hb9 : records v + 5 * v "ell" + 5 = v "cb" + lkRecords v + v "ell" + (v "ell" + 1) +
      v "ell" + 1 + 1 + lkRecords v + (v "ell" + 1) + (v "ell" + 1) := by
    unfold records lkRecords; omega
  have hb10 : records v + 5 * v "ell" + 5 + relW v = v "cb" + lkRecords v + v "ell" +
      (v "ell" + 1) + v "ell" + 1 + 1 + lkRecords v + (v "ell" + 1) + (v "ell" + 1) + relW v := by
    omega
  rw [hsplit, mem_zeroBand_add (v "cb") (lkRecords v),
    mem_zeroBand_add (v "cb" + lkRecords v) (v "ell"),
    mem_zeroBand_add (v "cb" + lkRecords v + v "ell") (v "ell" + 1),
    mem_zeroBand_add (v "cb" + lkRecords v + v "ell" + (v "ell" + 1)) (v "ell"),
    mem_zeroBand_add (v "cb" + lkRecords v + v "ell" + (v "ell" + 1) + v "ell") 1,
    mem_zeroBand_add (v "cb" + lkRecords v + v "ell" + (v "ell" + 1) + v "ell" + 1) 1,
    mem_zeroBand_add (v "cb" + lkRecords v + v "ell" + (v "ell" + 1) + v "ell" + 1 + 1)
      (lkRecords v),
    mem_zeroBand_add (v "cb" + lkRecords v + v "ell" + (v "ell" + 1) + v "ell" + 1 + 1 +
      lkRecords v) (v "ell" + 1),
    mem_zeroBand_add (v "cb" + lkRecords v + v "ell" + (v "ell" + 1) + v "ell" + 1 + 1 +
      lkRecords v + (v "ell" + 1)) (v "ell" + 1),
    mem_zeroBand_add (v "cb" + lkRecords v + v "ell" + (v "ell" + 1) + v "ell" + 1 + 1 +
      lkRecords v + (v "ell" + 1) + (v "ell" + 1)) (relW v)]
  simp only [recL1, recSub, recMx1, recAB, recFix, recFix2, recL2, recCmp, recMx2, recRelL,
    recRelH]
  rw [hb10, hb9, hb8, hb7, hb6, hb5, hb4, hb3, hb2, hb1]
  simp only [zeroBand_one]

/-! fits -/

theorem fit_of_zeroBand (v : String → Nat) (base n : Nat) (hfit : base + n ≤ v "dim") :
    ∀ p ∈ zeroBandCells base n, p.1 < v "dim" := by
  intro p hp
  obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp
  dsimp only; omega

theorem band_fit (v : String → Nat) (h : Layout v) : ∀ p ∈ band v, p.1 < v "dim" :=
  fit_of_zeroBand v _ _ (geo v h).2.2.2.1

theorem piece_fit (v : String → Nat) (h : Layout v) (L : List (Nat × Bool))
    (hL : ∀ p ∈ L, p ∈ band v) : ∀ p ∈ L, p.1 < v "dim" :=
  fun p hp ↦ band_fit v h p (hL p hp)

theorem recL1_fit (v : String → Nat) (h : Layout v) : ∀ p ∈ recL1 v, p.1 < v "dim" :=
  piece_fit v h _ (fun p hp ↦ (band_split v h p).mpr (Or.inl hp))
theorem recSub_fit (v : String → Nat) (h : Layout v) : ∀ p ∈ recSub v, p.1 < v "dim" :=
  piece_fit v h _ (fun p hp ↦ (band_split v h p).mpr (Or.inr (Or.inl hp)))
theorem recMx1_fit (v : String → Nat) (h : Layout v) : ∀ p ∈ recMx1 v, p.1 < v "dim" :=
  piece_fit v h _ (fun p hp ↦ (band_split v h p).mpr (Or.inr (Or.inr (Or.inl hp))))
theorem recAB_fit (v : String → Nat) (h : Layout v) : ∀ p ∈ recAB v, p.1 < v "dim" :=
  piece_fit v h _ (fun p hp ↦ (band_split v h p).mpr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))
theorem recFix_fit (v : String → Nat) (h : Layout v) : ∀ p ∈ recFix v, p.1 < v "dim" :=
  piece_fit v h _ (fun p hp ↦ (band_split v h p).mpr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))
theorem recFix2_fit (v : String → Nat) (h : Layout v) : ∀ p ∈ recFix2 v, p.1 < v "dim" :=
  piece_fit v h _ (fun p hp ↦ (band_split v h p).mpr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))
theorem recL2_fit (v : String → Nat) (h : Layout v) : ∀ p ∈ recL2 v, p.1 < v "dim" :=
  piece_fit v h _ (fun p hp ↦ (band_split v h p).mpr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))
theorem recCmp_fit (v : String → Nat) (h : Layout v) : ∀ p ∈ recCmp v, p.1 < v "dim" :=
  piece_fit v h _ (fun p hp ↦ (band_split v h p).mpr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))
theorem recMx2_fit (v : String → Nat) (h : Layout v) : ∀ p ∈ recMx2 v, p.1 < v "dim" :=
  piece_fit v h _ (fun p hp ↦ (band_split v h p).mpr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))
theorem recRelL_fit (v : String → Nat) (h : Layout v) : ∀ p ∈ recRelL v, p.1 < v "dim" :=
  piece_fit v h _ (fun p hp ↦ (band_split v h p).mpr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))
theorem recRelH_fit (v : String → Nat) (h : Layout v) : ∀ p ∈ recRelH v, p.1 < v "dim" :=
  piece_fit v h _ (fun p hp ↦ (band_split v h p).mpr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp)))))))))))

theorem fit_of_word (v : String → Nat) (base stride n x : Nat) (hs : 0 < stride)
    (hfit : base + stride * n ≤ v "dim") : ∀ p ∈ wordCells base stride n x, p.1 < v "dim" := by
  intro p hp
  obtain ⟨k, hk, rfl⟩ := (FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells _ _ _ _ _).mp hp
  dsimp only
  have := Nat.mul_lt_mul_of_pos_left hk hs
  omega

theorem winD_fit (v : String → Nat) (h : Layout v) (x : Nat) : ∀ p ∈ winD v x, p.1 < v "dim" := by
  have := h.dlog_res; have := h.res_help; have := h.help_addr; have := h.addr_pp
  have := h.pp_dim
  have hg := geo v h
  apply fit_of_word _ _ _ _ _ (by decide)
  have : 3 * (v "j" + 1) * v "w3" = 3 * (v "j" * v "w3") + 3 * v "w3" := by ring
  omega
theorem winR_fit (v : String → Nat) (h : Layout v) (y : Nat) : ∀ p ∈ winR v y, p.1 < v "dim" := by
  have := h.res_help; have := h.help_addr; have := h.addr_pp
  have := h.pp_dim
  have hg := geo v h
  apply fit_of_word _ _ _ _ _ (by decide)
  have : 3 * (v "k" + 1) * v "w3" = 3 * (v "k" * v "w3") + 3 * v "w3" := by ring
  omega
theorem addrC_fit (v : String → Nat) (h : Layout v) (a : Nat) : ∀ p ∈ addrC v a, p.1 < v "dim" := by
  have := h.addr_pp; have := h.pp_dim
  have hg := geo v h
  apply fit_of_word _ _ _ _ _ (by decide); omega
theorem addrLo_fit (v : String → Nat) (h : Layout v) (a : Nat) :
    ∀ p ∈ addrLo v a, p.1 < v "dim" := by
  have := h.addr_pp; have := h.pp_dim
  have hg := geo v h
  apply fit_of_word _ _ _ _ _ (by decide); omega
theorem addrHi_fit (v : String → Nat) (h : Layout v) (a : Nat) :
    ∀ p ∈ addrHi v a, p.1 < v "dim" := by
  have := h.addr_pp; have := h.pp_dim
  have hg := geo v h
  apply fit_of_word _ _ _ _ _ (by decide); omega
theorem ppZ_fit (v : String → Nat) (h : Layout v) : ∀ p ∈ ppZ v, p.1 < v "dim" :=
  fit_of_zeroBand v _ _ h.pp_dim
theorem ppLoZ_fit (v : String → Nat) (h : Layout v) : ∀ p ∈ ppLoZ v, p.1 < v "dim" := by
  have := geo v h; have := h.pp_dim
  apply fit_of_zeroBand; omega
theorem ppHiZ_fit (v : String → Nat) (h : Layout v) : ∀ p ∈ ppHiZ v, p.1 < v "dim" := by
  have := geo v h; have := h.pp_dim
  apply fit_of_zeroBand; omega
theorem ppRestZ_fit (v : String → Nat) (h : Layout v) : ∀ p ∈ ppRestZ v, p.1 < v "dim" := by
  have := geo v h; have := h.pp_dim
  apply fit_of_zeroBand; omega
theorem ppLoP_fit (v : String → Nat) (h : Layout v) (a : Nat) : ∀ p ∈ ppLoP v a, p.1 < v "dim" := by
  have := geo v h; have := h.pp_dim
  intro p hp
  obtain ⟨k, hk, rfl⟩ := HoareTailRow.mem_map_range.mp hp
  dsimp only; omega
theorem ppHiP_fit (v : String → Nat) (h : Layout v) (a : Nat) : ∀ p ∈ ppHiP v a, p.1 < v "dim" := by
  have := geo v h; have := h.pp_dim
  intro p hp
  obtain ⟨k, hk, rfl⟩ := HoareTailRow.mem_map_range.mp hp
  dsimp only; omega
theorem helper_fit (v : String → Nat) (h : Layout v) (r0 r1 : Nat) :
    ∀ p ∈ helper v r0 r1, p.1 < v "dim" := by
  have := geo v h; have := h.help_addr; have := h.addr_pp; have := h.pp_dim
  intro p hp
  have := HoareAddNoCarry.dataCellsAt_bound _ _ _ _ p hp
  omega
theorem rail0_fit (v : String → Nat) (h : Layout v) (x : Nat) : ∀ p ∈ rail0 v x, p.1 < v "dim" := by
  have := h.help_addr; have := h.addr_pp; have := h.pp_dim
  have hg := geo v h
  apply fit_of_word _ _ _ _ _ (by decide); omega
theorem rail1_fit (v : String → Nat) (h : Layout v) (x : Nat) : ∀ p ∈ rail1 v x, p.1 < v "dim" := by
  have := h.help_addr; have := h.addr_pp; have := h.pp_dim
  have hg := geo v h
  apply fit_of_word _ _ _ _ _ (by decide); omega
theorem carryZ_fit (v : String → Nat) (h : Layout v) : ∀ p ∈ carryZ v, p.1 < v "dim" := by
  have := h.help_addr; have := h.addr_pp; have := h.pp_dim
  have hg := geo v h
  apply fit_of_word _ _ _ _ _ (by decide); omega
theorem flagC_fit (v : String → Nat) (h : Layout v) : ∀ p ∈ flagC v, p.1 < v "dim" := by
  have := geo v h; have := h.help_addr; have := h.addr_pp; have := h.pp_dim
  intro p hp
  rw [flagC, List.mem_singleton] at hp
  subst hp
  unfold flag; dsimp only; omega

end FormalRV.Audit.Gidney2025.HoareUnloop3StepCells
