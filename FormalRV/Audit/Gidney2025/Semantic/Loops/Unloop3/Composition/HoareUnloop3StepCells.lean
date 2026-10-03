import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Composition.HoareLoop3AddBackFamily
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Composition.HoareLoop3CoherentCopies
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.HoareModAddSubActionConsume
import FormalRV.Audit.Gidney2025.Semantic.Readout.Graph.HoareReadoutGraphSupport
import FormalRV.Audit.Gidney2025.Semantic.Readout.Graph.HoareReadoutGraphCaller
import FormalRV.Audit.Gidney2025.Semantic.Readout.Graph.HoareReadoutGraphCells
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.PhaseProducts.HoareProductActionConsume
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.PhaseProducts.HoareMaskedPhaseConsume
import FormalRV.QParamSpec.Hoare.PairRange
import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Composition.HoareUnloop3StepLowering
import FormalRV.Audit.Gidney2025.Semantic.Lookup.HoareLookupCells
import FormalRV.Audit.Gidney2025.Semantic.Lookup.HoareLookupConsume
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareCascadeCells
import FormalRV.Audit.Gidney2025.Semantic.Readout.Outcomes.HoareAdderReadoutChain
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.HoareModAddBackPlacement
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.HoareCompareCoherentUse
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.HoareCompareCoherent
import FormalRV.QParamSpec.Hoare.CoherentCells

/-!
# `gUnloop3Step`: parsed assertions and partial composition

The actual subtraction/readout sequence consumes parsed pre/postconditions on
the mixed subtraction output, preserving correlations with old records. Input
table equality, carry cleanliness and fresh records remain explicit premises.
The coherent suffix composes both products, phase loops and releases through
parsed assertions; release inputs follow from the product postconditions.
Incoming parent assertions, branch/phase matching, the whole reverse step and
the final outcome remain open.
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
open HoareTailRow (triple_lists fit_app satCells_append_iff mem_wordCells triple_of_blockAt)
open HoareAddNoCarryAvoids (addNoCarryComAt_avoids)
open HoareLoop1CopyCells (wordCells)
open Matrix
open scoped ComplexOrder BigOperators

/-! ## §1 THE ROW'S GEOMETRY, FROM ITS OWN `requires` -/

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
  have lit (n : Nat) := valN_lit gDefs f c n
  have h1 : 2 * v "w3" < 2 ^ (2 * v "w3") := Nat.lt_two_pow_self
  exact valN_mul _ _ _ _ _ _ _ (lit 2) (valN_sub _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _
    (valN_pow gDefs f c _ _ 2 (2 * v "w3") (lit 2) (valN_mul _ _ _ _ _ _ _ (lit 2) (vv "w3")))
    (valN_mul _ _ _ _ _ _ _ (lit 2) (vv "w3")) (by omega)) (lit 1) (by omega))

theorem rel_value (f : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) :
    SExpr.evalF gDefs f c relE = ((2 * (2 ^ v "w3" - v "w3" - 1) : Nat) : ℂ) := by
  have vv (s : String) := valN_var gDefs f c s (v s) (hv s)
  have lit (n : Nat) := valN_lit gDefs f c n
  have h2 : v "w3" < 2 ^ v "w3" := Nat.lt_two_pow_self
  exact valN_mul _ _ _ _ _ _ _ (lit 2) (valN_sub _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _
    (valN_pow gDefs f c _ _ 2 (v "w3") (lit 2) (vv "w3")) (vv "w3") (by omega)) (lit 1)
    (by omega))

theorem width_value (f : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) :
    SExpr.evalF gDefs f c widthE = ((bandWidth v : Nat) : ℂ) := by
  have vv (s : String) := valN_var gDefs f c s (v s) (hv s)
  have lit (n : Nat) := valN_lit gDefs f c n
  exact valN_add _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (lk_value f c v hv)
    (valN_mul _ _ _ _ _ _ _ (lit 5) (vv "ell"))) (lit 5)) (rel_value f c v hv)

theorem cb_width_value (f : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) :
    SExpr.evalF gDefs f c cbWidthE = ((v "cb" + bandWidth v : Nat) : ℂ) := by
  have vv (s : String) := valN_var gDefs f c s (v s) (hv s)
  have lit (n : Nat) := valN_lit gDefs f c n
  have := valN_add _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _
    (valN_add _ _ _ _ _ _ _ (vv "cb") (lk_value f c v hv))
    (valN_mul _ _ _ _ _ _ _ (lit 5) (vv "ell"))) (lit 5)) (rel_value f c v hv)
  unfold cbWidthE ellE
  rw [this]
  unfold bandWidth
  push_cast
  ring

theorem layout_of_requires (f : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hr : SProp'.holds gDefs f c gU3SReq.requires) : Layout v := by
  have vv (s : String) := valN_var gDefs f c s (v s) (hv s)
  have lit (n : Nat) := valN_lit gDefs f c n
  obtain ⟨h1, h2, -, -, -, h6, -, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, -⟩ := hr
  have hp2 := valN_pow gDefs f c _ _ 2 (2 * v "w3") (lit 2)
    (valN_mul _ _ _ _ _ _ _ (lit 2) (vv "w3"))
  exact ⟨le_of_holds _ _ _ _ _ _ _ (lit 2) (vv "ell") h1,
    lt_of_holds _ _ _ _ _ _ _ (lit 0) (vv "w3") h2,
    le_of_holds _ _ _ _ _ _ _ (width_value f c v hv) (vv "rOff") h6,
    le_of_holds _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (vv "helpBase")
      (valN_mul _ _ _ _ _ _ _ (lit 3) (valN_add _ _ _ _ _ _ _ (vv "ell") (lit 2))))
      (vv "addrBase") h8,
    le_of_holds _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (vv "addrBase")
      (valN_mul _ _ _ _ _ _ _ (lit 2) (vv "w3"))) (vv "ppBase") h9,
    le_of_holds _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (vv "ppBase") hp2) (vv "dim") h10,
    le_of_holds _ _ _ _ _ _ _ (cb_width_value f c v hv) (vv "recTop") h11,
    lt_of_holds _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (vv "cb") (vv "rOff")) (vv "recTop") h12,
    le_of_holds _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (vv "dlogBase")
      (valN_mul _ _ _ _ _ _ _ (valN_mul _ _ _ _ _ _ _ (lit 3)
        (valN_add _ _ _ _ _ _ _ (vv "j") (lit 1))) (vv "w3"))) (vv "resBase") h13,
    le_of_holds _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (vv "resBase")
      (valN_mul _ _ _ _ _ _ _ (valN_mul _ _ _ _ _ _ _ (lit 3)
        (valN_add _ _ _ _ _ _ _ (vv "k") (lit 1))) (vv "w3"))) (vv "helpBase") h14,
    le_of_holds _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (vv "ppBase") hp2) (vv "top") h15,
    le_of_holds _ _ _ _ _ _ _ (vv "top") (vv "cb") h16,
    le_of_holds _ _ _ _ _ _ _ (vv "recTop") (vv "dim") h17⟩


/-! ## §2 THE CELL PIECES -/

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
  obtain ⟨k, hk, rfl⟩ := (mem_wordCells _ _ _ _ _).mp hp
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


/-! ## §3 THE CALLEE ROWS, AS CELLS TRIPLES -/

/-! ### the cascade row (copies and uncopies) -/

theorem cascade_geometry (v : String → Nat) (h : Layout v) (high : Bool) :
    HoareCascadeContract.Geometry (HoareLoop3CopyContract.values v high) := by
  have := h.dlog_res; have := h.res_help; have := h.help_addr; have := h.addr_pp
  have := h.pp_dim
  have hg := geo v h
  have h1 : 3 * (v "j" + 1) * v "w3" = 3 * (v "j" * v "w3") + 3 * v "w3" := by ring
  have h2 : 3 * (v "k" + 1) * v "w3" = 3 * (v "k" * v "w3") + 3 * v "w3" := by ring
  cases high <;>
    refine ⟨by change 0 < 3; decide, by change 0 < 1; decide, ?_, ?_, ?_⟩
  all_goals simp [HoareLoop3CopyContract.values]
  all_goals intros; omega

theorem cellsD_eq (v : String → Nat) (x y : Nat) :
    HoareCascadeCells.cells (HoareLoop3CopyContract.values v true) x y = winD v x ++ addrHi v y :=
  rfl
theorem cellsR_eq (v : String → Nat) (x y : Nat) :
    HoareCascadeCells.cells (HoareLoop3CopyContract.values v false) x y =
      winR v x ++ addrLo v y := rfl

/-- ★ the copy ROW (`cxCascade`'s parsed block, `HoareCascadeContract.block`) read at a Dirac
amplitude: the target half of the address is XORed with the window -/
theorem copy_cells (v : String → Nat) (h : Layout v) (c : Ctx) (high : Bool) (x y : Nat)
    (hx : x < 2 ^ v "w3") (hy : y < 2 ^ v "w3") :
    Triple (satCells (v "dim") (HoareCascadeCells.cells (HoareLoop3CopyContract.values v high) x y))
      (copyCmd v high)
      (satCells (v "dim") (HoareCascadeCells.cells (HoareLoop3CopyContract.values v high) x
        (xorNN (v "w3") y x))) := by
  have hb := HoareCascadeContract.block 0 c (HoareLoop3CopyContract.values v high)
  unfold Block at hb
  rw [SemanticProof.cc_binders] at hb
  exact HoareCascadeCells.source_cells 0 c (HoareLoop3CopyContract.values v high)
    (cascade_geometry v h high) x y hx hy _
    (fun α ↦ hb α ((HoareCascadeContract.geometry_iff _
        { c with amps := ("α", α) :: c.amps }
        (HoareLoop3CopyContract.values v high)).mpr (cascade_geometry v h high)))

/-- the linear forms of the window separations -/
theorem windows (v : String → Nat) (h : Layout v) :
    v "dlogBase" + 3 * (v "j" * v "w3") + 3 * v "w3" ≤ v "resBase" ∧
    v "resBase" + 3 * (v "k" * v "w3") + 3 * v "w3" ≤ v "helpBase" ∧
    (0 : ℤ) ≤ (v "j" : ℤ) * (v "w3" : ℤ) ∧ (0 : ℤ) ≤ (v "k" : ℤ) * (v "w3" : ℤ) := by
  have h1 := h.dlog_res; have h2 := h.res_help
  have e1 : 3 * (v "j" + 1) * v "w3" = 3 * (v "j" * v "w3") + 3 * v "w3" := by ring
  have e2 : 3 * (v "k" + 1) * v "w3" = 3 * (v "k" * v "w3") + 3 * v "w3" := by ring
  rw [e1] at h1; rw [e2] at h2
  exact ⟨by omega, by omega, mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _),
    mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)⟩


/-! ### the lookup row -/

theorem lkv_a (v : String → Nat) (t cb' : Nat) : lookupValues v t cb' "a" = 2 * v "w3" := rfl
theorem lkv_W (v : String → Nat) (t cb' : Nat) : lookupValues v t cb' "W" = v "ell" + 1 := rfl
theorem lkv_posBase (v : String → Nat) (t cb' : Nat) :
    lookupValues v t cb' "posBase" = v "helpBase" := rfl
theorem lkv_posStride (v : String → Nat) (t cb' : Nat) :
    lookupValues v t cb' "posStride" = 3 := rfl
theorem lkv_addrBase (v : String → Nat) (t cb' : Nat) :
    lookupValues v t cb' "addrBase" = v "addrBase" := rfl
theorem lkv_ppBase (v : String → Nat) (t cb' : Nat) :
    lookupValues v t cb' "ppBase" = v "ppBase" := rfl
theorem lkv_cb (v : String → Nat) (t cb' : Nat) : lookupValues v t cb' "cb" = cb' := rfl
theorem lkv_dim (v : String → Nat) (t cb' : Nat) : lookupValues v t cb' "dim" = v "dim" := rfl

theorem lookup_layout (v : String → Nat) (h : Layout v) (t cb' : Nat)
    (hcb : v "ppBase" + 2 ^ (2 * v "w3") ≤ cb') (hfit : cb' + lkRecords v ≤ v "dim") :
    HoareLookupWriters.Layout (lookupValues v t cb') := by
  have := h.help_addr
  refine ⟨by change 0 < 2 * v "w3"; have := h.w_pos; omega, by change 0 < v "ell" + 1; omega,
    by change 0 < 3; decide, ?_, ?_, ?_, ?_⟩
  · change v "helpBase" + 3 * (v "ell" + 1) ≤ v "addrBase"; omega
  · exact h.addr_pp
  · exact hcb
  · exact hfit

theorem lookup_ctx_arrays (c : Ctx) (v : String → Nat) (t cb' : Nat) (aenv : ArrEnv)
    (ht : ∀ k, c.lookupArr "Tanf" k = (arrAt aenv "Tanf" k : ℂ)) :
    ∀ k, (HoareLookupWriters.argumentCtx c (lookupValues v t cb')).lookupArr "Tanf" k =
      (arrAt aenv "Tanf" k : ℂ) := ht


/-- the lookup's cell list, as the row pieces -/
theorem lookup_mem (v : String → Nat) (h : Layout v) (t cb' : Nat)
    (hcb : v "ppBase" + 2 ^ (2 * v "w3") ≤ cb') (hfit : cb' + lkRecords v ≤ v "dim")
    (fresh : Bool) (addr y : Nat) (p : Nat × Bool) :
    p ∈ HoareLookupCells.cells (lookupValues v t cb') fresh addr y ↔
      p ∈ addrC v addr ∨ p ∈ rail0 v y ∨ p ∈ ppZ v ∨
        (fresh = true ∧ p ∈ zeroBandCells cb' (lkRecords v)) := by
  have hl := lookup_layout v h t cb' hcb hfit
  have := h.help_addr; have := h.addr_pp
  have hA (i : Nat) (hi : i < 2 * v "w3") :
      HoareLookupWriters.state (lookupValues v t cb') addr y (v "addrBase" + i) =
        addr.testBit i := by
    simpa only [lkv_addrBase] using HoareLookupWriters.state_address _ hl addr y i hi
  have hP (i : Nat) (hi : i < v "ell" + 1) :
      HoareLookupWriters.state (lookupValues v t cb') addr y (v "helpBase" + 3 * i) =
        y.testBit i := by
    simpa only [lkv_posBase, lkv_posStride] using
      HoareLookupWriters.state_position _ hl addr y i hi
  have hZ (q : Nat) (hq : v "ppBase" ≤ q) :
      HoareLookupWriters.state (lookupValues v t cb') addr y q = false :=
    HoareLookupWriters.state_above _ hl addr y q (by simpa only [lkv_ppBase] using hq)
  cases fresh
  · simp only [HoareLookupCells.cells, List.mem_map, HoareLookupContract.owned,
      Bool.false_eq_true, if_false, List.append_nil, List.mem_append, strideWires,
      List.mem_range, addrC, rail0, ppZ, mem_wordCells, mem_zeroBandCells, lkv_a, lkv_W,
      lkv_posBase, lkv_posStride, lkv_addrBase, lkv_ppBase, Nat.one_mul, false_and, or_false]
    constructor
    · rintro ⟨q, ((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩), rfl⟩
      · exact Or.inl ⟨i, hi, by rw [hA i hi]⟩
      · exact Or.inr (Or.inl ⟨i, hi, by rw [hP i hi]⟩)
      · exact Or.inr (Or.inr ⟨i, hi, by rw [hZ _ (by omega)]⟩)
    · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
      · exact ⟨_, Or.inl (Or.inl ⟨i, hi, rfl⟩), by rw [hA i hi]⟩
      · exact ⟨_, Or.inl (Or.inr ⟨i, hi, rfl⟩), by rw [hP i hi]⟩
      · exact ⟨_, Or.inr ⟨i, hi, rfl⟩, by rw [hZ _ (by omega)]⟩
  · simp only [HoareLookupCells.cells, List.mem_map, HoareLookupContract.owned, if_true,
      List.mem_append, strideWires, List.mem_range, addrC, rail0, ppZ, mem_wordCells,
      mem_zeroBandCells, lkv_a, lkv_W, lkv_posBase, lkv_posStride, lkv_addrBase, lkv_ppBase,
      lkv_cb, HoareLookupWriters.records, lkRecords, Nat.one_mul, true_and]
    constructor
    · rintro ⟨q, (((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩), rfl⟩
      · exact Or.inl ⟨i, hi, by rw [hA i hi]⟩
      · exact Or.inr (Or.inl ⟨i, hi, by rw [hP i hi]⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨i, hi, by rw [hZ _ (by omega)]⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨i, hi, by rw [hZ _ (by omega)]⟩))
    · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
      · exact ⟨_, Or.inl (Or.inl (Or.inl ⟨i, hi, rfl⟩)), by rw [hA i hi]⟩
      · exact ⟨_, Or.inl (Or.inl (Or.inr ⟨i, hi, rfl⟩)), by rw [hP i hi]⟩
      · exact ⟨_, Or.inl (Or.inr ⟨i, hi, rfl⟩), by rw [hZ _ (by omega)]⟩
      · exact ⟨_, Or.inr ⟨i, hi, rfl⟩, by rw [hZ _ (by omega)]⟩

/-! ### the subtract / readout pair -/

def subCtx (c : Ctx) (v : String → Nat) (a b : Nat) : Ctx :=
  { c with vars := [("bits", (v "ell" : ℂ)), ("cb", (release v : ℂ)), ("dim", (v "dim" : ℂ)),
    ("a", (a : ℂ)), ("b", (b : ℂ))] ++ c.vars }


/-! ### the add-back block: copy, conditional add, release -/

theorem addback_eq (v : String → Nat) :
    (Com.useq (cxCmd v) (.useq (condAddCmd v) (.useq (hCmd v) (.useq (meas1Cmd v)
      (fix1Cmd v)))) : BaseCom (v "dim")) =
      HoareModAddBackPlacement.command (v "dim") (v "helpBase") (v "ell") (v "modulus")
        (release v + 2 * v "ell" + 1) (v "ell") := by
  simp only [cxCmd, condAddCmd, hCmd, meas1Cmd, fix1Cmd, flag, fixup,
    HoareModAddBackPlacement.command, ModAddBackRow.releaseCell, ModAddBackRow.flagW,
    Nat.add_assoc]

theorem addback_layout (v : String → Nat) (h : Layout v) :
    HoareModAddBackPlacement.Layout (v "dim") (v "helpBase") (v "ell")
      (release v + 2 * v "ell" + 1) (v "ell") := by
  have hg := geo v h
  have := h.help_addr; have := h.addr_pp; have := h.ell2
  have hrel : v "cb" ≤ release v := by unfold release; omega
  have hfit := band_fit v h (fixup v, false)
    ((band_split v h _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp [recFix])))))))
  dsimp only at hfit
  unfold fixup at hfit
  exact ⟨by omega, by omega, le_rfl, by omega⟩

/-- ★ the add-back block row (`HoareModAddBackPlacement.sequence`: the copy, the conditional
adder's placed row and the flag release) -/
theorem addback_cells (v : String → Nat) (h : Layout v) (c : Ctx) (b : Nat)
    (hb : b < 2 ^ (v "ell" + 1)) :
    Triple (satCells (v "dim") (flagC v ++ helper v 0 b ++ recAB v ++ recFix v))
      (Com.useq (cxCmd v) (.useq (condAddCmd v) (.useq (hCmd v) (.useq (meas1Cmd v)
        (fix1Cmd v)))))
      (satCells (v "dim") (flagC v ++ helper v 0 (HoareModAddBackChain.result (v "ell")
        (v "modulus") b))) := by
  rw [addback_eq]
  have hs := HoareModAddBackPlacement.sequence (v "dim") (v "helpBase") (v "ell") (v "modulus")
    (release v + 2 * v "ell" + 1) (v "ell") b c (addback_layout v h) hb
  have hL := HoareModAddBackPlacement.input_fit _ _ _ _ _ b (addback_layout v h)
  refine Triple.conseq ?_ ?_ hs
  · intro ρ hρ
    refine satCells_of_sub _ _ _ (fit_app (fit_app (fit_app (flagC_fit v h) (helper_fit v h 0 b))
      (recAB_fit v h)) (recFix_fit v h)) ?_ ρ hρ
    intro p hp
    simp only [HoareModAddBackPlacement.input, HoareModAddBackPlacement.data,
      HoareModAddBackChain.records, flagC, helper, recAB, recFix, List.mem_cons, List.mem_append,
      List.not_mem_nil, or_false, ModAddBackRow.flagW, flag, fixup] at hp ⊢
    rcases hp with rfl | hp
    · left; simp only [Prod.mk.injEq, and_true]; omega
    · tauto
  · intro ρ hρ
    refine satCells_of_sub _ _ _ ?_ ?_ ρ hρ
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · have := hL (v "helpBase" + ModAddBackRow.flagW (v "ell"), false) List.mem_cons_self
        exact this
      · exact HoareModAddBackPlacement.data_fit _ _ _ _ _ _ (addback_layout v h) p hp
    · intro p hp
      simp only [HoareModAddBackPlacement.output, HoareModAddBackPlacement.data, flagC, helper,
        List.mem_cons, List.mem_append, List.not_mem_nil, or_false, ModAddBackRow.flagW,
        flag] at hp ⊢
      rcases hp with rfl | hp
      · left; simp only [Prod.mk.injEq, and_true]; omega
      · exact Or.inr hp

/-! ### the four flag statements, on basis states -/

theorem x_pure (dim q : Nat) (hq : q < dim) (f : Nat → Bool) :
    c_eval (Com.embedU (BaseUCom.X q) : BaseCom dim) (pureOf dim f) =
      pureOf dim (update f q (!f q)) := by
  show c_eval _ (f_to_vec dim f * (f_to_vec dim f)ᴴ) = _
  rw [c_eval_x_basis dim q hq f]
  rfl

theorem cif_x_pure (dim r q : Nat) (hr : r < dim) (hq : q < dim) (f : Nat → Bool) :
    c_eval (Com.meas r (Com.embedU (BaseUCom.X q)) Com.cskip : BaseCom dim) (pureOf dim f) =
      pureOf dim (if f r then update f q (!f q) else f) := by
  rw [FormalRV.QParamSpec.BasisMeasBasis.c_eval_meas_pure dim r hr _ _ f]
  split_ifs
  · exact x_pure dim q hq f
  · exact c_eval_cskip_pure f

/-- ★ `when c[fixup]: X flag ; when c[cb+rOff]: X flag ; measure flag → c[fixup+1] ;
when c[fixup+1]: X flag` resets the flag whatever the two records hold -/
theorem flag_dance (v : String → Nat) (h : Layout v) (L : List (Nat × Bool))
    (hL : ∀ p ∈ L, p.1 < v "dim") (hfl : ∀ p ∈ L, p.1 ≠ flag v)
    (hf2 : ∀ p ∈ L, p.1 ≠ fixup v + 1) :
    Triple (satCells (v "dim") ((flag v, false) :: (fixup v + 1, false) :: L))
      (Com.useq (fix1Cmd v) (.useq (fixPCmd v) (.useq (meas2Cmd v) (fix2Cmd v))))
      (satCells (v "dim") ((flag v, false) :: L)) := by
  have hg := geo v h
  have := h.help_addr; have := h.addr_pp; have := h.ell2; have := h.slot_above
  have hrel : v "cb" ≤ release v := by unfold release; omega
  have hfix2 := band_fit v h (fixup v + 1, false)
    ((band_split v h _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by
        simp [recFix2]))))))))
  have hfix := band_fit v h (fixup v, false)
    ((band_split v h _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp [recFix])))))))
  dsimp only at hfix2 hfix
  have hflagd : flag v < v "dim" := by unfold flag; omega
  have hslot : v "cb" + v "rOff" < v "dim" := hg.2.2.2.2.1
  have hne1 : flag v ≠ fixup v := by unfold flag fixup; omega
  have hne2 : flag v ≠ fixup v + 1 := by unfold flag fixup; omega
  have hne3 : flag v ≠ v "cb" + v "rOff" := by unfold flag; omega
  have hne4 : fixup v + 1 ≠ v "cb" + v "rOff" := by
    unfold fixup release bandWidth at *; omega
  have hne5 : fixup v + 1 ≠ fixup v := by omega
  apply triple_of_basis_support
  · intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | rfl | hp
    · exact hflagd
    · exact hfix2
    · exact hL p hp
  intro f hf
  change satCells (v "dim") _ (c_eval _ (pureOf (v "dim") f))
  have hflag0 : f (flag v) = false := hf _ List.mem_cons_self
  have hslot0 : f (fixup v + 1) = false := hf _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [c_eval_useq]
  rw [fix1Cmd, cif_x_pure _ _ _ hfix hflagd, fixPCmd, cif_x_pure _ _ _ hslot hflagd, meas2Cmd,
    cif_x_pure _ _ _ hflagd hfix2, fix2Cmd, cif_x_pure _ _ _ hfix2 hflagd]
  apply satCells_outerOf _ (fun p hp ↦ by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hflagd
    · exact hL p hp)
  all_goals
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · dsimp only
      split_ifs <;> simp_all [update_apply]
    · have h1 := hfl p hp
      have h2 := hf2 p hp
      have h0 := hf p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))
      split_ifs <;> simp [update_apply, h1, h2, h0]


/-! ### the comparator row at its placement, read at one basis label (its `ensures` carries a
`±1` sign the projector does not see; the row is `HoareCompareCoherent.placed` at
`base := helpBase`) -/

/-- `cellStep_of_coherent_blockAt` with a unit-modulus scalar on the ensures vector: the
projector `ψ ψᴴ` does not see it -/
theorem cellStep_of_coherent_blockAt_phase {b : SpecBlock} {de : DefEnv} {fuel : Nat} {c : Ctx}
    {dim : Nat} {C : BaseCom dim} {pre post : Assertion}
    (hA : b.assumes = some pre) (hE : b.ensures = some post)
    (hpk : Assertion.asWriter pre = none) (hqk : Assertion.asWriter post = none)
    (f g : Nat → Bool) (s : ℂ) (hs : s * star s = 1)
    (hpre : Ket.toVec de fuel c dim pre.ket = f_to_vec dim f)
    (hpost : Ket.toVec de fuel c dim post.ket = s • f_to_vec dim g)
    (L M : List (Nat × Bool)) (hL : ∀ p ∈ L, p.1 < dim) (hM : ∀ p ∈ M, p.1 < dim)
    (hcover : ∀ q, q < dim → q ∈ Ket.wires de fuel c pre.ket → (q, f q) ∈ L)
    (hkeep : ∀ p ∈ M, p.1 ∈ Ket.wires de fuel c post.ket)
    (houtput : ∀ p ∈ M, g p.1 = p.2)
    (hrow : BlockAt b de fuel c dim C) :
    Triple (satCells dim L) C (satCells dim M) := by
  apply triple_of_basis_support C L M hL
  intro a ha
  have hin := satisfiesKetStab_basis_of_agrees de fuel dim c pre.ket a f hpre
    (fun q hq hw ↦ ha (q, f q) (hcover q hq hw))
  have hout := hrow (outerOf dim a a) (by
    simpa only [AssertionHolds, postHolds, hA, hpk] using hin)
  have hout' : satisfiesKetStab de fuel c dim post.ket (c_eval C (outerOf dim a a)) := by
    simpa only [AssertionHolds, postHolds, hE, hqk] using hout
  unfold satisfiesKetStab at hout'
  rw [hpost] at hout'
  have hsm : (s • f_to_vec dim g) * (s • f_to_vec dim g)ᴴ =
      f_to_vec dim g * (f_to_vec dim g)ᴴ := by
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs, one_smul]
  rw [hsm] at hout'
  have hdis : ∀ p ∈ M, ∀ q ∈ restWires dim (Ket.wires de fuel c post.ket), p.1 ≠ q := by
    intro p hp q hq he
    exact (mem_restWires _ _ _ hq).2 (he ▸ hkeep p hp)
  apply satCells_of_forgetRest M _ hM (restWires_lt _ _) hdis _
    (FormalRV.Shor.ProgramAdapters.BaseComCPTP.c_eval_psd_preserving C _
      (Matrix.posSemidef_self_mul_conjTranspose _))
  change satCells dim M (forgetRest dim (restWires dim (Ket.wires de fuel c post.ket))
    (c_eval C (outerOf dim a a)))
  rw [hout']
  exact satCells_forgetRest M _ hdis _ (satCells_outerOf M hM g g houtput houtput)

/-- the comparator's context: its three scalars and the placement `base` at the helper -/
def cmpCtx (c : Ctx) (v : String → Nat) : Ctx :=
  { vars := [("n", ((v "ell" + 1 : Nat) : ℂ)), ("cb", ((records v + 3 * v "ell" + 3 : Nat) : ℂ)),
      ("dim", (v "dim" : ℂ)), ("base", (v "helpBase" : ℂ))] ++ c.vars,
    arrs := c.arrs, amps := c.amps, regs := c.regs, rbase := c.rbase }

theorem cmp_values (c : Ctx) (v : String → Nat) :
    HoareCompareCoherent.Values (cmpCtx c v) (v "dim") (v "helpBase") (v "ell" + 1)
      (records v + 3 * v "ell" + 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [cmpCtx, Ctx.lookupVar]

theorem helper_split (v : String → Nat) (r0 r1 : Nat) (p : Nat × Bool) :
    p ∈ helper v r0 r1 ↔ p ∈ rail0 v r0 ∨ p ∈ rail1 v r1 ∨ p ∈ carryZ v := by
  simp only [helper, HoareAddNoCarry.dataCellsAt, HoareAddNoCarry.dataCells, HoareAddNoCarry.rail,
    rail0, rail1, carryZ, mem_wordCells, List.mem_map, List.mem_append, List.mem_range,
    Nat.zero_testBit]
  constructor
  · rintro ⟨q, ((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩), rfl⟩
    · exact Or.inl ⟨i, hi, by simp only [Prod.mk.injEq, and_true]; omega⟩
    · exact Or.inr (Or.inl ⟨i, hi, by simp only [Prod.mk.injEq, and_true]; omega⟩)
    · exact Or.inr (Or.inr ⟨i, hi, by
        simp only [Prod.mk.injEq, eq_self_iff_true, and_true] <;> omega⟩)
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact ⟨_, Or.inl (Or.inl ⟨i, hi, rfl⟩), by simp only [Prod.mk.injEq, and_true]; omega⟩
    · exact ⟨_, Or.inl (Or.inr ⟨i, hi, rfl⟩), by simp only [Prod.mk.injEq, and_true]; omega⟩
    · exact ⟨_, Or.inr ⟨i, hi, rfl⟩, by
        simp only [Prod.mk.injEq, eq_self_iff_true, and_true] <;> omega⟩

/-- ★ the comparator ROW (`gidneyCompare`'s parsed block at its placement,
`HoareCompareCoherent.placed` at the helper offset) read at one basis label: the two operand
rails, the carry rail and the flag are kept, its record band is consumed -/
theorem cmp_cells (v : String → Nat) (h : Layout v) (c : Ctx) (a b : Nat)
    (ha : a < 2 ^ (v "ell" + 1)) (hb : b < 2 ^ (v "ell" + 1)) :
    Triple (satCells (v "dim") (rail0 v a ++ rail1 v b ++ carryZ v ++ flagC v ++ recCmp v))
      (cmpCmd v)
      (satCells (v "dim") (rail0 v a ++ rail1 v b ++ carryZ v ++ flagC v)) := by
  have hg := geo v h
  have := h.help_addr; have := h.addr_pp; have := h.ell2
  have hn : 2 ≤ v "ell" + 1 := by omega
  have hcb : v "helpBase" + (3 * (v "ell" + 1) + 3) ≤ records v + 3 * v "ell" + 3 := by
    unfold records; omega
  have hd : records v + 3 * v "ell" + 3 + (v "ell" + 1) ≤ v "dim" := by
    have := recCmp_fit v h (records v + 3 * v "ell" + 3 + v "ell", false)
      ((mem_zeroBandCells _ _ _).mpr ⟨v "ell", by omega, rfl⟩)
    dsimp only at this; omega
  have hL : HoareCompareCoherent.LayoutAt (v "dim") (v "helpBase") (v "ell" + 1)
      (records v + 3 * v "ell" + 3) := ⟨hn, hcb, hd⟩
  have hflag : flag v = v "helpBase" + (3 * (v "ell" + 1) + 2) := by unfold flag; omega
  refine HoareCompareCoherent.cells_of_placed 0 (cmpCtx c v) (v "dim") (v "helpBase")
    (v "ell" + 1) (records v + 3 * v "ell" + 3) (cmp_values c v) hL a b ha hb _ _
    (fit_app (fit_app (fit_app (fit_app (rail0_fit v h a) (rail1_fit v h b)) (carryZ_fit v h))
      (flagC_fit v h)) (recCmp_fit v h)) ?_
    (fit_app (fit_app (fit_app (rail0_fit v h a) (rail1_fit v h b)) (carryZ_fit v h))
      (flagC_fit v h)) ?_ ?_ _
    (HoareCompareCoherent.placed 0 (cmpCtx c v) (v "dim") (v "helpBase") (v "ell" + 1)
      (records v + 3 * v "ell" + 3) (cmp_values c v))
  · intro f hf
    have hm : ∀ p ∈ rail0 v a ++ rail1 v b ++ carryZ v ++ flagC v, f p.1 = p.2 :=
      fun p hp ↦ hf p (List.mem_append_left _ hp)
    apply HoareCompareCoherent.lab_of_facts _ _ _ _ a b ha f
    · intro i hi
      exact hm (v "helpBase" + 3 * i, a.testBit i) (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ ((mem_wordCells _ _ _ _ _).mpr ⟨i, hi, rfl⟩))))
    · intro i hi
      have := hm (v "helpBase" + 1 + 3 * i, b.testBit i) (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _
          ((mem_wordCells _ _ _ _ _).mpr ⟨i, hi, rfl⟩))))
      simpa only [show v "helpBase" + 1 + 3 * i = v "helpBase" + (3 * i + 1) by omega] using this
    · intro i hi
      have := hm (v "helpBase" + 2 + 3 * i, (0 : Nat).testBit i) (List.mem_append_left _
        (List.mem_append_right _ ((mem_wordCells _ _ _ _ _).mpr ⟨i, hi, rfl⟩)))
      simpa only [show v "helpBase" + 2 + 3 * i = v "helpBase" + (3 * i + 2) by omega,
        Nat.zero_testBit] using this
    · have := hm (flag v, false) (List.mem_append_right _ List.mem_cons_self)
      simpa only [hflag] using this
    · intro k hk
      exact hf (records v + 3 * v "ell" + 3 + k, false) (List.mem_append_right _
        ((mem_zeroBandCells _ _ _).mpr ⟨k, hk, rfl⟩))
  · intro p hp
    simp only [rail0, rail1, carryZ, flagC, List.mem_append, mem_wordCells,
      List.mem_singleton] at hp
    rcases hp with ((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | rfl <;> dsimp only <;> omega
  · intro z _ p hp
    simp only [rail0, rail1, carryZ, flagC, List.mem_append, mem_wordCells,
      List.mem_singleton] at hp
    rcases hp with ((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | rfl
    · exact HoareCompareCoherent.lab_rail0 _ _ _ z a b ha i hi
    · dsimp only
      rw [show v "helpBase" + 1 + 3 * i = v "helpBase" + (3 * i + 1) by omega]
      exact HoareCompareCoherent.lab_rail1 _ _ _ z a b ha i hi
    · dsimp only
      rw [show v "helpBase" + 2 + 3 * i = v "helpBase" + (3 * i + 2) by omega,
        HoareCompareCoherent.lab_carry _ _ _ z _ i hi]
      exact (Nat.zero_testBit i).symm
    · dsimp only
      rw [hflag]
      exact HoareCompareCoherent.lab_flag _ _ _ z _


/-! ### the readout row -/

def mxVal (v : String → Nat) (cb' : Nat) : String → Nat
  | "W" => v "ell" + 1
  | "base" => v "helpBase"
  | "stride" => 3
  | "cb" => cb'
  | s => v s

def mxCtx (c : Ctx) (v : String → Nat) (cb' : Nat) : Ctx :=
  { vars := HoareReadoutContracts.names.map (fun s ↦ (s, (mxVal v cb' s : ℂ))) ++ c.vars,
    arrs := c.arrs, amps := c.amps, regs := c.regs, rbase := 0 }

theorem mx_rowctx (c : Ctx) (v : String → Nat) (cb' : Nat) :
    HoareReadoutContracts.RowCtx (mxVal v cb') (mxCtx c v cb') := by
  refine ⟨?_, rfl⟩
  intro name hn
  simp only [HoareReadoutContracts.names, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl <;>
    simp [mxCtx, Ctx.lookupVar, HoareReadoutContracts.names]

theorem mx_geometry (v : String → Nat) (h : Layout v) (cb' : Nat)
    (hcb : v "addrBase" ≤ cb') (hfit : cb' + (v "ell" + 1) ≤ v "dim") :
    HoareReadoutContracts.Geometry (mxVal v cb') := by
  have := h.help_addr; have := h.addr_pp; have := h.pp_dim
  refine ⟨show 0 < 3 by decide, ?_, hfit, ?_⟩
  · intro k hk
    show v "helpBase" + 3 * k < v "dim"
    change k < v "ell" + 1 at hk
    omega
  · intro i j hi hj
    show v "helpBase" + 3 * i ≠ cb' + j
    change i < v "ell" + 1 at hi
    omega

/-- ★ the readout ROW (`mxDescending`, `HoareReadoutContracts.mx_support`) at the helper's
rail 0: fresh records clear the rail -/
theorem mx_cells (v : String → Nat) (h : Layout v) (c : Ctx) (cb' : Nat)
    (hcb : v "addrBase" ≤ cb') (hfit : cb' + (v "ell" + 1) ≤ v "dim") :
    Triple (satCells (v "dim") (zeroBandCells cb' (v "ell" + 1)))
      (HoareReadoutContracts.mxChain (v "dim") (v "helpBase") 3 cb' (v "ell" + 1))
      (satCells (v "dim") (rail0 v 0)) :=
  HoareReadoutContracts.mx_support 0 (mxVal v cb') (mxCtx c v cb') (mx_rowctx c v cb')
    (mx_geometry v h cb' hcb hfit)


/-- The retained physical address determines the table word measured by either readout. -/
noncomputable def mxAddress (v : String → Nat) (z : Nat) : Nat :=
  bitWord (fun k ↦ z.testBit (v "addrBase" + k)) (2 * v "w3")

theorem mx_retained_address (v : String → Nat) (h : Layout v) (rec : Nat)
    (hr : v "cb" ≤ rec) (f : Nat → Bool) :
    mxAddress v (ReadoutGraphCaller.canonical
      (ReadoutGraphSemantic.absoluteValues (mxVal v rec)) f) =
      bitWord (fun k ↦ f (v "addrBase" + k)) (2 * v "w3") := by
  apply (bitWord_eq_iff _ _ _ (bitWord_lt _ _)).mpr
  intro k hk
  have ha := h.addr_pp
  have hh := h.help_addr
  have hp := h.pp_top
  have ht := h.top_cb
  have hd := h.rec_dim
  have hf := h.band_top
  have hpb : v "ppBase" ≤ v "cb" := (Nat.le_add_right _ _).trans (hp.trans ht)
  have hpd : v "ppBase" ≤ v "dim" := (Nat.le_add_right _ _).trans h.pp_dim
  rw [testBit_bitWord _ _ _ hk]
  change (bitWord (HoareXReadoutInstrument.branch (v "helpBase") 3 rec (v "ell" + 1)
    0 f) (v "dim")).testBit (v "addrBase" + k) = _
  rw [testBit_bitWord _ _ _ (by omega)]
  exact HoareXReadoutInstrument.branch_off _ _ _ _ _ _ _
    (fun j hj ↦ by omega) (fun j hj ↦ by omega)

/-- Consume the parsed conditional readout assertions on an address-dependent table family. -/
theorem mx_table_family (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
    (rec : Nat) (hr : v "cb" ≤ rec) (hfit : rec + (v "ell" + 1) ≤ v "dim")
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (lab : ι → Nat → Bool) (table : Nat → Nat)
    (hf : ∀ x ∈ S, ∀ k < v "ell" + 1, lab x (rec + k) = false)
    (hw : ∀ x ∈ S, ∀ k < v "ell" + 1, lab x (v "helpBase" + 3 * k) =
      (table (bitWord (fun t ↦ lab x (v "addrBase" + t)) (2 * v "w3"))).testBit k) :
    c_eval (HoareReadoutContracts.mxChain (v "dim") (v "helpBase") 3 rec (v "ell" + 1))
      (superOf (v "dim") S α lab) = ∑ m : Fin (2 ^ (v "ell" + 1)),
        (1 / 2 : ℂ) ^ (v "ell" + 1) •
          HoareXReadoutBranches.familyState (v "dim") (v "helpBase") 3 rec
            (v "ell" + 1) S α lab m := by
  let rv := ReadoutGraphSemantic.absoluteValues (mxVal v rec)
  let rc := ReadoutGraphSemantic.absoluteContext c (mxVal v rec)
  have hc := ReadoutGraphSemantic.absolute_values c (mxVal v rec)
  have hcb : v "addrBase" ≤ rec := (Nat.le_add_right _ _).trans (h.addr_pp.trans
    ((Nat.le_add_right _ _).trans (h.pp_top.trans (h.top_cb.trans hr))))
  have hg := mx_geometry v h rec hcb hfit
  apply ReadoutGraphCaller.row_on_graph F rc rv hc rfl
    (ReadoutGraphCells.absolute_geometry _ hg) (Nat.zero_le rec) _
    (ReadoutGraphSemantic.state_rows F rc rv hc rfl)
    S α lab (fun z ↦ table (mxAddress v z)) hf
  intro x hx k hk
  rw [mx_retained_address v h rec hr]
  exact hw x hx k hk

open HoareAddNoCarryLabels (addAct final_read final_rest)

open FormalRV.Shor.ProgramAdapters.BaseComCPTP (c_eval_psd_preserving)
open FormalRV.QParamSpec.SeqBasisWriter (labelOf)
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open ReadoutGraphChannel (graphKet signedKet)

/-- The existing subtraction-label facts supply the readout input bits. -/
theorem mx_subtracted_inputs (v : String → Nat) (h : Layout v) (rec : Nat)
    (hr : v "cb" ≤ rec) {ι : Type} (S : Finset ι) (lab : ι → Nat → Bool)
    (table : Nat → Nat)
    (hc : ∀ x ∈ S, ∀ k < v "ell" + 1, lab x (v "helpBase" + (3 * k + 2)) = false)
    (hf : ∀ x ∈ S, ∀ k < v "ell" + 1, lab x (rec + k) = false)
    (hw : ∀ x ∈ S, ∀ k < v "ell" + 1, lab x (v "helpBase" + 3 * k) =
      (table (bitWord (fun t ↦ lab x (v "addrBase" + t)) (2 * v "w3"))).testBit k) :
    (∀ x ∈ S, ∀ k < v "ell" + 1,
      addAct (v "helpBase") (v "ell" - 1) (lab x) (rec + k) = false) ∧
    (∀ x ∈ S, ∀ k < v "ell" + 1,
      addAct (v "helpBase") (v "ell" - 1) (lab x) (v "helpBase" + 3 * k) =
      (table (bitWord (fun t ↦ addAct (v "helpBase") (v "ell" - 1) (lab x)
        (v "addrBase" + t)) (2 * v "w3"))).testBit k) := by
  have he := h.ell2
  have hh := h.help_addr
  have ha := h.addr_pp
  have hp := h.pp_top
  have ht := h.top_cb
  have hrec : v "helpBase" + 3 * (v "ell" + 2) ≤ rec :=
    h.help_addr.trans (((Nat.le_add_right _ _).trans h.addr_pp).trans
      ((Nat.le_add_right _ _).trans (h.pp_top.trans (h.top_cb.trans hr))))
  have clean (x : ι) (hx : x ∈ S) (k : Nat) (hk : k ≤ (v "ell" - 1) + 1) :
      lab x (v "helpBase" + 3 * k + 2) = false := by
    simpa only [Nat.add_assoc] using hc x hx k (by omega)
  constructor
  · intro x hx k hk
    rw [final_rest _ _ _ (clean x hx) (rec + k) (fun j hj ↦ by omega)]
    exact hf x hx k hk
  · intro x hx k hk
    rw [final_read _ _ _ (clean x hx) k (by omega), hw x hx k hk]
    have had : bitWord (fun t ↦ addAct (v "helpBase") (v "ell" - 1)
        (lab x) (v "addrBase" + t)) (2 * v "w3") =
        bitWord (fun t ↦ lab x (v "addrBase" + t)) (2 * v "w3") := by
      congr 1
      funext t
      exact final_rest _ _ _ (clean x hx) _ (fun j hj ↦ by omega)
    rw [had]

/-- The subtraction postcondition's data labels meet the readout's graph input.
The mixed-state handoff below also admits the actual output using only the
subtraction's parsed postcondition, without specifying its discarded records. -/
theorem mx_subtracted_family (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
    (rec : Nat) (hr : v "cb" ≤ rec) (hfit : rec + (v "ell" + 1) ≤ v "dim")
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (lab : ι → Nat → Bool) (table : Nat → Nat)
    (hc : ∀ x ∈ S, ∀ k < v "ell" + 1, lab x (v "helpBase" + (3 * k + 2)) = false)
    (hf : ∀ x ∈ S, ∀ k < v "ell" + 1, lab x (rec + k) = false)
    (hw : ∀ x ∈ S, ∀ k < v "ell" + 1, lab x (v "helpBase" + 3 * k) =
      (table (bitWord (fun t ↦ lab x (v "addrBase" + t)) (2 * v "w3"))).testBit k) :
    c_eval (HoareReadoutContracts.mxChain (v "dim") (v "helpBase") 3 rec (v "ell" + 1))
      (superOf (v "dim") S α (fun x ↦ addAct (v "helpBase") (v "ell" - 1) (lab x))) =
        ∑ m : Fin (2 ^ (v "ell" + 1)), (1 / 2 : ℂ) ^ (v "ell" + 1) •
          HoareXReadoutBranches.familyState (v "dim") (v "helpBase") 3 rec
            (v "ell" + 1) S α (fun x ↦ addAct (v "helpBase") (v "ell" - 1) (lab x)) m := by
  have hin := mx_subtracted_inputs v h rec hr S lab table hc hf hw
  exact mx_table_family F c v h rec hr hfit S α
    (fun x ↦ addAct (v "helpBase") (v "ell" - 1) (lab x)) table hin.1 hin.2


/-- Input support required by the parsed subtraction and readout assertions. -/
def mxSubInput (v : String → Nat) (table : Nat → Nat) (lab : Nat → Bool) : Prop :=
  (∀ k < v "ell" + 1, lab (v "helpBase" + (3 * k + 2)) = false) ∧
  (∀ k < v "ell", lab (release v + k) = false) ∧
  (∀ k < v "ell" + 1, lab (release v + v "ell" + k) = false) ∧
  (∀ k < v "ell" + 1, lab (v "helpBase" + 3 * k) =
    (table (bitWord (fun t ↦ lab (v "addrBase" + t)) (2 * v "w3"))).testBit k)

/-- The lookup's retained postcondition admits its actual mixed output to subtraction. -/
theorem mx_input_of_marginal (v : String → Nat) (h : Layout v) (table : Nat → Nat)
    (rs : List Nat) (hrs : ∀ q ∈ rs, v "cb" ≤ q ∧ q < release v)
    (rho : DensityMat (v "dim")) (hpos : rho.PosSemidef)
    {ι : Type} (S : Finset ι) (a : ι → ℂ) (lab : ι → Nat → Bool)
    (he : forgetRest (v "dim") rs rho = forgetRest (v "dim") rs (superOf (v "dim") S a lab))
    (hl : ∀ x ∈ S, mxSubInput v table (lab x))
    (i j : Fin (2 ^ v "dim")) (hij : rho i j ≠ 0) :
    mxSubInput v table (labelOf (v "dim") i) ∧ mxSubInput v table (labelOf (v "dim") j) := by
  let L (m : Fin (2 ^ (2 * v "w3"))) :=
    ((rail0 v (table m.val) ++ carryZ v) ++ recSub v) ++ recMx1 v
  have hL (m) : ∀ p ∈ L m, p.1 < v "dim" :=
    fit_app (fit_app (fit_app (rail0_fit v h _) (carryZ_fit v h))
      (recSub_fit v h)) (recMx1_fit v h)
  have hh := h.help_addr
  have ha := h.addr_pp
  have hp := h.pp_top
  have ht := h.top_cb
  have hdim := h.pp_dim
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hrel : release v ≤ v "dim" := by
    have hf := recSub_fit v h (release v, false)
      ((mem_zeroBandCells _ _ _).mpr ⟨0, by have := h.ell2; omega, by simp⟩)
    omega
  have hcorr := ReadoutGraphSupport.correlation_of_marginal (v "dim") (v "addrBase")
    (2 * v "w3") (by omega) rs (fun q hq ↦ (hrs q hq).2.trans_le hrel)
    (by
      intro q hq w hw
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hw
      have := List.mem_range.mp hk
      have := hrs q hq
      omega) rho (superOf (v "dim") S a lab) hpos he L hL
    (by
      intro m p hp' q hq
      have hq' := hrs q hq
      simp only [L, List.mem_append, rail0, carryZ, recSub, recMx1,
        mem_wordCells, mem_zeroBandCells] at hp'
      rcases hp' with ((⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩ <;>
        dsimp only <;> omega)
    (by
      intro m
      apply ReadoutGraphSupport.branch_family_cells _ _ _ (by omega) S a lab m _ (hL m)
      intro x hx hxword p hp'
      have hx' := hl x hx
      simp only [L, List.mem_append, rail0, carryZ, recSub, recMx1,
        mem_wordCells, mem_zeroBandCells] at hp'
      rcases hp' with ((⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩
      · have hw := hx'.2.2.2 k hk
        change _ = (table (ewWord (v "addrBase") (2 * v "w3") (lab x))).testBit k at hw
        rw [hxword] at hw
        exact hw
      · simpa only [Nat.zero_testBit, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
          using hx'.1 k hk
      · exact hx'.2.1 k hk
      · exact hx'.2.2.1 k hk) i j hij
  have conv (z : Fin (2 ^ v "dim"))
      (hz : ∀ p ∈ L ⟨ewWord (v "addrBase") (2 * v "w3") (labelOf (v "dim") z),
        bitWord_lt _ _⟩, labelOf (v "dim") z p.1 = p.2) :
      mxSubInput v table (labelOf (v "dim") z) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k hk
      have hf := hz _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ ((mem_wordCells _ _ _ _ _).mpr ⟨k, hk, rfl⟩))))
      simpa only [Nat.zero_testBit, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hf
    · intro k hk
      exact hz _ (List.mem_append_left _ (List.mem_append_right _
        ((mem_zeroBandCells _ _ _).mpr ⟨k, hk, rfl⟩)))
    · intro k hk
      exact hz _ (List.mem_append_right _ ((mem_zeroBandCells _ _ _).mpr ⟨k, hk, rfl⟩))
    · intro k hk
      exact hz _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ ((mem_wordCells _ _ _ _ _).mpr ⟨k, hk, rfl⟩))))
  exact ⟨conv i hcorr.1, conv j hcorr.2⟩

#verify_clean mx_input_of_marginal

/-- Read the next input facts from the lookup's output labels, using only its assertion. -/
theorem mx_lookup_post_input (v : String → Nat) (h : Layout v) (tanf table : Nat → Nat)
    (lab : Nat → Bool)
    (hpp : ∀ k < 2 ^ (2 * v "w3"), lab (v "ppBase" + k) = false)
    (hrec : ∀ k < lkRecords v, lab (v "cb" + k) = false)
    (hin : mxSubInput v table lab) :
    mxSubInput v (fun addr ↦ xorNN (v "ell" + 1) (table addr)
      (AnfFold.anfFoldN tanf (2 * v "w3") (v "ell" + 1) (v "tOff") addr
        (2 ^ (2 * v "w3"))))
      (HoareLookupConsume.familyLabel false (lookupValues v (v "tOff") (v "cb")) tanf
        (HoareLookupConsume.canonical (lookupValues v (v "tOff") (v "cb")) lab)) := by
  let lv := lookupValues v (v "tOff") (v "cb")
  let p := HoareLookupConsume.canonical lv lab
  let out := HoareLookupConsume.familyLabel false lv tanf p
  have hh := h.help_addr
  have ha := h.addr_pp
  have hp := h.pp_top
  have ht := h.top_cb
  have hd := h.pp_dim
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hcb : v "ppBase" + 2 ^ (2 * v "w3") ≤ v "cb" := hp.trans ht
  have hend : v "cb" + lkRecords v = release v := by unfold lkRecords release; omega
  have hfit : v "cb" + lkRecords v ≤ v "dim" := by
    have hf := recSub_fit v h (release v, false)
      ((mem_zeroBandCells _ _ _).mpr ⟨0, by have := h.ell2; omega, by simp⟩)
    omega
  have hl := lookup_layout v h (v "tOff") (v "cb") hcb hfit
  have hoff (q : Nat) (hq : q < v "dim")
      (hqp : q < v "ppBase" ∨ v "ppBase" + 2 ^ (2 * v "w3") ≤ q)
      (hpos : ∀ j < v "ell" + 1, q ≠ v "helpBase" + 3 * j) : out q = lab q := by
    exact HoareLookupConsume.canonical_output_off lv hl tanf lab hpp hrec
      q hq hqp hpos
  have haddr : bitWord (fun k ↦ out (v "addrBase" + k)) (2 * v "w3") = p.2.1 := by
    apply bitWord_congr
    intro k hk
    exact hoff _ (by omega) (Or.inl (by omega)) (by intro j hj; omega)
  have hword : ∀ k < v "ell" + 1, p.2.2.testBit k = (table p.2.1).testBit k := by
    intro k hk
    exact (testBit_bitWord _ _ _ hk).trans (hin.2.2.2 k hk)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk
    exact (hoff _ (by omega) (Or.inl (by omega)) (by intro j hj; omega)).trans (hin.1 k hk)
  · intro k hk
    have hf := recSub_fit v h _ ((mem_zeroBandCells _ _ _).mpr ⟨k, hk, rfl⟩)
    exact (hoff _ hf (Or.inr (by omega)) (by intro j hj; omega)).trans (hin.2.1 k hk)
  · intro k hk
    have hf := recMx1_fit v h _ ((mem_zeroBandCells _ _ _).mpr ⟨k, hk, rfl⟩)
    exact (hoff _ hf (Or.inr (by omega)) (by intro j hj; omega)).trans (hin.2.2.1 k hk)
  · intro k hk
    change out (v "helpBase" + 3 * k) = _
    rw [haddr]
    change HoareLookupWriters.label lv p.1 p.2.1
      (xorNN (lv "W") p.2.2 (AnfFold.anfFoldN tanf (lv "a") (lv "W")
        (lv "tOff") p.2.1 (2 ^ lv "a"))) (lv "posBase" + lv "posStride" * k) = _
    rw [HoareLookupWriters.label_position lv hl _ _ _ k hk]
    change (xorNN (v "ell" + 1) p.2.2 _).testBit k =
      (xorNN (v "ell" + 1) (table p.2.1) _).testBit k
    rw [testBit_xorNN p.2.2 _ _ k hk, testBit_xorNN (table p.2.1) _ _ k hk, hword k hk]
    rfl

#verify_clean mx_lookup_post_input


theorem mx_input_of_lookup (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
    (aenv : ArrEnv) (ht : ∀ k, c.lookupArr "Tanf" k = (arrAt aenv "Tanf" k : ℂ))
    {ι : Type} (S : Finset ι) (a : ι → ℂ) (lab : ι → Nat → Bool) (table : Nat → Nat)
    (hpp : ∀ x ∈ S, ∀ k < 2 ^ (2 * v "w3"), lab x (v "ppBase" + k) = false)
    (hrec : ∀ x ∈ S, ∀ k < lkRecords v, lab x (v "cb" + k) = false)
    (hpost : ∀ x ∈ S, mxSubInput v table
      (HoareLookupConsume.familyLabel false (lookupValues v (v "tOff") (v "cb"))
        (arrAt aenv "Tanf")
        (HoareLookupConsume.canonical (lookupValues v (v "tOff") (v "cb")) (lab x))))
    (row : Block LookupPP.gLookupPPReq gDefs
      (HoareLookupWriters.fuel F (lookupValues v (v "tOff") (v "cb")))
      (HoareLookupWriters.argumentCtx c (lookupValues v (v "tOff") (v "cb")))
      (v "dim") (lookupCmd v aenv (v "tOff") (v "cb"))) :
    ∀ i j : Fin (2 ^ v "dim"),
      c_eval (lookupCmd v aenv (v "tOff") (v "cb")) (superOf (v "dim") S a lab) i j ≠ 0 →
        mxSubInput v table (labelOf (v "dim") i) ∧ mxSubInput v table (labelOf (v "dim") j) := by
  let lv := lookupValues v (v "tOff") (v "cb")
  let rs := HoareAddNoCarryCoherent.recs (v "cb") (lkRecords v)
  have hp := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hend : v "cb" + lkRecords v = release v := by unfold lkRecords release; omega
  have hfit : v "cb" + lkRecords v ≤ v "dim" := by
    have hf := recSub_fit v h (release v, false)
      ((mem_zeroBandCells _ _ _).mpr ⟨0, by have := h.ell2; omega, by simp⟩)
    omega
  have hcb : v "ppBase" + 2 ^ (2 * v "w3") ≤ v "cb" := h.pp_top.trans h.top_cb
  have he := HoareLookupConsume.row_on_superposition F (HoareLookupWriters.argumentCtx c lv)
    lv (HoareLookupWriters.argumentCtx_values c lv) (lookup_layout v h _ _ hcb hfit)
    (arrAt aenv "Tanf") ht S a lab hpp hrec rs
    (by
      intro q hlo hhi
      change v "cb" ≤ q at hlo
      change q < v "cb" + lkRecords v at hhi
      exact (HoareAddNoCarryCoherent.mem_recs _ _ _).mpr
        ⟨q - v "cb", by omega, by omega⟩)
    (lookupCmd v aenv (v "tOff") (v "cb")) row
  exact mx_input_of_marginal v h table rs (by
    intro q hq
    obtain ⟨k, hk, rfl⟩ := (HoareAddNoCarryCoherent.mem_recs _ _ _).mp hq
    omega) _ (c_eval_psd_preserving _ _ (by
      rw [superOf_eq_ket]
      exact Matrix.posSemidef_self_mul_conjTranspose _)) S a _ he hpost

#verify_clean mx_input_of_lookup

/-- Lift the source postcondition to support of the actual subtraction output. -/
theorem mx_subtraction_graph_entries (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
    (hv : HoareModAddSubCoherent.Values c (v "dim") (v "helpBase") (v "ell") (release v))
    (input : DensityMat (v "dim")) (hpos : input.PosSemidef) (table : Nat → Nat)
    (hin : ∀ i j : Fin (2 ^ v "dim"), input i j ≠ 0 →
      mxSubInput v table (labelOf (v "dim") i) ∧ mxSubInput v table (labelOf (v "dim") j))
    (C : BaseCom (v "dim"))
    (row : underBinders gDefs F HoareModAddSubCoherent.row.binders.tail c (fun cc ↦
      SProp'.holds gDefs F cc HoareModAddSubCoherent.row.requires →
        BlockAt HoareModAddSubCoherent.row gDefs F cc (v "dim") C)) :
    let rv := ReadoutGraphSemantic.absoluteValues (mxVal v (release v + v "ell"))
    let rho := c_eval C input
    ∀ i j : Fin (2 ^ v "dim"), rho i j ≠ 0 →
      (∀ k < v "ell" + 1, labelOf (v "dim") i (release v + v "ell" + k) = false) ∧
      (∀ k < v "ell" + 1, labelOf (v "dim") i (v "helpBase" + 3 * k) =
        (table (mxAddress v (ReadoutGraphCaller.canonical rv (labelOf (v "dim") i)))).testBit k) ∧
      (∀ k < v "ell" + 1, labelOf (v "dim") j (release v + v "ell" + k) = false) ∧
      (∀ k < v "ell" + 1, labelOf (v "dim") j (v "helpBase" + 3 * k) =
        (table (mxAddress v (ReadoutGraphCaller.canonical rv (labelOf (v "dim") j)))).testBit k) :=
    by
  dsimp only
  let readBase := release v + v "ell"
  let rv := ReadoutGraphSemantic.absoluteValues (mxVal v readBase)
  let rs := HoareAddNoCarryCoherent.recs (release v) (v "ell")
  have hp := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hrel : v "cb" ≤ release v := by unfold release; omega
  have hr : v "cb" ≤ readBase := by dsimp [readBase]; omega
  have he := h.ell2
  have hh := h.help_addr
  have ha := h.addr_pp
  have hpt := h.pp_top
  have ht := h.top_cb
  have hrfit : readBase + (v "ell" + 1) ≤ v "dim" := by
    have hf' := recMx1_fit v h (readBase + v "ell", false)
      ((mem_zeroBandCells _ _ _).mpr ⟨v "ell", by omega, rfl⟩)
    omega
  have hg := mx_geometry v h readBase (by omega) hrfit
  have hs : HoareModAddSubCoherent.LayoutAt (v "dim") (v "helpBase")
      (v "ell") (release v) := ⟨by omega, by omega, by dsimp [readBase] at hrfit; omega⟩
  have hm := HoareModAddSubActionConsume.row_on_supported F c _ _ _ _ hv hs input
    (fun i j hij ↦ ⟨⟨(hin i j hij).1.1, (hin i j hij).1.2.1⟩,
      ⟨(hin i j hij).2.1, (hin i j hij).2.2.1⟩⟩) rs
    (fun q hlo hhi ↦ (HoareAddNoCarryCoherent.mem_recs _ _ _).mpr
      ⟨q - release v, by omega, by omega⟩) C row
  have bounds (q : Nat) (hq : q ∈ rs) : release v ≤ q ∧ q < readBase := by
    obtain ⟨k, hk, rfl⟩ := (HoareAddNoCarryCoherent.mem_recs _ _ _).mp hq
    dsimp [readBase]
    omega
  have hins (z : Fin (2 ^ v "dim")) (hz : mxSubInput v table (labelOf (v "dim") z)) :=
    mx_subtracted_inputs v h readBase hr ({z} : Finset (Fin (2 ^ v "dim")))
      (labelOf (v "dim")) table
      (fun x hx ↦ by simpa only [Finset.mem_singleton.mp hx] using hz.1)
      (fun x hx ↦ by simpa only [Finset.mem_singleton.mp hx] using hz.2.2.1)
      (fun x hx ↦ by simpa only [Finset.mem_singleton.mp hx] using hz.2.2.2)
  intro i j hij
  apply ReadoutGraphSupport.graph_entries_of_reference rv
    (ReadoutGraphCells.absolute_geometry _ hg) (v "addrBase") (2 * v "w3") (by
      change v "addrBase" + 2 * v "w3" ≤ v "dim"
      have := h.pp_dim
      omega) rs
    (fun q hq ↦ by have := bounds q hq; change q < v "dim"; omega) ?_ ?_ ?_
    _ (c_eval_psd_preserving C input hpos) _ hm table
    (fun z ↦ table (mxAddress v z)) ?_ ?_ i j hij
  · intro q hq w hw
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hw
    have := List.mem_range.mp hk
    have := bounds q hq
    omega
  · intro q hq k hk
    have := bounds q hq
    change k < v "ell" + 1 at hk
    change v "helpBase" + 3 * k ≠ q
    omega
  · intro q hq k hk
    have := bounds q hq
    change readBase + k ≠ q
    omega
  · intro f
    exact congrArg table (mx_retained_address v h readBase hr f)
  · intro m
    let L := HoareReadoutContracts.dataCells rv (table m.val) ++
      zeroBandCells readBase (v "ell" + 1)
    have hL : ∀ p ∈ L, p.1 < v "dim" := by
      intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact ReadoutGraphSupport.data_fit rv
          (ReadoutGraphCells.absolute_geometry _ hg) _ p hp
      · obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp
        omega
    have hlabel (z : Fin (2 ^ v "dim")) (hz : mxSubInput v table (labelOf (v "dim") z))
        (hw : ewWord (v "addrBase") (2 * v "w3")
          (addAct (v "helpBase") (v "ell" - 1) (labelOf (v "dim") z)) = m.val) :
        ∀ p ∈ L, addAct (v "helpBase") (v "ell" - 1) (labelOf (v "dim") z) p.1 = p.2 := by
      intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
        have he := (hins z hz).2 z (Finset.mem_singleton_self z) k (List.mem_range.mp hk)
        change _ = (table (ewWord (v "addrBase") (2 * v "w3") _)).testBit k at he
        rw [hw] at he
        exact he
      · obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp
        exact (hins z hz).1 z (Finset.mem_singleton_self z) k hk
    change satCells (v "dim") L (RecordPartition.branch (v "dim") (v "addrBase")
      (2 * v "w3") m (∑ x : Fin (2 ^ v "dim"), ∑ y : Fin (2 ^ v "dim"), input x y •
        outerOf (v "dim") (addAct (v "helpBase") (v "ell" - 1) (labelOf (v "dim") x))
          (addAct (v "helpBase") (v "ell" - 1) (labelOf (v "dim") y))))
    simp only [RecordPartition.branch, Matrix.mul_sum, Matrix.sum_mul,
      Matrix.mul_smul, Matrix.smul_mul]
    apply satCells_sum
    intro x _
    apply satCells_sum
    intro y _
    by_cases hxy : input x y = 0
    · simp only [hxy, zero_smul, satCells, Matrix.mul_zero, Matrix.zero_mul]
    · apply satCells_smul
      exact ReadoutGraphSupport.branch_pair_cells _ (v "addrBase") (2 * v "w3")
        (by have := h.pp_dim; omega) _ _ m L hL
        (hlabel x (hin x y hxy).1) (hlabel y (hin x y hxy).2)

theorem mx_readout_after_subtraction (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
    (hv : HoareModAddSubCoherent.Values c (v "dim") (v "helpBase") (v "ell") (release v))
    (input : DensityMat (v "dim")) (hpos : input.PosSemidef) (table : Nat → Nat)
    (hin : ∀ i j : Fin (2 ^ v "dim"), input i j ≠ 0 →
      mxSubInput v table (labelOf (v "dim") i) ∧ mxSubInput v table (labelOf (v "dim") j))
    (row : underBinders gDefs F HoareModAddSubCoherent.row.binders.tail c (fun cc ↦
      SProp'.holds gDefs F cc HoareModAddSubCoherent.row.requires →
        BlockAt HoareModAddSubCoherent.row gDefs F cc (v "dim") (subCmd v))) :
    let rv := ReadoutGraphSemantic.absoluteValues (mxVal v (release v + v "ell"))
    let rho := c_eval (subCmd v) input
    let beta : Nat → ℂ := fun z ↦ (table (mxAddress v z) : ℂ)
    let amp : Fin (2 ^ v "dim") → Nat → ℂ := fun i ↦
      Pi.single (ReadoutGraphCaller.canonical rv (labelOf (v "dim") i)) (1 : ℂ)
    ∀ m : Fin (2 ^ (v "ell" + 1)),
      RecordPartition.ClassicalOn (v "dim") (release v + v "ell") (v "ell" + 1)
          (c_eval (.useq (subCmd v) (mx1Cmd v)) input) ∧
        RecordPartition.branch (v "dim") (release v + v "ell") (v "ell" + 1) m
          (c_eval (.useq (subCmd v) (mx1Cmd v)) input) =
          ∑ ij : Fin (2 ^ v "dim") × Fin (2 ^ v "dim"), rho ij.1 ij.2 •
            ((1 / 2 : ℂ) ^ (v "ell" + 1) •
              (signedKet rv beta m (amp ij.1) * (signedKet rv beta m (amp ij.2))ᴴ)) := by
  dsimp only
  let readBase := release v + v "ell"
  let rv := ReadoutGraphSemantic.absoluteValues (mxVal v readBase)
  let rc := ReadoutGraphSemantic.absoluteContext c (mxVal v readBase)
  have hh := h.help_addr
  have ha := h.addr_pp
  have hpt := h.pp_top
  have ht := h.top_cb
  have hp := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hrel : v "cb" ≤ release v := by unfold release; omega
  have hrfit : readBase + (v "ell" + 1) ≤ v "dim" := by
    have hf' := recMx1_fit v h (readBase + v "ell", false)
      ((mem_zeroBandCells _ _ _).mpr ⟨v "ell", by omega, rfl⟩)
    omega
  have hg := ReadoutGraphCells.absolute_geometry (mxVal v readBase)
    (mx_geometry v h readBase (by dsimp [readBase]; omega) hrfit)
  have hs := mx_subtraction_graph_entries F c v h hv input hpos table hin (subCmd v) row
  let amp : Fin (2 ^ v "dim") → Nat → ℂ := fun i ↦
    Pi.single (ReadoutGraphCaller.canonical rv (labelOf (v "dim") i)) 1
  have hexp : c_eval (subCmd v) input =
      ∑ ij : Fin (2 ^ v "dim") × Fin (2 ^ v "dim"),
        c_eval (subCmd v) input ij.1 ij.2 •
          (graphKet rv (fun z ↦ (table (mxAddress v z) : ℂ)) (amp ij.1) *
            (graphKet rv (fun z ↦ (table (mxAddress v z) : ℂ)) (amp ij.2))ᴴ) :=
    ReadoutGraphCaller.graph_pair_expansion rv hg (fun z ↦ table (mxAddress v z))
      (c_eval (subCmd v) input) hs
  intro m
  have hrow := ReadoutGraphSemantic.state_rows F rc rv
    (ReadoutGraphSemantic.absolute_values c (mxVal v readBase)) rfl
  have hm := ReadoutGraphChannel.mixed_graph F rc rv
    (ReadoutGraphSemantic.absolute_values c (mxVal v readBase)) rfl hg (Nat.zero_le _)
    _ hrow (Finset.univ : Finset (Fin (2 ^ v "dim") × Fin (2 ^ v "dim")))
    (fun ij ↦ c_eval (subCmd v) input ij.1 ij.2)
    (fun ij ↦ amp ij.1) (fun ij ↦ amp ij.2)
    (fun z ↦ (table (mxAddress v z) : ℂ)) m
  rw [← hexp] at hm
  exact hm

/-- Compose the three actual calls using their parsed assertions and retained postconditions. -/
theorem mx_readout_after_lookup (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
    (hv : HoareModAddSubCoherent.Values c (v "dim") (v "helpBase") (v "ell") (release v))
    (aenv : ArrEnv) (ht : ∀ k, c.lookupArr "Tanf" k = (arrAt aenv "Tanf" k : ℂ))
    {ι : Type} (S : Finset ι) (a : ι → ℂ) (lab : ι → Nat → Bool) (table : Nat → Nat)
    (hpp : ∀ x ∈ S, ∀ k < 2 ^ (2 * v "w3"), lab x (v "ppBase" + k) = false)
    (hrec : ∀ x ∈ S, ∀ k < lkRecords v, lab x (v "cb" + k) = false)
    (hin : ∀ x ∈ S, mxSubInput v table (lab x))
    (lookupRow : Block LookupPP.gLookupPPReq gDefs
      (HoareLookupWriters.fuel F (lookupValues v (v "tOff") (v "cb")))
      (HoareLookupWriters.argumentCtx c (lookupValues v (v "tOff") (v "cb")))
      (v "dim") (lookupCmd v aenv (v "tOff") (v "cb")))
    (subRow : underBinders gDefs F HoareModAddSubCoherent.row.binders.tail c (fun cc ↦
      SProp'.holds gDefs F cc HoareModAddSubCoherent.row.requires →
        BlockAt HoareModAddSubCoherent.row gDefs F cc (v "dim") (subCmd v))) :
    let outputTable : Nat → Nat := fun addr ↦ xorNN (v "ell" + 1) (table addr)
      (AnfFold.anfFoldN (arrAt aenv "Tanf") (2 * v "w3") (v "ell" + 1)
        (v "tOff") addr (2 ^ (2 * v "w3")))
    let rv := ReadoutGraphSemantic.absoluteValues (mxVal v (release v + v "ell"))
    let rho := c_eval (.useq (lookupCmd v aenv (v "tOff") (v "cb")) (subCmd v))
      (superOf (v "dim") S a lab)
    let beta : Nat → ℂ := fun z ↦ (outputTable (mxAddress v z) : ℂ)
    let amp : Fin (2 ^ v "dim") → Nat → ℂ := fun i ↦
      Pi.single (ReadoutGraphCaller.canonical rv (labelOf (v "dim") i)) (1 : ℂ)
    let command : BaseCom (v "dim") := .useq (lookupCmd v aenv (v "tOff") (v "cb"))
      (.useq (subCmd v) (mx1Cmd v))
    ∀ m : Fin (2 ^ (v "ell" + 1)),
      RecordPartition.ClassicalOn (v "dim") (release v + v "ell") (v "ell" + 1)
          (c_eval command (superOf (v "dim") S a lab)) ∧
        RecordPartition.branch (v "dim") (release v + v "ell") (v "ell" + 1) m
          (c_eval command (superOf (v "dim") S a lab)) =
          ∑ ij : Fin (2 ^ v "dim") × Fin (2 ^ v "dim"), rho ij.1 ij.2 •
            ((1 / 2 : ℂ) ^ (v "ell" + 1) •
              (signedKet rv beta m (amp ij.1) * (signedKet rv beta m (amp ij.2))ᴴ)) := by
  let outputTable : Nat → Nat := fun addr ↦ xorNN (v "ell" + 1) (table addr)
      (AnfFold.anfFoldN (arrAt aenv "Tanf") (2 * v "w3") (v "ell" + 1)
        (v "tOff") addr (2 ^ (2 * v "w3")))
  have hpost := fun x hx ↦ mx_lookup_post_input v h (arrAt aenv "Tanf") table
    (lab x) (hpp x hx) (hrec x hx) (hin x hx)
  have hsupport := mx_input_of_lookup F c v h aenv ht S a lab outputTable
    hpp hrec hpost lookupRow
  exact mx_readout_after_subtraction F c v h hv _ (c_eval_psd_preserving _ _ (by
    rw [superOf_eq_ket]
    exact Matrix.posSemidef_self_mul_conjTranspose _)) outputTable hsupport subRow

/-- The actual first five calls, admitted by clean work bits and parsed callee rows. -/
theorem mx_readout_after_copies (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
    (hv : HoareModAddSubCoherent.Values c (v "dim") (v "helpBase") (v "ell") (release v))
    (aenv : ArrEnv) (ht : ∀ k, c.lookupArr "Tanf" k = (arrAt aenv "Tanf" k : ℂ))
    {ι : Type} (S : Finset ι) (a : ι → ℂ) (lab : ι → Nat → Bool)
    (hpp : ∀ x ∈ S, ∀ k < 2 ^ (2 * v "w3"), lab x (v "ppBase" + k) = false)
    (hrec : ∀ x ∈ S, ∀ k < lkRecords v, lab x (v "cb" + k) = false)
    (hin : ∀ x ∈ S, mxSubInput v (fun _ ↦ 0) (lab x))
    (lookupRow : Block LookupPP.gLookupPPReq gDefs
      (HoareLookupWriters.fuel F (lookupValues v (v "tOff") (v "cb")))
      (HoareLookupWriters.argumentCtx c (lookupValues v (v "tOff") (v "cb")))
      (v "dim") (lookupCmd v aenv (v "tOff") (v "cb")))
    (subRow : underBinders gDefs F HoareModAddSubCoherent.row.binders.tail c (fun cc ↦
      SProp'.holds gDefs F cc HoareModAddSubCoherent.row.requires →
        BlockAt HoareModAddSubCoherent.row gDefs F cc (v "dim") (subCmd v))) :
    let outputTable : Nat → Nat := fun addr ↦ xorNN (v "ell" + 1) 0
      (AnfFold.anfFoldN (arrAt aenv "Tanf") (2 * v "w3") (v "ell" + 1)
        (v "tOff") addr (2 ^ (2 * v "w3")))
    let rv := ReadoutGraphSemantic.absoluteValues (mxVal v (release v + v "ell"))
    let initialCalls : BaseCom (v "dim") := .useq (copyCmd v true) (.useq (copyCmd v false)
      (.useq (lookupCmd v aenv (v "tOff") (v "cb")) (subCmd v)))
    let rho := c_eval initialCalls (superOf (v "dim") S a lab)
    let beta : Nat → ℂ := fun z ↦ (outputTable (mxAddress v z) : ℂ)
    let amp : Fin (2 ^ v "dim") → Nat → ℂ := fun i ↦
      Pi.single (ReadoutGraphCaller.canonical rv (labelOf (v "dim") i)) (1 : ℂ)
    ∀ m : Fin (2 ^ (v "ell" + 1)),
      RecordPartition.ClassicalOn (v "dim") (release v + v "ell") (v "ell" + 1)
          (c_eval (.useq initialCalls (mx1Cmd v)) (superOf (v "dim") S a lab)) ∧
        RecordPartition.branch (v "dim") (release v + v "ell") (v "ell" + 1) m
          (c_eval (.useq initialCalls (mx1Cmd v)) (superOf (v "dim") S a lab)) =
          ∑ ij : Fin (2 ^ v "dim") × Fin (2 ^ v "dim"), rho ij.1 ij.2 •
            ((1 / 2 : ℂ) ^ (v "ell" + 1) •
              (signedKet rv beta m (amp ij.1) * (signedKet rv beta m (amp ij.2))ᴴ)) := by
  let copied := fun x ↦ HoareLoop3CoherentCopies.copied v (lab x)
  have hh := h.help_addr
  have ha := h.addr_pp
  have hp := h.pp_top
  have ht' := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hrel : v "cb" ≤ release v := by unfold release; omega
  have off (x : ι) (q : Nat)
      (hq : q < v "addrBase" ∨ v "addrBase" + 2 * v "w3" ≤ q) :
      copied x q = lab x q := HoareLoop3CoherentCopies.copied_off v (lab x) q hq
  have hpp' : ∀ x ∈ S, ∀ k < 2 ^ (2 * v "w3"), copied x (v "ppBase" + k) = false := by
    intro x hx k hk
    rw [off x _ (Or.inr (by omega))]
    exact hpp x hx k hk
  have hrec' : ∀ x ∈ S, ∀ k < lkRecords v, copied x (v "cb" + k) = false := by
    intro x hx k hk
    rw [off x _ (Or.inr (by omega))]
    exact hrec x hx k hk
  have hin' : ∀ x ∈ S, mxSubInput v (fun _ ↦ 0) (copied x) := by
    intro x hx
    obtain ⟨hc, hs, hm, hz⟩ := hin x hx
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k hk
      rw [off x _ (Or.inl (by omega))]
      exact hc k hk
    · intro k hk
      rw [off x _ (Or.inr (by omega))]
      exact hs k hk
    · intro k hk
      rw [off x _ (Or.inr (by omega))]
      exact hm k hk
    · intro k hk
      rw [off x _ (Or.inl (by omega))]
      exact hz k hk
  have hc := HoareLoop3CoherentCopies.copies F c v (cascade_geometry v h) S a lab
    (fun high ↦ HoareCascadeContract.block F c (HoareLoop3CopyContract.values v high))
  change c_eval (.useq (copyCmd v true) (copyCmd v false))
    (superOf (v "dim") S a lab) = superOf (v "dim") S a copied at hc
  rw [c_eval_useq] at hc
  have hr := mx_readout_after_lookup F c v h hv aenv ht S a copied (fun _ ↦ 0)
    hpp' hrec' hin' lookupRow subRow
  simpa only [c_eval_useq, hc] using hr

#verify_clean mx_readout_after_copies

#verify_clean mx_subtracted_inputs
#verify_clean mx_subtraction_graph_entries
#verify_clean mx_readout_after_subtraction
#verify_clean mx_readout_after_lookup
#verify_clean mx_subtracted_family

#verify_clean mx_retained_address
#verify_clean mx_table_family


/-! ### the power products, the phase flips, the releases -/


theorem relH_eq (v : String → Nat) (h : Layout v) :
    relHCmd v = PPRelease.ppReleaseCom (v "dim") (v "w3") (v "addrBase" + v "w3")
      (v "ppBase" + 2 ^ v "w3") (records v + 5 * v "ell" + 5 + relW v) PPRelease.lamCZ := by
  have hg := geo v h
  have hcb : records v + 5 * v "ell" + 5 + 2 ^ v "w3" - v "w3" - 1 =
      records v + 5 * v "ell" + 5 + relW v := by unfold relW; omega
  unfold relHCmd
  rw [hcb]


theorem xorNN_cancel (n a b : Nat) (ha : a < 2 ^ n) : xorNN n (xorNN n a b) b = a := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < n
  · rw [testBit_xorNN _ _ _ _ hk, testBit_xorNN _ _ _ _ hk]
    cases a.testBit k <;> cases b.testBit k <;> rfl
  · have hp : 2 ^ n ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_eq_false_of_lt ((xorNN_lt _ _ _).trans_le hp),
      Nat.testBit_eq_false_of_lt (ha.trans_le hp)]


/-! ## §4 THE REMAINING PIECES: SPLITS, CONJUNCTION, WORD DECODING, THE FRAMED BLOCKS -/

theorem pp_split (v : String → Nat) (h : Layout v) (p : Nat × Bool) :
    p ∈ ppZ v ↔ p ∈ ppLoZ v ∨ p ∈ ppHiZ v ∨ p ∈ ppRestZ v := by
  have hg := geo v h
  simp only [ppZ, ppLoZ, ppHiZ, ppRestZ, mem_zeroBandCells]
  constructor
  · rintro ⟨k, hk, rfl⟩
    by_cases h1 : k < 2 ^ v "w3"
    · exact Or.inl ⟨k, h1, rfl⟩
    by_cases h2 : k < 2 ^ v "w3" + 2 ^ v "w3"
    · exact Or.inr (Or.inl ⟨k - 2 ^ v "w3", by omega,
        by simp only [Prod.mk.injEq, and_true]; omega⟩)
    · exact Or.inr (Or.inr ⟨k - 2 ^ v "w3" - 2 ^ v "w3", by omega,
        by simp only [Prod.mk.injEq, and_true]; omega⟩)
  · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
    · exact ⟨k, by omega, rfl⟩
    · exact ⟨2 ^ v "w3" + k, by omega, by simp only [Prod.mk.injEq, and_true]; omega⟩
    · exact ⟨2 ^ v "w3" + 2 ^ v "w3" + k, by omega, by simp only [Prod.mk.injEq, and_true]; omega⟩

theorem addr_split (v : String → Nat) (lo hi : Nat) (hlo : lo < 2 ^ v "w3") :
    addrC v (lo + 2 ^ v "w3" * hi) = addrLo v lo ++ addrHi v hi :=
  HoareLoop3Address.word_packed (v "addrBase") (v "w3") lo hi hlo

/-- two cells triples on the same command, conjoined -/
theorem triple_conj {dim : Nat} {C : BaseCom dim} {L1 M1 L2 M2 : List (Nat × Bool)}
    (hL1 : ∀ p ∈ L1, p.1 < dim) (hM1 : ∀ p ∈ M1, p.1 < dim) (hL2 : ∀ p ∈ L2, p.1 < dim)
    (hM2 : ∀ p ∈ M2, p.1 < dim)
    (h1 : Triple (satCells dim L1) C (satCells dim M1))
    (h2 : Triple (satCells dim L2) C (satCells dim M2)) :
    Triple (satCells dim (L1 ++ L2)) C (satCells dim (M1 ++ M2)) := by
  intro ρ hρ
  have hh := (satCells_append_iff L1 L2 hL1 hL2 ρ).mp hρ
  exact (satCells_append_iff M1 M2 hM1 hM2 _).mpr ⟨h1 ρ hh.1, h2 ρ hh.2⟩

/-- every basis state carries a word on every strided band -/
theorem exists_word (f : Nat → Bool) (base stride : Nat) :
    ∀ n, ∃ x, x < 2 ^ n ∧ ∀ i < n, x.testBit i = f (base + stride * i) := by
  intro n
  induction n with
  | zero => exact ⟨0, by simp, fun i hi ↦ by omega⟩
  | succ n ih =>
    obtain ⟨x, hx, hb⟩ := ih
    refine ⟨x + (if f (base + stride * n) then 2 ^ n else 0), ?_, ?_⟩
    · rw [pow_succ]; split_ifs <;> omega
    · intro i hi
      rcases Nat.lt_or_ge i n with hlt | hge
      · split_ifs
        · rw [Nat.add_comm, Nat.testBit_two_pow_add_gt hlt]; exact hb i hlt
        · rw [Nat.add_zero]; exact hb i hlt
      · have hin : i = n := by omega
        subst hin
        split_ifs with hf
        · rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt hx, hf]
          rfl
        · simp only [Bool.not_eq_true] at hf
          rw [Nat.add_zero, Nat.testBit_eq_false_of_lt hx, hf]

/-- the add-back block with the untouched cells riding (`HoareModAddBackPlacement.frame`) -/
theorem addback_framed (v : String → Nat) (h : Layout v) (c : Ctx) (b : Nat)
    (hb : b < 2 ^ (v "ell" + 1)) (R : List (Nat × Bool)) (hR : ∀ p ∈ R, p.1 < v "dim")
    (hdata : ∀ p ∈ R, p.1 < v "helpBase" ∨ v "helpBase" + 3 * (v "ell" + 2) ≤ p.1)
    (hrec : ∀ p ∈ R, ∀ i < v "ell", p.1 ≠ release v + 2 * v "ell" + 1 + i)
    (hslot : ∀ p ∈ R, p.1 ≠ fixup v) :
    Triple (satCells (v "dim") (flagC v ++ helper v 0 b ++ recAB v ++ recFix v ++ R))
      (Com.useq (cxCmd v) (.useq (condAddCmd v) (.useq (hCmd v) (.useq (meas1Cmd v)
        (fix1Cmd v)))))
      (satCells (v "dim") (flagC v ++ helper v 0 (HoareModAddBackChain.result (v "ell")
        (v "modulus") b) ++ R)) := by
  have h1 := addback_cells v h c b hb
  rw [addback_eq] at h1 ⊢
  have h2 := HoareModAddBackPlacement.frame (v "dim") (v "helpBase") (v "ell") (v "modulus")
    (release v + 2 * v "ell" + 1) (v "ell") R (addback_layout v h) hR hdata hrec hslot
  have hAB : ∀ p ∈ zeroBandCells (release v + 2 * v "ell" + 1) (v "ell"), p.1 < v "dim" :=
    recAB_fit v h
  have hfit1 := fit_app (fit_app (fit_app (flagC_fit v h) (helper_fit v h 0 b)) (recAB_fit v h))
    (recFix_fit v h)
  have hfit2 := fit_app (flagC_fit v h)
    (helper_fit v h 0 (HoareModAddBackChain.result (v "ell") (v "modulus") b))
  refine Triple.conseq ?_ ?_ (triple_conj hfit1 hfit2 (fit_app hR hAB) hR h1 h2)
  · intro ρ hρ
    refine satCells_of_sub _ _ _ (fit_app hfit1 hR) ?_ ρ hρ
    intro p hp
    simp only [recAB, List.mem_append] at hp ⊢
    tauto
  · intro ρ hρ
    refine satCells_of_sub _ _ _ (fit_app hfit2 hR) ?_ ρ hρ
    intro p hp
    simp only [List.mem_append] at hp ⊢
    tauto


/-! ## §5 ONE STEP, STATEMENT BY STATEMENT, ON A BASIS BRANCH -/

/-- the untouched pieces that ride from the copy to the uncopy -/
def restRecs (v : String → Nat) : List (Nat × Bool) :=
  recL1 v ++ recSub v ++ recMx1 v ++ recAB v ++ recFix v ++ recFix2 v ++ recL2 v ++ recCmp v ++
    recMx2 v ++ recRelL v ++ recRelH v

theorem restRecs_fit (v : String → Nat) (h : Layout v) : ∀ p ∈ restRecs v, p.1 < v "dim" :=
  fit_app (fit_app (fit_app (fit_app (fit_app (fit_app (fit_app (fit_app (fit_app (fit_app
    (recL1_fit v h) (recSub_fit v h)) (recMx1_fit v h)) (recAB_fit v h)) (recFix_fit v h))
    (recFix2_fit v h)) (recL2_fit v h)) (recCmp_fit v h)) (recMx2_fit v h)) (recRelL_fit v h))
    (recRelH_fit v h)

theorem restRecs_mem (v : String → Nat) (h : Layout v) (p : Nat × Bool) :
    p ∈ restRecs v ↔ p ∈ band v := by
  rw [band_split v h p]
  simp only [restRecs, List.mem_append]
  tauto

theorem restRecs_positions (v : String → Nat) (h : Layout v) (p : Nat × Bool)
    (hp : p ∈ restRecs v) : v "cb" ≤ p.1 ∧ p.1 < v "cb" + bandWidth v := by
  rw [restRecs_mem v h] at hp
  obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp
  dsimp only; omega

/-! the values of one branch -/

def loP (v : String → Nat) (a : Nat) : Nat := a % 2 ^ v "w3"
def hiP (v : String → Nat) (a : Nat) : Nat := a / 2 ^ v "w3"
def loX (v : String → Nat) (a y : Nat) : Nat := xorNN (v "w3") (loP v a) y
def hiX (v : String → Nat) (a x : Nat) : Nat := xorNN (v "w3") (hiP v a) x
def aX (v : String → Nat) (a x y : Nat) : Nat := loX v a y + 2 ^ v "w3" * hiX v a x
def t1 (v : String → Nat) (aenv : ArrEnv) (a x y : Nat) : Nat :=
  AnfFold.anfFoldN (arrAt aenv "Tanf") (2 * v "w3") (v "ell" + 1) (v "tOff") (aX v a x y)
    (2 ^ (2 * v "w3"))
def r0X (v : String → Nat) (aenv : ArrEnv) (a x y r0 : Nat) : Nat :=
  xorNN (v "ell" + 1) r0 (t1 v aenv a x y)
def s1X (v : String → Nat) (aenv : ArrEnv) (a x y r0 r1 : Nat) : Nat :=
  (r0X v aenv a x y r0 + r1) % 2 ^ (v "ell" + 1)
def s2X (v : String → Nat) (aenv : ArrEnv) (a x y r0 r1 : Nat) : Nat :=
  HoareModAddBackChain.result (v "ell") (v "modulus") (s1X v aenv a x y r0 r1)

theorem loP_lt (v : String → Nat) (a : Nat) : loP v a < 2 ^ v "w3" :=
  Nat.mod_lt _ (Nat.two_pow_pos _)
theorem hiP_lt (v : String → Nat) (a : Nat) (ha : a < 2 ^ (2 * v "w3")) : hiP v a < 2 ^ v "w3" :=
  HoareLoop3Address.high_lt (v "w3") a ha
theorem loX_lt (v : String → Nat) (a y : Nat) : loX v a y < 2 ^ v "w3" := xorNN_lt _ _ _
theorem hiX_lt (v : String → Nat) (a x : Nat) : hiX v a x < 2 ^ v "w3" := xorNN_lt _ _ _
theorem aX_lt (v : String → Nat) (a x y : Nat) : aX v a x y < 2 ^ (2 * v "w3") :=
  HoareLoop3Address.packed_lt (v "w3") _ _ (loX_lt v a y) (hiX_lt v a x)
theorem r0X_lt (v : String → Nat) (aenv : ArrEnv) (a x y r0 : Nat) :
    r0X v aenv a x y r0 < 2 ^ (v "ell" + 1) := xorNN_lt _ _ _
theorem s1X_lt (v : String → Nat) (aenv : ArrEnv) (a x y r0 r1 : Nat) :
    s1X v aenv a x y r0 r1 < 2 ^ (v "ell" + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
theorem s2X_lt (v : String → Nat) (aenv : ArrEnv) (a x y r0 r1 : Nat) :
    s2X v aenv a x y r0 r1 < 2 ^ (v "ell" + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
theorem addr_aX (v : String → Nat) (a x y : Nat) :
    addrC v (aX v a x y) = addrLo v (loX v a y) ++ addrHi v (hiX v a x) :=
  addr_split v _ _ (loX_lt v a y)
theorem addr_orig (v : String → Nat) (a : Nat) :
    addrC v a = addrLo v (loP v a) ++ addrHi v (hiP v a) := by
  rw [← addr_split v _ _ (loP_lt v a)]
  unfold loP hiP
  rw [Nat.mod_add_div]

/-! the twenty-three statements -/


/-- the records above the first lookup's -/
def recsAfterL1 (v : String → Nat) : List (Nat × Bool) :=
  recSub v ++ recMx1 v ++ recAB v ++ recFix v ++ recFix2 v ++ recL2 v ++ recCmp v ++ recMx2 v ++
    recRelL v ++ recRelH v
theorem recsAfterL1_fit (v : String → Nat) (h : Layout v) : ∀ p ∈ recsAfterL1 v, p.1 < v "dim" :=
  fit_app (fit_app (fit_app (fit_app (fit_app (fit_app (fit_app (fit_app (fit_app
    (recSub_fit v h) (recMx1_fit v h)) (recAB_fit v h)) (recFix_fit v h)) (recFix2_fit v h))
    (recL2_fit v h)) (recCmp_fit v h)) (recMx2_fit v h)) (recRelL_fit v h)) (recRelH_fit v h)
theorem recsAfterL1_positions (v : String → Nat) (h : Layout v) (p : Nat × Bool)
    (hp : p ∈ recsAfterL1 v) : v "cb" + lkRecords v ≤ p.1 ∧ p.1 < v "cb" + bandWidth v := by
  have hg := geo v h
  simp only [recsAfterL1, List.mem_append, recSub, recMx1, recAB, recFix, recFix2, recL2, recCmp,
    recMx2, recRelL, recRelH, mem_zeroBandCells, List.mem_singleton] at hp
  rcases hp with (((((((((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | rfl) | rfl) |
    ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) <;>
    (try dsimp only) <;> (try simp only [release, records, fixup, lkRecords, relW, bandWidth] at
        *) <;>
    constructor <;> omega


/-- the records above the readout's -/
def recsAfterMx1 (v : String → Nat) : List (Nat × Bool) :=
  recAB v ++ recFix v ++ recFix2 v ++ recL2 v ++ recCmp v ++ recMx2 v ++ recRelL v ++ recRelH v
theorem recsAfterMx1_fit (v : String → Nat) (h : Layout v) :
    ∀ p ∈ recsAfterMx1 v, p.1 < v "dim" :=
  fit_app (fit_app (fit_app (fit_app (fit_app (fit_app (fit_app (recAB_fit v h)
    (recFix_fit v h)) (recFix2_fit v h)) (recL2_fit v h)) (recCmp_fit v h)) (recMx2_fit v h))
    (recRelL_fit v h)) (recRelH_fit v h)
theorem recsAfterMx1_positions (v : String → Nat) (h : Layout v) (p : Nat × Bool)
    (hp : p ∈ recsAfterMx1 v) :
    release v + 2 * v "ell" + 1 ≤ p.1 ∧ p.1 < v "cb" + bandWidth v := by
  have hg := geo v h
  simp only [recsAfterMx1, List.mem_append, recAB, recFix, recFix2, recL2, recCmp, recMx2,
    recRelL, recRelH, mem_zeroBandCells, List.mem_singleton] at hp
  rcases hp with (((((((⟨i, hi, rfl⟩ | rfl) | rfl) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) |
    ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) <;>
    (try dsimp only) <;> (try simp only [release, records, fixup, lkRecords, relW, bandWidth] at
        *) <;>
    constructor <;> omega


/-- the records above the add-back's -/
def recsAfterAB (v : String → Nat) : List (Nat × Bool) :=
  recFix2 v ++ recL2 v ++ recCmp v ++ recMx2 v ++ recRelL v ++ recRelH v
theorem recsAfterAB_fit (v : String → Nat) (h : Layout v) : ∀ p ∈ recsAfterAB v, p.1 < v "dim" :=
  fit_app (fit_app (fit_app (fit_app (fit_app (recFix2_fit v h) (recL2_fit v h)) (recCmp_fit v h))
    (recMx2_fit v h)) (recRelL_fit v h)) (recRelH_fit v h)
theorem recsAfterAB_positions (v : String → Nat) (h : Layout v) (p : Nat × Bool)
    (hp : p ∈ recsAfterAB v) : fixup v + 1 ≤ p.1 ∧ p.1 < v "cb" + bandWidth v := by
  have hg := geo v h
  simp only [recsAfterAB, List.mem_append, recFix2, recL2, recCmp, recMx2, recRelL, recRelH,
    mem_zeroBandCells, List.mem_singleton] at hp
  rcases hp with ((((rfl | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) |
    ⟨i, hi, rfl⟩ <;> (try dsimp only) <;>
    (try simp only [release, records, fixup, lkRecords, relW, bandWidth] at *) <;>
    constructor <;> omega

theorem step10 (v : String → Nat) (h : Layout v) (c : Ctx) (aenv : ArrEnv) (x y a r0 r1 : Nat) :
    Triple (satCells (v "dim") (winD v x ++ winR v y ++ addrC v (aX v a x y) ++ ppZ v ++
        helper v 0 (s1X v aenv a x y r0 r1) ++ flagC v ++ recsAfterMx1 v))
      (Com.useq (cxCmd v) (.useq (condAddCmd v) (.useq (hCmd v) (.useq (meas1Cmd v)
        (fix1Cmd v)))))
      (satCells (v "dim") (winD v x ++ winR v y ++ addrC v (aX v a x y) ++ ppZ v ++
        helper v 0 (s2X v aenv a x y r0 r1) ++ flagC v ++ recsAfterAB v)) := by
  have hg := geo v h
  have hw := windows v h
  have := h.help_addr; have := h.addr_pp
  have hrel : v "cb" ≤ release v := by unfold release; omega
  have hRfit := fit_app (fit_app (fit_app (fit_app (winD_fit v h x) (winR_fit v h y))
    (addrC_fit v h (aX v a x y))) (ppZ_fit v h)) (recsAfterAB_fit v h)
  have hframe := addback_framed v h c (s1X v aenv a x y r0 r1) (s1X_lt v aenv a x y r0 r1)
    (winD v x ++ winR v y ++ addrC v (aX v a x y) ++ ppZ v ++ recsAfterAB v) hRfit ?_ ?_ ?_
  · refine Triple.conseq ?_ ?_ hframe
    · intro ρ hρ
      refine satCells_of_sub _ _ _ ?_ ?_ ρ hρ
      · exact fit_app (fit_app (fit_app (fit_app (fit_app (fit_app (winD_fit v h x)
          (winR_fit v h y)) (addrC_fit v h _)) (ppZ_fit v h)) (helper_fit v h 0 _))
          (flagC_fit v h)) (recsAfterMx1_fit v h)
      · intro p hp; simp only [List.mem_append, recsAfterMx1, recsAfterAB] at hp ⊢; tauto
    · intro ρ hρ
      refine satCells_of_sub _ _ _ ?_ ?_ ρ hρ
      · exact fit_app (fit_app (flagC_fit v h) (helper_fit v h 0 _)) hRfit
      · intro p hp; simp only [List.mem_append, s2X] at hp ⊢; tauto
  · intro p hp
    simp only [List.mem_append, winD, winR, addrC, ppZ, mem_wordCells, mem_zeroBandCells] at hp
    rcases hp with (((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | hp <;>
      (try dsimp only)
    · left; omega
    · left; omega
    · right; omega
    · right; omega
    · right; have := recsAfterAB_positions v h p hp; unfold fixup release at *; omega
  · intro p hp i hi
    simp only [List.mem_append, winD, winR, addrC, ppZ, mem_wordCells, mem_zeroBandCells] at hp
    rcases hp with (((⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | hp <;>
      (try dsimp only)
    · omega
    · omega
    · omega
    · omega
    · have := recsAfterAB_positions v h p hp; unfold fixup release at *; omega
  · intro p hp
    simp only [List.mem_append, winD, winR, addrC, ppZ, mem_wordCells, mem_zeroBandCells] at hp
    rcases hp with (((⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | hp <;>
      (try dsimp only)
    · unfold fixup release; omega
    · unfold fixup release; omega
    · unfold fixup release; omega
    · unfold fixup release; omega
    · have := recsAfterAB_positions v h p hp; omega

/-- the records above the flag statements' -/
def recsAfterFix (v : String → Nat) : List (Nat × Bool) :=
  recL2 v ++ recCmp v ++ recMx2 v ++ recRelL v ++ recRelH v
theorem recsAfterFix_fit (v : String → Nat) (h : Layout v) :
    ∀ p ∈ recsAfterFix v, p.1 < v "dim" :=
  fit_app (fit_app (fit_app (fit_app (recL2_fit v h) (recCmp_fit v h)) (recMx2_fit v h))
    (recRelL_fit v h)) (recRelH_fit v h)
theorem recsAfterFix_positions (v : String → Nat) (h : Layout v) (p : Nat × Bool)
    (hp : p ∈ recsAfterFix v) : fixup v + 2 ≤ p.1 ∧ p.1 < v "cb" + bandWidth v := by
  have hg := geo v h
  simp only [recsAfterFix, List.mem_append, recL2, recCmp, recMx2, recRelL, recRelH,
    mem_zeroBandCells] at hp
  rcases hp with (((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) |
    ⟨i, hi, rfl⟩ <;> (try dsimp only) <;>
    (try simp only [release, records, fixup, lkRecords, relW, bandWidth] at *) <;>
    constructor <;> omega

theorem step14 (v : String → Nat) (h : Layout v) (x y a s : Nat) :
    Triple (satCells (v "dim") (winD v x ++ winR v y ++ addrC v a ++ ppZ v ++ helper v 0 s ++
        flagC v ++ recsAfterAB v))
      (Com.useq (fix1Cmd v) (.useq (fixPCmd v) (.useq (meas2Cmd v) (fix2Cmd v))))
      (satCells (v "dim") (winD v x ++ winR v y ++ addrC v a ++ ppZ v ++ helper v 0 s ++
        flagC v ++ recsAfterFix v)) := by
  have hg := geo v h
  have hw := windows v h
  have := h.help_addr; have := h.addr_pp
  have hL0 : ∀ p ∈ winD v x ++ winR v y ++ addrC v a ++ ppZ v ++ helper v 0 s ++ recsAfterFix v,
      p.1 < v "dim" :=
    fit_app (fit_app (fit_app (fit_app (fit_app (winD_fit v h x) (winR_fit v h y))
      (addrC_fit v h a)) (ppZ_fit v h)) (helper_fit v h 0 s)) (recsAfterFix_fit v h)
  have hwires : ∀ p ∈ winD v x ++ winR v y ++ addrC v a ++ ppZ v ++ helper v 0 s ++ recsAfterFix v,
      p.1 ≠ flag v ∧ p.1 ≠ fixup v + 1 := by
    intro p hp
    simp only [List.mem_append, winD, winR, addrC, ppZ, mem_wordCells, mem_zeroBandCells,
      helper_split, rail0, rail1, carryZ] at hp
    rcases hp with ((((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) |
      (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)) | hp <;> (try dsimp only)
    · unfold flag fixup release; constructor <;> omega
    · unfold flag fixup release; constructor <;> omega
    · unfold flag fixup release; constructor <;> omega
    · unfold flag fixup release; constructor <;> omega
    · unfold flag fixup release; constructor <;> omega
    · unfold flag fixup release; constructor <;> omega
    · unfold flag fixup release; constructor <;> omega
    · have := recsAfterFix_positions v h p hp; unfold flag fixup release at *; constructor <;> omega
  have core := flag_dance v h _ hL0 (fun p hp ↦ (hwires p hp).1) (fun p hp ↦ (hwires p hp).2)
  refine Triple.conseq ?_ ?_ core
  · intro ρ hρ
    refine satCells_of_sub _ _ _ ?_ ?_ ρ hρ
    · exact fit_app (fit_app (fit_app (fit_app (fit_app (fit_app (winD_fit v h x)
        (winR_fit v h y)) (addrC_fit v h a)) (ppZ_fit v h)) (helper_fit v h 0 s))
        (flagC_fit v h)) (recsAfterAB_fit v h)
    · intro p hp
      simp only [List.mem_cons, List.mem_append, flagC, recsAfterAB, recsAfterFix, recFix2,
        List.mem_singleton] at hp ⊢
      tauto
  · intro ρ hρ
    refine satCells_of_sub _ _ _ ?_ ?_ ρ hρ
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact flagC_fit v h _ (by simp [flagC])
      · exact hL0 p hp
    · intro p hp
      simp only [List.mem_cons, List.mem_append, flagC, List.mem_singleton] at hp ⊢
      tauto

/-- the release records -/
def recsRel (v : String → Nat) : List (Nat × Bool) := recRelL v ++ recRelH v
theorem recsRel_fit (v : String → Nat) (h : Layout v) : ∀ p ∈ recsRel v, p.1 < v "dim" :=
  fit_app (recRelL_fit v h) (recRelH_fit v h)
theorem recsRel_positions (v : String → Nat) (h : Layout v) (p : Nat × Bool)
    (hp : p ∈ recsRel v) : records v + 5 * v "ell" + 5 ≤ p.1 ∧ p.1 < v "cb" + bandWidth v := by
  have hg := geo v h
  simp only [recsRel, List.mem_append, recRelL, recRelH, mem_zeroBandCells] at hp
  rcases hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;> (try dsimp only) <;>
    (try simp only [release, records, fixup, lkRecords, relW, bandWidth] at *) <;>
    constructor <;> omega


/-- the whole command, regrouped into the blocks the rows speak about -/
theorem regroup (v : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat) (ρ : DensityMat (v "dim")) :
    c_eval (command v aenv tb) ρ = c_eval (Com.useq (copyCmd v true)
      (.useq (copyCmd v false) (.useq (lookupCmd v aenv (v "tOff") (v "cb"))
      (.useq (.useq (subCmd v) (mx1Cmd v))
      (.useq (.useq (cxCmd v) (.useq (condAddCmd v) (.useq (hCmd v) (.useq (meas1Cmd v)
        (fix1Cmd v)))))
      (.useq (.useq (fix1Cmd v) (.useq (fixPCmd v) (.useq (meas2Cmd v) (fix2Cmd v))))
      (.useq (condCmd v aenv) (.useq (ppLCmd v) (.useq (ppHCmd v) (.useq (phaseACmd v tb)
      (.useq (phaseBCmd v tb) (.useq (relLCmd v) (.useq (relHCmd v)
      (.useq (copyCmd v false) (copyCmd v true))))))))))))))) ρ := by
  simp only [command, c_eval_useq]


/-! ## §6 THE ROW: EVERY BRANCH, THE PARSED WRITERS, THE BLOCK -/


/-! the parsed writers -/

def addrBand : Band :=
  .range .q (.var "addrBase") ((SExpr.var "addrBase").add ((SExpr.lit 2).mul (.var "w3")))
def ppBand : Band :=
  .range .q (.var "ppBase") ((SExpr.var "ppBase").add ((SExpr.lit 2).pow ((SExpr.lit 2).mul
    (.var "w3"))))
def carryBand : Band :=
  .strided .q ((SExpr.var "helpBase").add (.lit 2)) (((SExpr.var "helpBase").add
    ((SExpr.lit 3).mul ((SExpr.var "ell").add (.lit 1)))).add (.lit 2)) (.lit 3)
def flagBand : Band :=
  .one .q (((SExpr.var "helpBase").add ((SExpr.lit 3).mul ((SExpr.var "ell").add (.lit 1)))).add
    (.lit 2))
def recBand : Band := .range .q (.var "cb") cbWidthE

/-- the basis-cleanup input writer (the step's assumes before its coherent restatement) -/
def rowInput : Writer :=
  ((((Writer.ketE (.var "addr") addrBand).tensor (.ketConst false ppBand)).tensor
    (.ketConst false carryBand)).tensor (.ketConst false flagBand)).tensor (.ketConst false recBand)
/-- the basis-cleanup output writer, still the halves' and round's `ensures` -/
def rowOutput : Writer :=
  (((Writer.ketE (.var "addr") addrBand).tensor (.ketConst false ppBand)).tensor
    (.ketConst false flagBand)).tensor (.ketConst false carryBand)


section writers
variable (f : Nat) (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
include hv

theorem addr_cells : writerCells gDefs f c (.ketE (.var "addr") addrBand) = addrC v (v "addr") := by
  have vv (s : String) := valN_var gDefs f c s (v s) (hv s)
  have lit (n : Nat) := valN_lit gDefs f c n
  unfold addrBand addrC
  rw [HoareLoop1Contract.range_word f c _ _ _ (v "addr") (v "addrBase")
    (v "addrBase" + 2 * v "w3") (vv "addr") (vv "addrBase")
    (valN_add _ _ _ _ _ _ _ (vv "addrBase") (valN_mul _ _ _ _ _ _ _ (lit 2) (vv "w3"))),
    Nat.add_sub_cancel_left]

theorem pp_cells : writerCells gDefs f c (.ketConst false ppBand) = ppZ v := by
  have vv (s : String) := valN_var gDefs f c s (v s) (hv s)
  have lit (n : Nat) := valN_lit gDefs f c n
  unfold ppBand ppZ
  rw [HoareLoop1Contract.range_zero f c _ _ (v "ppBase") (v "ppBase" + 2 ^ (2 * v "w3"))
    (vv "ppBase") (valN_add _ _ _ _ _ _ _ (vv "ppBase") (valN_pow _ _ _ _ _ 2 (2 * v "w3") (lit 2)
      (valN_mul _ _ _ _ _ _ _ (lit 2) (vv "w3")))), Nat.add_sub_cancel_left]

theorem carry_wires :
    Band.wires gDefs f c carryBand = strideWires (v "helpBase" + 2) 3 (v "ell" + 1) := by
  have vv (s : String) := valN_var gDefs f c s (v s) (hv s)
  have lit (n : Nat) := valN_lit gDefs f c n
  have hhi : SExpr.evalF gDefs f c (((SExpr.var "helpBase").add
      ((SExpr.lit 3).mul ((SExpr.var "ell").add (.lit 1)))).add (.lit 2)) =
      ((v "helpBase" + 2 + 3 * (v "ell" + 1) : Nat) : ℂ) := by
    rw [valN_add _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (vv "helpBase")
      (valN_mul _ _ _ _ _ _ _ (lit 3) (valN_add _ _ _ _ _ _ _ (vv "ell") (lit 1)))) (lit 2)]
    push_cast; ring
  rw [carryBand, wires_strided_q _ _ _ _ _ _ (v "helpBase" + 2) (v "helpBase" + 2 +
    3 * (v "ell" + 1)) 3 (valN_add _ _ _ _ _ _ _ (vv "helpBase") (lit 2)) hhi (lit 3) (by decide),
    Nat.add_sub_cancel_left, stride_cells _ _ (by decide)]

theorem carry_cells : writerCells gDefs f c (.ketConst false carryBand) = carryZ v := by
  rw [cellsEq_ketConst_stride _ _ _ _ _ _ _ _ (carry_wires f c v hv)]
  simp only [carryZ, wordCells, Nat.zero_testBit]

theorem flag_cells : writerCells gDefs f c (.ketConst false flagBand) = flagC v := by
  have vv (s : String) := valN_var gDefs f c s (v s) (hv s)
  have lit (n : Nat) := valN_lit gDefs f c n
  rw [writerCells, flagBand, wires_one_q gDefs f c _ (flag v)
    (by unfold flag; exact valN_add _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (vv "helpBase")
      (valN_mul _ _ _ _ _ _ _ (lit 3) (valN_add _ _ _ _ _ _ _ (vv "ell") (lit 1)))) (lit 2))]
  simp [flagC, List.zipIdx]

theorem rec_cells : writerCells gDefs f c (.ketConst false recBand) = band v := by
  have vv (s : String) := valN_var gDefs f c s (v s) (hv s)
  unfold recBand band
  rw [HoareLoop1Contract.range_zero f c _ _ (v "cb") (v "cb" + bandWidth v) (vv "cb")
    (cb_width_value f c v hv), Nat.add_sub_cancel_left]

theorem input_cells : writerCells gDefs f c rowInput =
    addrC v (v "addr") ++ ppZ v ++ carryZ v ++ flagC v ++ band v := by
  simp only [rowInput, writerCells_tensor, addr_cells f c v hv, pp_cells f c v hv,
    carry_cells f c v hv, flag_cells f c v hv, rec_cells f c v hv]

theorem output_cells : writerCells gDefs f c rowOutput =
    addrC v (v "addr") ++ ppZ v ++ flagC v ++ carryZ v := by
  simp only [rowOutput, writerCells_tensor, addr_cells f c v hv, pp_cells f c v hv,
    carry_cells f c v hv, flag_cells f c v hv]

end writers


def withAddr (v : String → Nat) (a : Nat) : String → Nat
  | "addr" => a
  | s => v s

theorem addr_values (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (a : Nat) :
    ∀ s, (c.withVar "addr" (a : ℂ)).lookupVar s = (withAddr v a s : ℂ) := by
  intro s
  by_cases hs : s = "addr"
  · subst s; simp [Ctx.withVar, Ctx.lookupVar, withAddr]
  · simpa [Ctx.withVar, Ctx.lookupVar, withAddr, hs, Ne.symm hs] using hv s


#verify_clean layout_of_requires
#verify_clean copy_cells
#verify_clean addback_cells
#verify_clean flag_dance
#verify_clean cmp_cells
#verify_clean mx_cells
#verify_clean input_cells
#verify_clean output_cells

def powerValues (v : String → Nat) (ab pb cb : Nat) (n : String) : Nat :=
  if n = "dim" then v "dim" else if n = "k" then v "w3" else
  if n = "addrBase" then ab else if n = "ppBase" then pb else if n = "cb" then cb else 0

def powerContext (v : String → Nat) (ab pb cb : Nat) : Ctx :=
  { vars := [("dim", (v "dim" : ℂ)), ("k", (v "w3" : ℂ)),
    ("addrBase", (ab : ℂ)), ("ppBase", (pb : ℂ)), ("cb", (cb : ℂ))] }

theorem powerContext_values (v : String → Nat) (ab pb cb : Nat) :
    ∀ n, (powerContext v ab pb cb).lookupVar n = (powerValues v ab pb cb n : ℂ) := by
  intro n
  by_cases hd : n = "dim"
  · subst n; simp [powerContext, powerValues, Ctx.lookupVar]
  by_cases hk : n = "k"
  · subst n; simp [powerContext, powerValues, Ctx.lookupVar]
  by_cases hab : n = "addrBase"
  · subst n; simp [powerContext, powerValues, Ctx.lookupVar]
  by_cases hpb : n = "ppBase"
  · subst n; simp [powerContext, powerValues, Ctx.lookupVar]
  by_cases hcb : n = "cb"
  · subst n; simp [powerContext, powerValues, Ctx.lookupVar]
  simp [powerContext, powerValues, Ctx.lookupVar, hd, hk, hab, hpb, hcb,
    Ne.symm hd, Ne.symm hk, Ne.symm hab, Ne.symm hpb, Ne.symm hcb]

#verify_clean powerContext_values

/-- Both reverse-step product calls consume their parsed source assertions. -/
theorem products_family (v : String → Nat) (h : Layout v)
    {I : Type} (S : Finset I) (a : I → ℂ) (f : I → Nat → Bool)
    (hz : ∀ i ∈ S, ∀ j < 2 ^ (2 * v "w3"), f i (v "ppBase" + j) = false) :
    c_eval (.useq (ppLCmd v) (ppHCmd v)) (superOf (v "dim") S a f) =
      superOf (v "dim") S a (fun i ↦ LookupPP.ppAct (v "w3")
        (v "addrBase" + v "w3") (v "ppBase" + 2 ^ v "w3")
          (LookupPP.ppAct (v "w3") (v "addrBase") (v "ppBase") (f i))) := by
  have hg := geo v h
  have ha := h.addr_pp
  have hd := h.pp_dim
  have one (ab pb : Nat) (hs : ab + v "w3" ≤ pb)
      (hf : pb + 2 ^ v "w3" ≤ v "dim") (g : I → Nat → Bool)
      (hp : ∀ i ∈ S, ∀ j < 2 ^ v "w3", g i (pb + j) = false) :
      c_eval (GidneyEkera2021.HoarePowerProductCoh.command (v "dim") ab pb (v "w3"))
        (superOf (v "dim") S a g) =
        superOf (v "dim") S a (fun i ↦ LookupPP.ppAct (v "w3") ab pb (g i)) := by
    let pv := powerValues v ab pb 0
    let pc := powerContext v ab pb 0
    have hv := powerContext_values v ab pb 0
    exact HoareProductActionConsume.compute_on_action 0 pc pv hv h.w_pos hs hf S a g hp
      _ (HoareLeafContracts.powerProduct_block 0 pc pv hv)
  rw [c_eval_useq, show c_eval (ppLCmd v) (superOf (v "dim") S a f) = _ from
    one (v "addrBase") (v "ppBase") (by omega) (by omega) f
      (fun i hi j hj ↦ hz i hi j (by omega))]
  apply one (v "addrBase" + v "w3") (v "ppBase" + 2 ^ v "w3")
    (by omega) (by omega)
  intro i hi j hj
  rw [GidneyEkera2021.SemanticProof.ppAct_off _ _ _ h.w_pos (by omega) _ _
    (by rintro ⟨k, hk, he⟩; omega)]
  simpa only [Nat.add_assoc] using hz i hi (2 ^ v "w3" + j) (by omega)

#verify_clean products_family

/-! The reverse vent uses the same parsed masked-phase row as the fourth loop. -/

def phaseValues (v : String → Nat) (base b : Nat) : String → Nat
  | "dim" => v "dim"
  | "kL" => v "w3"
  | "kH" => v "w3"
  | "ppLow" => v "ppBase"
  | "ppHigh" => v "ppBase" + 2 ^ v "w3"
  | "tOff" => base + b * 2 ^ v "w3"
  | _ => 0

noncomputable def phaseContext (c : Ctx) (v : String → Nat) (base b : Nat) : Ctx :=
  { c with vars := [("dim", (v "dim" : ℂ)), ("kL", (v "w3" : ℂ)), ("kH", (v "w3" : ℂ)),
      ("ppLow", (v "ppBase" : ℂ)), ("ppHigh", (v "ppBase" + 2 ^ v "w3" : Nat)),
      ("tOff", (base + b * 2 ^ v "w3" : Nat))] ++ c.vars }

theorem phaseContext_values (c : Ctx) (v : String → Nat) (base b : Nat) :
    GidneyEkera2021.HoareMaskedPhaseFlips.Values (phaseContext c v base b)
      (phaseValues v base b) := by
  intro n hn
  simp only [GidneyEkera2021.HoareMaskedPhaseFlips.names, List.mem_cons,
    List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [phaseContext, phaseValues, Ctx.lookupVar]

theorem phase_requires (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
    (base b : Nat) :
    SProp'.holds TransplantedLeafSpecs.Row.gDefsHere (F + 1) (phaseContext c v base b)
      TransplantedLeafSpecs.g25MaskedPhaseFlipsReq.requires := by
  have hv := phaseContext_values c v base b
  have va (n : String) (hn : n ∈ GidneyEkera2021.HoareMaskedPhaseFlips.names) :=
    valN_var TransplantedLeafSpecs.Row.gDefsHere (F + 1) (phaseContext c v base b) n
      (phaseValues v base b n) (hv n hn)
  have vl := valN_pow TransplantedLeafSpecs.Row.gDefsHere (F + 1) (phaseContext c v base b)
    (.lit 2) (.var "kL") 2 (v "w3") (valN_lit _ _ _ _)
    (va _ (by simp [GidneyEkera2021.HoareMaskedPhaseFlips.names]))
  have vh := valN_pow TransplantedLeafSpecs.Row.gDefsHere (F + 1) (phaseContext c v base b)
    (.lit 2) (.var "kH") 2 (v "w3") (valN_lit _ _ _ _)
    (va _ (by simp [GidneyEkera2021.HoareMaskedPhaseFlips.names]))
  have hg := geo v h
  have hd := h.pp_dim
  change _ ∧ _ ∧ _ ∧ _
  refine ⟨holds_lt _ _ _ _ _ 0 (v "w3") (valN_lit _ _ _ _)
    (va _ (by simp [GidneyEkera2021.HoareMaskedPhaseFlips.names])) h.w_pos,
    holds_lt _ _ _ _ _ 0 (v "w3") (valN_lit _ _ _ _)
      (va _ (by simp [GidneyEkera2021.HoareMaskedPhaseFlips.names])) h.w_pos, ?_, ?_⟩
  · exact holds_le _ _ _ _ _ (v "ppBase" + 2 ^ v "w3") (v "ppBase" + 2 ^ v "w3")
      (valN_add _ _ _ _ _ _ _
        (va _ (by simp [GidneyEkera2021.HoareMaskedPhaseFlips.names])) vl)
      (va _ (by simp [GidneyEkera2021.HoareMaskedPhaseFlips.names])) le_rfl
  · exact holds_le _ _ _ _ _ (v "ppBase" + 2 ^ v "w3" + 2 ^ v "w3") (v "dim")
      (valN_add _ _ _ _ _ _ _
        (va _ (by simp [GidneyEkera2021.HoareMaskedPhaseFlips.names])) vh)
      (va _ (by simp [GidneyEkera2021.HoareMaskedPhaseFlips.names])) (by omega)

noncomputable def ventSign (v : String → Nat) (tb : Nat → Nat) (base b : Nat)
    (f : Nat → Bool) : ℂ :=
  (-1 : ℂ) ^ GidneyEkera2021.HoareUnlookPhaseupCoh.phaseExponent
    (fun lo hi ↦ (tb (base + b * 2 ^ v "w3" + lo)).testBit hi)
    (v "ppBase") (v "ppBase" + 2 ^ v "w3") (2 ^ v "w3") (2 ^ v "w3") f

/-- Every iteration consumes the actual callee pre/postcondition at its source arguments. -/
theorem vent_family (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v) (tb : Nat → Nat)
    (ht : ∀ j, c.lookupArr "Tbar" j = (tb j : ℂ))
    (rec base : Nat) (hr : rec + (v "ell" + 1) ≤ v "dim")
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (lab : ι → Nat → Bool) (record : Nat → Bool)
    (hrec : ∀ x ∈ S, ∀ b < v "ell" + 1, lab x (rec + b) = record b) :
    c_eval (phaseCom v tb rec base) (superOf (v "dim") S α lab) =
      superOf (v "dim") S (fun x ↦ α x * ∏ b ∈ Finset.range (v "ell" + 1),
        if record b then ventSign v tb base b (lab x) else 1) lab := by
  apply range_phase_family
  intro b hb β
  rw [phaseCell,
    HoareLoop4StepChannel.cif_deterministic (v "dim") S β lab (rec + b) (by omega)
      _ _ (record b) (fun x hx ↦ hrec x hx b hb)]
  cases he : record b with
  | false => simp [c_eval_skip]
  | true =>
    simp only [if_true]
    have step := HoareMaskedPhaseConsume.row_on_superposition F (phaseContext c v base b)
      (phaseValues v base b) (phaseContext_values c v base b) tb ht
      (phase_requires F c v h base b) S β lab _
      (HoareMaskedPhaseConsume.source_row F (phaseContext c v base b)
        (phaseValues v base b) (phaseContext_values c v base b) tb ht)
    simpa only [HoareMaskedPhaseConsume.sign_value] using step

#verify_clean phaseContext_values
#verify_clean phase_requires
#verify_clean vent_family

/-- The composed labels specified by the two source product calls. -/
noncomputable def productsLabel (v : String → Nat) (f : Nat → Bool) : Nat → Bool :=
  LookupPP.ppAct (v "w3") (v "addrBase" + v "w3") (v "ppBase" + 2 ^ v "w3")
    (LookupPP.ppAct (v "w3") (v "addrBase") (v "ppBase") f)

/-- The product pre/postconditions leave the later record bits available to the vents. -/
theorem productsLabel_record (v : String → Nat) (h : Layout v) (f : Nat → Bool)
    (q : Nat) (hq : v "ppBase" + 2 ^ (2 * v "w3") ≤ q) :
    productsLabel v f q = f q := by
  have hg := geo v h
  have ha := h.addr_pp
  unfold productsLabel
  rw [GidneyEkera2021.SemanticProof.ppAct_off _ _ _ h.w_pos (by omega) _ _
    (by rintro ⟨k, hk, he⟩; omega)]
  exact GidneyEkera2021.SemanticProof.ppAct_off _ _ _ h.w_pos (by omega) _ _
    (by rintro ⟨k, hk, he⟩; omega)

/-- Chain both product calls and both record-conditioned vent loops through source assertions. -/
theorem products_vents_family (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
    (tb : Nat → Nat) (ht : ∀ j, c.lookupArr "Tbar" j = (tb j : ℂ))
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (lab : ι → Nat → Bool)
    (hz : ∀ x ∈ S, ∀ j < 2 ^ (2 * v "w3"), lab x (v "ppBase" + j) = false)
    (first second : Nat → Bool)
    (hfirst : ∀ x ∈ S, ∀ b < v "ell" + 1,
      lab x (release v + v "ell" + b) = first b)
    (hsecond : ∀ x ∈ S, ∀ b < v "ell" + 1,
      lab x (records v + 4 * v "ell" + 4 + b) = second b) :
    c_eval (.useq (.useq (ppLCmd v) (ppHCmd v))
        (.useq (phaseACmd v tb) (phaseBCmd v tb))) (superOf (v "dim") S α lab) =
      superOf (v "dim") S (fun x ↦
        (α x * ∏ b ∈ Finset.range (v "ell" + 1),
          if first b then ventSign v tb (v "tOff" * 4096) b (productsLabel v (lab x)) else 1) *
        ∏ b ∈ Finset.range (v "ell" + 1), if second b then
          ventSign v tb ((v "tOff" + 2 ^ (2 * v "w3")) * 4096) b
            (productsLabel v (lab x)) else 1) (fun x ↦ productsLabel v (lab x)) := by
  have hg := geo v h
  have hband := hg.2.2.2.1
  unfold bandWidth at hband
  have hA : release v + v "ell" + (v "ell" + 1) ≤ v "dim" := by
    unfold release
    omega
  have hB : records v + 4 * v "ell" + 4 + (v "ell" + 1) ≤ v "dim" := by
    unfold records
    omega
  have hArec (x : ι) (hx : x ∈ S) (b : Nat) (hb : b < v "ell" + 1) :
      productsLabel v (lab x) (release v + v "ell" + b) = first b := by
    rw [productsLabel_record v h _ _ (by unfold release; omega)]
    exact hfirst x hx b hb
  have hBrec (x : ι) (hx : x ∈ S) (b : Nat) (hb : b < v "ell" + 1) :
      productsLabel v (lab x) (records v + 4 * v "ell" + 4 + b) = second b := by
    rw [productsLabel_record v h _ _ (by unfold records; omega)]
    exact hsecond x hx b hb
  rw [c_eval_useq, products_family v h S α lab hz, c_eval_useq]
  change c_eval (phaseCom v tb (records v + 4 * v "ell" + 4) _)
    (c_eval (phaseCom v tb (release v + v "ell") _)
      (superOf (v "dim") S α (fun x ↦ productsLabel v (lab x)))) = _
  rw [vent_family F c v h tb ht _ (v "tOff" * 4096) hA S α _ first hArec]
  exact vent_family F c v h tb ht _ _ hB S _ _ second hBrec

#verify_clean productsLabel_record
#verify_clean products_vents_family

open HoareProductFamilyConsume (above)
open HoareProductSuperpositionConsume (canonical)
open GidneyEkera2021.SemanticProof (ppUpto)

/-- The two actual reverse releases compose using their parsed pre/postconditions. -/
theorem releases_family (v : String → Nat) (h : Layout v)
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (lab : ι → Nat → Bool)
    (hlo : ∀ x ∈ S, ∀ j < 2 ^ v "w3", lab x (v "ppBase" + j) =
      ppUpto (bitWord (fun t ↦ lab x (v "addrBase" + t)) (v "w3")) j (v "w3"))
    (hhi : ∀ x ∈ S, ∀ j < 2 ^ v "w3",
      LookupPP.relAct (v "w3") (v "addrBase") (v "ppBase") (lab x)
        (v "ppBase" + 2 ^ v "w3" + j) =
      ppUpto (bitWord (fun t ↦ LookupPP.relAct (v "w3") (v "addrBase")
        (v "ppBase") (lab x) (v "addrBase" + v "w3" + t)) (v "w3")) j (v "w3"))
    (hz : ∀ x ∈ S, ∀ q, records v + 5 * v "ell" + 5 ≤ q →
      q < records v + 5 * v "ell" + 5 + relW v + relW v → lab x q = false) :
    forgetRest (v "dim") ((above (v "dim") (records v + 5 * v "ell" + 5)).filter
      (fun q ↦ decide (q < records v + 5 * v "ell" + 5 + relW v + relW v)))
      (c_eval (.useq (relLCmd v) (relHCmd v)) (superOf (v "dim") S α lab)) =
      forgetRest (v "dim") ((above (v "dim") (records v + 5 * v "ell" + 5)).filter
        (fun q ↦ decide (q < records v + 5 * v "ell" + 5 + relW v + relW v)))
        (superOf (v "dim") S α (fun x ↦ LookupPP.relAct (v "w3")
          (v "addrBase" + v "w3") (v "ppBase" + 2 ^ v "w3")
            (LookupPP.relAct (v "w3") (v "addrBase") (v "ppBase") (lab x)))) := by
  let base := records v + 5 * v "ell" + 5
  let lo := powerValues v (v "addrBase") (v "ppBase") base
  let hi := powerValues v (v "addrBase" + v "w3") (v "ppBase" + 2 ^ v "w3")
    (base + relW v)
  let lc := powerContext v (v "addrBase") (v "ppBase") base
  let hc := powerContext v (v "addrBase" + v "w3") (v "ppBase" + 2 ^ v "w3")
    (base + relW v)
  have lv := powerContext_values v (v "addrBase") (v "ppBase") base
  have hv := powerContext_values v (v "addrBase" + v "w3") (v "ppBase" + 2 ^ v "w3")
    (base + relW v)
  have hg := geo v h
  have ha := h.addr_pp
  have hb := hg.2.2.2.1
  unfold bandWidth at hb
  have lowSep : lo "addrBase" + lo "k" ≤ lo "ppBase" := by
    change v "addrBase" + v "w3" ≤ v "ppBase"; omega
  have lowCb : lo "ppBase" + 2 ^ lo "k" ≤ lo "cb" := by
    change v "ppBase" + 2 ^ v "w3" ≤ records v + 5 * v "ell" + 5
    unfold records; omega
  have lowFit : lo "cb" + (2 ^ lo "k" - lo "k" - 1) ≤ lo "dim" := by
    change records v + 5 * v "ell" + 5 + relW v ≤ v "dim"
    unfold records relW; omega
  have first := HoareProductActionConsume.release_on_action 0 lc lo lv lowSep lowCb lowFit
    S α lab hlo (fun x hx q hq hd ↦ hz x hx q hq (by
      change q < base + relW v at hd
      change q < base + relW v + relW v; omega)) _
    (HoarePowerProductRelease.block 0 lc lo lv)
  have highSep : hi "addrBase" + hi "k" ≤ hi "ppBase" := by
    change v "addrBase" + v "w3" + v "w3" ≤ v "ppBase" + 2 ^ v "w3"; omega
  have highCut : hi "ppBase" + 2 ^ hi "k" ≤ base := by
    change v "ppBase" + 2 ^ v "w3" + 2 ^ v "w3" ≤ records v + 5 * v "ell" + 5
    unfold records; omega
  have highFit : HoareProductReleaseConsume.endRecord hi ≤ hi "dim" := by
    change records v + 5 * v "ell" + 5 + relW v + relW v ≤ v "dim"
    unfold records relW; omega
  have zeroHigh (x : ι) (hx : x ∈ S) (q : Nat) (hq : base ≤ q)
      (hd : q < HoareProductReleaseConsume.endRecord hi) :
      LookupPP.relAct (v "w3") (v "addrBase") (v "ppBase") (lab x) q = false := by
    rw [GidneyEkera2021.SemanticProof.relAct_off (v "w3") (v "addrBase") (v "ppBase")
      lowSep (lab x) q (by
      rintro ⟨j, hj, he⟩; change v "ppBase" + 2 ^ v "w3" ≤ base at lowCb; omega)]
    exact hz x hx q hq hd
  rw [c_eval_useq, relH_eq v h]
  exact HoareProductActionConsume.release_on_marginal 0 hc hi hv highSep base highCut
    (Nat.le_add_right _ _) highFit S α
    (fun x ↦ LookupPP.relAct (v "w3") (v "addrBase") (v "ppBase") (lab x))
    hhi zeroHigh (c_eval (relLCmd v) (superOf (v "dim") S α lab)) first _
    (HoarePowerProductRelease.block 0 hc hi hv)

#verify_clean releases_family

open LookupPP (ppAct ppAct_bands relAct)
open GidneyEkera2021.SemanticProof (ppAct_off relAct_off relAct_clears_pp_at_every_k ppUpto)

/-- The two product postconditions supply both release product-word preconditions. -/
theorem products_release_inputs (v : String → Nat) (h : Layout v) (f : Nat → Bool)
    (hz : ∀ j < 2 ^ (2 * v "w3"), f (v "ppBase" + j) = false) :
    (∀ j < 2 ^ v "w3", productsLabel v f (v "ppBase" + j) =
      ppUpto (bitWord (fun t ↦ productsLabel v f (v "addrBase" + t)) (v "w3"))
        j (v "w3")) ∧
    (∀ j < 2 ^ v "w3", relAct (v "w3") (v "addrBase") (v "ppBase") (productsLabel v f)
        (v "ppBase" + 2 ^ v "w3" + j) =
      ppUpto (bitWord (fun t ↦ relAct (v "w3") (v "addrBase") (v "ppBase")
        (productsLabel v f) (v "addrBase" + v "w3" + t)) (v "w3")) j (v "w3")) := by
  have hg := geo v h
  have ha := h.addr_pp
  have hsL : v "addrBase" + v "w3" ≤ v "ppBase" := by omega
  have hsH : v "addrBase" + v "w3" + v "w3" ≤ v "ppBase" + 2 ^ v "w3" := by omega
  have lo : ∀ j < 2 ^ v "w3", f (v "ppBase" + j) = false :=
    fun j hj ↦ hz j (by omega)
  have addrL (t : Nat) (ht : t < v "w3") :
      f (v "addrBase" + t) =
        (bitWord (fun t ↦ productsLabel v f (v "addrBase" + t)) (v "w3")).testBit t := by
    rw [testBit_bitWord _ _ _ ht]
    unfold productsLabel
    rw [ppAct_off (v "w3") (v "addrBase" + v "w3") (v "ppBase" + 2 ^ v "w3")
      h.w_pos hsH _ _ (by rintro ⟨j, hj, he⟩; omega),
      ppAct_off (v "w3") (v "addrBase") (v "ppBase") h.w_pos hsL _ _
        (by rintro ⟨j, hj, he⟩; omega)]
  have hi : ∀ j < 2 ^ v "w3",
      ppAct (v "w3") (v "addrBase") (v "ppBase") f
        (v "ppBase" + 2 ^ v "w3" + j) = false := by
    intro j hj
    rw [ppAct_off (v "w3") (v "addrBase") (v "ppBase") h.w_pos hsL _ _
      (by rintro ⟨t, ht, he⟩; omega)]
    simpa only [Nat.add_assoc] using hz (2 ^ v "w3" + j) (by omega)
  have addrH (t : Nat) (ht : t < v "w3") :
      ppAct (v "w3") (v "addrBase") (v "ppBase") f (v "addrBase" + v "w3" + t) =
        (bitWord (fun t ↦ relAct (v "w3") (v "addrBase") (v "ppBase")
          (productsLabel v f) (v "addrBase" + v "w3" + t)) (v "w3")).testBit t := by
    rw [testBit_bitWord _ _ _ ht,
      relAct_off (v "w3") (v "addrBase") (v "ppBase") hsL _ _
        (by rintro ⟨j, hj, he⟩; omega)]
    unfold productsLabel
    rw [ppAct_off (v "w3") (v "addrBase" + v "w3") (v "ppBase" + 2 ^ v "w3")
      h.w_pos hsH _ _ (by rintro ⟨j, hj, he⟩; omega)]
  constructor
  · intro j hj
    unfold productsLabel
    rw [ppAct_off (v "w3") (v "addrBase" + v "w3") (v "ppBase" + 2 ^ v "w3")
      h.w_pos hsH _ (v "ppBase" + j) (by rintro ⟨t, ht, he⟩; omega)]
    exact (ppAct_bands _ _ _ _ h.w_pos hsL f lo addrL).1 j hj
  · intro j hj
    rw [relAct_off (v "w3") (v "addrBase") (v "ppBase") hsL _ _
      (by rintro ⟨t, ht, he⟩; omega)]
    exact (ppAct_bands _ _ _ _ h.w_pos hsH _ hi addrH).1 j hj

/-- The postconditions of both releases restore the original data labels. -/
theorem products_release_cancel (v : String → Nat) (h : Layout v) (f : Nat → Bool)
    (hz : ∀ j < 2 ^ (2 * v "w3"), f (v "ppBase" + j) = false) :
    relAct (v "w3") (v "addrBase" + v "w3") (v "ppBase" + 2 ^ v "w3")
      (relAct (v "w3") (v "addrBase") (v "ppBase") (productsLabel v f)) = f := by
  have hg := geo v h
  have ha := h.addr_pp
  have hsL : v "addrBase" + v "w3" ≤ v "ppBase" := by omega
  have hsH : v "addrBase" + v "w3" + v "w3" ≤ v "ppBase" + 2 ^ v "w3" := by omega
  obtain ⟨low, high⟩ := products_release_inputs v h f hz
  funext q
  by_cases hl : ∃ j < 2 ^ v "w3", q = v "ppBase" + j
  · obtain ⟨j, hj, rfl⟩ := hl
    rw [relAct_off (v "w3") (v "addrBase" + v "w3") (v "ppBase" + 2 ^ v "w3")
      hsH _ _ (by rintro ⟨t, ht, he⟩; omega)]
    rw [relAct_clears_pp_at_every_k _ _ _ _ j hsL _ hj low
      (fun t ht ↦ (testBit_bitWord (fun s ↦ productsLabel v f (v "addrBase" + s))
        (v "w3") t ht).symm), hz j (by omega)]
  · by_cases hh : ∃ j < 2 ^ v "w3", q = v "ppBase" + 2 ^ v "w3" + j
    · obtain ⟨j, hj, rfl⟩ := hh
      rw [relAct_clears_pp_at_every_k _ _ _ _ j hsH _ hj high
        (fun t ht ↦ (testBit_bitWord (fun s ↦ relAct (v "w3") (v "addrBase")
          (v "ppBase") (productsLabel v f) (v "addrBase" + v "w3" + s))
          (v "w3") t ht).symm)]
      simpa only [Nat.add_assoc] using (hz (2 ^ v "w3" + j) (by omega)).symm
    · rw [relAct_off (v "w3") (v "addrBase" + v "w3") (v "ppBase" + 2 ^ v "w3")
        hsH _ _ hh, relAct_off (v "w3") (v "addrBase") (v "ppBase") hsL _ _ hl]
      unfold productsLabel
      rw [ppAct_off (v "w3") (v "addrBase" + v "w3") (v "ppBase" + 2 ^ v "w3")
        h.w_pos hsH _ _ hh, ppAct_off (v "w3") (v "addrBase") (v "ppBase") h.w_pos hsL _ _ hl]

#verify_clean products_release_inputs
#verify_clean products_release_cancel

/-- Both release preconditions follow from the preceding product postconditions. -/
theorem releases_products_family (v : String → Nat) (h : Layout v)
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (lab : ι → Nat → Bool)
    (hpp : ∀ x ∈ S, ∀ j < 2 ^ (2 * v "w3"), lab x (v "ppBase" + j) = false)
    (hz : ∀ x ∈ S, ∀ q, records v + 5 * v "ell" + 5 ≤ q →
      q < records v + 5 * v "ell" + 5 + relW v + relW v → lab x q = false) :
    forgetRest (v "dim") ((above (v "dim") (records v + 5 * v "ell" + 5)).filter
      (fun q ↦ decide (q < records v + 5 * v "ell" + 5 + relW v + relW v)))
      (c_eval (.useq (relLCmd v) (relHCmd v))
        (superOf (v "dim") S α (fun x ↦ productsLabel v (lab x)))) =
      forgetRest (v "dim") ((above (v "dim") (records v + 5 * v "ell" + 5)).filter
        (fun q ↦ decide (q < records v + 5 * v "ell" + 5 + relW v + relW v)))
        (superOf (v "dim") S α lab) := by
  have hg := geo v h
  have fresh (x : ι) (hx : x ∈ S) (q : Nat) (hq : records v + 5 * v "ell" + 5 ≤ q)
      (hd : q < records v + 5 * v "ell" + 5 + relW v + relW v) :
      productsLabel v (lab x) q = false := by
    rw [productsLabel_record v h _ _ (by unfold records at hq; omega)]
    exact hz x hx q hq hd
  refine (releases_family v h S α (fun x ↦ productsLabel v (lab x))
    (fun x hx ↦ (products_release_inputs v h (lab x) (hpp x hx)).1)
    (fun x hx ↦ (products_release_inputs v h (lab x) (hpp x hx)).2) fresh).trans ?_
  apply congrArg _
  exact HoareCascadeConsume.superOf_congr_on _ _ _ _ _
    (fun x hx q _ ↦ congrFun (products_release_cancel v h (lab x) (hpp x hx)) q)

/-- Compose the two products, two phase loops, and two releases through their source rows. -/
theorem products_vents_releases_family (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
    (tb : Nat → Nat) (ht : ∀ j, c.lookupArr "Tbar" j = (tb j : ℂ))
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (lab : ι → Nat → Bool)
    (hpp : ∀ x ∈ S, ∀ j < 2 ^ (2 * v "w3"), lab x (v "ppBase" + j) = false)
    (hz : ∀ x ∈ S, ∀ q, records v + 5 * v "ell" + 5 ≤ q →
      q < records v + 5 * v "ell" + 5 + relW v + relW v → lab x q = false)
    (first second : Nat → Bool)
    (hfirst : ∀ x ∈ S, ∀ b < v "ell" + 1,
      lab x (release v + v "ell" + b) = first b)
    (hsecond : ∀ x ∈ S, ∀ b < v "ell" + 1,
      lab x (records v + 4 * v "ell" + 4 + b) = second b) :
    forgetRest (v "dim") ((above (v "dim") (records v + 5 * v "ell" + 5)).filter
      (fun q ↦ decide (q < records v + 5 * v "ell" + 5 + relW v + relW v)))
      (c_eval (.useq (.useq (.useq (ppLCmd v) (ppHCmd v))
          (.useq (phaseACmd v tb) (phaseBCmd v tb))) (.useq (relLCmd v) (relHCmd v)))
        (superOf (v "dim") S α lab)) =
      forgetRest (v "dim") ((above (v "dim") (records v + 5 * v "ell" + 5)).filter
        (fun q ↦ decide (q < records v + 5 * v "ell" + 5 + relW v + relW v)))
        (superOf (v "dim") S (fun x ↦
          (α x * ∏ b ∈ Finset.range (v "ell" + 1),
            if first b then ventSign v tb (v "tOff" * 4096) b (productsLabel v (lab x)) else 1) *
          ∏ b ∈ Finset.range (v "ell" + 1), if second b then
            ventSign v tb ((v "tOff" + 2 ^ (2 * v "w3")) * 4096) b
              (productsLabel v (lab x)) else 1) lab) := by
  rw [c_eval_useq, products_vents_family F c v h tb ht S α lab hpp first second hfirst hsecond]
  exact releases_products_family v h S _ lab hpp hz

#verify_clean releases_products_family
#verify_clean products_vents_releases_family

section

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

open scoped BigOperators
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open HoareUnloop3StepLowering
open HoareModAddBackChain (wrap result)
open HoareModAddBackFamily (label)

def addbackValues (v : String → Nat) : String → Nat
  | "base" => v "helpBase"
  | "bits" => v "ell"
  | "p" => v "modulus"
  | "cb" => release v + 2 * v "ell" + 1
  | "rOff" => v "ell"
  | n => v n

/-- Readout clears the add-back operand rail and preserves its other input cells. -/
theorem mx_addback_input (v : String → Nat) (h : Layout v) (f : Nat → Bool) (b m : Nat)
    (hw : ∀ k < v "ell" + 1, f (v "helpBase" + (3 * k + 1)) = b.testBit k)
    (hc : ∀ k < v "ell" + 1, f (v "helpBase" + (3 * k + 2)) = false)
    (hf : f (flag v) = false)
    (hz : ∀ k < v "ell" + 1, f (release v + 2 * v "ell" + 1 + k) = false) :
    ∀ q ∈ HoareModAddBackPlacement.input (v "helpBase") (v "ell")
      (release v + 2 * v "ell" + 1) (v "ell") b,
      HoareXReadoutInstrument.branch (v "helpBase") 3 (release v + v "ell")
        (v "ell" + 1) m f q.1 = q.2 := by
  have ha := h.help_addr
  have hp := h.addr_pp
  have ht := h.pp_top
  have hcb := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hrel : v "cb" ≤ release v := by unfold release; omega
  have haddr : v "addrBase" ≤ release v := by omega
  have off (q : Nat) (hd : ∀ k < v "ell" + 1, q ≠ v "helpBase" + 3 * k)
      (hr : ∀ k < v "ell" + 1, q ≠ release v + v "ell" + k) :
      HoareXReadoutInstrument.branch (v "helpBase") 3 (release v + v "ell")
        (v "ell" + 1) m f q = f q :=
    HoareXReadoutInstrument.branch_off _ _ _ _ _ _ _ hd hr
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · dsimp only
    rw [off _ (by unfold ModAddBackRow.flagW; omega)
      (by unfold ModAddBackRow.flagW; omega)]
    simpa only [ModAddBackRow.flagW, flag, Nat.add_assoc] using hf
  rcases List.mem_append.mp hq with hq | hq
  · obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hq
    simp only [HoareAddNoCarry.dataCells, HoareAddNoCarry.rail, List.mem_append,
      List.mem_map, List.mem_range] at hp'
    rcases hp' with (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩
    · dsimp only
      simpa only [Nat.zero_testBit] using
        (HoareXReadoutInstrument.branch_data (v "helpBase") 3 (release v + v "ell")
          (v "ell" + 1) m f (by decide) (by omega) k hk)
    · dsimp only
      rw [off _ (by omega) (by omega)]
      exact hw k hk
    · dsimp only
      rw [off _ (by omega) (by omega)]
      simpa only [Nat.zero_testBit] using hc k hk
  · rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hq
      dsimp only
      rw [off _ (by omega) (by omega)]
      exact hz k (by omega)
    · have eq : q = (release v + 2 * v "ell" + 1 + v "ell", false) := by
        simpa only [List.mem_singleton] using hq
      subst q
      dsimp only
      rw [off _ (by omega) (by omega)]
      exact hz (v "ell") (by omega)

#verify_clean mx_addback_input

/-- Admit the mixed readout labels to the actual add-back sequence through its source row. -/
theorem addback_after_readout_mixture (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
    (hc : ∀ n, c.lookupVar n = (addbackValues v n : ℂ))
    (hr : c.recBase = 3 * (v "ell" + 2))
    (callees : ∀ (r : Fin (2 ^ 1)) (amp : Nat → ℂ),
      HoareModAddBackConditional.CalleeRows F (HoareModAddBackDelta.reading c amp r.val)
        (HoareModAddBackDelta.values (addbackValues v) r.val))
    {I J : Type} (S : Finset I) (T : Finset J) (p : J → ℂ) (a a' : J → I → ℂ)
    (f : I → Nat → Bool) (b : I → Nat) (hb : ∀ i ∈ S, b i < 2 ^ (v "ell" + 1))
    (hw : ∀ i ∈ S, ∀ k < v "ell" + 1,
      f i (v "helpBase" + (3 * k + 1)) = (b i).testBit k)
    (hcarr : ∀ i ∈ S, ∀ k < v "ell" + 1, f i (v "helpBase" + (3 * k + 2)) = false)
    (hflag : ∀ i ∈ S, f i (flag v) = false)
    (hz : ∀ i ∈ S, ∀ k < v "ell" + 1, f i (release v + 2 * v "ell" + 1 + k) = false)
    (beta : Nat → ℂ) (readout : Fin (2 ^ (v "ell" + 1)))
    (rs : List Nat) (hcover : ∀ w, release v + 2 * v "ell" + 1 ≤ w →
      w < release v + 2 * v "ell" + 1 + v "ell" → w ∈ rs) (m : Fin (2 ^ 1)) :
    let rv := ReadoutGraphSemantic.absoluteValues (mxVal v (release v + v "ell"))
    let phase := fun i ↦ ReadoutGraphFamily.sign (v "ell" + 1) readout.val
      (ReadoutGraphValues.word (v "ell" + 1) (beta (ReadoutGraphCaller.canonical rv (f i))))
    let lab := fun i ↦ HoareXReadoutInstrument.branch (v "helpBase") 3
      (release v + v "ell") (v "ell" + 1) readout.val (f i)
    let ik := fun amp : I → ℂ ↦ ∑ i ∈ S, amp i •
      ReadoutGraphChannel.signedKet rv beta readout
        (Pi.single (ReadoutGraphCaller.canonical rv (f i)) 1)
    let ok := fun amp : I → ℂ ↦ ∑ i ∈ S,
      (amp i * phase i * (-1 : ℂ) ^ (m.val * wrap (v "ell") (b i))) •
        f_to_vec (v "dim") (label (v "helpBase") (v "ell")
          (release v + 2 * v "ell" + 1) (v "ell") (bitWord (lab i) (v "dim"))
          (result (v "ell") (v "modulus") (b i)) m.val)
    let C := .useq (cxCmd v) (.useq (condAddCmd v)
      (.useq (hCmd v) (.useq (meas1Cmd v) (fix1Cmd v))))
    RecordPartition.ClassicalOn (v "dim") (fixup v) 1
        (c_eval C (∑ j ∈ T, p j • (ik (a j) * (ik (a' j))ᴴ))) ∧
      forgetRest (v "dim") rs (RecordPartition.branch (v "dim") (fixup v) 1 m
        (c_eval C (∑ j ∈ T, p j • (ik (a j) * (ik (a' j))ᴴ)))) =
        ∑ j ∈ T, p j • forgetRest (v "dim") rs
          ((1 / 2 : ℂ) • (ok (a j) * (ok (a' j))ᴴ)) := by
  have rows : underBinders ResourceProof.gDefs (F + 1)
      HoareModAddBackSource.row.binders.tail c (fun cc ↦
        SProp'.holds ResourceProof.gDefs (F + 1) cc HoareModAddBackSource.row.requires →
          SourceRowAt HoareModAddBackSource.row ResourceProof.gDefs (F + 1) cc (v "dim")
            (HoareModAddBackPlacement.command (v "dim") (v "helpBase") (v "ell")
              (v "modulus") (release v + 2 * v "ell" + 1) (v "ell"))) := by
    rw [HoareModAddBackSource.binders_shape]
    intro r hrange amp hreq
    have rlt : r < 2 := by
      change r < toN (SExpr.evalF ResourceProof.gDefs (F + 1) c (.lit 2)) at hrange
      rwa [valN_toN (valN_lit ResourceProof.gDefs (F + 1) c 2)] at hrange
    exact HoareModAddBackSource.at_from_child F _ _
      (HoareModAddBackDelta.reading_values c (addbackValues v) amp r hc) hr rlt hreq
      (callees ⟨r, rlt⟩ amp)
  let rv := ReadoutGraphSemantic.absoluteValues (mxVal v (release v + v "ell"))
  let phase := fun i ↦ ReadoutGraphFamily.sign (v "ell" + 1) readout.val
    (ReadoutGraphValues.word (v "ell" + 1) (beta (ReadoutGraphCaller.canonical rv (f i))))
  let lab := fun i ↦ HoareXReadoutInstrument.branch (v "helpBase") 3
    (release v + v "ell") (v "ell" + 1) readout.val (f i)
  have hg : HoareReadoutContracts.Geometry rv := by
    apply ReadoutGraphCells.absolute_geometry
    apply mx_geometry v h
    · have := h.addr_pp
      have := h.pp_top
      have := h.top_cb
      have := Nat.lt_two_pow_self (n := 2 * v "w3")
      have hrel : v "cb" ≤ release v := by unfold release; omega
      change v "addrBase" ≤ release v + v "ell"
      omega
    · have hf' := recMx1_fit v h (release v + v "ell" + v "ell", false)
        ((mem_zeroBandCells _ _ _).mpr ⟨v "ell", by omega, rfl⟩)
      dsimp only at hf'
      omega
  have ik_eq (amp : I → ℂ) :
      (∑ i ∈ S, amp i • ReadoutGraphChannel.signedKet rv beta readout
        (Pi.single (ReadoutGraphCaller.canonical rv (f i)) 1)) =
        ∑ i ∈ S, (amp i * phase i) • f_to_vec (v "dim") (lab i) := by
    simp_rw [ReadoutGraphCaller.signedKet_basis rv hg]
    simp only [smul_smul]
    rfl
  have hh := HoareLoop3AddBackFamily.row_on_label_mixture F c (addbackValues v) hc
    (addback_layout v h) hr S T p (fun j i ↦ a j i * phase i)
    (fun j i ↦ a' j i * phase i) lab b hb
    (fun i hi ↦ mx_addback_input v h (f i) (b i) readout.val
      (hw i hi) (hcarr i hi) (hflag i hi) (hz i hi)) rs hcover _ rows m
  dsimp only
  dsimp only [rv] at ik_eq
  simp_rw [ik_eq]
  rw [addback_eq]
  exact hh

#verify_clean addback_after_readout_mixture

end

section

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

open FormalRV.Framework FormalRV.Framework.BaseCom Matrix
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisForget FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.QParamSpec.CallFrame
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (c_eval_psd_preserving)
open FormalRV.Shor.ProgramAdapters.CircPairRail
open HoareUnloop3StepLowering
open HoareAddNoCarryLabels (addAct final_carry final_rest)
open HoareTailRow (fit_app mem_wordCells)
open scoped BigOperators ComplexOrder

/-- The subtraction assertion preserves the clean cells needed by the next add-back. -/
theorem mx_subtraction_addback_clean_with_cells (F : Nat) (c : Ctx)
    (v : String → Nat) (h : Layout v)
    (hv : HoareModAddSubCoherent.Values c (v "dim") (v "helpBase") (v "ell") (release v))
    (extra : List (Nat × Bool))
    (hExtra : ∀ p ∈ extra, p.1 < v "dim" ∧
      (fixup v < p.1 ∨ (v "ppBase" ≤ p.1 ∧ p.1 < v "ppBase" + 2 ^ (2 * v "w3"))))
    (rho : DensityMat (v "dim"))
    (hin : satCells (v "dim")
      ((carryZ v ++ flagC v ++ recAB v ++ recFix v ++ extra) ++ recSub v) rho)
    (row : underBinders ResourceProof.gDefs F HoareModAddSubCoherent.row.binders.tail c
      (fun cc ↦ SProp'.holds ResourceProof.gDefs F cc HoareModAddSubCoherent.row.requires →
        BlockAt HoareModAddSubCoherent.row ResourceProof.gDefs F cc (v "dim") (subCmd v))) :
    satCells (v "dim") (carryZ v ++ flagC v ++ recAB v ++ recFix v ++ extra)
      (c_eval (subCmd v) rho) := by
  classical
  let L := carryZ v ++ flagC v ++ recAB v ++ recFix v ++ extra
  have hL : ∀ p ∈ L, p.1 < v "dim" :=
    fit_app (fit_app (fit_app (fit_app (carryZ_fit v h) (flagC_fit v h))
      (recAB_fit v h)) (recFix_fit v h)) (fun p hp ↦ (hExtra p hp).1)
  have hpre := fit_app hL (recSub_fit v h)
  have carry (f : Nat → Bool) (hf : ∀ p ∈ L ++ recSub v, f p.1 = p.2)
      (k : Nat) (hk : k < v "ell" + 1) : f (v "helpBase" + (3 * k + 2)) = false := by
    have hh := hf _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        ((mem_wordCells _ _ _ _ _).mpr ⟨k, hk, rfl⟩))))))
    simpa only [Nat.zero_testBit, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hh
  have records (f : Nat → Bool) (hf : ∀ p ∈ L ++ recSub v, f p.1 = p.2)
      (k : Nat) (hk : k < v "ell") : f (release v + k) = false :=
    hf _ (List.mem_append_right _ ((mem_zeroBandCells _ _ _).mpr ⟨k, hk, rfl⟩))
  have ell := h.ell2
  have hh := h.help_addr
  have ha := h.addr_pp
  have hp := h.pp_top
  have ht := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hrel : v "cb" ≤ release v := by unfold release; omega
  let rs := HoareAddNoCarryCoherent.recs (release v) (v "ell")
  have bounds (q : Nat) (hq : q ∈ rs) : release v ≤ q ∧ q < release v + v "ell" := by
    obtain ⟨k, hk, rfl⟩ := (HoareAddNoCarryCoherent.mem_recs _ _ _).mp hq
    omega
  have hfit : release v + v "ell" ≤ v "dim" := by
    have hf := recSub_fit v h (release v + (v "ell" - 1), false)
      ((mem_zeroBandCells _ _ _).mpr ⟨v "ell" - 1, by omega, rfl⟩)
    omega
  have hs : HoareModAddSubCoherent.LayoutAt (v "dim") (v "helpBase")
      (v "ell") (release v) := ⟨by omega, by omega, hfit⟩
  have hd : ∀ p ∈ L, ∀ q ∈ rs, p.1 ≠ q := by
    intro p hp q hq
    have hq' := bounds q hq
    simp only [L, carryZ, flagC, recAB, recFix, flag, fixup,
      List.mem_append, mem_wordCells,
      mem_zeroBandCells, List.mem_singleton] at hp
    rcases hp with (((⟨k, hk, rfl⟩ | rfl) | ⟨k, hk, rfl⟩) | rfl) | hpe
    all_goals try have he := hExtra _ hpe; dsimp only [fixup] at he
    all_goals try dsimp only
    all_goals omega
  have output (f : Nat → Bool) (hf : ∀ p ∈ L ++ recSub v, f p.1 = p.2) :
      ∀ p ∈ L, addAct (v "helpBase") (v "ell" - 1) f p.1 = p.2 := by
    have hc (k : Nat) (hk : k ≤ (v "ell" - 1) + 1) :
        f (v "helpBase" + 3 * k + 2) = false := by
      simpa only [Nat.add_assoc] using carry f hf k (by omega)
    intro p hp
    have hf' := hf p (List.mem_append_left _ hp)
    simp only [L, carryZ, flagC, recAB, recFix, flag, fixup,
      List.mem_append, mem_wordCells,
      mem_zeroBandCells, List.mem_singleton] at hp
    rcases hp with (((⟨k, hk, rfl⟩ | rfl) | ⟨k, hk, rfl⟩) | rfl) | hpe
    · simpa only [Nat.zero_testBit, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
        final_carry (v "helpBase") (v "ell" - 1) f hc k (by omega)
    all_goals try have he := hExtra _ hpe; dsimp only [fixup] at he
    all_goals
      try dsimp only at hf' ⊢
      rw [final_rest _ _ _ hc _ (by intro k hk; omega)]
      exact hf'
  exact HoareModAddSubActionConsume.row_on_cells F c _ _ _ _ hv hs
    (L ++ recSub v) L hpre hL carry records output rs
    (fun q hlo hhi ↦ (HoareAddNoCarryCoherent.mem_recs _ _ _).mpr
      ⟨q - release v, by omega, by omega⟩)
    (fun q hq ↦ by have := bounds q hq; omega) hd (subCmd v) row rho hin

#verify_clean mx_subtraction_addback_clean_with_cells

end

section

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.QParam Matrix
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (c_eval_psd_preserving)
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open HoareUnloop3StepLowering
open HoareTailRow (fit_app mem_wordCells)
open ResourceProof (gDefs)
open scoped ComplexOrder

/-- The actual lookup and subtraction calls supply the next add-back's clean cells. -/
theorem mx_lookup_subtraction_addback_clean_with_cells (F : Nat) (c : Ctx) (v : String → Nat)
    (h : Layout v)
    (hv : HoareModAddSubCoherent.Values c (v "dim") (v "helpBase") (v "ell") (release v))
    (extra : List (Nat × Bool))
    (hExtra : ∀ p ∈ extra, p.1 < v "dim" ∧
      (fixup v < p.1 ∨ (v "ppBase" ≤ p.1 ∧ p.1 < v "ppBase" + 2 ^ (2 * v "w3"))))
    (hExtraPP : ∀ p ∈ extra, v "ppBase" ≤ p.1 → p.1 < v "ppBase" + 2 ^ (2 * v "w3") →
      p.2 = false)
    (aenv : ArrEnv) (ht : ∀ k, c.lookupArr "Tanf" k = (arrAt aenv "Tanf" k : ℂ))
    {I : Type} (S : Finset I) (a : I → ℂ) (lab : I → Nat → Bool)
    (hpp : ∀ x ∈ S, ∀ k < 2 ^ (2 * v "w3"), lab x (v "ppBase" + k) = false)
    (hrec : ∀ x ∈ S, ∀ k < lkRecords v, lab x (v "cb" + k) = false)
    (hin : ∀ x ∈ S,
      ∀ p ∈ (carryZ v ++ flagC v ++ recAB v ++ recFix v ++ extra) ++ recSub v, lab x p.1 = p.2)
    (lookupRow : Block LookupPP.gLookupPPReq gDefs
      (HoareLookupWriters.fuel F (lookupValues v (v "tOff") (v "cb")))
      (HoareLookupWriters.argumentCtx c (lookupValues v (v "tOff") (v "cb")))
      (v "dim") (lookupCmd v aenv (v "tOff") (v "cb")))
    (subRow : underBinders gDefs F HoareModAddSubCoherent.row.binders.tail c (fun cc ↦
      SProp'.holds gDefs F cc HoareModAddSubCoherent.row.requires →
        BlockAt HoareModAddSubCoherent.row gDefs F cc (v "dim") (subCmd v))) :
    satCells (v "dim") (carryZ v ++ flagC v ++ recAB v ++ recFix v ++ extra)
      (c_eval (.useq (lookupCmd v aenv (v "tOff") (v "cb")) (subCmd v))
        (superOf (v "dim") S a lab)) := by
  let lv := lookupValues v (v "tOff") (v "cb")
  let L := (carryZ v ++ flagC v ++ recAB v ++ recFix v ++ extra) ++ recSub v
  let rs := HoareAddNoCarryCoherent.recs (v "cb") (lkRecords v)
  have hL : ∀ p ∈ L, p.1 < v "dim" :=
    fit_app (fit_app (fit_app (fit_app (fit_app (carryZ_fit v h) (flagC_fit v h))
      (recAB_fit v h)) (recFix_fit v h)) (fun p hp ↦ (hExtra p hp).1)) (recSub_fit v h)
  have hh := h.help_addr
  have ha := h.addr_pp
  have hp := h.pp_top
  have ht' := h.top_cb
  have he := h.ell2
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hrel : v "cb" ≤ release v := by unfold release; omega
  have hend : v "cb" + lkRecords v = release v := by unfold lkRecords release; omega
  have hfit : v "cb" + lkRecords v ≤ v "dim" := by
    have hf := recSub_fit v h (release v, false)
      ((mem_zeroBandCells _ _ _).mpr ⟨0, by omega, by simp⟩)
    omega
  have bounds (q : Nat) (hq : q ∈ rs) : v "cb" ≤ q ∧ q < release v := by
    obtain ⟨k, hk, rfl⟩ := (HoareAddNoCarryCoherent.mem_recs _ _ _).mp hq
    omega
  have hoff : ∀ p ∈ L,
      ((p.1 < lv "ppBase" ∨ lv "ppBase" + 2 ^ lv "a" ≤ p.1) ∧
        ∀ j < lv "W", p.1 ≠ lv "posBase" + lv "posStride" * j) ∨
      (lv "ppBase" ≤ p.1 ∧ p.1 < lv "ppBase" + 2 ^ lv "a" ∧ p.2 = false) := by
    intro p hp'
    change ((p.1 < v "ppBase" ∨ v "ppBase" + 2 ^ (2 * v "w3") ≤ p.1) ∧
      ∀ j < v "ell" + 1, p.1 ≠ v "helpBase" + 3 * j) ∨
      (v "ppBase" ≤ p.1 ∧ p.1 < v "ppBase" + 2 ^ (2 * v "w3") ∧ p.2 = false)
    by_cases hpp' : v "ppBase" ≤ p.1 ∧ p.1 < v "ppBase" + 2 ^ (2 * v "w3")
    · right
      refine ⟨hpp'.1, hpp'.2, ?_⟩
      rcases List.mem_append.mp hp' with hp' | hsub
      · rcases List.mem_append.mp hp' with hcore | hpe
        · exfalso
          simp only [carryZ, flagC, recAB, recFix, flag, fixup, List.mem_append,
            mem_wordCells, mem_zeroBandCells, List.mem_singleton] at hcore
          rcases hcore with (((⟨k, hk, rfl⟩ | rfl) | ⟨k, hk, rfl⟩) | rfl) <;>
            dsimp only at hpp' <;> omega
        · exact hExtraPP p hpe hpp'.1 hpp'.2
      · exfalso
        obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hsub
        dsimp only at hpp'
        omega
    left
    simp only [L, carryZ, flagC, recAB, recFix, recSub, flag, fixup,
      List.mem_append,
      mem_wordCells, mem_zeroBandCells, List.mem_singleton] at hp'
    rcases hp' with ((((⟨k, hk, rfl⟩ | rfl) | ⟨k, hk, rfl⟩) | rfl) | hpe) | ⟨k, hk, rfl⟩
    all_goals try have he := hExtra _ hpe; dsimp only [fixup] at he
    all_goals
      try dsimp only at hpp' ⊢
      constructor
      · first | exact Or.inl (by omega) | exact Or.inr (by omega)
      · intro j hj
        omega
  have hdis : ∀ p ∈ L, ∀ q ∈ rs, p.1 ≠ q := by
    intro p hp' q hq
    have := bounds q hq
    simp only [L, carryZ, flagC, recAB, recFix, recSub, flag, fixup,
      List.mem_append,
      mem_wordCells, mem_zeroBandCells, List.mem_singleton] at hp'
    rcases hp' with ((((⟨k, hk, rfl⟩ | rfl) | ⟨k, hk, rfl⟩) | rfl) | hpe) | ⟨k, hk, rfl⟩
    all_goals try have he := hExtra _ hpe; dsimp only [fixup] at he
    all_goals try dsimp only
    all_goals omega
  have hlookup := HoareLookupConsume.row_preserves_cells F
    (HoareLookupWriters.argumentCtx c lv) lv (HoareLookupWriters.argumentCtx_values c lv)
    (lookup_layout v h _ _ (hp.trans ht') hfit) (arrAt aenv "Tanf") ht S a lab hpp hrec
    L hL hin hoff rs (fun q hlo hhi ↦ by
      change v "cb" ≤ q at hlo
      change q < v "cb" + lkRecords v at hhi
      exact (HoareAddNoCarryCoherent.mem_recs _ _ _).mpr
        ⟨q - v "cb", by omega, by omega⟩)
    (fun q hq ↦ by have := bounds q hq; change q < v "dim"; omega) hdis _ lookupRow
  exact mx_subtraction_addback_clean_with_cells F c v h hv extra hExtra _ hlookup subRow

#verify_clean mx_lookup_subtraction_addback_clean_with_cells

end

section

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.QParam Matrix
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (c_eval_psd_preserving)
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open HoareUnloop3StepLowering
open HoareTailRow (fit_app mem_wordCells)
open ResourceProof (gDefs)
open scoped ComplexOrder

/-- The actual lookup and subtraction calls supply the next add-back's clean cells. -/
theorem mx_lookup_subtraction_addback_clean (F : Nat) (c : Ctx) (v : String → Nat)
    (h : Layout v)
    (hv : HoareModAddSubCoherent.Values c (v "dim") (v "helpBase") (v "ell") (release v))
    (aenv : ArrEnv) (ht : ∀ k, c.lookupArr "Tanf" k = (arrAt aenv "Tanf" k : ℂ))
    {I : Type} (S : Finset I) (a : I → ℂ) (lab : I → Nat → Bool)
    (hpp : ∀ x ∈ S, ∀ k < 2 ^ (2 * v "w3"), lab x (v "ppBase" + k) = false)
    (hrec : ∀ x ∈ S, ∀ k < lkRecords v, lab x (v "cb" + k) = false)
    (hin : ∀ x ∈ S,
      ∀ p ∈ (carryZ v ++ flagC v ++ recAB v ++ recFix v) ++ recSub v, lab x p.1 = p.2)
    (lookupRow : Block LookupPP.gLookupPPReq gDefs
      (HoareLookupWriters.fuel F (lookupValues v (v "tOff") (v "cb")))
      (HoareLookupWriters.argumentCtx c (lookupValues v (v "tOff") (v "cb")))
      (v "dim") (lookupCmd v aenv (v "tOff") (v "cb")))
    (subRow : underBinders gDefs F HoareModAddSubCoherent.row.binders.tail c (fun cc ↦
      SProp'.holds gDefs F cc HoareModAddSubCoherent.row.requires →
        BlockAt HoareModAddSubCoherent.row gDefs F cc (v "dim") (subCmd v))) :
    satCells (v "dim") (carryZ v ++ flagC v ++ recAB v ++ recFix v)
      (c_eval (.useq (lookupCmd v aenv (v "tOff") (v "cb")) (subCmd v))
        (superOf (v "dim") S a lab)) := by
  simpa only [List.append_nil] using
    mx_lookup_subtraction_addback_clean_with_cells F c v h hv [] (by simp) (by simp) aenv ht
      S a lab
      hpp hrec (by simpa only [List.append_nil] using hin) lookupRow subRow

#verify_clean mx_lookup_subtraction_addback_clean

end

section

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.SeqBasisWriter
open HoareUnloop3StepLowering
open HoareTailRow (fit_app mem_wordCells)
open HoareModAddBackChain (wrap result)
open HoareModAddBackFamily (label)
open scoped BigOperators

/-- Admit every nonzero matrix entry of the first readout to the parsed add-back row. -/
theorem addback_on_readout_matrix (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
    (hc : ∀ n, c.lookupVar n = (addbackValues v n : ℂ))
    (hr : c.recBase = 3 * (v "ell" + 2))
    (callees : ∀ (r : Fin (2 ^ 1)) (amp : Nat → ℂ),
      HoareModAddBackConditional.CalleeRows F (HoareModAddBackDelta.reading c amp r.val)
        (HoareModAddBackDelta.values (addbackValues v) r.val))
    (rho : DensityMat (v "dim"))
    (hclean : satCells (v "dim") (carryZ v ++ flagC v ++ recAB v ++ recFix v) rho)
    (weight : ℂ) (beta : Nat → ℂ) (readout : Fin (2 ^ (v "ell" + 1)))
    (rs : List Nat) (hcover : ∀ w, release v + 2 * v "ell" + 1 ≤ w →
      w < release v + 2 * v "ell" + 1 + v "ell" → w ∈ rs) (m : Fin (2 ^ 1)) :
    let rv := ReadoutGraphSemantic.absoluteValues (mxVal v (release v + v "ell"))
    let f := labelOf (v "dim")
    let b := fun i ↦ bitWord (fun k ↦ f i (v "helpBase" + (3 * k + 1))) (v "ell" + 1)
    let ik := fun i ↦ ReadoutGraphChannel.signedKet rv beta readout
      (Pi.single (ReadoutGraphCaller.canonical rv (f i)) 1)
    let phase := fun i ↦ ReadoutGraphFamily.sign (v "ell" + 1) readout.val
      (ReadoutGraphValues.word (v "ell" + 1) (beta (ReadoutGraphCaller.canonical rv (f i))))
    let lab := fun i ↦ HoareXReadoutInstrument.branch (v "helpBase") 3
      (release v + v "ell") (v "ell" + 1) readout.val (f i)
    let ok := fun i ↦ (phase i * (-1 : ℂ) ^ (m.val * wrap (v "ell") (b i))) •
      f_to_vec (v "dim") (label (v "helpBase") (v "ell")
        (release v + 2 * v "ell" + 1) (v "ell") (bitWord (lab i) (v "dim"))
        (result (v "ell") (v "modulus") (b i)) m.val)
    let C : BaseCom (v "dim") := .useq (cxCmd v) (.useq (condAddCmd v)
      (.useq (hCmd v) (.useq (meas1Cmd v) (fix1Cmd v))))
    RecordPartition.ClassicalOn (v "dim") (fixup v) 1
        (c_eval C (∑ ij : Fin (2 ^ v "dim") × Fin (2 ^ v "dim"),
          (rho ij.1 ij.2 * weight) • (ik ij.1 * (ik ij.2)ᴴ))) ∧
      forgetRest (v "dim") rs (RecordPartition.branch (v "dim") (fixup v) 1 m
        (c_eval C (∑ ij : Fin (2 ^ v "dim") × Fin (2 ^ v "dim"),
          (rho ij.1 ij.2 * weight) • (ik ij.1 * (ik ij.2)ᴴ)))) =
        ∑ ij : Fin (2 ^ v "dim") × Fin (2 ^ v "dim"),
          (rho ij.1 ij.2 * weight) • forgetRest (v "dim") rs
            ((1 / 2 : ℂ) • (ok ij.1 * (ok ij.2)ᴴ)) := by
  classical
  let L := carryZ v ++ flagC v ++ recAB v ++ recFix v
  have hL : ∀ p ∈ L, p.1 < v "dim" :=
    fit_app (fit_app (fit_app (carryZ_fit v h) (flagC_fit v h)) (recAB_fit v h))
      (recFix_fit v h)
  let rv := ReadoutGraphSemantic.absoluteValues (mxVal v (release v + v "ell"))
  let f := labelOf (v "dim")
  let b := fun i ↦ bitWord (fun k ↦ f i (v "helpBase" + (3 * k + 1))) (v "ell" + 1)
  let ik := fun i ↦ ReadoutGraphChannel.signedKet rv beta readout
    (Pi.single (ReadoutGraphCaller.canonical rv (f i)) 1)
  let phase := fun i ↦ ReadoutGraphFamily.sign (v "ell" + 1) readout.val
    (ReadoutGraphValues.word (v "ell" + 1) (beta (ReadoutGraphCaller.canonical rv (f i))))
  let lab := fun i ↦ HoareXReadoutInstrument.branch (v "helpBase") 3
    (release v + v "ell") (v "ell" + 1) readout.val (f i)
  let ok := fun i ↦ (phase i * (-1 : ℂ) ^ (m.val * wrap (v "ell") (b i))) •
    f_to_vec (v "dim") (label (v "helpBase") (v "ell")
      (release v + 2 * v "ell" + 1) (v "ell") (bitWord (lab i) (v "dim"))
      (result (v "ell") (v "modulus") (b i)) m.val)
  let C : BaseCom (v "dim") := .useq (cxCmd v) (.useq (condAddCmd v)
    (.useq (hCmd v) (.useq (meas1Cmd v) (fix1Cmd v))))
  have meets := ReadoutGraphSupport.meets_of_satCells_entry L hL rho hclean
  have pair (i j : Fin (2 ^ v "dim")) (hij : rho i j ≠ 0) :
      RecordPartition.ClassicalOn (v "dim") (fixup v) 1 (c_eval C (ik i * (ik j)ᴴ)) ∧
        forgetRest (v "dim") rs (RecordPartition.branch (v "dim") (fixup v) 1 m
          (c_eval C (ik i * (ik j)ᴴ))) =
          forgetRest (v "dim") rs ((1 / 2 : ℂ) • (ok i * (ok j)ᴴ)) := by
    let f' := fun z : Bool ↦ if z then f j else f i
    let b' := fun z : Bool ↦ if z then b j else b i
    have hf (z : Bool) : ∀ p ∈ L, f' z p.1 = p.2 := by
      cases z
      · exact (meets i j hij).1
      · exact (meets i j hij).2
    have hb' (z : Bool) : b' z < 2 ^ (v "ell" + 1) := by
      cases z <;> exact bitWord_lt _ _
    have hw (z : Bool) (k : Nat) (hk : k < v "ell" + 1) :
        f' z (v "helpBase" + (3 * k + 1)) = (b' z).testBit k := by
      have hw0 (n : Fin (2 ^ v "dim")) :
          f n (v "helpBase" + (3 * k + 1)) = (b n).testBit k :=
        (testBit_bitWord (fun k ↦ f n (v "helpBase" + (3 * k + 1))) _ _ hk).symm
      cases z
      · exact hw0 i
      · exact hw0 j
    have carr (z : Bool) (k : Nat) (hk : k < v "ell" + 1) :
        f' z (v "helpBase" + (3 * k + 2)) = false := by
      have hs := hf z _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ ((mem_wordCells _ _ _ _ _).mpr ⟨k, hk, rfl⟩))))
      simpa only [Nat.zero_testBit, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hs
    have flag0 (z : Bool) : f' z (flag v) = false :=
      hf z _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ List.mem_cons_self)))
    have rec0 (z : Bool) (k : Nat) (hk : k < v "ell" + 1) :
        f' z (release v + 2 * v "ell" + 1 + k) = false := by
      by_cases he : k < v "ell"
      · exact hf z _ (List.mem_append_left _ (List.mem_append_right _
          ((mem_zeroBandCells _ _ _).mpr ⟨k, he, rfl⟩)))
      · have heq : k = v "ell" := by omega
        subst k
        have hs := hf z _ (List.mem_append_right _ List.mem_cons_self)
        simpa only [fixup, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hs
    have hp := addback_after_readout_mixture F c v h hc hr callees
      (Finset.univ : Finset Bool) ({()} : Finset Unit) (fun _ ↦ 1)
      (fun _ ↦ Pi.single false 1) (fun _ ↦ Pi.single true 1) f' b'
      (fun z _ ↦ hb' z) (fun z _ ↦ hw z) (fun z _ ↦ carr z)
      (fun z _ ↦ flag0 z) (fun z _ ↦ rec0 z) beta readout rs hcover m
    simpa [f', b', ik, ok, phase, lab, C, Fintype.sum_bool, Pi.single_apply] using hp
  let T := Finset.univ.filter
    (fun ij : Fin (2 ^ v "dim") × Fin (2 ^ v "dim") ↦ rho ij.1 ij.2 ≠ 0)
  have restrict (u : (Fin (2 ^ v "dim") × Fin (2 ^ v "dim")) → DensityMat (v "dim")) :
      (∑ ij ∈ T, (rho ij.1 ij.2 * weight) • u ij) =
        ∑ ij, (rho ij.1 ij.2 * weight) • u ij := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro ij _
    by_cases he : rho ij.1 ij.2 = 0 <;> simp [he]
  have hm := RecordMixtureConsume.row_on_sum (v "dim") (fixup v) 1 C T
    (fun ij ↦ rho ij.1 ij.2 * weight) (fun ij ↦ ik ij.1 * (ik ij.2)ᴴ) rs m
    (fun ij ↦ forgetRest (v "dim") rs ((1 / 2 : ℂ) • (ok ij.1 * (ok ij.2)ᴴ)))
    (fun ij sigma ↦ sigma = ik ij.1 * (ik ij.2)ᴴ) (fun _ _ ↦ rfl)
    (fun ij hij sigma he ↦ by
      subst sigma
      exact pair ij.1 ij.2 (Finset.mem_filter.mp hij).2)
  simp_rw [restrict] at hm
  exact hm

#verify_clean addback_on_readout_matrix

end

section

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.Shor.Program.GateLang
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open ResourceProof (gDefs)
open HoareUnloop3StepLowering
open HoareTailRow (fit_app mem_wordCells)
open HoareModAddBackChain (wrap result)
open HoareModAddBackFamily (label)
open scoped BigOperators

/-- Compose lookup, subtraction, readout and add-back through their parsed assertions. -/
theorem addback_after_lookup_readout (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
    (hv : HoareModAddSubCoherent.Values c (v "dim") (v "helpBase") (v "ell") (release v))
    (aenv : ArrEnv) (ht : ∀ k, c.lookupArr "Tanf" k = (arrAt aenv "Tanf" k : ℂ))
    {ι : Type} (S : Finset ι) (a : ι → ℂ) (lab : ι → Nat → Bool) (table : Nat → Nat)
    (hpp : ∀ x ∈ S, ∀ k < 2 ^ (2 * v "w3"), lab x (v "ppBase" + k) = false)
    (hrec : ∀ x ∈ S, ∀ k < lkRecords v, lab x (v "cb" + k) = false)
    (hin : ∀ x ∈ S, mxSubInput v table (lab x))
    (lookupRow : Block LookupPP.gLookupPPReq gDefs
      (HoareLookupWriters.fuel F (lookupValues v (v "tOff") (v "cb")))
      (HoareLookupWriters.argumentCtx c (lookupValues v (v "tOff") (v "cb")))
      (v "dim") (lookupCmd v aenv (v "tOff") (v "cb")))
    (subRow : underBinders gDefs F HoareModAddSubCoherent.row.binders.tail c (fun cc ↦
      SProp'.holds gDefs F cc HoareModAddSubCoherent.row.requires →
        BlockAt HoareModAddSubCoherent.row gDefs F cc (v "dim") (subCmd v)))
    (clean : ∀ x ∈ S,
      ∀ p ∈ (carryZ v ++ flagC v ++ recAB v ++ recFix v) ++ recSub v, lab x p.1 = p.2)
    (cAB : Ctx) (hcAB : ∀ n, cAB.lookupVar n = (addbackValues v n : ℂ))
    (hrAB : cAB.recBase = 3 * (v "ell" + 2))
    (callees : ∀ (r : Fin (2 ^ 1)) (amp : Nat → ℂ),
      HoareModAddBackConditional.CalleeRows F (HoareModAddBackDelta.reading cAB amp r.val)
        (HoareModAddBackDelta.values (addbackValues v) r.val))
    (rs : List Nat) (hcover : ∀ w, release v + 2 * v "ell" + 1 ≤ w →
      w < release v + 2 * v "ell" + 1 + v "ell" → w ∈ rs) :
    let outputTable : Nat → Nat := fun addr ↦ xorNN (v "ell" + 1) (table addr)
      (AnfFold.anfFoldN (arrAt aenv "Tanf") (2 * v "w3") (v "ell" + 1)
        (v "tOff") addr (2 ^ (2 * v "w3")))
    let beta : Nat → ℂ := fun z ↦ (outputTable (mxAddress v z) : ℂ)
    let rv := ReadoutGraphSemantic.absoluteValues (mxVal v (release v + v "ell"))
    let f := labelOf (v "dim")
    let b := fun i ↦ bitWord (fun k ↦ f i (v "helpBase" + (3 * k + 1))) (v "ell" + 1)
    let rho := c_eval (.useq (lookupCmd v aenv (v "tOff") (v "cb")) (subCmd v))
      (superOf (v "dim") S a lab)
    let phase := fun (r : Fin (2 ^ (v "ell" + 1))) i ↦
      ReadoutGraphFamily.sign (v "ell" + 1) r.val
        (ReadoutGraphValues.word (v "ell" + 1) (beta (ReadoutGraphCaller.canonical rv (f i))))
    let outLabel := fun (r : Fin (2 ^ (v "ell" + 1))) i ↦
      HoareXReadoutInstrument.branch (v "helpBase") 3
        (release v + v "ell") (v "ell" + 1) r.val (f i)
    let ok := fun (r : Fin (2 ^ (v "ell" + 1))) (m : Fin (2 ^ 1)) i ↦
      (phase r i * (-1 : ℂ) ^ (m.val * wrap (v "ell") (b i))) •
        f_to_vec (v "dim") (label (v "helpBase") (v "ell")
          (release v + 2 * v "ell" + 1) (v "ell") (bitWord (outLabel r i) (v "dim"))
          (result (v "ell") (v "modulus") (b i)) m.val)
    let C : BaseCom (v "dim") := .useq (cxCmd v) (.useq (condAddCmd v)
      (.useq (hCmd v) (.useq (meas1Cmd v) (fix1Cmd v))))
    let headCmd : BaseCom (v "dim") := .useq (lookupCmd v aenv (v "tOff") (v "cb"))
      (.useq (subCmd v) (mx1Cmd v))
    forgetRest (v "dim") rs (c_eval (.useq headCmd C) (superOf (v "dim") S a lab)) =
      ∑ r : Fin (2 ^ (v "ell" + 1)), ∑ m : Fin (2 ^ 1),
        ∑ ij : Fin (2 ^ v "dim") × Fin (2 ^ v "dim"),
          (rho ij.1 ij.2 * (1 / 2 : ℂ) ^ (v "ell" + 1)) •
            forgetRest (v "dim") rs ((1 / 2 : ℂ) • (ok r m ij.1 * (ok r m ij.2)ᴴ)) := by
  classical
  dsimp only
  let outputTable : Nat → Nat := fun addr ↦ xorNN (v "ell" + 1) (table addr)
    (AnfFold.anfFoldN (arrAt aenv "Tanf") (2 * v "w3") (v "ell" + 1)
      (v "tOff") addr (2 ^ (2 * v "w3")))
  let beta : Nat → ℂ := fun z ↦ (outputTable (mxAddress v z) : ℂ)
  let rv := ReadoutGraphSemantic.absoluteValues (mxVal v (release v + v "ell"))
  let rho := c_eval (.useq (lookupCmd v aenv (v "tOff") (v "cb")) (subCmd v))
    (superOf (v "dim") S a lab)
  let C : BaseCom (v "dim") := .useq (cxCmd v) (.useq (condAddCmd v)
    (.useq (hCmd v) (.useq (meas1Cmd v) (fix1Cmd v))))
  let headCmd : BaseCom (v "dim") := .useq (lookupCmd v aenv (v "tOff") (v "cb"))
    (.useq (subCmd v) (mx1Cmd v))
  let sigma := c_eval headCmd (superOf (v "dim") S a lab)
  have hclean := mx_lookup_subtraction_addback_clean F c v h hv aenv ht S a lab
    hpp hrec clean lookupRow subRow
  have hr := mx_readout_after_lookup F c v h hv aenv ht S a lab table
    hpp hrec hin lookupRow subRow
  have hp (r : Fin (2 ^ (v "ell" + 1))) (m : Fin (2 ^ 1)) :=
    addback_on_readout_matrix F cAB v h hcAB hrAB callees rho hclean
      ((1 / 2 : ℂ) ^ (v "ell" + 1)) beta r rs hcover m
  have he (r : Fin (2 ^ (v "ell" + 1))) :
      RecordPartition.branch (v "dim") (release v + v "ell") (v "ell" + 1) r sigma =
        ∑ ij : Fin (2 ^ v "dim") × Fin (2 ^ v "dim"),
          (rho ij.1 ij.2 * (1 / 2 : ℂ) ^ (v "ell" + 1)) •
            (ReadoutGraphChannel.signedKet rv beta r
              (Pi.single (ReadoutGraphCaller.canonical rv (labelOf (v "dim") ij.1)) 1) *
              (ReadoutGraphChannel.signedKet rv beta r
                (Pi.single (ReadoutGraphCaller.canonical rv (labelOf (v "dim") ij.2)) 1))ᴴ) := by
    simpa only [smul_smul] using (hr r).2
  change forgetRest (v "dim") rs (c_eval C sigma) = _
  apply RecordPartition.marginal_of_branch_rows
    (Pm := fun r tau ↦ tau =
      RecordPartition.branch (v "dim") (release v + v "ell") (v "ell" + 1) r sigma)
    rs _ (hr 0).1 (fun _ ↦ rfl)
  intro r tau htau
  subst tau
  rw [he]
  exact (RecordPartition.forgotten_branches_reconstruct (v "dim") (fixup v) 1 rs _
    (hp r 0).1).trans (Finset.sum_congr rfl (fun m _ ↦ (hp r m).2))

#verify_clean addback_after_lookup_readout

end

section

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail
open HoareUnloop3StepLowering

/-- The four primitive corrections retain a pair exactly when its saved readings agree. -/
theorem flag_dance_pair (v : String → Nat) (h : Layout v) (f g : Nat → Bool) (m : Bool)
    (hfm : f (fixup v) = m) (hgm : g (fixup v) = m)
    (hff : f (flag v) = false) (hgf : g (flag v) = false)
    (hfr : f (fixup v + 1) = false) (hgr : g (fixup v + 1) = false) :
    c_eval (.useq (fix1Cmd v) (.useq (fixPCmd v) (.useq (meas2Cmd v) (fix2Cmd v))))
      (outerOf (v "dim") f g) =
      if f (v "cb" + v "rOff") = g (v "cb" + v "rOff") then
        outerOf (v "dim") (update f (fixup v + 1) (xor m (f (v "cb" + v "rOff"))))
          (update g (fixup v + 1) (xor m (g (v "cb" + v "rOff"))))
      else 0 := by
  have hflag := flagC_fit v h (flag v, false) (by simp [flagC])
  have hfix := recFix_fit v h (fixup v, false) (by simp [recFix])
  have hnext := recFix2_fit v h (fixup v + 1, false) (by simp [recFix2])
  have hsaved : v "cb" + v "rOff" < v "dim" := h.slot_top.trans_le h.rec_dim
  have hh := h.help_addr
  have ha := h.addr_pp
  have hp := h.pp_top
  have ht := h.top_cb
  have hhelp : v "helpBase" + 3 * (v "ell" + 2) ≤ v "cb" :=
    h.help_addr.trans ((Nat.le_add_right _ _).trans (h.addr_pp.trans
      ((Nat.le_add_right _ _).trans (h.pp_top.trans h.top_cb))))
  have hr : v "cb" ≤ release v := by
    have := Nat.lt_two_pow_self (n := 2 * v "w3")
    unfold release
    omega
  have hfn : flag v ≠ fixup v + 1 := by unfold flag fixup; omega
  have hfm' : flag v ≠ fixup v := by unfold flag fixup; omega
  have hfs : flag v ≠ v "cb" + v "rOff" := by unfold flag; omega
  have hns : fixup v + 1 ≠ v "cb" + v "rOff" := by
    have := h.slot_above
    unfold fixup release bandWidth at *
    omega
  have hnm : fixup v + 1 ≠ fixup v := by omega
  have cell (r q : Nat) (hr : r < v "dim") (hq : q < v "dim") (u w : Nat → Bool) :=
    cif_pair_channel (v "dim") r hr (.embedU (BaseUCom.X q))
      (fun u ↦ update u q (!u q)) (fun _ _ ↦ (1 : ℂ))
      (fun u w ↦ embedU_X_pair (v "dim") q hq u w) u w
  cases m <;> cases hf : f (v "cb" + v "rOff") <;>
    cases hg : g (v "cb" + v "rOff") <;>
    simp only [c_eval_useq, fix1Cmd, fixPCmd, meas2Cmd, fix2Cmd,
      cell _ _ hfix hflag, cell _ _ hsaved hflag,
      cell _ _ hflag hnext, cell _ _ hnext hflag,
      cifKappa, cifSem, hfm, hgm, hff, hgf, hfr, hgr, hf, hg,
      update_apply, hfn, hfn.symm, hfm', hfm'.symm, hfs, hfs.symm,
      hns, hns.symm, hnm, hnm.symm, c_eval_smul, c_eval_zero,
      update_update, update_self, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
      Bool.not_false, Bool.not_true, Bool.false_xor, Bool.true_xor,
      one_smul, zero_smul, mul_one, if_true, if_false]

  all_goals
    congr 1 <;> funext q <;>
      by_cases hq : q = flag v <;> by_cases hn : q = fixup v + 1 <;>
        simp_all [update_apply]

#verify_clean flag_dance_pair

end

section

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

open FormalRV.Framework FormalRV.Framework.BaseCom Matrix
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail
open HoareUnloop3StepLowering
open scoped BigOperators

/-- Carry a retained pair mixture through the four actual primitive flag corrections. -/
theorem flag_dance_marginal (v : String → Nat) (h : Layout v)
    {I : Type} (S : Finset I) (a : I → ℂ) (f g : I → Nat → Bool) (m : I → Bool)
    (hf : ∀ i ∈ S, a i ≠ 0 → f i (fixup v) = m i ∧ f i (flag v) = false ∧
      f i (fixup v + 1) = false)
    (hg : ∀ i ∈ S, a i ≠ 0 → g i (fixup v) = m i ∧ g i (flag v) = false ∧
      g i (fixup v + 1) = false)
    (rs : List Nat) (hd : ∀ q ∈ rs, flag v ≠ q ∧ fixup v ≠ q ∧
      fixup v + 1 ≠ q ∧ v "cb" + v "rOff" ≠ q)
    (rho : DensityMat (v "dim"))
    (hin : forgetRest (v "dim") rs rho =
      ∑ i ∈ S, a i • forgetRest (v "dim") rs (outerOf (v "dim") (f i) (g i))) :
    forgetRest (v "dim") rs
        (c_eval (.useq (fix1Cmd v) (.useq (fixPCmd v) (.useq (meas2Cmd v) (fix2Cmd v))))
          rho) =
      ∑ i ∈ S, a i • forgetRest (v "dim") rs
        (if f i (v "cb" + v "rOff") = g i (v "cb" + v "rOff") then
          outerOf (v "dim")
            (update (f i) (fixup v + 1) (xor (m i) (f i (v "cb" + v "rOff"))))
            (update (g i) (fixup v + 1) (xor (m i) (g i (v "cb" + v "rOff"))))
        else 0) := by
  let D : BaseCom (v "dim") :=
    .useq (fix1Cmd v) (.useq (fixPCmd v) (.useq (meas2Cmd v) (fix2Cmd v)))
  have ha : ∀ q ∈ rs, ComAvoids q D := by
    intro q hq
    obtain ⟨hf, hm, hn, hp⟩ := hd q hq
    have cell (r t : Nat) (hr : r ≠ q) (ht : t ≠ q) :
        ComAvoids (dim := v "dim") q (.meas r (.embedU (BaseUCom.X t)) .cskip) :=
      .meas r hr (.embedU _ (by simpa only [BaseUCom.is_fresh] using ht.symm)) .cskip
    exact .useq (cell _ _ hm hf)
      (.useq (cell _ _ hp hf) (.useq (cell _ _ hf hn) (cell _ _ hn hf)))
  change forgetRest (v "dim") rs (c_eval D rho) = _
  rw [← c_eval_forgetRest_comm rs ha, hin]
  simp only [c_eval_finset_sum, c_eval_smul]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hz : a i = 0
  · simp only [hz, zero_smul]
  rw [c_eval_forgetRest_comm rs ha]
  rw [show c_eval D (outerOf (v "dim") (f i) (g i)) = _ from
    flag_dance_pair v h (f i) (g i) (m i)
      (hf i hi hz).1 (hg i hi hz).1 (hf i hi hz).2.1 (hg i hi hz).2.1
      (hf i hi hz).2.2 (hg i hi hz).2.2]

#verify_clean flag_dance_marginal

end

section

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

open FormalRV.QParamSpec.BasisRail
open HoareUnloop3StepLowering
open HoareModAddBackFamily (label)

/-- Away from the helper and the step's record band, the add-back and readout output labels
retain the incoming label. -/
theorem addback_readout_off (v : String → Nat) (f : Nat → Bool) (r b m q : Nat)
    (hq : q < v "dim") (hhelp : q < v "helpBase" ∨ v "helpBase" + 3 * (v "ell" + 2) ≤ q)
    (hband : q < release v ∨ fixup v < q) :
    label (v "helpBase") (v "ell") (release v + 2 * v "ell" + 1) (v "ell")
      (bitWord (HoareXReadoutInstrument.branch (v "helpBase") 3 (release v + v "ell")
        (v "ell" + 1) r f) (v "dim")) b m q = f q := by
  unfold fixup at hband
  simp only [label, HoareConstAddCoherent.labIn, ModAddBackRow.flagW]
  simp (disch := omega) only [if_neg]
  rw [testBit_bitWord _ _ _ hq]
  exact HoareXReadoutInstrument.branch_off _ _ _ _ _ _ _
    (by intro k hk; omega) (by intro k hk; omega)

#verify_clean addback_readout_off

/-- The add-back postcondition supplies the flag and retains the two later record bits. -/
theorem addback_flag_cells (v : String → Nat) (h : Layout v)
    (f : Nat → Bool) (r b m : Nat) :
    let g := label (v "helpBase") (v "ell") (release v + 2 * v "ell" + 1) (v "ell")
      (bitWord (HoareXReadoutInstrument.branch (v "helpBase") 3 (release v + v "ell")
        (v "ell" + 1) r f) (v "dim")) b m
    g (fixup v) = m.testBit 0 ∧ g (flag v) = false ∧
      g (fixup v + 1) = f (fixup v + 1) ∧
        g (v "cb" + v "rOff") = f (v "cb" + v "rOff") := by
  have hhelp : v "helpBase" + 3 * (v "ell" + 2) ≤ v "cb" :=
    h.help_addr.trans ((Nat.le_add_right _ _).trans (h.addr_pp.trans
      ((Nat.le_add_right _ _).trans (h.pp_top.trans h.top_cb))))
  have hrel : v "cb" ≤ release v := by
    have := Nat.lt_two_pow_self (n := 2 * v "w3")
    unfold release
    omega
  have hs := h.slot_above
  have hnext := recFix2_fit v h (fixup v + 1, false) (by simp [recFix2])
  have hsaved := h.slot_top.trans_le h.rec_dim
  have beyond : fixup v + 1 < v "cb" + v "rOff" := by
    unfold fixup release bandWidth at *
    omega
  have off (q : Nat) (hq : fixup v < q) (hd : q < v "dim") :
      label (v "helpBase") (v "ell") (release v + 2 * v "ell" + 1) (v "ell")
        (bitWord (HoareXReadoutInstrument.branch (v "helpBase") 3 (release v + v "ell")
          (v "ell" + 1) r f) (v "dim")) b m q = f q :=
    addback_readout_off v f r b m q hd (Or.inr (by unfold fixup at hq; omega)) (Or.inr hq)
  dsimp only
  refine ⟨?_, ?_, off _ (by omega) hnext, off _ (by omega) hsaved⟩
  · simp [label, fixup]
  · simp only [label, HoareConstAddCoherent.labIn, flag, ModAddBackRow.flagW]
    simp (disch := omega) only [if_neg, if_pos, Nat.zero_testBit, true_and]

#verify_clean addback_flag_cells

end

section

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.Shor.Program.GateLang
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open ResourceProof (gDefs)
open HoareUnloop3StepLowering
open HoareTailRow (fit_app mem_wordCells)
open HoareModAddBackChain (wrap result)
open HoareModAddBackFamily (label)
open scoped BigOperators

/-- Compose the actual lookup through the second flag correction using parsed rows. -/
theorem flag_after_lookup_readout (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
    (hv : HoareModAddSubCoherent.Values c (v "dim") (v "helpBase") (v "ell") (release v))
    (aenv : ArrEnv) (ht : ∀ k, c.lookupArr "Tanf" k = (arrAt aenv "Tanf" k : ℂ))
    {ι : Type} (S : Finset ι) (a : ι → ℂ) (lab : ι → Nat → Bool) (table : Nat → Nat)
    (hpp : ∀ x ∈ S, ∀ k < 2 ^ (2 * v "w3"), lab x (v "ppBase" + k) = false)
    (hrec : ∀ x ∈ S, ∀ k < lkRecords v, lab x (v "cb" + k) = false)
    (hin : ∀ x ∈ S, mxSubInput v table (lab x))
    (lookupRow : Block LookupPP.gLookupPPReq gDefs
      (HoareLookupWriters.fuel F (lookupValues v (v "tOff") (v "cb")))
      (HoareLookupWriters.argumentCtx c (lookupValues v (v "tOff") (v "cb")))
      (v "dim") (lookupCmd v aenv (v "tOff") (v "cb")))
    (subRow : underBinders gDefs F HoareModAddSubCoherent.row.binders.tail c (fun cc ↦
      SProp'.holds gDefs F cc HoareModAddSubCoherent.row.requires →
        BlockAt HoareModAddSubCoherent.row gDefs F cc (v "dim") (subCmd v)))
    (clean : ∀ x ∈ S,
      ∀ p ∈ (carryZ v ++ flagC v ++ recAB v ++ recFix v ++ recFix2 v) ++ recSub v,
        lab x p.1 = p.2)
    (cAB : Ctx) (hcAB : ∀ n, cAB.lookupVar n = (addbackValues v n : ℂ))
    (hrAB : cAB.recBase = 3 * (v "ell" + 2))
    (callees : ∀ (r : Fin (2 ^ 1)) (amp : Nat → ℂ),
      HoareModAddBackConditional.CalleeRows F (HoareModAddBackDelta.reading cAB amp r.val)
        (HoareModAddBackDelta.values (addbackValues v) r.val))
    (rs : List Nat) (hcover : ∀ w, release v + 2 * v "ell" + 1 ≤ w →
      w < release v + 2 * v "ell" + 1 + v "ell" → w ∈ rs)
    (hd : ∀ q ∈ rs, flag v ≠ q ∧ fixup v ≠ q ∧
      fixup v + 1 ≠ q ∧ v "cb" + v "rOff" ≠ q) :
    let outputTable : Nat → Nat := fun addr ↦ xorNN (v "ell" + 1) (table addr)
      (AnfFold.anfFoldN (arrAt aenv "Tanf") (2 * v "w3") (v "ell" + 1)
        (v "tOff") addr (2 ^ (2 * v "w3")))
    let beta : Nat → ℂ := fun z ↦ (outputTable (mxAddress v z) : ℂ)
    let rv := ReadoutGraphSemantic.absoluteValues (mxVal v (release v + v "ell"))
    let f := labelOf (v "dim")
    let b := fun i ↦ bitWord (fun k ↦ f i (v "helpBase" + (3 * k + 1))) (v "ell" + 1)
    let rho := c_eval (.useq (lookupCmd v aenv (v "tOff") (v "cb")) (subCmd v))
      (superOf (v "dim") S a lab)
    let phase := fun (r : Fin (2 ^ (v "ell" + 1))) i ↦
      ReadoutGraphFamily.sign (v "ell" + 1) r.val
        (ReadoutGraphValues.word (v "ell" + 1) (beta (ReadoutGraphCaller.canonical rv (f i))))
    let outLabel := fun (r : Fin (2 ^ (v "ell" + 1))) i ↦
      HoareXReadoutInstrument.branch (v "helpBase") 3
        (release v + v "ell") (v "ell" + 1) r.val (f i)
    let kappa := fun (r : Fin (2 ^ (v "ell" + 1))) (m : Fin (2 ^ 1)) i ↦
      phase r i * (-1 : ℂ) ^ (m.val * wrap (v "ell") (b i))
    let g := fun (r : Fin (2 ^ (v "ell" + 1))) (m : Fin (2 ^ 1)) i ↦
      label (v "helpBase") (v "ell") (release v + 2 * v "ell" + 1) (v "ell")
        (bitWord (outLabel r i) (v "dim")) (result (v "ell") (v "modulus") (b i)) m.val
    let I := Fin (2 ^ (v "ell" + 1)) × Fin (2 ^ 1) ×
      Fin (2 ^ v "dim") × Fin (2 ^ v "dim")
    let cf := fun x : I ↦ rho x.2.2.1 x.2.2.2 * (1 / 2 : ℂ) ^ (v "ell" + 1) *
      (1 / 2 : ℂ) * (star (kappa x.1 x.2.1 x.2.2.2) * kappa x.1 x.2.1 x.2.2.1)
    let lf := fun x : I ↦ g x.1 x.2.1 x.2.2.1
    let lg := fun x : I ↦ g x.1 x.2.1 x.2.2.2
    let C : BaseCom (v "dim") := .useq (cxCmd v) (.useq (condAddCmd v)
      (.useq (hCmd v) (.useq (meas1Cmd v) (fix1Cmd v))))
    let headCmd : BaseCom (v "dim") := .useq (lookupCmd v aenv (v "tOff") (v "cb"))
      (.useq (subCmd v) (mx1Cmd v))
    let D : BaseCom (v "dim") :=
      .useq (fix1Cmd v) (.useq (fixPCmd v) (.useq (meas2Cmd v) (fix2Cmd v)))
    forgetRest (v "dim") rs (c_eval (.useq (.useq headCmd C) D)
      (superOf (v "dim") S a lab)) =
      ∑ x : I, cf x • forgetRest (v "dim") rs
        (if lf x (v "cb" + v "rOff") = lg x (v "cb" + v "rOff") then
          FormalRV.Shor.ProgramAdapters.CircPairRail.outerOf (v "dim")
            (update (lf x) (fixup v + 1) (xor (x.2.1.val.testBit 0) (lf x (v "cb" + v "rOff"))))
            (update (lg x) (fixup v + 1) (xor (x.2.1.val.testBit 0) (lg x (v "cb" + v "rOff"))))
        else 0) := by
  classical
  dsimp only
  let outputTable : Nat → Nat := fun addr ↦ xorNN (v "ell" + 1) (table addr)
    (AnfFold.anfFoldN (arrAt aenv "Tanf") (2 * v "w3") (v "ell" + 1)
      (v "tOff") addr (2 ^ (2 * v "w3")))
  let beta : Nat → ℂ := fun z ↦ (outputTable (mxAddress v z) : ℂ)
  let rv := ReadoutGraphSemantic.absoluteValues (mxVal v (release v + v "ell"))
  let f := labelOf (v "dim")
  let b := fun i ↦ bitWord (fun k ↦ f i (v "helpBase" + (3 * k + 1))) (v "ell" + 1)
  let rho := c_eval (.useq (lookupCmd v aenv (v "tOff") (v "cb")) (subCmd v))
    (superOf (v "dim") S a lab)
  let phase := fun (r : Fin (2 ^ (v "ell" + 1))) i ↦
    ReadoutGraphFamily.sign (v "ell" + 1) r.val
      (ReadoutGraphValues.word (v "ell" + 1) (beta (ReadoutGraphCaller.canonical rv (f i))))
  let outLabel := fun (r : Fin (2 ^ (v "ell" + 1))) i ↦
    HoareXReadoutInstrument.branch (v "helpBase") 3
      (release v + v "ell") (v "ell" + 1) r.val (f i)
  let kappa := fun (r : Fin (2 ^ (v "ell" + 1))) (m : Fin (2 ^ 1)) i ↦
    phase r i * (-1 : ℂ) ^ (m.val * wrap (v "ell") (b i))
  let g := fun (r : Fin (2 ^ (v "ell" + 1))) (m : Fin (2 ^ 1)) i ↦
    label (v "helpBase") (v "ell") (release v + 2 * v "ell" + 1) (v "ell")
      (bitWord (outLabel r i) (v "dim")) (result (v "ell") (v "modulus") (b i)) m.val
  let I := Fin (2 ^ (v "ell" + 1)) × Fin (2 ^ 1) ×
    Fin (2 ^ v "dim") × Fin (2 ^ v "dim")
  let cf := fun x : I ↦ rho x.2.2.1 x.2.2.2 * (1 / 2 : ℂ) ^ (v "ell" + 1) *
    (1 / 2 : ℂ) * (star (kappa x.1 x.2.1 x.2.2.2) * kappa x.1 x.2.1 x.2.2.1)
  let lf := fun x : I ↦ g x.1 x.2.1 x.2.2.1
  let lg := fun x : I ↦ g x.1 x.2.1 x.2.2.2
  let C : BaseCom (v "dim") := .useq (cxCmd v) (.useq (condAddCmd v)
    (.useq (hCmd v) (.useq (meas1Cmd v) (fix1Cmd v))))
  let headCmd : BaseCom (v "dim") := .useq (lookupCmd v aenv (v "tOff") (v "cb"))
    (.useq (subCmd v) (mx1Cmd v))
  let D : BaseCom (v "dim") :=
    .useq (fix1Cmd v) (.useq (fixPCmd v) (.useq (meas2Cmd v) (fix2Cmd v)))
  have clean0 : ∀ x ∈ S,
      ∀ p ∈ (carryZ v ++ flagC v ++ recAB v ++ recFix v) ++ recSub v,
        lab x p.1 = p.2 := by
    intro x hx p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact clean x hx p (List.mem_append_left _ (List.mem_append_left _ hp))
    · exact clean x hx p (List.mem_append_right _ hp)
  have hrow := addback_after_lookup_readout F c v h hv aenv ht S a lab table
    hpp hrec hin lookupRow subRow clean0 cAB hcAB hrAB callees rs hcover
  have hnext : ∀ p ∈ recFix2 v, p.1 < v "dim" ∧
      (fixup v < p.1 ∨ (v "ppBase" ≤ p.1 ∧ p.1 < v "ppBase" + 2 ^ (2 * v "w3"))) := by
    intro p hp
    refine ⟨recFix2_fit v h p hp, Or.inl ?_⟩
    simp only [recFix2, List.mem_singleton] at hp
    subst hp
    exact Nat.lt_succ_self _
  have hc := mx_lookup_subtraction_addback_clean_with_cells F c v h hv (recFix2 v) hnext
    (fun p hp _ _ ↦ by simp only [recFix2, List.mem_singleton] at hp; subst hp; rfl)
    aenv ht S a lab hpp hrec clean lookupRow subRow
  let L := carryZ v ++ flagC v ++ recAB v ++ recFix v ++ recFix2 v
  have hL : ∀ p ∈ L, p.1 < v "dim" :=
    fit_app (fit_app (fit_app (fit_app (carryZ_fit v h) (flagC_fit v h))
      (recAB_fit v h)) (recFix_fit v h)) (recFix2_fit v h)
  have fresh (x : I) (hx : cf x ≠ 0) :
      f x.2.2.1 (fixup v + 1) = false ∧ f x.2.2.2 (fixup v + 1) = false := by
    have hn : rho x.2.2.1 x.2.2.2 ≠ 0 := by
      intro hz
      apply hx
      simp only [cf, hz, zero_mul]
    have hm := ReadoutGraphSupport.meets_of_satCells_entry L hL rho hc x.2.2.1 x.2.2.2 hn
    exact ⟨hm.1 _ (List.mem_append_right _ List.mem_cons_self),
      hm.2 _ (List.mem_append_right _ List.mem_cons_self)⟩
  have hf (x : I) (_ : x ∈ (Finset.univ : Finset I)) (hx : cf x ≠ 0) :
      lf x (fixup v) = x.2.1.val.testBit 0 ∧ lf x (flag v) = false ∧
        lf x (fixup v + 1) = false := by
    have hh := addback_flag_cells v h (f x.2.2.1) x.1.val
      (result (v "ell") (v "modulus") (b x.2.2.1)) x.2.1.val
    exact ⟨hh.1, hh.2.1, hh.2.2.1.trans (fresh x hx).1⟩
  have hg (x : I) (_ : x ∈ (Finset.univ : Finset I)) (hx : cf x ≠ 0) :
      lg x (fixup v) = x.2.1.val.testBit 0 ∧ lg x (flag v) = false ∧
        lg x (fixup v + 1) = false := by
    have hh := addback_flag_cells v h (f x.2.2.2) x.1.val
      (result (v "ell") (v "modulus") (b x.2.2.2)) x.2.1.val
    exact ⟨hh.1, hh.2.1, hh.2.2.1.trans (fresh x hx).2⟩
  apply flag_dance_marginal v h Finset.univ cf lf lg
    (fun x ↦ x.2.1.val.testBit 0) hf hg rs hd
    (c_eval (.useq headCmd C) (superOf (v "dim") S a lab))
  simpa only [I, cf, lf, lg, g, kappa, phase, outLabel, rho, b, f, beta, rv, outputTable,
    C, headCmd, Fintype.sum_prod_type, Matrix.conjTranspose_smul, Matrix.smul_mul,
    Matrix.mul_smul, FormalRV.Shor.ProgramAdapters.CircPairRail.outerOf,
    FormalRV.QParamSpec.BasisForget.forgetRest_smul, smul_smul, mul_assoc] using hrow

#verify_clean flag_after_lookup_readout

end

end FormalRV.Audit.Gidney2025.HoareUnloop3StepCells
