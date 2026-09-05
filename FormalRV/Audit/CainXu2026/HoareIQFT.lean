import FormalRV.QParamSpec.Hoare.UnitaryFrame
import FormalRV.Audit.CainXu2026.HoareLayout
import FormalRV.Audit.CainXu2026.Semantic.Bindings
import FormalRV.Audit.GidneyEkera2021.Semantic.ChainIdealIQFT

/-!
# The Cain–Xu IQFT preserves its parsed workspace assertion

The circuit is the existing coherent H/controlled-Rz ladder. Matrix freshness proves the
primitive frame rule; the common Hoare loop rule composes its rungs, stages, and windows.
No basis-permutation assumption is made for Hadamard gates.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.CainXu2026.HoareProof

open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.CorpusShor.QftInv
open FormalRV.Shor.Program.GateLang
open FormalRV.Audit.CainXu2026.HoareLayout
open FormalRV.Audit.CainXu2026.SemanticProof
open FormalRV.Audit.GidneyEkera2021.SemanticProof
open Matrix

/-- All coherent IQFT stages preserve cell assertions strictly below their band. -/
theorem iqft_stage_frame (dim base i : Nat) (L : List (Nat × Bool))
    (hbefore : ∀ p ∈ L, p.1 < base) :
    Triple (satCells dim L) (stageCom dim base i) (satCells dim L) := by
  apply Triple.seq
  · exact Triple.range (rungCell dim base i) (fun _ ↦ satCells dim L) i (by
      intro s _
      apply frame_embedU
      intro p hp
      have hc : p.1 ≠ base + s := by have := hbefore p hp; omega
      have ht : p.1 ≠ base + i := by have := hbefore p hp; omega
      exact ⟨hc, ⟨hc, ht⟩, ht, ⟨hc, ht⟩, ht⟩)
  · apply frame_embedU
    intro p hp
    show p.1 ≠ base + i
    have := hbefore p hp
    omega

/-- The two nested source loops preserve every cell below the exponent register. -/
theorem iqft_frame (dim wExp expWire numMults nA : Nat) (L : List (Nat × Bool))
    (hbefore : ∀ p ∈ L, p.1 < expWire) :
    Triple (satCells dim L) (giqftCom dim wExp expWire numMults nA) (satCells dim L) := by
  refine Triple.range
    (fun m ↦ iqrCom dim (expWire + iqrFloor wExp m nA) (iqrDepth wExp m nA) wExp)
    (fun _ ↦ satCells dim L) numMults ?_
  intro m _
  refine Triple.range
    (fun i ↦ stageCom dim (expWire + iqrFloor wExp m nA) (iqrDepth wExp m nA + i))
    (fun _ ↦ satCells dim L) wExp ?_
  intro i _
  apply iqft_stage_frame
  intro p hp
  have := hbefore p hp
  omega

/-- The Cain–Xu read window is exactly the already lowered coherent GE window. -/
theorem iqftRead_elab_eq (f wExp expWire m nA : Nat) (env : VarEnv) :
    FormalRV.QParam.elabAt checkedGadgets [] (f + 6) env
      (.call "cxIQFTRead" [.lit wExp, .lit expWire, .lit m, .lit nA] MapExpr.idM) =
    FormalRV.QParam.elabAt geGadgets [] (f + 6) env
      (.call "gIdealIQFTRead" [.lit wExp, .lit expWire, .lit m, .lit nA] MapExpr.idM) := by
  rfl

/-- The actual Cain–Xu call lowers to the existing coherent ladder command. -/
theorem iqft_lower (f dim wExp expWire numMults nA bits gSep pieceLen wMul numWinMul
    anzBase addrZone : Nat) (env venv : VarEnv) :
    (FormalRV.QParam.elabAt checkedGadgets [] (f + 8) env
      (.call "cxIQFT" [.lit wExp, .lit expWire, .lit numMults, .lit nA, .lit bits,
        .lit gSep, .lit pieceLen, .lit wMul, .lit numWinMul, .lit anzBase, .lit addrZone]
        MapExpr.idM)).toBaseCom [] dim venv 0 =
      some (giqftCom dim wExp expWire numMults nA) := by
  have hsame : FormalRV.QParam.elabAt checkedGadgets [] (f + 8) env
      (.call "cxIQFT" [.lit wExp, .lit expWire, .lit numMults, .lit nA, .lit bits,
        .lit gSep, .lit pieceLen, .lit wMul, .lit numWinMul, .lit anzBase, .lit addrZone]
        MapExpr.idM) =
      FormalRV.QParam.elabAt geGadgets [] (f + 8) env
        (.call "gIdealIQFT" [.lit wExp, .lit expWire, .lit numMults, .lit nA] MapExpr.idM) := by
    rfl
  rw [hsame]
  exact giqft_lower dim wExp expWire numMults nA f venv env
    (.lit wExp) (.lit expWire) (.lit numMults) (.lit nA) MapExpr.idM rfl rfl rfl rfl rfl

def iqftWorkEnd : SExpr := (SExpr.var "anzBase").add
  (.app "regWidth" [.var "bits", .var "gSep", .var "pieceLen"])

def iqftAddrEnd : SExpr := (SExpr.var "addrZone").add
  ((SExpr.var "numWinMul").mul (.app "zoneStride" [.var "wExp", .var "wMul"]))

def iqftFrameWriter : Writer :=
  .tensor (.ketConst false (.range .q (.var "anzBase") iqftWorkEnd))
    (.ketConst false (.range .q (.var "addrZone") iqftAddrEnd))

theorem iqft_assumes : iqftSpec.assumes = some { ket := .w iqftFrameWriter } := rfl
theorem iqft_ensures : iqftSpec.ensures = some { ket := .w iqftFrameWriter } := rfl

def iqftZoneStrideBody : SExpr :=
  SExpr.add
    (SExpr.add (.mul (.lit 2) (.add (.var "we") (.var "wm")))
      (.pow (.lit 2) (.app "halfLo" [.add (.var "we") (.var "wm")])))
    (.pow (.lit 2) (.app "halfHi" [.add (.var "we") (.var "wm")]))

/-- The exact source definition; the arithmetic sign proof does not assume a zone width. -/
theorem iqft_zoneStride_lookup : cxDefs.find? (fun p ↦ p.1 == "zoneStride") =
    some ("zoneStride", { params := ["we", "wm"], body := iqftZoneStrideBody }) := rfl

theorem iqft_pow_two_re_nonneg (z : Int) : 0 ≤ ((2 : ℂ) ^ z).re := by
  rw [show (2 : ℂ) = Complex.ofReal (2 : ℝ) from rfl, ← Complex.ofReal_zpow]
  change 0 ≤ (2 : ℝ) ^ z
  exact zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) z

/-- At every fuel, the parsed zone stride has nonnegative real part on natural parameters. -/
theorem iqft_zoneStride_nonneg (fuel wExp wMul : Nat) (c : Ctx)
    (hw : c.lookupVar "wExp" = (wExp : ℂ)) (hm : c.lookupVar "wMul" = (wMul : ℂ)) :
    0 ≤ (SExpr.evalF cxDefs fuel c (.app "zoneStride" [.var "wExp", .var "wMul"])).re := by
  cases fuel with
  | zero => simp only [SExpr.evalF]; norm_num
  | succ fuel =>
      rw [SExpr.evalF, iqft_zoneStride_lookup]
      unfold iqftZoneStrideBody
      simp only [List.map_cons, List.map_nil, evalF_var_any, hw, hm]
      simp only [evalF_add_any, evalF_mul_any, evalF_pow_any, evalF_lit_any, evalF_var_any]
      simp only [List.zip_cons_cons, List.zip_nil_left, List.cons_append, List.nil_append,
        Ctx.lookupVar, List.find?_cons]
      norm_num only
      simp only [Complex.add_re, Complex.mul_re]
      exact add_nonneg (add_nonneg (by
        change (0 : ℝ) ≤ 2 * ((wExp : ℝ) + (wMul : ℝ)) - 0 * _
        simp only [zero_mul, sub_zero]
        positivity) (iqft_pow_two_re_nonneg _))
        (iqft_pow_two_re_nonneg _)

/-- Source ordering puts both interpreted workspace bands below the exponent register. -/
theorem iqft_cells_before (fuel wExp wMul numWinMul expWire : Nat) (c : Ctx)
    (hw : c.lookupVar "wExp" = (wExp : ℂ)) (hm : c.lookupVar "wMul" = (wMul : ℂ))
    (hnw : c.lookupVar "numWinMul" = (numWinMul : ℂ))
    (he : c.lookupVar "expWire" = (expWire : ℂ))
    (hreq : SProp'.holds cxDefs fuel c iqftSpec.requires) :
    ∀ p ∈ writerCells cxDefs fuel c iqftFrameWriter, p.1 < expWire := by
  have hwork : toI (SExpr.evalF cxDefs fuel c iqftWorkEnd) ≤
      toI (SExpr.evalF cxDefs fuel c (.var "addrZone")) := by
    unfold iqftSpec at hreq
    simp only [SProp'.holds, CmpOp.rel] at hreq
    exact hreq.2.2.2.2.2.2.1
  have haddr := iqft_workspace_before_exponent cxDefs fuel c hreq
  change toI (SExpr.evalF cxDefs fuel c iqftAddrEnd) ≤
    toI (SExpr.evalF cxDefs fuel c (.var "expWire")) at haddr
  rw [evalF_var_any, he, toI_natCast] at haddr
  have hmono : toI (SExpr.evalF cxDefs fuel c (.var "addrZone")) ≤
      toI (SExpr.evalF cxDefs fuel c iqftAddrEnd) := by
    apply Int.floor_mono
    simp only [iqftAddrEnd, evalF_add_any, evalF_mul_any, evalF_var_any, hnw,
      Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
      zero_mul, sub_zero]
    have hz := iqft_zoneStride_nonneg fuel wExp wMul c hw hm
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg numWinMul) hz)
  have hworkN : toN (SExpr.evalF cxDefs fuel c iqftWorkEnd) ≤ expWire := by
    simpa only [toN, Int.toNat_natCast] using Int.toNat_le_toNat (hwork.trans (hmono.trans haddr))
  have haddrN : toN (SExpr.evalF cxDefs fuel c iqftAddrEnd) ≤ expWire := by
    simpa only [toN, Int.toNat_natCast] using Int.toNat_le_toNat haddr
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · exact (zeroRange_cell_bound cxDefs fuel c _ _ p hp).trans_le hworkN
  · exact (zeroRange_cell_bound cxDefs fuel c _ _ p hp).trans_le haddrN

/-- The corrected parsed IQFT frame holds on every matrix satisfying its assumes. -/
private theorem iqft_block (fuel dim wExp wMul numMults numWinMul expWire nA : Nat) (c : Ctx)
    (hw : c.lookupVar "wExp" = (wExp : ℂ)) (hm : c.lookupVar "wMul" = (wMul : ℂ))
    (hnw : c.lookupVar "numWinMul" = (numWinMul : ℂ))
    (he : c.lookupVar "expWire" = (expWire : ℂ)) :
    Block iqftSpec cxDefs fuel c dim (giqftCom dim wExp expWire numMults nA) := by
  intro hreq
  apply blockAt_of_cellStep iqft_assumes iqft_ensures rfl rfl rfl rfl
  exact iqft_frame dim wExp expWire numMults nA _
    (iqft_cells_before fuel wExp wMul numWinMul expWire c hw hm hnw he hreq)

/-- All parameters of the actual source call denote the same values in the assertion context. -/
structure IQFTParameters (c : Ctx) (dim wExp expWire numMults nA bits gSep pieceLen wMul
    numWinMul anzBase addrZone : Nat) : Prop where
  dimension : c.lookupVar "dim" = (dim : ℂ)
  exponentWindow : c.lookupVar "wExp" = (wExp : ℂ)
  exponentBase : c.lookupVar "expWire" = (expWire : ℂ)
  multiplierCount : c.lookupVar "numMults" = (numMults : ℂ)
  firstExponentWidth : c.lookupVar "nA" = (nA : ℂ)
  arithmeticWidth : c.lookupVar "bits" = (bits : ℂ)
  separation : c.lookupVar "gSep" = (gSep : ℂ)
  pieceWidth : c.lookupVar "pieceLen" = (pieceLen : ℂ)
  multiplicationWindow : c.lookupVar "wMul" = (wMul : ℂ)
  windowCount : c.lookupVar "numWinMul" = (numWinMul : ℂ)
  ancillaBase : c.lookupVar "anzBase" = (anzBase : ℂ)
  addressBase : c.lookupVar "addrZone" = (addrZone : ℂ)

/-- Actual source lowering and the universal parsed workspace contract share one command.
The assertion fuel is fixed at 8: the source's longest workspace-definition path is
`regWidth → pieceCount → ceilDiv` (three calls); `zoneStride → halfLo/halfHi` uses two. -/
theorem iqft_parsedCall (f dim wExp expWire numMults nA bits gSep pieceLen wMul
    numWinMul anzBase addrZone : Nat) (c : Ctx) (env venv : VarEnv)
    (params : IQFTParameters c dim wExp expWire numMults nA bits gSep pieceLen wMul
      numWinMul anzBase addrZone) :
    ∃ C : BaseCom dim,
      (FormalRV.QParam.elabAt checkedGadgets [] (f + 8) env
        (.call "cxIQFT" [.lit wExp, .lit expWire, .lit numMults, .lit nA, .lit bits,
          .lit gSep, .lit pieceLen, .lit wMul, .lit numWinMul, .lit anzBase, .lit addrZone]
          MapExpr.idM)).toBaseCom [] dim venv 0 = some C ∧ Block iqftSpec cxDefs 8 c dim C :=
  ⟨_, iqft_lower f dim wExp expWire numMults nA bits gSep pieceLen wMul numWinMul
    anzBase addrZone env venv,
    iqft_block 8 dim wExp wMul numMults numWinMul expWire nA c params.exponentWindow
      params.multiplicationWindow params.windowCount params.exponentBase⟩

#verify_clean FormalRV.Audit.CainXu2026.HoareProof.iqft_frame
#verify_clean FormalRV.Audit.CainXu2026.HoareProof.iqft_parsedCall

end FormalRV.Audit.CainXu2026.HoareProof
