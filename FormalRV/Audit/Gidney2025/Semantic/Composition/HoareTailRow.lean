import FormalRV.Audit.Gidney2025.Semantic.Composition.HoareTailWindow
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareAddNoCarryAvoids
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop1.Composition.HoareLoop1Contract
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop1.Composition.HoareLoop1LookupAgreement
import FormalRV.Audit.Gidney2025.Semantic.Readout.Outcomes.HoareReadoutContracts
import FormalRV.Audit.Gidney2025.Semantic.Readout.Outcomes.HoareReadoutFrame
import FormalRV.Audit.Gidney2025.Semantic.Readout.Outcomes.HoareMzCells
import FormalRV.Audit.Gidney2025.Semantic.Contracts.HoareLeafContracts
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.PhaseProducts.HoarePowerProductRelease
import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.PhaseProducts.HoarePowerProductSupport
import FormalRV.Audit.GidneyEkera2021.Semantic.Lookup.ChainUnlookup
import FormalRV.Audit.GidneyEkera2021.Semantic.Lookup.UnlookPhaseup
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.PhaseProducts.HoareMaskedPhaseConsume
import FormalRV.QParamSpec.Hoare.BasisSupport
import FormalRV.QParamSpec.Hoare.PairSupport

/-!
★ **Gidney2025's `tailAfterPrimes` ROW** — the first measuring-spine row proved as its own
parsed `Block`.  The unit runs the first loop once more at `tOff = P·primeStride` (its `gLoop1`
callee ROW, consumed as a `Block`), measures and resets the dlog rail (the inlined
`mzDescending` body, `Semantic/MzOutcomes`), and then, window by window, copies the exponent
window into the address band, builds both power products, applies the record-conditioned phase
flips (diagonal, so invisible to the basis cells), releases both products (fresh records), and
uncopies.  Everything after the first loop is a basis-cell composition (`Triple.seq`,
`Triple.range`) of the callee rows' cell readings; the record bands are pinned `|0⟩` in the
row's `assumes` (2026-09-13 source repair) and consumed in address order.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025.HoareTailRow

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.Examples.Lookup.SegCohLowering (arrAt toBaseCom_seq_some toBaseCom_X
  toBaseCom_measure toBaseCom_cif)
open ResourceProof (gDefs gGadgets gL1Req)
open HoareTailWindow (tailReq copyCall uncopyCall copyWidth windowBody)
open HoareLoop1LookupContract (recordStride LoopLayout)
open HoareLoop1CopyCells (wordCells window registers)
open HoareAddNoCarry (dataCellsAt)
open HoareDlogTables (Tables)

/-! ## §1 THE VALUES -/

/-- the first loop is called at `tOff = P * primeStride`; every other name is the unit's own -/
def loopValues (v : String → Nat) : String → Nat
  | "tOff" => v "P" * v "primeStride"
  | s => v s

theorem loopValues_tOff (v : String → Nat) : loopValues v "tOff" = v "P" * v "primeStride" := rfl

theorem loopValues_ne (v : String → Nat) (s : String) (h : s ≠ "tOff") :
    loopValues v s = v s := by
  simp [loopValues, h]

/-- one release trip's record width: both halves of the power-product release -/
def relStride (v : String → Nat) : Nat :=
  2 ^ (v "w1" / 2) + 2 ^ (v "w1" - v "w1" / 2) - v "w1" - 2

/-- the dlog readout band starts after the first loop's `W1` trips -/
def mzBase (v : String → Nat) : Nat := v "cb" + v "W1" * recordStride v

/-- the release band of window `j` -/
def relBase (v : String → Nat) (j : Nat) : Nat := mzBase v + v "D" + j * relStride v

/-- the unit's whole declared record band -/
def tailWidth (v : String → Nat) : Nat :=
  v "W1" * recordStride v + v "D" + v "W1" * relStride v

theorem relStride_split (v : String → Nat) (h1 : 1 ≤ v "w1" / 2) (h2 : 1 ≤ v "w1" - v "w1" / 2) :
    relStride v = (2 ^ (v "w1" / 2) - v "w1" / 2 - 1)
      + (2 ^ (v "w1" - v "w1" / 2) - (v "w1" - v "w1" / 2) - 1) := by
  have hL : v "w1" / 2 + 1 ≤ 2 ^ (v "w1" / 2) := Nat.succ_le_of_lt Nat.lt_two_pow_self
  have hH : (v "w1" - v "w1" / 2) + 1 ≤ 2 ^ (v "w1" - v "w1" / 2) :=
    Nat.succ_le_of_lt Nat.lt_two_pow_self
  unfold relStride
  omega

/-! ## §2 THE FIRST LOOP'S COMMAND AVOIDS EVERY WIRE ABOVE ITS OWN RECORD BAND -/

/-- ★ the whole first-loop command avoids every wire at or above `cb + W1 * recordStride`
(the coherent row's own frame lemma). -/
theorem loop1_command_avoids (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hr : SProp'.holds gDefs F c gL1Req.requires) (aenv : ArrEnv) (q : Nat)
    (hq : v "cb" + v "W1" * recordStride v ≤ q) :
    ComAvoids q (HoareLoop1Lowering.command v aenv) :=
  HoareLoop1Contract.command_avoids_above F c v hv hr aenv q hq

/-! ## §3 THE PARSED BODY, PINNED -/

def body : Circ := match GadgetEnv.find gGadgets "tailAfterPrimes" with
  | some d => d.body
  | none => .skip

theorem params_shape : (GadgetEnv.find gGadgets "tailAfterPrimes").map (fun d ↦ d.params)
    = some ["cb"] := rfl

/-- the substituted body: the one parameter `cb` becomes a literal at the call -/
def bodyAt (cbv : Nat) : Circ := body.substE [("cb", .lit cbv)]

def strideE : GExpr :=
  .sub (.add (.sub (.pow (.lit 2) (.var "w1")) (.var "w1")) (.mul (.lit 2) (.var "D"))) (.lit 2)
def kLE : GExpr := .div (.var "w1") (.lit 2)
def kHE : GExpr := .sub (.var "w1") kLE
def ppHighE : GExpr := .add (.var "ppBase") (.pow (.lit 2) kLE)
def relStrideE : GExpr :=
  .sub (.sub (.add (.pow (.lit 2) kLE) (.pow (.lit 2) kHE)) (.var "w1")) (.lit 2)
def phaseOffE : GExpr :=
  .add (.mul (.mul (.var "j") (.pow (.lit 2) (.var "w1"))) (.lit 4096))
    (.mul (.var "b") (.pow (.lit 2) kLE))

def loopArgsAt (cbv : Nat) : List GExpr :=
  [.var "W1", .var "w1", .var "m", .var "D", .var "expBase", .var "dlogBase", .var "addrBase",
    .var "ppBase", .mul (.var "P") (.var "primeStride"), .lit cbv]
def mzBaseE (cbv : Nat) : GExpr := .add (.lit cbv) (.mul (.var "W1") strideE)
def mzRecE (cbv : Nat) : GExpr := .add (mzBaseE cbv) (.var "b")
def mzWireE : GExpr := .add (.add (.var "dlogBase") (.lit 1)) (.mul (.lit 3) (.var "b"))
def relBaseE (cbv : Nat) : GExpr :=
  .add (.add (mzBaseE cbv) (.var "D")) (.mul (.var "j") relStrideE)
def relBase2E (cbv : Nat) : GExpr :=
  .sub (.sub (.add (relBaseE cbv) (.pow (.lit 2) kLE)) kLE) (.lit 1)

def mzLoopAt (cbv : Nat) : Circ :=
  .forRange "b" (.lit 0) (.var "D")
    (.seq (.measure mzWireE (mzRecE cbv)) (.cif (mzRecE cbv) (.X mzWireE)))
def phaseLoopAt (cbv : Nat) : Circ :=
  .forRange "b" (.lit 0) (.var "D") (.cif (mzRecE cbv)
    (.call "maskedPhaseFlips" [kLE, kHE, .var "ppBase", ppHighE, phaseOffE] .idM))
def windowAt (cbv : Nat) : Circ :=
  .seq copyCall (.seq (.call "powerProduct" [kLE, .var "addrBase", .var "ppBase"] .idM)
    (.seq (.call "powerProduct" [kHE, .add (.var "addrBase") kLE, ppHighE] .idM)
      (.seq (phaseLoopAt cbv)
        (.seq (.call "powerProductRelease"
            [kLE, .var "addrBase", .var "ppBase", relBaseE cbv] .idM)
          (.seq (.call "powerProductRelease"
              [kHE, .add (.var "addrBase") kLE, ppHighE, relBase2E cbv] .idM) copyCall)))))

theorem bodyAt_shape (cbv : Nat) : bodyAt cbv = .seq (.call "gLoop1" (loopArgsAt cbv) .idM)
    (.seq (mzLoopAt cbv) (.forRange "j" (.lit 0) (.var "W1") (windowAt cbv))) := rfl

/-- the window is the tail-window module's window body with `cb` substituted -/
theorem windowAt_eq (cbv : Nat) : windowAt cbv = windowBody.substE [("cb", .lit cbv)] := rfl

/-! ## §4 THE FIRST LOOP, LOWERED AT ITS SUBSTITUTED BODY -/

def loopParams : List String :=
  ["W1", "w1", "m", "D", "expBase", "dlogBase", "addrBase", "ppBase", "tOff", "cb"]

theorem loop1_defines : ∃ d : GadgetDef, GadgetEnv.find gGadgets "gLoop1" = some d ∧
    d.params = loopParams ∧ d.body = HoareLoop1Lowering.body := ⟨_, rfl, rfl, rfl⟩

def loopSubst (v : String → Nat) : List (String × GExpr) :=
  loopParams.zip (loopParams.map (fun s ↦ .lit (v s)))

theorem iteration_substE (v : String → Nat) :
    HoareLoop1CopyContract.iteration.substE (loopSubst v) =
      .seq (HoareLoop1CopyContract.copyStatement.substE (loopSubst v))
        (.seq (HoareLoop1Lowering.ppStatement.substE (loopSubst v))
          (.seq (HoareLoop1Lowering.tableStatement.substE (loopSubst v))
            (.seq (HoareLoop1AdderContract.adderStatement.substE (loopSubst v))
              (.seq (HoareLoop1ReadoutContract.readoutStatement.substE (loopSubst v))
                (.seq (HoareLoop1Lowering.ventStatement.substE (loopSubst v))
                  (.seq (HoareLoop1Lowering.releaseStatement.substE (loopSubst v))
                    (HoareLoop1CopyContract.uncopyStatement.substE (loopSubst v)))))))) := by
  rw [HoareLoop1Lowering.iteration_shape]; rfl

theorem copy_substE_values (v : String → Nat) (j : Nat) (env : VarEnv) (aenv : ArrEnv) :
    (HoareLoop1CopyContract.args.map (GExpr.subst (loopSubst v))).map
        (fun e ↦ e.eval (("j", j) :: env) aenv) =
      [HoareLoop1CopyContract.values v j "n", HoareLoop1CopyContract.values v j "cStride",
        HoareLoop1CopyContract.values v j "cBase", HoareLoop1CopyContract.values v j "tStride",
        HoareLoop1CopyContract.values v j "tBase"] := by
  simp [HoareLoop1CopyContract.args, HoareTailWindow.copyWidth, FormalRV.Symbolic.NExpr.subst, nexpr_eval,
    loopSubst, loopParams, HoareLoop1CopyContract.values, HoareLoop1CopyContract.width]
  split <;> omega

/-- the loop's substitution has no entry for a loop variable, so the body filters are inert -/
theorem loopSubst_filter_b (v : String → Nat) :
    (loopSubst v).filter (fun p ↦ p.1 != "b") = loopSubst v := by
  first | rfl | simp [loopSubst, loopParams]
theorem loopSubst_filter_S (v : String → Nat) :
    (loopSubst v).filter (fun p ↦ p.1 != "S") = loopSubst v := by
  first | rfl | simp [loopSubst, loopParams]
theorem loopSubst_filter_jOut (v : String → Nat) :
    (loopSubst v).filter (fun p ↦ p.1 != "jOut") = loopSubst v := by
  first | rfl | simp [loopSubst, loopParams]

/-- one substituted `Z` cell of the vent -/
theorem zcell_substE_lower (G : Nat) (v : String → Nat) (j : Nat) (aenv : ArrEnv)
    (eenv venv : VarEnv) (b S : Nat)
    (hS : ((GExpr.var "S").subst (loopSubst v)).eval eenv aenv = S)
    (hb : ((GExpr.var "b").subst (loopSubst v)).eval eenv aenv = b)
    (hcube : (HoareLoop1Lowering.cubeE.subst (loopSubst v)).eval eenv aenv =
      v "tOff" + j * 2 ^ v "w1")
    (hpb : ((GExpr.var "ppBase").subst (loopSubst v)).eval eenv aenv = v "ppBase") :
    (elabAt gGadgets aenv (G + 2) eenv (HoareLoop1Lowering.zCell.substE (loopSubst v))).toBaseCom
      aenv (v "dim") venv 0
      = some (if (arrAt aenv "Tanf" (v "tOff" + j * 2 ^ v "w1" + S)).testBit b
          then Com.embedU (BaseUCom.Rz (-Real.pi) (v "ppBase" + S)) else Com.cskip) := by
  have hguard : ((GPred.testBit (.idx "Tanf" (.add HoareLoop1Lowering.cubeE (.var "S")))
      (.var "b")).subst (loopSubst v)).eval eenv aenv
      = (arrAt aenv "Tanf" (v "tOff" + j * 2 ^ v "w1" + S)).testBit b := by
    show Nat.testBit (arrAt aenv "Tanf"
      ((HoareLoop1Lowering.cubeE.subst (loopSubst v)).eval eenv aenv +
        ((GExpr.var "S").subst (loopSubst v)).eval eenv aenv))
      (((GExpr.var "b").subst (loopSubst v)).eval eenv aenv) = _
    rw [hcube, hS, hb]
  show (elabAt gGadgets aenv (G + 2) eenv (.ite ((GPred.testBit (.idx "Tanf"
    (.add HoareLoop1Lowering.cubeE (.var "S"))) (.var "b")).subst (loopSubst v))
    (.Rz ((GExpr.add (.var "ppBase") (.var "S")).subst (loopSubst v))
      ((GExpr.lit 0).subst (loopSubst v))) .skip)).toBaseCom aenv (v "dim") venv 0 = _
  rw [elab_ite, hguard]
  by_cases h : (arrAt aenv "Tanf" (v "tOff" + j * 2 ^ v "w1" + S)).testBit b
  · rw [if_pos h, if_pos h, elab_Rz]
    have h1 : ((GExpr.add (.var "ppBase") (.var "S")).subst (loopSubst v)).eval eenv aenv
        = v "ppBase" + S := by
      show ((GExpr.var "ppBase").subst (loopSubst v)).eval eenv aenv +
        ((GExpr.var "S").subst (loopSubst v)).eval eenv aenv = _
      rw [hpb, hS]
    have h0 : ((GExpr.lit 0).subst (loopSubst v)).eval eenv aenv = 0 := rfl
    rw [h1, h0]
    show some (Com.embedU (BaseUCom.Rz
      (-(Real.pi / (2 : ℝ) ^ ((GExpr.lit 0).eval venv aenv)))
      (0 + (GExpr.lit (v "ppBase" + S)).eval venv aenv))) = _
    simp only [nexpr_eval, pow_zero, div_one, Nat.zero_add]
  · rw [if_neg h, if_neg h]
    rfl

/-- the substituted vent loop -/
theorem vent_substE_lower (G : Nat) (v : String → Nat) (j : Nat) (aenv : ArrEnv)
    (env : VarEnv) (hD : 2 ≤ v "D") :
    (elabAt gGadgets aenv (G + 5) (("j", j) :: env)
      (HoareLoop1Lowering.ventStatement.substE (loopSubst v))).toBaseCom
        aenv (v "dim") (("j", j) :: env) 0
      = some (HoareLoop1Lowering.ventCommand v j aenv) := by
  have hp : v "w1" < 2 ^ v "w1" := Nat.lt_two_pow_self
  rw [HoareLoop1Lowering.parsed_vent]
  show (elabAt gGadgets aenv (G + 5) (("j", j) :: env)
    (.forRange "b" (.lit 0) ((GExpr.var "D").subst (loopSubst v))
      (.cif ((GExpr.add HoareLoop1Lowering.mxRecE (.var "b")).subst (loopSubst v))
        (.forRange "S" (.lit 0) ((GExpr.pow (.lit 2) (.var "w1")).subst (loopSubst v))
          (HoareLoop1Lowering.zCell.substE (loopSubst v)))))).toBaseCom
      aenv (v "dim") (("j", j) :: env) 0 = _
  rw [elab_forRange]
  have hcnt : ((GExpr.var "D").subst (loopSubst v)).eval (("j", j) :: env) aenv
      - (GExpr.lit 0).eval (("j", j) :: env) aenv = v "D" := by
    simp [FormalRV.Symbolic.NExpr.subst, nexpr_eval, loopSubst, loopParams]
  rw [hcnt, HoareLoop1Lowering.ventCommand, ← HoarePrimeLoopLowering.comAsc_eq_fold]
  refine ExE.toBaseCom_unrollAsc_lt aenv (("j", j) :: env) 0 _ _ (v "D") (fun b _ ↦ ?_)
  have hrec : ((GExpr.add HoareLoop1Lowering.mxRecE (.var "b")).subst (loopSubst v)).eval
      (("b", (GExpr.lit 0).eval (("j", j) :: env) aenv + b) :: ("j", j) :: env) aenv
      = HoareLoop1Lowering.mxBase v j + b := by
    simp [HoareLoop1Lowering.mxRecE, HoareLoop1Lowering.recE, HoareLoop1Lowering.strideE,
      FormalRV.Symbolic.NExpr.subst, nexpr_eval, loopSubst, loopParams, HoareLoop1Lowering.mxBase,
      HoareLoop1AdderContract.recordBase, recordStride]
    all_goals omega
  rw [elab_cif, hrec, show (GExpr.lit 0).eval (("j", j) :: env) aenv + b = b by simp [nexpr_eval]]
  refine toBaseCom_cif aenv (v "dim") _ _ _ _ ?_
  rw [elab_forRange]
  have hcnt2 : ((GExpr.pow (.lit 2) (.var "w1")).subst (loopSubst v)).eval
      (("b", b) :: ("j", j) :: env) aenv
      - (GExpr.lit 0).eval (("b", b) :: ("j", j) :: env) aenv = 2 ^ v "w1" := by
    simp [FormalRV.Symbolic.NExpr.subst, nexpr_eval, loopSubst, loopParams]
  rw [hcnt2, HoareLoop1Lowering.zRow, ← HoarePrimeLoopLowering.comAsc_eq_fold]
  refine ExE.toBaseCom_unrollAsc_lt aenv (("j", j) :: env) 0 _ _ (2 ^ v "w1") (fun S _ ↦ ?_)
  exact zcell_substE_lower G v j aenv _ _ b S (by simp [FormalRV.Symbolic.NExpr.subst, nexpr_eval, loopSubst,
    loopParams]) (by simp [FormalRV.Symbolic.NExpr.subst, nexpr_eval, loopSubst, loopParams])
    (by simp [HoareLoop1Lowering.cubeE, FormalRV.Symbolic.NExpr.subst, nexpr_eval, loopSubst, loopParams])
    (by simp [FormalRV.Symbolic.NExpr.subst, nexpr_eval, loopSubst, loopParams])

theorem iteration_instantiated_lower (G : Nat) (v : String → Nat) (j : Nat) (aenv : ArrEnv)
    (env : VarEnv) (hD : 2 ≤ v "D") :
    (elabAt gGadgets aenv (G + 26) (("j", j) :: env)
      (HoareLoop1CopyContract.iteration.substE (loopSubst v))).toBaseCom
        aenv (v "dim") (("j", j) :: env) 0
      = some (HoareLoop1Lowering.iterationCommand v j aenv) := by
  have hp : v "w1" < 2 ^ v "w1" := Nat.lt_two_pow_self
  have hcopy (H : Nat) :
      (elabAt gGadgets aenv (H + 3) (("j", j) :: env)
        (HoareLoop1CopyContract.copyStatement.substE (loopSubst v))).toBaseCom
          aenv (v "dim") (("j", j) :: env) 0 = some (HoareLoop1Lowering.copyCommand v j) := by
    rw [HoareLoop1CopyContract.parsed_copy]
    exact HoareCascadeContract.call_lower H (HoareLoop1CopyContract.values v j) aenv _ _
      (copy_substE_values v j env aenv)
  rw [iteration_substE, elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") _ 0 _ _ _ _ (hcopy (G + 22)) ?_
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") _ 0 _ _ _ _ ?_ ?_
  · -- the power product
    rw [HoareLoop1Lowering.parsed_pp]
    show (elabAt gGadgets aenv ((G + 17) + 7) _ (.call "powerProduct"
      [(GExpr.var "w1").subst (loopSubst v), (GExpr.var "addrBase").subst (loopSubst v),
        (GExpr.var "ppBase").subst (loopSubst v)] .idM)).toBaseCom _ _ _ _ = _
    exact HoareLoop1Lowering.pp_call_lower (G + 17) (v "dim") aenv _ _ _ _ (v "w1")
      (v "addrBase") (v "ppBase") (by simp [FormalRV.Symbolic.NExpr.subst, nexpr_eval, loopSubst, loopParams])
      (by simp [FormalRV.Symbolic.NExpr.subst, nexpr_eval, loopSubst, loopParams])
      (by simp [FormalRV.Symbolic.NExpr.subst, nexpr_eval, loopSubst, loopParams])
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") _ 0 _ _ _ _ ?_ ?_
  · -- the table
    rw [HoareLoop1Lowering.parsed_table]
    show (elabAt gGadgets aenv ((G + 19) + 4) _ (TableLoop.tblLoopCirc
      ((GExpr.var "w1").subst (loopSubst v)) ((GExpr.var "D").subst (loopSubst v))
      ((GExpr.var "ppBase").subst (loopSubst v)) ((GExpr.var "dlogBase").subst (loopSubst v))
      ((GExpr.lit 3).subst (loopSubst v))
      (HoareLoop1Lowering.cubeE.subst (loopSubst v)))).toBaseCom _ _ _ _ = _
    exact TableLoop.tbl_loop_lower (v "dim") (v "w1") (v "tOff" + j * 2 ^ v "w1") (v "ppBase")
      (v "dlogBase") 3 (v "D") (G + 19) _ _ _ _ _ _ aenv (("j", j) :: env) (("j", j) :: env)
      (by simp [FormalRV.Symbolic.NExpr.subst, nexpr_eval, loopSubst, loopParams])
      (fun x ↦ by simp [FormalRV.Symbolic.NExpr.subst, nexpr_eval, loopSubst, loopParams])
      (fun x y ↦ by simp [HoareLoop1Lowering.cubeE, FormalRV.Symbolic.NExpr.subst, nexpr_eval, loopSubst,
        loopParams])
      (fun x y ↦ by simp [FormalRV.Symbolic.NExpr.subst, nexpr_eval, loopSubst, loopParams])
      (fun x y ↦ by simp [FormalRV.Symbolic.NExpr.subst, nexpr_eval, loopSubst, loopParams])
      (fun x y ↦ by simp [FormalRV.Symbolic.NExpr.subst, nexpr_eval, loopSubst, loopParams])
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") _ 0 _ _ _ _ ?_ ?_
  · -- the placed adder
    rw [HoareLoop1AdderContract.parsed_adder]
    show (elabAt gGadgets aenv ((G + 21) + 1) _ (.embed _ _)).toBaseCom _ _ _ _ = _
    rw [elab_embed]
    have hoff : ((GExpr.var "dlogBase").subst (loopSubst v)).eval (("j", j) :: env) aenv
        = v "dlogBase" := by simp [FormalRV.Symbolic.NExpr.subst, nexpr_eval, loopSubst, loopParams]
    rw [hoff, Circ.toBaseCom, FormalRV.Symbolic.NExpr.eval, Nat.zero_add]
    show (elabAt gGadgets aenv ((G + 1) + 20) _ _).toBaseCom _ _ _ _ = _
    apply HoareAddNoCarryPlacement.call_lower _ _ _ _ (G + 1) _ aenv _
    simp [HoareLoop1AdderContract.adderArgs, FormalRV.Symbolic.NExpr.subst, nexpr_eval, loopSubst, loopParams,
      HoareLoop1AdderContract.recordBase, recordStride]
    all_goals omega
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") _ 0 _ _ _ _ ?_ ?_
  · -- the X-readout
    rw [HoareLoop1ReadoutContract.parsed_readout]
    show (elabAt gGadgets aenv ((G + 15) + 6) _ _).toBaseCom _ _ _ _ =
      some (HoareReadoutContracts.mxChain (v "dim") (v "dlogBase") 3
        (HoareLoop1Lowering.mxBase v j) (v "D"))
    apply HoareLoop1ReadoutContract.call_lower _ _ _ _ _ (G + 15) _ aenv _
    simp [HoareLoop1ReadoutContract.readoutArgs, HoareLoop1AdderContract.adderArgs, FormalRV.Symbolic.NExpr.subst,
      nexpr_eval, loopSubst, loopParams, HoareLoop1Lowering.mxBase,
      HoareLoop1AdderContract.recordBase, recordStride]
    all_goals generalize (2 : Nat) ^ v "w1" = P2 at hp ⊢
    all_goals generalize j * (P2 - v "w1" + 2 * v "D" - 2) = B
    all_goals omega
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") _ 0 _ _ _ _ (vent_substE_lower (G + 15) v j aenv env hD)
    ?_
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") _ 0 _ _ _ _ ?_ ?_
  · -- the release
    rw [HoareLoop1Lowering.parsed_release]
    show (elabAt gGadgets aenv ((G + 9) + 10) _ (.call "powerProductRelease"
      [(GExpr.var "w1").subst (loopSubst v), (GExpr.var "addrBase").subst (loopSubst v),
        (GExpr.var "ppBase").subst (loopSubst v),
        HoareLoop1Lowering.relRecE.subst (loopSubst v)] .idM)).toBaseCom _ _ _ _ =
      some (PPRelease.ppReleaseCom (v "dim") (v "w1") (v "addrBase") (v "ppBase")
        (HoareLoop1Lowering.relBase v j) PPRelease.lamCZ)
    refine HoareLoop1Lowering.release_call_lower (G + 9) (v "dim") aenv _ _ _ _ _ (v "w1")
      (v "addrBase") (v "ppBase") (HoareLoop1Lowering.relBase v j)
      (by simp [FormalRV.Symbolic.NExpr.subst, nexpr_eval, loopSubst, loopParams])
      (by simp [FormalRV.Symbolic.NExpr.subst, nexpr_eval, loopSubst, loopParams])
      (by simp [FormalRV.Symbolic.NExpr.subst, nexpr_eval, loopSubst, loopParams]) ?_
    simp [HoareLoop1Lowering.relRecE, HoareLoop1Lowering.recE, HoareLoop1Lowering.strideE,
      FormalRV.Symbolic.NExpr.subst, nexpr_eval, loopSubst, loopParams, HoareLoop1Lowering.relBase,
      HoareLoop1AdderContract.recordBase, recordStride]
    all_goals omega
  · rw [HoareLoop1CopyContract.parsed_uncopy]
    exact hcopy (G + 16)

theorem iteration_ground_26 : groundAfter gGadgets 26 HoareLoop1CopyContract.iteration = true := by
  decide

theorem iteration_substE_ground (v : String → Nat) :
    groundAfter gGadgets 26 (HoareLoop1CopyContract.iteration.substE (loopSubst v)) = true :=
  groundAfter_substE gGadgets 26 _ _ iteration_ground_26

theorem iteration_instantiated_lower_parent (G : Nat) (v : String → Nat) (j : Nat)
    (aenv : ArrEnv) (env : VarEnv) (hD : 2 ≤ v "D") :
    (elabAt gGadgets aenv (G + 26) (("j", j) :: env)
      (HoareLoop1CopyContract.iteration.substE (loopSubst v))).toBaseCom
        aenv (v "dim") env 0 = some (HoareLoop1Lowering.iterationCommand v j aenv) := by
  have hg : isGround (elabAt gGadgets aenv (G + 26) (("j", j) :: env)
      (HoareLoop1CopyContract.iteration.substE (loopSubst v))) = true := by
    rw [elab_ge_of_groundAfter gGadgets aenv 26 _ _ (iteration_substE_ground v) (by omega)]
    exact isGround_of_groundAfter gGadgets aenv 26 _ (iteration_substE_ground v) _
  rw [FormalRV.QParamSpec.Hoare.toBaseCom_env_congr _ hg (v "dim") aenv env (("j", j) :: env) 0]
  exact iteration_instantiated_lower G v j aenv env hD

/-- ★ the `gLoop1` call, at the tail's actual arguments, is the first-loop command at
`loopValues v` (the callee's own parameter values). -/
theorem loop1_call_lower (G : Nat) (v : String → Nat) (aenv : ArrEnv) (env : VarEnv)
    (hv : ∀ name, (GExpr.var name).eval env aenv = v name) (hD : 2 ≤ v "D") :
    (elabAt gGadgets aenv (G + 28) env (.call "gLoop1" (loopArgsAt (v "cb")) .idM)).toBaseCom
      aenv (v "dim") env 0 = some (HoareLoop1Lowering.command (loopValues v) aenv) := by
  obtain ⟨d, hd, hparams, hbody⟩ := loop1_defines
  rw [elab_call_idM gGadgets aenv (G + 27) env hd _ rfl, hparams, hbody]
  have hargs : (loopArgsAt (v "cb")).map (fun e ↦ GExpr.lit (e.eval env aenv)) =
      loopParams.map (fun s ↦ .lit (loopValues v s)) := by
    simp only [nexpr_eval] at hv
    simp [loopArgsAt, loopParams, nexpr_eval, hv, loopValues]
  rw [hargs]
  change (elabAt gGadgets aenv (G + 27) env
    (HoareLoop1Lowering.body.substE (loopSubst (loopValues v)))).toBaseCom
      aenv (v "dim") env 0 = _
  rw [HoareLoop1Lowering.body_shape]
  show (elabAt gGadgets aenv ((G + 26) + 1) env (.forRange "j" (.lit 0) (.lit (v "W1"))
    (HoareLoop1CopyContract.iteration.substE (loopSubst (loopValues v))))).toBaseCom
      aenv (v "dim") env 0 = _
  rw [elab_forRange]
  simp only [nexpr_eval, Nat.sub_zero, Nat.zero_add]
  rw [HoareLoop1Lowering.command, ← HoarePrimeLoopLowering.comAsc_eq_fold]
  exact ExE.toBaseCom_unrollAsc_lt aenv env 0 _ _ (v "W1")
    (fun j _ ↦ iteration_instantiated_lower_parent G (loopValues v) j aenv env hD)


/-! ## §5 THE DLOG READOUT LOOP, LOWERED -/

theorem eval_var_cons_ne (env : VarEnv) (aenv : ArrEnv) (name s : String) (x : Nat)
    (h : name ≠ s) :
    (GExpr.var name).eval ((s, x) :: env) aenv = (GExpr.var name).eval env aenv := by
  simp [nexpr_eval, h, Ne.symm h]

theorem eval_var_cons_self (env : VarEnv) (aenv : ArrEnv) (s : String) (x : Nat) :
    (GExpr.var s).eval ((s, x) :: env) aenv = x := by
  simp [nexpr_eval]

theorem mz_loop_lower (G : Nat) (v : String → Nat) (aenv : ArrEnv) (env : VarEnv)
    (hv : ∀ name, (GExpr.var name).eval env aenv = v name) :
    (elabAt gGadgets aenv (G + 4) env (mzLoopAt (v "cb"))).toBaseCom aenv (v "dim") env 0
      = some (MzOutcomes.mzChain (v "dim") (v "dlogBase" + 1) 3 (mzBase v) (v "D")) := by
  have hD := hv "D"
  simp only [nexpr_eval] at hv hD
  unfold mzLoopAt
  rw [elab_forRange]
  simp only [nexpr_eval, hD, Nat.sub_zero]
  apply ExE.toBaseCom_unrollAsc_lt aenv env 0 _ (MzOutcomes.mzCell (v "dim") (v "dlogBase" + 1) 3
    (mzBase v)) (v "D")
  intro k _
  have hq : mzWireE.eval (("b", 0 + k) :: env) aenv = v "dlogBase" + 1 + 3 * k := by
    simp [mzWireE, nexpr_eval, hv]
  have hr : (mzRecE (v "cb")).eval (("b", 0 + k) :: env) aenv = mzBase v + k := by
    simp [mzRecE, mzBaseE, strideE, nexpr_eval, hv, mzBase, recordStride]
  rw [elab_seq, elab_measure, elab_cif, elab_X, hq, hr]
  exact toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _ (toBaseCom_measure aenv (v "dim") env _ _)
    (toBaseCom_cif aenv (v "dim") env _ _ _ (toBaseCom_X aenv (v "dim") env _))

/-! ## §6 ONE WINDOW, LOWERED -/

/-- the phase-flip table offset of window `j`, record `b` -/
def phaseOff (v : String → Nat) (j b : Nat) : Nat := j * 2 ^ v "w1" * 4096 + b * 2 ^ (v "w1" / 2)

noncomputable def phaseCell (v : String → Nat) (tb : Nat → Nat) (j b : Nat) : BaseCom (v "dim") :=
  Com.meas (mzBase v + b)
    (FormalRV.Audit.GidneyEkera2021.SemanticProof.mpfCom (v "dim")
      (fun i k ↦ Nat.testBit (tb (phaseOff v j b + i)) k) (v "ppBase")
      (v "ppBase" + 2 ^ (v "w1" / 2)) (2 ^ (v "w1" / 2)) (2 ^ (v "w1" - v "w1" / 2)))
    Com.cskip

noncomputable def phaseCom (v : String → Nat) (tb : Nat → Nat) (j : Nat) : BaseCom (v "dim") :=
  (List.range (v "D")).foldl (fun acc b ↦ Com.useq acc (phaseCell v tb j b)) Com.cskip

noncomputable def ppLow (v : String → Nat) : BaseCom (v "dim") :=
  LookupPP.ppCom (v "dim") (v "addrBase") (v "ppBase") (v "w1" / 2)

noncomputable def ppHigh (v : String → Nat) : BaseCom (v "dim") :=
  LookupPP.ppCom (v "dim") (v "addrBase" + v "w1" / 2) (v "ppBase" + 2 ^ (v "w1" / 2))
    (v "w1" - v "w1" / 2)

noncomputable def relLow (v : String → Nat) (j : Nat) : BaseCom (v "dim") :=
  PPRelease.ppReleaseCom (v "dim") (v "w1" / 2) (v "addrBase") (v "ppBase") (relBase v j)
    PPRelease.lamCZ

noncomputable def relHigh (v : String → Nat) (j : Nat) : BaseCom (v "dim") :=
  PPRelease.ppReleaseCom (v "dim") (v "w1" - v "w1" / 2) (v "addrBase" + v "w1" / 2)
    (v "ppBase" + 2 ^ (v "w1" / 2)) (relBase v j + 2 ^ (v "w1" / 2) - v "w1" / 2 - 1)
    PPRelease.lamCZ

noncomputable def windowCom (v : String → Nat) (tb : Nat → Nat) (j : Nat) : BaseCom (v "dim") :=
  .useq (HoareLoop1Lowering.copyCommand v j)
    (.useq (ppLow v) (.useq (ppHigh v) (.useq (phaseCom v tb j)
      (.useq (relLow v j) (.useq (relHigh v j) (HoareLoop1Lowering.copyCommand v j))))))

theorem pp_defines : ∃ d : GadgetDef, GadgetEnv.find gGadgets "powerProduct" = some d :=
  ⟨_, rfl⟩

theorem release_defines : ∃ d : GadgetDef, GadgetEnv.find gGadgets "powerProductRelease" = some d
    := ⟨_, rfl⟩

/-- the power-product call at general argument expressions -/
theorem pp_call_lower (G : Nat) (v : String → Nat) (aenv : ArrEnv) (env : VarEnv)
    (kE abE pbE : GExpr) (k ab pb : Nat) (hk : kE.eval env aenv = k)
    (hab : abE.eval env aenv = ab) (hpb : pbE.eval env aenv = pb) :
    (elabAt gGadgets aenv (G + 7) env (.call "powerProduct" [kE, abE, pbE] .idM)).toBaseCom
      aenv (v "dim") env 0 = some (LookupPP.ppCom (v "dim") ab pb k) := by
  obtain ⟨d, hd⟩ := pp_defines
  have hc : elabAt gGadgets aenv (G + 7) env (.call "powerProduct" [kE, abE, pbE] .idM)
      = elabAt gGadgets aenv (G + 7) env (.call "powerProduct" [.lit k, .lit ab, .lit pb]
          .idM) := by
    rw [elab_call_idM gGadgets aenv (G + 6) env hd _ rfl,
      elab_call_idM gGadgets aenv (G + 6) env hd _ rfl]
    simp only [List.map_cons, List.map_nil, hk, hab, hpb, nexpr_eval]
  rw [hc]
  change (elabAt gGadgets aenv (G + 6) env
    (LookupPP.ppLoopE (.lit k) (.lit ab) (.lit pb))).toBaseCom aenv (v "dim") env 0 = _
  exact LookupPP.g25_pp_lower (v "dim") ab pb k G (.lit k) (.lit ab) (.lit pb) aenv env rfl rfl rfl
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- the release call at general argument expressions -/
theorem release_call_lower (G : Nat) (v : String → Nat) (aenv : ArrEnv) (env : VarEnv)
    (kE abE pbE cbE : GExpr) (k ab pb cbv : Nat) (hk : kE.eval env aenv = k)
    (hab : abE.eval env aenv = ab) (hpb : pbE.eval env aenv = pb) (hcb : cbE.eval env aenv = cbv) :
    (elabAt gGadgets aenv (G + 10) env
      (.call "powerProductRelease" [kE, abE, pbE, cbE] .idM)).toBaseCom aenv (v "dim") env 0
      = some (PPRelease.ppReleaseCom (v "dim") k ab pb cbv PPRelease.lamCZ) := by
  obtain ⟨d, hd⟩ := release_defines
  have hc : elabAt gGadgets aenv (G + 10) env (.call "powerProductRelease" [kE, abE, pbE, cbE] .idM)
      = elabAt gGadgets aenv (G + 10) env
        (.call "powerProductRelease" [.lit k, .lit ab, .lit pb, .lit cbv] .idM) := by
    rw [elab_call_idM gGadgets aenv (G + 9) env hd _ rfl,
      elab_call_idM gGadgets aenv (G + 9) env hd _ rfl]
    simp only [List.map_cons, List.map_nil, hk, hab, hpb, hcb, nexpr_eval]
  rw [hc]
  exact HoarePowerProductRelease.parsed_call_lower G (v "dim") k ab pb cbv aenv env

/-- the masked phase flips, on the Gidney gadget table (the same gadget as GE2021's) -/
theorem mpf_call_lower (f : Nat) (v : String → Nat) (aenv : ArrEnv) (eenv venv : VarEnv)
    (tb : Nat → Nat) (hT : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
    (kLE' kHE' plE phE toE : GExpr) (kL kH ppLow' ppHigh' tOff : Nat)
    (hkL : kLE'.eval eenv aenv = kL) (hkH : kHE'.eval eenv aenv = kH)
    (hpl : plE.eval eenv aenv = ppLow') (hph : phE.eval eenv aenv = ppHigh')
    (hto : toE.eval eenv aenv = tOff) :
    (elabAt gGadgets aenv (f + 6) eenv
        (Circ.call "maskedPhaseFlips" [kLE', kHE', plE, phE, toE] .idM)).toBaseCom
          aenv (v "dim") venv 0
      = some (FormalRV.Audit.GidneyEkera2021.SemanticProof.mpfCom (v "dim")
          (fun i j ↦ Nat.testBit (tb (tOff + i)) j) ppLow' ppHigh' (2 ^ kL) (2 ^ kH)) :=
  FormalRV.Audit.GidneyEkera2021.SemanticProof.mpf_arg_lower gGadgets ⟨_, rfl, rfl, rfl⟩ (v "dim")
    f aenv eenv venv
    kLE' kHE' plE phE toE .idM rfl tb hT kL kH ppLow' ppHigh' tOff hkL hkH hpl hph hto

theorem window_lower (G : Nat) (v : String → Nat) (aenv : ArrEnv) (env : VarEnv) (j : Nat)
    (tb : Nat → Nat) (hT : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
    (hvj : (GExpr.var "j").eval env aenv = j)
    (hv : ∀ name, name ≠ "j" → (GExpr.var name).eval env aenv = v name) :
    (elabAt gGadgets aenv (G + 17) env (windowAt (v "cb"))).toBaseCom aenv (v "dim") env 0
      = some (windowCom v tb j) := by
  have hw1 : v "w1" < 2 ^ v "w1" := Nat.lt_two_pow_self
  have hW1 := hv "W1" (by decide)
  have hw := hv "w1" (by decide)
  have hD := hv "D" (by decide)
  have hab := hv "addrBase" (by decide)
  have hpb := hv "ppBase" (by decide)
  have hexp := hv "expBase" (by decide)
  have hm := hv "m" (by decide)
  simp only [nexpr_eval] at hW1 hw hD hab hpb hexp hm hvj
  have hcopy (H : Nat) : (elabAt gGadgets aenv (H + 3) env copyCall).toBaseCom
      aenv (v "dim") env 0 = some (HoareLoop1Lowering.copyCommand v j) := by
    rw [HoareTailWindow.parsed_copy]
    apply HoareCascadeContract.call_lower H (HoareLoop1CopyContract.values v j) aenv env
    simp [HoareTailWindow.copyWidth, nexpr_eval, hw, hm, hexp, hab, hvj,
      HoareLoop1CopyContract.values, HoareLoop1CopyContract.width]
    split <;> omega
  have hkL : kLE.eval env aenv = v "w1" / 2 := by simp [kLE, nexpr_eval, hw]
  have hkH : kHE.eval env aenv = v "w1" - v "w1" / 2 := by simp [kHE, kLE, nexpr_eval, hw]
  have hab2 : (GExpr.add (.var "addrBase") kLE).eval env aenv = v "addrBase" + v "w1" / 2 := by
    simp [kLE, nexpr_eval, hw, hab]
  have hph : ppHighE.eval env aenv = v "ppBase" + 2 ^ (v "w1" / 2) := by
    simp [ppHighE, kLE, nexpr_eval, hw, hpb]
  have hrel : (relBaseE (v "cb")).eval env aenv = relBase v j := by
    simp [relBaseE, mzBaseE, strideE, relStrideE, kLE, kHE, nexpr_eval, hW1, hw, hD, hvj, relBase,
      mzBase, recordStride, relStride]
  have hrel2 : (relBase2E (v "cb")).eval env aenv
      = relBase v j + 2 ^ (v "w1" / 2) - v "w1" / 2 - 1 := by
    simp only [relBase2E, nexpr_eval, hrel, hkL]
  unfold windowAt
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _ (hcopy (G + 13)) ?_
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _
    (pp_call_lower (G + 8) v aenv env _ _ _ _ _ _ hkL hab hpb) ?_
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _
    (pp_call_lower (G + 7) v aenv env _ _ _ _ _ _ hkH hab2 hph) ?_
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _ ?_ ?_
  · -- the record-conditioned phase flips
    unfold phaseLoopAt
    rw [elab_forRange]
    simp only [nexpr_eval, hD, Nat.sub_zero]
    rw [phaseCom, ← HoarePrimeLoopLowering.comAsc_eq_fold]
    apply ExE.toBaseCom_unrollAsc_lt aenv env 0 _ (phaseCell v tb j) (v "D")
    intro b _
    have hrec : (mzRecE (v "cb")).eval (("b", 0 + b) :: env) aenv = mzBase v + b := by
      simp [mzRecE, mzBaseE, strideE, nexpr_eval, hW1, hw, hD, mzBase, recordStride]
    rw [elab_cif, hrec]
    apply toBaseCom_cif aenv (v "dim") env _ _ _
    apply mpf_call_lower (G + 5) v aenv _ env tb hT kLE kHE (.var "ppBase") ppHighE phaseOffE
      (v "w1" / 2) (v "w1" - v "w1" / 2) (v "ppBase") (v "ppBase" + 2 ^ (v "w1" / 2))
      (phaseOff v j b)
    · simp [kLE, nexpr_eval, hw]
    · simp [kHE, kLE, nexpr_eval, hw]
    · simp [nexpr_eval, hpb]
    · simp [ppHighE, kLE, nexpr_eval, hw, hpb]
    · simp [phaseOffE, kLE, nexpr_eval, hw, hvj, phaseOff]
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _
    (release_call_lower (G + 2) v aenv env _ _ _ _ _ _ _ _ hkL hab hpb hrel) ?_
  rw [elab_seq]
  exact toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _
    (release_call_lower (G + 1) v aenv env _ _ _ _ _ _ _ _ hkH hab2 hph hrel2) (hcopy (G + 8))

theorem window_ground : groundAfter gGadgets 16 windowBody = true := by decide

theorem windowAt_ground (cbv : Nat) : groundAfter gGadgets 16 (windowAt cbv) = true := by
  rw [windowAt_eq]
  exact groundAfter_substE gGadgets 16 _ _ window_ground

theorem window_lower_parent (G : Nat) (v : String → Nat) (aenv : ArrEnv) (env : VarEnv) (j : Nat)
    (tb : Nat → Nat) (hT : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
    (hv : ∀ name, (GExpr.var name).eval env aenv = v name) :
    (elabAt gGadgets aenv (G + 17) (("j", 0 + j) :: env) (windowAt (v "cb"))).toBaseCom
      aenv (v "dim") env 0 = some (windowCom v tb j) := by
  have hg : isGround (elabAt gGadgets aenv (G + 17) (("j", 0 + j) :: env) (windowAt (v "cb")))
      = true := by
    rw [elab_ge_of_groundAfter gGadgets aenv 16 _ _ (windowAt_ground (v "cb")) (by omega)]
    exact isGround_of_groundAfter gGadgets aenv 16 _ (windowAt_ground (v "cb")) _
  rw [FormalRV.QParamSpec.Hoare.toBaseCom_env_congr _ hg (v "dim") aenv env (("j", 0 + j) :: env) 0]
  apply window_lower G v aenv _ j tb hT
  · simp [nexpr_eval]
  · intro name hn
    rw [eval_var_cons_ne _ _ _ _ _ hn]
    exact hv name

/-! ## §7 THE WHOLE PARSED CALL -/

noncomputable def command (v : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat) : BaseCom (v "dim") :=
  .useq (HoareLoop1Lowering.command (loopValues v) aenv)
    (.useq (MzOutcomes.mzChain (v "dim") (v "dlogBase" + 1) 3 (mzBase v) (v "D"))
      ((List.range (v "W1")).foldl (fun acc j ↦ Com.useq acc (windowCom v tb j)) Com.cskip))

theorem tail_defines : ∃ d : GadgetDef, GadgetEnv.find gGadgets "tailAfterPrimes" = some d ∧
    d.params = ["cb"] ∧ d.body = body := ⟨_, rfl, rfl, rfl⟩

/-- ★ the parsed call `tailAfterPrimes(cb)` lowers to the command above. -/
theorem call_lower (G : Nat) (v : String → Nat) (aenv : ArrEnv) (env : VarEnv) (tb : Nat → Nat)
    (hT : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
    (hv : ∀ name, (GExpr.var name).eval env aenv = v name) (hD : 2 ≤ v "D")
    (cbE : GExpr) (hcb : cbE.eval env aenv = v "cb") :
    (elabAt gGadgets aenv (G + 30) env (.call "tailAfterPrimes" [cbE] .idM)).toBaseCom
      aenv (v "dim") env 0 = some (command v aenv tb) := by
  obtain ⟨d, hd, hp, hb⟩ := tail_defines
  rw [elab_call_idM gGadgets aenv (G + 29) env hd _ rfl, hp, hb]
  simp only [List.map_cons, List.map_nil, hcb, List.zip_cons_cons, List.zip_nil_right]
  change (elabAt gGadgets aenv (G + 29) env (bodyAt (v "cb"))).toBaseCom aenv (v "dim") env 0 = _
  rw [bodyAt_shape, elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _ (loop1_call_lower G v aenv env hv hD) ?_
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _ (mz_loop_lower (G + 23) v aenv env hv) ?_
  rw [elab_forRange]
  have hW := hv "W1"
  simp only [nexpr_eval] at hW
  simp only [nexpr_eval, hW, Nat.sub_zero]
  rw [← HoarePrimeLoopLowering.comAsc_eq_fold]
  exact ExE.toBaseCom_unrollAsc_lt aenv env 0 _ (windowCom v tb) (v "W1")
    (fun j _ ↦ window_lower_parent (G + 9) v aenv env j tb hT hv)


/-! ## §8 THE ROW'S `requires`, DECODED -/

/-- the row is stated at the first-loop contract's fuel (the callee row is consumed at it) -/
def tailFuel (F : Nat) (v : String → Nat) : Nat :=
  HoareLoop1LookupAgreement.fuel (F + v "W1" + 2) v

theorem tailFuel_eq (F : Nat) (v : String → Nat) :
    HoareLoop1Contract.fuel F (loopValues v) = tailFuel F v := rfl

structure Layout (v : String → Nat) : Prop where
  half_pos : 0 < v "w1" / 2
  half_pos' : 0 < v "w1" - v "w1" / 2
  adder_width : 2 ≤ v "D"
  windows_pos : 0 < v "W1"
  covers : v "m" ≤ v "W1" * v "w1"
  last_window : v "W1" * v "w1" < v "m" + v "w1"
  exp_dlog : v "expBase" + v "m" ≤ v "dlogBase"
  dlog_addr : v "dlogBase" + 3 * v "D" ≤ v "addrBase"
  addr_pp : v "addrBase" + v "w1" ≤ v "ppBase"
  pp_dim : v "ppBase" + 2 ^ v "w1" ≤ v "dim"
  records_fit : v "cb" + tailWidth v ≤ v "recTop"
  pp_top : v "ppBase" + 2 ^ v "w1" ≤ v "top"
  top_cb : v "top" ≤ v "cb"
  rec_dim : v "recTop" ≤ v "dim"
  off_zero : v "offL1" = 0

/-- the record-band width expression of the parsed row -/
def widthE : SExpr :=
  (((SExpr.var "cb").add ((SExpr.var "W1").mul HoareLoop1Contract.strideExpr)).add
    (SExpr.var "D")).add ((SExpr.var "W1").mul
      (((((SExpr.lit 2).pow ((SExpr.var "w1").fdiv (SExpr.lit 2))).add
        ((SExpr.lit 2).pow ((SExpr.var "w1").sub ((SExpr.var "w1").fdiv (SExpr.lit 2))))).sub
          (SExpr.var "w1")).sub (SExpr.lit 2)))

theorem width_value (f : Nat) (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hD : 2 ≤ v "D") :
    SExpr.evalF gDefs f c widthE = ((v "cb" + tailWidth v : Nat) : ℂ) := by
  have vv (s : String) := valN_var gDefs f c s (v s) (hv s)
  have h1 : v "w1" < 2 ^ v "w1" := Nat.lt_two_pow_self
  have hL : v "w1" / 2 < 2 ^ (v "w1" / 2) := Nat.lt_two_pow_self
  have hH : v "w1" - v "w1" / 2 < 2 ^ (v "w1" - v "w1" / 2) := Nat.lt_two_pow_self
  have hstride : SExpr.evalF gDefs f c HoareLoop1Contract.strideExpr = (recordStride v : ℂ) :=
    valN_sub _ _ _ _ _ _ 2 (valN_add _ _ _ _ _ _ _
      (valN_sub _ _ _ _ _ _ _ (valN_pow _ _ _ _ _ 2 (v "w1") (valN_lit _ _ _ _) (vv "w1"))
        (vv "w1") (by omega))
      (valN_mul _ _ _ _ _ _ _ (valN_lit _ _ _ _) (vv "D"))) (valN_lit _ _ _ _) (by omega)
  have hrel : SExpr.evalF gDefs f c (((((SExpr.lit 2).pow ((SExpr.var "w1").fdiv (SExpr.lit 2))).add
      ((SExpr.lit 2).pow ((SExpr.var "w1").sub ((SExpr.var "w1").fdiv (SExpr.lit 2))))).sub
        (SExpr.var "w1")).sub (SExpr.lit 2)) = (relStride v : ℂ) := by
    have hd : SExpr.evalF gDefs f c ((SExpr.var "w1").fdiv (SExpr.lit 2)) = ((v "w1" / 2 : Nat) :
        ℂ) :=
      valN_fdiv _ _ _ _ _ _ 2 (vv "w1") (valN_lit _ _ _ _) (by omega)
    exact valN_sub _ _ _ _ _ _ 2 (valN_sub _ _ _ _ _ _ _
      (valN_add _ _ _ _ _ _ _ (valN_pow _ _ _ _ _ 2 _ (valN_lit _ _ _ _) hd)
        (valN_pow _ _ _ _ _ 2 _ (valN_lit _ _ _ _)
          (valN_sub _ _ _ _ _ _ _ (vv "w1") hd (Nat.div_le_self _ _)))) (vv "w1") (by omega))
      (valN_lit _ _ _ _) (by omega)
  have := valN_add _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _
    (valN_add _ _ _ _ _ _ _ (vv "cb") (valN_mul _ _ _ _ _ _ _ (vv "W1") hstride)) (vv "D"))
    (valN_mul _ _ _ _ _ _ _ (vv "W1") hrel)
  unfold widthE tailWidth
  rw [this]
  congr 1
  omega

theorem layout_of_requires (f : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hr : SProp'.holds gDefs f c tailReq.requires) : Layout v := by
  have vv (s : String) := valN_var gDefs f c s (v s) (hv s)
  have lit (n : Nat) := valN_lit gDefs f c n
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, _⟩ := hr
  have hD : 2 ≤ v "D" := le_of_holds _ _ _ _ _ _ _ (lit 2) (vv "D") h3
  have hd : SExpr.evalF gDefs f c ((SExpr.var "w1").fdiv (SExpr.lit 2)) = ((v "w1" / 2 : Nat) :
      ℂ) :=
    valN_fdiv _ _ _ _ _ _ 2 (vv "w1") (lit 2) (by omega)
  refine ⟨lt_of_holds _ _ _ _ _ _ _ (lit 0) hd h1, ?_, hD, lt_of_holds _ _ _ _ _ _ _ (lit 0) (vv
      "W1") h4,
    le_of_holds _ _ _ _ _ _ _ (vv "m") (valN_mul _ _ _ _ _ _ _ (vv "W1") (vv "w1")) h5,
    lt_of_holds _ _ _ _ _ _ _ (valN_mul _ _ _ _ _ _ _ (vv "W1") (vv "w1"))
      (valN_add _ _ _ _ _ _ _ (vv "m") (vv "w1")) h6,
    le_of_holds _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (vv "expBase") (vv "m")) (vv "dlogBase") h7,
    le_of_holds _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (vv "dlogBase")
      (valN_mul _ _ _ _ _ _ _ (lit 3) (vv "D"))) (vv "addrBase") h8,
    le_of_holds _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (vv "addrBase") (vv "w1")) (vv "ppBase") h9,
    le_of_holds _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (vv "ppBase")
      (valN_pow _ _ _ _ _ 2 _ (lit 2) (vv "w1"))) (vv "dim") h10,
    le_of_holds _ _ _ _ _ _ _ (width_value f c v hv hD) (vv "recTop") h11,
    le_of_holds _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (vv "ppBase")
      (valN_pow _ _ _ _ _ 2 _ (lit 2) (vv "w1"))) (vv "top") h12,
    le_of_holds _ _ _ _ _ _ _ (vv "top") (vv "cb") h13,
    le_of_holds _ _ _ _ _ _ _ (vv "recTop") (vv "dim") h14,
    eq_of_holds _ _ _ _ _ _ _ (vv "offL1") (lit 0) h15⟩
  exact lt_of_holds _ _ _ _ _ _ _ (lit 0)
    (valN_sub _ _ _ _ _ _ _ (vv "w1") hd (Nat.div_le_self _ _)) h2

/-! ## §9 THE TABLE LAW, DECODED AND RE-ENCODED FOR THE FIRST-LOOP CALLEE -/

def tailOffset : SExpr :=
  .add (.mul (.var "P") (.var "primeStride")) (.mul (.var "j") (.pow (.lit 2) (.var "w1")))
def tailActual : SExpr := .app "lookupVal" [.var "w1", .var "D", tailOffset, .var "addr"]
def tailIntended : SExpr := .app "lookup1"
  [.var "P", .var "mx", .var "D", .var "w1", .var "P", .var "j", .var "addr"]

theorem tail_table (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hr : SProp'.holds gDefs (tailFuel F v) c tailReq.requires)
    (tanf : Nat → Nat) (ht : ∀ k, c.lookupArr "Tanf" k = (tanf k : ℂ)) (T : Tables) (hT : T.At c)
    (j addr : Nat) (hj : j < v "W1") (ha : addr < 2 ^ v "w1") :
    AnfFold.anfFoldN tanf (v "w1") (v "D") (v "P" * v "primeStride" + j * 2 ^ v "w1") addr
        (2 ^ v "w1") =
      HoareLoop1Lookup.lookupSum T (v "w1") (v "P") (v "mx") (v "my") (v "D") (v "w1") (v "P") j
        addr %
        2 ^ v "D" := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hs, _⟩ := hr
  let cc := (c.withVar "j" (j : ℂ)).withVar "addr" (addr : ℂ)
  have hvars (s : String) (hsj : s ≠ "j") (hsa : s ≠ "addr") :
      cc.lookupVar s = (v s : ℂ) := by
    simpa [cc, Ctx.withVar, Ctx.lookupVar, Ne.symm hsj, Ne.symm hsa] using hv s
  have vv (f : Nat) (s : String) (hsj : s ≠ "j") (hsa : s ≠ "addr") :=
    valN_var gDefs f cc s (v s) (hvars s hsj hsa)
  have vj (f : Nat) : SExpr.evalF gDefs f cc (.var "j") = (j : ℂ) := by
    simp [cc, evalF_var_any, Ctx.withVar, Ctx.lookupVar]
  have va (f : Nat) : SExpr.evalF gDefs f cc (.var "addr") = (addr : ℂ) := by
    simp [cc, evalF_var_any, Ctx.withVar, Ctx.lookupVar]
  have vo (f : Nat) : SExpr.evalF gDefs f cc tailOffset =
      ((v "P" * v "primeStride" + j * 2 ^ v "w1" : Nat) : ℂ) :=
    valN_add _ _ _ _ _ _ _
      (valN_mul _ _ _ _ _ _ _ (vv f _ (by decide) (by decide)) (vv f _ (by decide) (by decide)))
      (valN_mul _ _ _ _ _ _ _ (vj f)
        (valN_pow _ _ _ _ _ 2 (v "w1") (valN_lit _ _ _ _) (vv f _ (by decide) (by decide))))
  have hs' := hs j (by
    rw [valN_toN (valN_var _ _ _ _ _ (hv "W1"))]
    exact hj)
  have he := hs' addr (by
    rw [valN_toN (valN_pow gDefs (tailFuel F v) (c.withVar "j" (j : ℂ)) _ _ 2 (v "w1")
      (valN_lit _ _ _ _) (valN_var _ _ _ _ _ (by
        simpa [Ctx.withVar, Ctx.lookupVar] using hv "w1")))]
    exact ha)
  simp only [SProp'.holds, CmpOp.rel] at he
  have hl := AnfFold.lookupVal_value_at tanf (v "w1") (v "D")
    (v "P" * v "primeStride" + j * 2 ^ v "w1") addr (F + v "W1" + 2 + v "w1" + 7) cc ht
    (.var "w1") (.var "D") tailOffset (.var "addr")
    (fun f ↦ vv f _ (by decide) (by decide)) (fun f ↦ vv f _ (by decide) (by decide)) vo va
  have hi := HoareLoop1Lookup.lookup1_app_value
    (F + v "W1" + 2 + AnfFold.anfFuel (v "w1") (v "D") (2 ^ v "w1") + 2) cc
    (.var "P") (.var "mx") (.var "D") (.var "w1") (.var "P") (.var "j") (.var "addr")
    (v "P") (v "mx") (v "D") (v "w1") (v "P") j addr T hT (v "my")
    (hvars "mx" (by decide) (by decide)) (hvars "my" (by decide) (by decide))
    (vv _ _ (by decide) (by decide)) (vv _ _ (by decide) (by decide))
    (vv _ _ (by decide) (by decide)) (vv _ _ (by decide) (by decide))
    (vv _ _ (by decide) (by decide)) (vj _) (va _)
  have hlf : F + v "W1" + 2 + v "w1" + 7 + AnfFold.anfFuel (v "w1") (v "D") (2 ^ v "w1") + 2 =
      tailFuel F v := by unfold tailFuel HoareLoop1LookupAgreement.fuel; omega
  have hif : F + v "W1" + 2 + AnfFold.anfFuel (v "w1") (v "D") (2 ^ v "w1") + 2 + v "w1" + 7 =
      tailFuel F v := by unfold tailFuel HoareLoop1LookupAgreement.fuel; omega
  rw [hlf] at hl
  rw [hif] at hi
  change SExpr.evalF gDefs (tailFuel F v) cc tailActual = _ at hl
  change SExpr.evalF gDefs (tailFuel F v) cc tailIntended = _ at hi
  change toI (SExpr.evalF gDefs (tailFuel F v) cc tailActual) =
    toI (SExpr.evalF gDefs (tailFuel F v) cc tailIntended) at he
  rw [hl, hi, toI_natCast, toI_natCast] at he
  exact_mod_cast he

/-- the first-loop callee's context: `tOff ↦ P·primeStride`, the binder `i ↦ P`, and the
tail's own `y`/`x0` rebound to the values the tail's context already carries -/
def calleeValues (v : String → Nat) : String → Nat :=
  fun s ↦ if s = "tOff" then v "P" * v "primeStride" else if s = "i" then v "P" else v s

theorem calleeValues_lookup (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) :
    ∀ s, ((((c.withVar "tOff" ((v "P" * v "primeStride" : Nat) : ℂ)).withVar "i"
      ((v "P" : Nat) : ℂ)).withVar "y" ((v "y" : Nat) : ℂ)).withVar "x0"
        ((v "x0" : Nat) : ℂ)).lookupVar s = (calleeValues v s : ℂ) := by
  intro s
  by_cases hx : s = "x0"
  · subst hx; simp [Ctx.withVar, Ctx.lookupVar, calleeValues]
  by_cases hy : s = "y"
  · subst hy; simp [Ctx.withVar, Ctx.lookupVar, calleeValues]
  by_cases hi : s = "i"
  · subst hi; simp [Ctx.withVar, Ctx.lookupVar, calleeValues]
  by_cases ht : s = "tOff"
  · subst ht; simp [Ctx.withVar, Ctx.lookupVar, calleeValues]
  simpa [Ctx.withVar, Ctx.lookupVar, calleeValues, hx, hy, hi, ht, Ne.symm hx, Ne.symm hy,
    Ne.symm hi, Ne.symm ht] using hv s

theorem calleeValues_ne (v : String → Nat) (s : String) (h1 : s ≠ "tOff") (h2 : s ≠ "i") :
    calleeValues v s = v s := by
  simp [calleeValues, h1, h2]

theorem calleeValues_tOff (v : String → Nat) :
    calleeValues v "tOff" = v "P" * v "primeStride" := rfl

theorem calleeValues_i (v : String → Nat) : calleeValues v "i" = v "P" := rfl

/-- the first loop's `requires` at the callee context, from the layout and the Nat-level table
law alone — so it runs at ANY base context with these lookups, amplitudes included -/
theorem loop1_requires_of_table (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (h : Layout v) (tanf : Nat → Nat) (T : Tables)
    (hT : T.At c)
    (htab : ∀ j addr, j < v "W1" → addr < 2 ^ v "w1" →
      AnfFold.anfFoldN tanf (v "w1") (v "D") (v "P" * v "primeStride" + j * 2 ^ v "w1")
          addr (2 ^ v "w1") =
        HoareLoop1Lookup.lookupSum T (v "w1") (v "P") (v "mx") (v "my") (v "D") (v "w1") (v "P") j
          addr % 2 ^ v "D")
    (ht : ∀ k, c.lookupArr "Tanf" k = (tanf k : ℂ)) :
    SProp'.holds gDefs (tailFuel F v)
      ((((c.withVar "tOff" ((v "P" * v "primeStride" : Nat) : ℂ)).withVar "i"
        ((v "P" : Nat) : ℂ)).withVar "y" ((v "y" : Nat) : ℂ)).withVar "x0" ((v "x0" : Nat) : ℂ))
      gL1Req.requires := by
  set c3 := (((c.withVar "tOff" ((v "P" * v "primeStride" : Nat) : ℂ)).withVar "i"
    ((v "P" : Nat) : ℂ)).withVar "y" ((v "y" : Nat) : ℂ)).withVar "x0" ((v "x0" : Nat) : ℂ) with hc3
  have hv3 := calleeValues_lookup c v hv
  rw [← hc3] at hv3
  have vvs (s : String) := valN_var gDefs (tailFuel F v) c3 s _ (hv3 s)
  have vv (s : String) (h1 : s ≠ "tOff") (h2 : s ≠ "i") :
      SExpr.evalF gDefs (tailFuel F v) c3 (.var s) = (v s : ℂ) :=
    valN_var gDefs _ c3 s (v s) (by rw [hv3 s, calleeValues_ne v s h1 h2])
  have lit (n : Nat) := valN_lit gDefs (tailFuel F v) c3 n
  have hw1 : v "w1" < 2 ^ v "w1" := Nat.lt_two_pow_self
  have hL : v "w1" / 2 < 2 ^ (v "w1" / 2) := Nat.lt_two_pow_self
  have hH : v "w1" - v "w1" / 2 < 2 ^ (v "w1" - v "w1" / 2) := Nat.lt_two_pow_self
  have hD := h.adder_width
  have hstride : SExpr.evalF gDefs (tailFuel F v) c3 HoareLoop1Contract.strideExpr
      = (recordStride v : ℂ) :=
    valN_sub _ _ _ _ _ _ 2 (valN_add _ _ _ _ _ _ _
      (valN_sub _ _ _ _ _ _ _ (valN_pow _ _ _ _ _ 2 (v "w1") (lit 2) (vv "w1" (by decide) (by
          decide)))
        (vv "w1" (by decide) (by decide)) (by omega))
      (valN_mul _ _ _ _ _ _ _ (lit 2) (vv "D" (by decide) (by decide)))) (lit 2) (by omega)
  have hwidth : v "W1" * recordStride v ≤ tailWidth v := by unfold tailWidth; omega
  unfold ResourceProof.gL1Req
  simp only [SProp'.holds]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact holds_lt _ _ _ _ _ _ _ (lit 0) (vv "w1" (by decide) (by decide))
      (by have := h.half_pos; omega)
  · exact holds_le _ _ _ _ _ _ _ (lit 2) (vv "D" (by decide) (by decide)) hD
  · exact holds_le _ _ _ _ _ _ _ (vv "m" (by decide) (by decide)) (valN_mul _ _ _ _ _ _ _ (vv "W1"
      (by decide) (by decide)) (vv "w1" (by decide) (by decide))) h.covers
  · exact holds_lt _ _ _ _ _ _ _ (valN_mul _ _ _ _ _ _ _ (vv "W1" (by decide) (by decide)) (vv "w1"
      (by decide) (by decide)))
      (valN_add _ _ _ _ _ _ _ (vv "m" (by decide) (by decide)) (vv "w1" (by decide) (by decide)))
          h.last_window
  · exact holds_eq _ _ _ _ _ _ _ (vvs "tOff") (valN_add _ _ _ _ _ _ _
      (valN_mul _ _ _ _ _ _ _ (vvs "i") (vv "primeStride" (by decide) (by decide))) (vv "offL1" (by
          decide) (by decide)))
      (by rw [calleeValues_tOff, calleeValues_i]; have := h.off_zero; omega)
  · exact holds_le _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (vv "expBase" (by decide) (by decide)) (vv
      "m" (by decide) (by decide))) (vv "dlogBase" (by decide) (by decide))
      h.exp_dlog
  · exact holds_le _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (vv "dlogBase" (by decide) (by decide))
      (valN_mul _ _ _ _ _ _ _ (lit 3) (vv "D" (by decide) (by decide)))) (vv "addrBase" (by decide)
          (by decide)) h.dlog_addr
  · exact holds_le _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (vv "addrBase" (by decide) (by decide)) (vv
      "w1" (by decide) (by decide))) (vv "ppBase" (by decide) (by decide))
      h.addr_pp
  · exact holds_le _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (vv "ppBase" (by decide) (by decide))
      (valN_pow _ _ _ _ _ 2 _ (lit 2) (vv "w1" (by decide) (by decide)))) (vv "dim" (by decide) (by
          decide)) h.pp_dim
  · exact holds_le _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (vv "cb" (by decide) (by decide))
      (valN_mul _ _ _ _ _ _ _ (vv "W1" (by decide) (by decide)) hstride)) (vv "dim" (by decide) (by
          decide))
      (by have := h.records_fit; have := h.rec_dim; omega)
  · exact holds_le _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (vv "ppBase" (by decide) (by decide))
      (valN_pow _ _ _ _ _ 2 _ (lit 2) (vv "w1" (by decide) (by decide)))) (vv "cb" (by decide) (by
          decide))
      (by have := h.pp_top; have := h.top_cb; omega)
  · -- the table law at `i = P`, `tOff = P · primeStride`
    intro j hj addr ha
    rw [valN_toN (vv "W1" (by decide) (by decide))] at hj
    rw [valN_toN (valN_pow gDefs (tailFuel F v) (c3.withVar "j" (j : ℂ)) _ _ 2 (v "w1")
      (valN_lit _ _ _ _) (valN_var _ _ _ _ _ (by
        simpa [Ctx.withVar, Ctx.lookupVar] using hv3 "w1")))] at ha
    let cc := (c3.withVar "j" (j : ℂ)).withVar "addr" (addr : ℂ)
    have hvars (s : String) (hsj : s ≠ "j") (hsa : s ≠ "addr") :
        cc.lookupVar s = (calleeValues v s : ℂ) := by
      simpa [cc, Ctx.withVar, Ctx.lookupVar, Ne.symm hsj, Ne.symm hsa] using hv3 s
    have vvc (f : Nat) (s : String) (hsj : s ≠ "j") (hsa : s ≠ "addr") (h1 : s ≠ "tOff")
        (h2 : s ≠ "i") : SExpr.evalF gDefs f cc (.var s) = (v s : ℂ) :=
      valN_var gDefs f cc s (v s) (by rw [hvars s hsj hsa, calleeValues_ne v s h1 h2])
    have vt (f : Nat) : SExpr.evalF gDefs f cc (.var "tOff") = ((v "P" * v "primeStride" : Nat) :
        ℂ) :=
      valN_var gDefs f cc _ _ (by rw [hvars _ (by decide) (by decide), calleeValues_tOff])
    have vi (f : Nat) : SExpr.evalF gDefs f cc (.var "i") = (v "P" : ℂ) :=
      valN_var gDefs f cc _ _ (by rw [hvars _ (by decide) (by decide), calleeValues_i])
    have vj (f : Nat) : SExpr.evalF gDefs f cc (.var "j") = (j : ℂ) := by
      simp [cc, evalF_var_any, Ctx.withVar, Ctx.lookupVar]
    have va (f : Nat) : SExpr.evalF gDefs f cc (.var "addr") = (addr : ℂ) := by
      simp [cc, evalF_var_any, Ctx.withVar, Ctx.lookupVar]
    have vo (f : Nat) : SExpr.evalF gDefs f cc HoareLoop1LookupAgreement.offset =
        ((v "P" * v "primeStride" + j * 2 ^ v "w1" : Nat) : ℂ) :=
      valN_add _ _ _ _ _ _ _ (vt f)
        (valN_mul _ _ _ _ _ _ _ (vj f)
          (valN_pow _ _ _ _ _ 2 (v "w1") (valN_lit _ _ _ _)
            (vvc f "w1" (by decide) (by decide) (by decide) (by decide))))
    have hl := AnfFold.lookupVal_value_at tanf (v "w1") (v "D")
      (v "P" * v "primeStride" + j * 2 ^ v "w1") addr (F + v "W1" + 2 + v "w1" + 7) cc ht
      (.var "w1") (.var "D") HoareLoop1LookupAgreement.offset (.var "addr")
      (fun f ↦ vvc f _ (by decide) (by decide) (by decide) (by decide))
      (fun f ↦ vvc f _ (by decide) (by decide) (by decide) (by decide)) vo va
    have hi := HoareLoop1Lookup.lookup1_app_value
      (F + v "W1" + 2 + AnfFold.anfFuel (v "w1") (v "D") (2 ^ v "w1") + 2) cc
      (.var "P") (.var "mx") (.var "D") (.var "w1") (.var "i") (.var "j") (.var "addr")
      (v "P") (v "mx") (v "D") (v "w1") (v "P") j addr T hT (v "my")
      (by rw [hvars "mx" (by decide) (by decide), calleeValues_ne v "mx" (by decide) (by decide)])
      (by rw [hvars "my" (by decide) (by decide), calleeValues_ne v "my" (by decide) (by decide)])
      (vvc _ _ (by decide) (by decide) (by decide) (by decide))
      (vvc _ _ (by decide) (by decide) (by decide) (by decide))
      (vvc _ _ (by decide) (by decide) (by decide) (by decide))
      (vvc _ _ (by decide) (by decide) (by decide) (by decide)) (vi _) (vj _) (va _)
    have hlf : F + v "W1" + 2 + v "w1" + 7 + AnfFold.anfFuel (v "w1") (v "D") (2 ^ v "w1") + 2 =
        tailFuel F v := by unfold tailFuel HoareLoop1LookupAgreement.fuel; omega
    have hif : F + v "W1" + 2 + AnfFold.anfFuel (v "w1") (v "D") (2 ^ v "w1") + 2 + v "w1" + 7 =
        tailFuel F v := by unfold tailFuel HoareLoop1LookupAgreement.fuel; omega
    rw [hlf] at hl
    rw [hif] at hi
    exact holds_eq gDefs (tailFuel F v) cc HoareLoop1LookupAgreement.actual
      HoareLoop1LookupAgreement.intended _ _ hl hi (htab j addr hj ha)

/-- ★ the first-loop row's `requires` at the callee context, from the tail's own `requires`. -/
theorem loop1_requires (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (h : Layout v)
    (hr : SProp'.holds gDefs (tailFuel F v) c tailReq.requires)
    (tanf : Nat → Nat) (ht : ∀ k, c.lookupArr "Tanf" k = (tanf k : ℂ)) (T : Tables)
    (hT : T.At c) :
    SProp'.holds gDefs (tailFuel F v)
      ((((c.withVar "tOff" ((v "P" * v "primeStride" : Nat) : ℂ)).withVar "i"
        ((v "P" : Nat) : ℂ)).withVar "y" ((v "y" : Nat) : ℂ)).withVar "x0" ((v "x0" : Nat) : ℂ))
      gL1Req.requires :=
  loop1_requires_of_table F c v hv h tanf T hT
    (fun j addr hj ha ↦ tail_table F c v hv hr tanf ht T hT j addr hj ha) ht


/-! ## §10 THE FIRST-LOOP ROW, CONSUMED AS A CELLS TRIPLE WITH THE TAIL'S RECORD BANDS RIDING -/

theorem mem_wordCells (base stride n x : Nat) (p : Nat × Bool) :
    p ∈ wordCells base stride n x ↔ ∃ k, k < n ∧ p = (base + stride * k, x.testBit k) := by
  simp only [wordCells, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, rfl⟩
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, rfl⟩

/-- a parsed `BlockAt` between two basis writers is a cells triple -/
theorem triple_of_blockAt {b : SpecBlock} {de : DefEnv} {fuel : Nat} {c : Ctx} {dim : Nat}
    {C : BaseCom dim} {wp wq : Writer}
    (hA : b.assumes = some { ket := .w wp }) (hE : b.ensures = some { ket := .w wq })
    (hwp : isBasisWriter wp = true) (hwq : isBasisWriter wq = true)
    (h : BlockAt b de fuel c dim C) :
    Triple (satCells dim (writerCells de fuel c wp)) C (satCells dim (writerCells de fuel c
        wq)) := by
  intro ρ hρ
  have hin : AssertionHolds de fuel c dim b.assumes ρ := by
    simpa only [AssertionHolds, postHolds, hA, Assertion.asWriter] using
      (satisfiesWriter_iff_satCells de fuel c dim wp hwp ρ).mpr hρ
  have hout := h ρ hin
  exact (satisfiesWriter_iff_satCells de fuel c dim wq hwq _).mp
    (by simpa only [AssertionHolds, postHolds, hE, Assertion.asWriter] using hout)

/-- the first-loop row's `assumes`, as a cell list (the writer's own tensor order) -/
def loopInList (v : String → Nat) : List (Nat × Bool) :=
  (((((zeroBandCells (v "addrBase") (v "w1") ++ HoareLoop1Frame.products v) ++
    wordCells (v "expBase") 1 (v "m") (v "y")) ++
    wordCells (v "dlogBase" + 1) 3 (v "D") (v "x0")) ++
    wordCells (v "dlogBase" + 0) 3 (v "D") 0) ++
    wordCells (v "dlogBase" + 2) 3 (v "D") 0) ++ HoareLoop1Frame.futureRecords v 0

/-- the first-loop row's `ensures`, as a cell list -/
def loopOutList (v : String → Nat) (sum : Nat) : List (Nat × Bool) :=
  (((wordCells (v "expBase") 1 (v "m") (v "y") ++ wordCells (v "dlogBase" + 1) 3 (v "D") sum) ++
    wordCells (v "dlogBase" + 0) 3 (v "D") 0) ++ zeroBandCells (v "addrBase") (v "w1")) ++
    HoareLoop1Frame.products v

theorem loopIn_fit (v : String → Nat) (h : Layout v) : ∀ p ∈ loopInList v, p.1 < v "dim" := by
  have hw1 : v "w1" < 2 ^ v "w1" := Nat.lt_two_pow_self
  have := h.exp_dlog; have := h.dlog_addr; have := h.addr_pp; have := h.pp_dim
  have := h.records_fit; have := h.rec_dim; have := h.pp_top; have := h.top_cb
  have hwidth : v "W1" * recordStride v ≤ tailWidth v := by unfold tailWidth; omega
  intro p hp
  simp only [loopInList, List.mem_append, mem_zeroBandCells, mem_wordCells,
    HoareLoop1Frame.products, HoareLoop1Frame.futureRecords, HoareLoop1Frame.recordStart,
    Nat.sub_zero, Nat.zero_mul, Nat.add_zero] at hp
  rcases hp with ((((((⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩)
    | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) <;> dsimp only <;> omega

theorem loopOut_fit (v : String → Nat) (h : Layout v) (sum : Nat) :
    ∀ p ∈ loopOutList v sum, p.1 < v "dim" := by
  have hw1 : v "w1" < 2 ^ v "w1" := Nat.lt_two_pow_self
  have := h.exp_dlog; have := h.dlog_addr; have := h.addr_pp; have := h.pp_dim
  intro p hp
  simp only [loopOutList, List.mem_append, mem_zeroBandCells, mem_wordCells,
    HoareLoop1Frame.products] at hp
  rcases hp with ((((⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨k, hk,
      rfl⟩) <;>
    dsimp only <;> omega


/-! ## §11 CELL BOOKKEEPING -/

theorem satCells_append_iff {dim : Nat} (A B : List (Nat × Bool))
    (hA : ∀ p ∈ A, p.1 < dim) (hB : ∀ p ∈ B, p.1 < dim) (ρ : DensityMat dim) :
    satCells dim (A ++ B) ρ ↔ satCells dim A ρ ∧ satCells dim B ρ := by
  have hAB : ∀ p ∈ A ++ B, p.1 < dim := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact hA p hp
    · exact hB p hp
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun h ↦ satCells_append h.1 h.2⟩
  · exact satCells_of_sub dim (A ++ B) A hAB (fun p hp ↦ List.mem_append_left _ hp) ρ h
  · exact satCells_of_sub dim (A ++ B) B hAB (fun p hp ↦ List.mem_append_right _ hp) ρ h

/-- frame an untouched cell list beside a cells triple -/
theorem triple_frame {dim : Nat} {C : BaseCom dim} {L M R : List (Nat × Bool)}
    (h : Triple (satCells dim L) C (satCells dim M)) (hR : ∀ p ∈ R, ComAvoids p.1 C) :
    Triple (fun ρ ↦ satCells dim L ρ ∧ satCells dim R ρ) C
      (fun ρ ↦ satCells dim M ρ ∧ satCells dim R ρ) :=
  fun ρ hρ ↦ ⟨h ρ hρ.1, satCells_frame_of_avoids R hR ρ hρ.2⟩

/-- a cells triple between list assertions, from one between their conjunctive splits -/
theorem triple_lists {dim : Nat} {C : BaseCom dim} {L M R L' M' : List (Nat × Bool)}
    (hLd : ∀ p ∈ L, p.1 < dim) (hRd : ∀ p ∈ R, p.1 < dim) (hMd : ∀ p ∈ M, p.1 < dim)
    (hL : ∀ p ∈ L ++ R, p ∈ L') (hLd' : ∀ p ∈ L', p.1 < dim)
    (hM : ∀ p ∈ M', p ∈ M ++ R)
    (h : Triple (satCells dim L) C (satCells dim M)) (hR : ∀ p ∈ R, ComAvoids p.1 C) :
    Triple (satCells dim L') C (satCells dim M') := by
  intro ρ hρ
  have h1 := satCells_of_sub dim L' (L ++ R) hLd' hL ρ hρ
  have h2 := (satCells_append_iff L R hLd hRd ρ).mp h1
  have h3 := triple_frame h hR ρ h2
  have h4 := (satCells_append_iff M R hMd hRd _).mpr h3
  exact satCells_of_sub dim (M ++ R) M' (fun p hp ↦ by
    rcases List.mem_append.mp hp with hp | hp
    · exact hMd p hp
    · exact hRd p hp) hM _ h4

def kL (v : String → Nat) : Nat := v "w1" / 2
def kH (v : String → Nat) : Nat := v "w1" - v "w1" / 2

theorem halves_le (v : String → Nat) (h : Layout v) :
    2 ^ kL v + 2 ^ kH v ≤ 2 ^ v "w1" := by
  have h1 := h.half_pos
  have h2 := h.half_pos'
  have hsum : kL v + kH v = v "w1" := by unfold kL kH; omega
  have ha : 2 ≤ 2 ^ kL v := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ kL v := Nat.pow_le_pow_right (by omega) h1
  have hb : 2 ≤ 2 ^ kH v := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ kH v := Nat.pow_le_pow_right (by omega) h2
  rw [← hsum, pow_add]
  exact Nat.add_le_mul ha hb

theorem relStride_eq (v : String → Nat) (h : Layout v) :
    relStride v = (2 ^ kL v - kL v - 1) + (2 ^ kH v - kH v - 1) :=
  relStride_split v h.half_pos h.half_pos'

/-! the window's cell pieces -/

def expC (v : String → Nat) (y : Nat) : List (Nat × Bool) := wordCells (v "expBase") 1 (v "m") y
def rail1C (v : String → Nat) : List (Nat × Bool) := wordCells (v "dlogBase" + 1) 3 (v "D") 0
def addrC (v : String → Nat) (a : Nat) : List (Nat × Bool) := wordCells (v "addrBase") 1 (v "w1") a
def addrLoC (v : String → Nat) (a : Nat) : List (Nat × Bool) :=
  (List.range (kL v)).map (fun i ↦ (v "addrBase" + i, (a % 2 ^ kL v).testBit i))
def addrHiC (v : String → Nat) (a : Nat) : List (Nat × Bool) :=
  (List.range (kH v)).map (fun i ↦ (v "addrBase" + kL v + i, (a / 2 ^ kL v).testBit i))
def ppLowZ (v : String → Nat) : List (Nat × Bool) := zeroBandCells (v "ppBase") (2 ^ kL v)
def ppHighZ (v : String → Nat) : List (Nat × Bool) := zeroBandCells (v "ppBase" + 2 ^ kL v) (2 ^ kH
    v)
def ppRestZ (v : String → Nat) : List (Nat × Bool) :=
  zeroBandCells (v "ppBase" + 2 ^ kL v + 2 ^ kH v) (2 ^ v "w1" - 2 ^ kL v - 2 ^ kH v)
def ppLowP (v : String → Nat) (a : Nat) : List (Nat × Bool) :=
  (List.range (2 ^ kL v)).map (fun S ↦ (v "ppBase" + S,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.ppUpto (a % 2 ^ kL v) S (kL v)))
def ppHighP (v : String → Nat) (a : Nat) : List (Nat × Bool) :=
  (List.range (2 ^ kH v)).map (fun S ↦ (v "ppBase" + 2 ^ kL v + S,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.ppUpto (a / 2 ^ kL v) S (kH v)))
def relC (v : String → Nat) (j : Nat) : List (Nat × Bool) :=
  zeroBandCells (relBase v j) ((v "W1" - j) * relStride v)
def wL (v : String → Nat) : Nat := 2 ^ kL v - kL v - 1
def wH (v : String → Nat) : Nat := 2 ^ kH v - kH v - 1
def relC' (v : String → Nat) (j : Nat) : List (Nat × Bool) :=
  zeroBandCells (relBase v j + wL v) ((v "W1" - j) * relStride v - wL v)

/-- the loop invariant of the window loop: exponent, cleared dlog rail, clean address and
power-product bands, and every not-yet-consumed release record clean -/
def tailState (v : String → Nat) (y j : Nat) : List (Nat × Bool) :=
  expC v y ++ rail1C v ++ addrC v 0 ++ zeroBandCells (v "ppBase") (2 ^ v "w1") ++ relC v j


/-! ## §12 THE WINDOW PIECES: MEMBERSHIP, FIT, SPLITS -/

theorem mem_map_range {n : Nat} {g : Nat → Nat × Bool} {p : Nat × Bool} :
    p ∈ (List.range n).map g ↔ ∃ k, k < n ∧ p = g k := by
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, rfl⟩
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, rfl⟩

theorem addrC_split (v : String → Nat) (h : Layout v) (a : Nat) (p : Nat × Bool) :
    p ∈ addrC v a ↔ p ∈ addrLoC v a ∨ p ∈ addrHiC v a := by
  have hsum : kL v + kH v = v "w1" := by unfold kL kH; omega
  simp only [addrC, addrLoC, addrHiC, mem_wordCells, mem_map_range, Nat.one_mul]
  constructor
  · rintro ⟨i, hi, rfl⟩
    by_cases hlt : i < kL v
    · exact Or.inl ⟨i, hlt, by simp [Nat.testBit_mod_two_pow, hlt]⟩
    · obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp hlt)
      refine Or.inr ⟨i', by omega, ?_⟩
      rw [Nat.testBit_div_two_pow, Nat.add_comm i' (kL v), Nat.add_assoc]
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact ⟨i, by omega, by simp [Nat.testBit_mod_two_pow, hi]⟩
    · refine ⟨kL v + i, by omega, ?_⟩
      rw [Nat.testBit_div_two_pow, Nat.add_comm i (kL v), Nat.add_assoc]

theorem pp_split (v : String → Nat) (h : Layout v) (p : Nat × Bool) :
    p ∈ zeroBandCells (v "ppBase") (2 ^ v "w1") ↔
      p ∈ ppLowZ v ∨ p ∈ ppHighZ v ∨ p ∈ ppRestZ v := by
  have hh := halves_le v h
  have hpL : 0 < 2 ^ kL v := Nat.two_pow_pos _
  have hpH : 0 < 2 ^ kH v := Nat.two_pow_pos _
  simp only [ppLowZ, ppHighZ, ppRestZ, mem_zeroBandCells]
  constructor
  · rintro ⟨k, hk, rfl⟩
    by_cases h1 : k < 2 ^ kL v
    · exact Or.inl ⟨k, h1, rfl⟩
    by_cases h2 : k < 2 ^ kL v + 2 ^ kH v
    · exact Or.inr (Or.inl ⟨k - 2 ^ kL v, by omega, by congr 1; omega⟩)
    · exact Or.inr (Or.inr ⟨k - 2 ^ kL v - 2 ^ kH v, by omega, by congr 1; omega⟩)
  · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
    · exact ⟨k, by omega, rfl⟩
    · exact ⟨2 ^ kL v + k, by omega, by congr 1; omega⟩
    · exact ⟨2 ^ kL v + 2 ^ kH v + k, by omega, by congr 1; omega⟩

theorem rel_split (v : String → Nat) (h : Layout v) (j : Nat) (hj : j < v "W1") (p : Nat × Bool) :
    p ∈ relC v j ↔ p ∈ zeroBandCells (relBase v j) (wL v) ∨ p ∈ relC' v j := by
  have hrs := relStride_eq v h
  have htrip : relStride v ≤ (v "W1" - j) * relStride v := by
    calc relStride v = 1 * relStride v := (Nat.one_mul _).symm
      _ ≤ (v "W1" - j) * relStride v := Nat.mul_le_mul_right _ (by omega)
  have hL : kL v < 2 ^ kL v := Nat.lt_two_pow_self
  have hH : kH v < 2 ^ kH v := Nat.lt_two_pow_self
  have hwl : wL v + wH v = relStride v := by unfold wL wH; omega
  simp only [relC, relC', mem_zeroBandCells]
  constructor
  · rintro ⟨k, hk, rfl⟩
    by_cases h1 : k < wL v
    · exact Or.inl ⟨k, h1, rfl⟩
    · obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp h1)
      exact Or.inr ⟨k', by omega, by rw [Nat.add_assoc]⟩
  · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
    · exact ⟨k, by omega, rfl⟩
    · exact ⟨wL v + k, by omega, by rw [Nat.add_assoc]⟩

theorem rel_split' (v : String → Nat) (h : Layout v) (j : Nat) (hj : j < v "W1")
    (p : Nat × Bool) :
    p ∈ relC' v j ↔ p ∈ zeroBandCells (relBase v j + wL v) (wH v) ∨ p ∈ relC v (j + 1) := by
  have hrs := relStride_eq v h
  have hsucc : (v "W1" - j) * relStride v = relStride v + (v "W1" - (j + 1)) * relStride v := by
    rw [show v "W1" - j = (v "W1" - (j + 1)) + 1 by omega, Nat.add_mul, Nat.one_mul, Nat.add_comm]
  have hL : kL v < 2 ^ kL v := Nat.lt_two_pow_self
  have hH : kH v < 2 ^ kH v := Nat.lt_two_pow_self
  have hwl : wL v + wH v = relStride v := by unfold wL wH; omega
  have hnext : relBase v (j + 1) = relBase v j + wL v + wH v := by
    unfold relBase; rw [← hwl]; ring
  simp only [relC, relC', mem_zeroBandCells, hnext]
  constructor
  · rintro ⟨k, hk, rfl⟩
    by_cases h1 : k < wH v
    · exact Or.inl ⟨k, h1, rfl⟩
    · obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp h1)
      exact Or.inr ⟨k', by omega, by simp only [Nat.add_assoc]⟩
  · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
    · exact ⟨k, by omega, rfl⟩
    · exact ⟨wH v + k, by omega, by simp only [Nat.add_assoc]⟩

/-- every window piece sits inside the register -/
theorem window_geometry (v : String → Nat) (h : Layout v) (j : Nat) (hj : j < v "W1") :
    v "expBase" + v "m" ≤ v "dlogBase" ∧ v "dlogBase" + 3 * v "D" ≤ v "addrBase" ∧
    v "addrBase" + v "w1" ≤ v "ppBase" ∧ v "ppBase" + 2 ^ v "w1" ≤ v "cb" ∧
    kL v + kH v = v "w1" ∧ 2 ^ kL v + 2 ^ kH v ≤ 2 ^ v "w1" ∧ 1 ≤ kL v ∧ 1 ≤ kH v ∧
    kL v + 1 ≤ 2 ^ kL v ∧ kH v + 1 ≤ 2 ^ kH v ∧
    v "cb" ≤ mzBase v ∧ mzBase v + v "D" ≤ relBase v 0 ∧ relBase v 0 ≤ relBase v j ∧
    relBase v j + relStride v ≤ relBase v (j + 1) ∧
    relBase v j + (v "W1" - j) * relStride v ≤ v "cb" + tailWidth v ∧
    v "cb" + tailWidth v ≤ v "dim" ∧ relStride v = wL v + wH v := by
  have hw1 : v "w1" < 2 ^ v "w1" := Nat.lt_two_pow_self
  have hL : kL v < 2 ^ kL v := Nat.lt_two_pow_self
  have hH : kH v < 2 ^ kH v := Nat.lt_two_pow_self
  have hrs := relStride_eq v h
  have h1 := h.half_pos
  have h2 := h.half_pos'
  have hsum : kL v + kH v = v "w1" := by unfold kL kH; omega
  have hhalves := halves_le v h
  have hmul : (v "W1" - j) * relStride v + j * relStride v = v "W1" * relStride v := by
    rw [← Nat.add_mul]; congr 1; omega
  have hjr : (j + 1) * relStride v ≤ v "W1" * relStride v := Nat.mul_le_mul_right _ hj
  refine ⟨h.exp_dlog, h.dlog_addr, h.addr_pp, by have := h.pp_top; have := h.top_cb; omega,
    hsum, hhalves, h1, h2, by unfold kL at *; omega, by unfold kH at *; omega,
    Nat.le_add_right _ _, ?_, ?_, ?_, ?_, by have := h.records_fit; have := h.rec_dim; omega,
    by unfold wL wH; exact hrs⟩
  · unfold relBase; omega
  · unfold relBase; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.zero_le _)) _
  · unfold relBase; rw [Nat.add_mul, Nat.one_mul]; omega
  · unfold relBase mzBase tailWidth; rw [Nat.add_mul, Nat.one_mul] at hjr; omega

/-! fit lemmas for the pieces -/

theorem expC_fit (v : String → Nat) (h : Layout v) (y : Nat) : ∀ p ∈ expC v y, p.1 < v "dim" := by
  have hw1 : v "w1" < 2 ^ v "w1" := Nat.lt_two_pow_self
  have := h.exp_dlog; have := h.dlog_addr; have := h.addr_pp; have := h.pp_dim
  intro p hp
  obtain ⟨k, hk, rfl⟩ := (mem_wordCells _ _ _ _ _).mp hp
  dsimp only; omega

theorem rail1C_fit (v : String → Nat) (h : Layout v) : ∀ p ∈ rail1C v, p.1 < v "dim" := by
  have hw1 : v "w1" < 2 ^ v "w1" := Nat.lt_two_pow_self
  have := h.dlog_addr; have := h.addr_pp; have := h.pp_dim
  intro p hp
  obtain ⟨k, hk, rfl⟩ := (mem_wordCells _ _ _ _ _).mp hp
  dsimp only; omega

theorem addrC_fit (v : String → Nat) (h : Layout v) (a : Nat) : ∀ p ∈ addrC v a, p.1 < v "dim" := by
  have hw1 : v "w1" < 2 ^ v "w1" := Nat.lt_two_pow_self
  have := h.addr_pp; have := h.pp_dim
  intro p hp
  obtain ⟨k, hk, rfl⟩ := (mem_wordCells _ _ _ _ _).mp hp
  dsimp only; omega

theorem addrLo_fit (v : String → Nat) (h : Layout v) (a : Nat) :
    ∀ p ∈ addrLoC v a, p.1 < v "dim" := by
  intro p hp
  have := addrC_fit v h a p ((addrC_split v h a p).mpr (Or.inl hp))
  exact this

theorem addrHi_fit (v : String → Nat) (h : Layout v) (a : Nat) :
    ∀ p ∈ addrHiC v a, p.1 < v "dim" := by
  intro p hp
  exact addrC_fit v h a p ((addrC_split v h a p).mpr (Or.inr hp))

theorem ppBand_fit (v : String → Nat) (h : Layout v) :
    ∀ p ∈ zeroBandCells (v "ppBase") (2 ^ v "w1"), p.1 < v "dim" := by
  have := h.pp_dim
  intro p hp
  obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp
  dsimp only; omega

theorem ppLowZ_fit (v : String → Nat) (h : Layout v) : ∀ p ∈ ppLowZ v, p.1 < v "dim" :=
  fun p hp ↦ ppBand_fit v h p ((pp_split v h p).mpr (Or.inl hp))
theorem ppHighZ_fit (v : String → Nat) (h : Layout v) : ∀ p ∈ ppHighZ v, p.1 < v "dim" :=
  fun p hp ↦ ppBand_fit v h p ((pp_split v h p).mpr (Or.inr (Or.inl hp)))
theorem ppRestZ_fit (v : String → Nat) (h : Layout v) : ∀ p ∈ ppRestZ v, p.1 < v "dim" :=
  fun p hp ↦ ppBand_fit v h p ((pp_split v h p).mpr (Or.inr (Or.inr hp)))

theorem ppLowP_fit (v : String → Nat) (h : Layout v) (a : Nat) : ∀ p ∈ ppLowP v a, p.1 < v
    "dim" := by
  have := h.pp_dim; have := halves_le v h
  have hpL : 0 < 2 ^ kL v := Nat.two_pow_pos _
  have hpH : 0 < 2 ^ kH v := Nat.two_pow_pos _
  intro p hp
  obtain ⟨k, hk, rfl⟩ := mem_map_range.mp hp
  dsimp only; omega

theorem ppHighP_fit (v : String → Nat) (h : Layout v) (a : Nat) :
    ∀ p ∈ ppHighP v a, p.1 < v "dim" := by
  have := h.pp_dim; have := halves_le v h
  have hpL : 0 < 2 ^ kL v := Nat.two_pow_pos _
  have hpH : 0 < 2 ^ kH v := Nat.two_pow_pos _
  intro p hp
  obtain ⟨k, hk, rfl⟩ := mem_map_range.mp hp
  dsimp only; omega

theorem relC_fit (v : String → Nat) (h : Layout v) (j : Nat) (hj : j ≤ v "W1") :
    ∀ p ∈ relC v j, p.1 < v "dim" := by
  have hjr : (v "W1" - j) * relStride v + j * relStride v = v "W1" * relStride v := by
    rw [← Nat.add_mul]; congr 1; omega
  have := h.records_fit; have := h.rec_dim
  intro p hp
  obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp
  dsimp only; simp only [relBase, mzBase, tailWidth] at *; omega

theorem relC'_fit (v : String → Nat) (h : Layout v) (j : Nat) (hj : j < v "W1") :
    ∀ p ∈ relC' v j, p.1 < v "dim" :=
  fun p hp ↦ relC_fit v h j hj.le p ((rel_split v h j hj p).mpr (Or.inr hp))

theorem relZ_fit (v : String → Nat) (h : Layout v) (j : Nat) (hj : j < v "W1") :
    ∀ p ∈ zeroBandCells (relBase v j) (wL v), p.1 < v "dim" :=
  fun p hp ↦ relC_fit v h j hj.le p ((rel_split v h j hj p).mpr (Or.inl hp))

theorem relZ'_fit (v : String → Nat) (h : Layout v) (j : Nat) (hj : j < v "W1") :
    ∀ p ∈ zeroBandCells (relBase v j + wL v) (wH v), p.1 < v "dim" :=
  fun p hp ↦ relC'_fit v h j hj p ((rel_split' v h j hj p).mpr (Or.inl hp))


/-! ## §13 THE WINDOW'S SEVEN STATEMENTS, AS CELLS TRIPLES -/


/-! avoidance of each window command by the wires it does not touch -/

theorem copy_avoids (v : String → Nat) (h : Layout v) (j : Nat) (q : Nat)
    (hq : (v "dlogBase" ≤ q ∧ q < v "addrBase") ∨ v "ppBase" ≤ q) :
    ComAvoids q (HoareLoop1Lowering.copyCommand v j) := by
  have := h.exp_dlog; have := h.addr_pp; have := h.dlog_addr
  have hw1 : HoareLoop1CopyContract.width v j ≤ v "w1" := Nat.min_le_left _ _
  have hw2 : HoareLoop1CopyContract.width v j ≤ v "m" - j * v "w1" := Nat.min_le_right _ _
  unfold HoareLoop1Lowering.copyCommand
  apply HoareCascadeContract.command_avoids
  · intro i hi
    simp only [HoareLoop1CopyContract.values] at hi ⊢
    omega
  · intro i hi
    simp only [HoareLoop1CopyContract.values] at hi ⊢
    omega

/-- the geometry the avoidance lemmas need: the address, product and release bands in order -/
theorem avoid_geometry (v : String → Nat) (h : Layout v) (j : Nat) :
    v "addrBase" + v "w1" ≤ v "ppBase" ∧ kL v + kH v = v "w1" ∧
    2 ^ kL v + 2 ^ kH v ≤ 2 ^ v "w1" ∧ kL v < 2 ^ kL v ∧ kH v < 2 ^ kH v ∧
    v "ppBase" + 2 ^ v "w1" ≤ relBase v j := by
  have hsum : kL v + kH v = v "w1" := by unfold kL kH; omega
  refine ⟨h.addr_pp, hsum, halves_le v h, Nat.lt_two_pow_self, Nat.lt_two_pow_self, ?_⟩
  have := h.pp_top; have := h.top_cb
  unfold relBase mzBase
  omega

theorem ppLow_avoids (v : String → Nat) (h : Layout v) (q : Nat)
    (hq : q < v "addrBase" ∨ (v "addrBase" + kL v ≤ q ∧ q < v "ppBase") ∨
      v "ppBase" + 2 ^ kL v ≤ q) :
    ComAvoids q (ppLow v) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := avoid_geometry v h 0
  exact FormalRV.Audit.GidneyEkera2021.HoarePowerProductSupport.command_avoids (v "dim") (kL v)
    (v "addrBase") (v "ppBase") q h.half_pos (fun i hi ↦ by omega) (fun s hs ↦ by omega)

theorem ppHigh_avoids (v : String → Nat) (h : Layout v) (q : Nat)
    (hq : q < v "addrBase" + kL v ∨ (v "addrBase" + v "w1" ≤ q ∧ q < v "ppBase" + 2 ^ kL v) ∨
      v "ppBase" + 2 ^ kL v + 2 ^ kH v ≤ q) :
    ComAvoids q (ppHigh v) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := avoid_geometry v h 0
  exact FormalRV.Audit.GidneyEkera2021.HoarePowerProductSupport.command_avoids (v "dim") (kH v)
    (v "addrBase" + kL v) (v "ppBase" + 2 ^ kL v) q h.half_pos' (fun i hi ↦ by omega)
    (fun s hs ↦ by omega)

theorem relLow_avoids (v : String → Nat) (h : Layout v) (j : Nat) (q : Nat)
    (hq : q < v "addrBase" ∨ (v "addrBase" + kL v ≤ q ∧ q < v "ppBase") ∨
      (v "ppBase" + 2 ^ kL v ≤ q ∧ q < relBase v j) ∨ relBase v j + wL v ≤ q) :
    ComAvoids q (relLow v j) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := avoid_geometry v h j
  exact FormalRV.Audit.GidneyEkera2021.HoarePowerProductSupport.release_avoids (v "dim") q (kL v)
    (v "addrBase") (v "ppBase") (relBase v j) PPRelease.lamCZ (fun i hi ↦ by omega)
    (fun i hi ↦ by omega) (fun i hi ↦ by unfold wL at hq; omega)

theorem relHigh_avoids (v : String → Nat) (h : Layout v) (j : Nat) (q : Nat)
    (hq : q < v "addrBase" + kL v ∨ (v "addrBase" + v "w1" ≤ q ∧ q < v "ppBase" + 2 ^ kL v) ∨
      (v "ppBase" + 2 ^ kL v + 2 ^ kH v ≤ q ∧ q < relBase v j + wL v) ∨
      relBase v j + wL v + wH v ≤ q) :
    ComAvoids q (relHigh v j) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := avoid_geometry v h j
  have hcb : relBase v j + 2 ^ (v "w1" / 2) - v "w1" / 2 - 1 = relBase v j + wL v := by
    unfold wL kL at *; omega
  unfold relHigh
  rw [hcb]
  exact FormalRV.Audit.GidneyEkera2021.HoarePowerProductSupport.release_avoids (v "dim") q (kH v)
    (v "addrBase" + kL v) (v "ppBase" + 2 ^ kL v) (relBase v j + wL v) PPRelease.lamCZ
    (fun i hi ↦ by omega) (fun i hi ↦ by omega) (fun i hi ↦ by unfold wH at hq; omega)


/-! ## §14 THE COPY ROW AT THE TAIL CONTEXT, THE READOUT STEP, AND ONE WINDOW -/

/-- ★ the window copy and uncopy are the first-loop copy ROW (`cxCascade`'s parsed block) read
at the callee context that the tail's `requires` supplies; the valuation differs from the
tail's only on `tOff`/`i`, which neither the copy command nor its registers mention. -/
theorem copy_core (F G : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (h : Layout v)
    (hr : SProp'.holds gDefs (tailFuel F v) c tailReq.requires)
    (aenv : ArrEnv) (ht : ∀ k, c.lookupArr "Tanf" k = (arrAt aenv "Tanf" k : ℂ))
    (T : Tables) (hT : T.At c)
    (j : Nat) (hj : j < v "W1") (y : Nat) (hy : y < 2 ^ v "m") :
    Triple (satCells (v "dim") (expC v y ++ addrC v 0)) (HoareLoop1Lowering.copyCommand v j)
        (satCells (v "dim") (expC v y ++ addrC v (window v j y))) ∧
      Triple (satCells (v "dim") (expC v y ++ addrC v (window v j y)))
        (HoareLoop1Lowering.copyCommand v j) (satCells (v "dim") (expC v y ++ addrC v 0)) := by
  have hv3 := calleeValues_lookup c v hv
  have hr3 := loop1_requires F c v hv h hr _ ht T hT
  obtain ⟨C, hc, _, rows⟩ := HoareLoop1CopyCells.parsed_registers (tailFuel F v) G _
    (calleeValues v) hv3 hr3 j hj aenv
  have he := Option.some.inj (hc.symm.trans
    (HoareLoop1Lowering.copy_lower G (calleeValues v) j aenv))
  subst he
  exact rows y hy

/-- the readout row's valuation: rail 1 of the dlog band, recorded into the band after the
first loop's records -/
def mzVal (v : String → Nat) : String → Nat
  | "base" => v "dlogBase" + 1
  | "stride" => 3
  | "cb" => mzBase v
  | "W" => v "D"
  | s => v s

theorem mz_geometry (v : String → Nat) (h : Layout v) :
    HoareReadoutContracts.Geometry (mzVal v) := by
  have := h.exp_dlog; have := h.dlog_addr; have := h.addr_pp; have := h.pp_dim
  have := h.pp_top; have := h.top_cb; have := h.records_fit; have := h.rec_dim
  have hw1 : v "w1" < 2 ^ v "w1" := Nat.lt_two_pow_self
  have hmz : v "cb" ≤ mzBase v := Nat.le_add_right _ _
  have hwidth : v "W1" * recordStride v + v "D" ≤ tailWidth v := by unfold tailWidth; omega
  refine ⟨show 0 < 3 by decide, ?_, ?_, ?_⟩
  · intro k hk
    show v "dlogBase" + 1 + 3 * k < v "dim"
    change k < v "D" at hk
    omega
  · show mzBase v + v "D" ≤ v "dim"
    unfold mzBase at *
    omega
  · intro i j hi hj
    show v "dlogBase" + 1 + 3 * i ≠ mzBase v + j
    change i < v "D" at hi
    change j < v "D" at hj
    unfold mzBase at *
    omega

/-- ★ the readout ROW at the tail's context: the parsed spectator-framed `mzDescending` row
(`HoareMzFramedRow.chain_lists`), with the rest of the state carried by the row's spectator
family. -/
theorem mz_step (v : String → Nat) (h : Layout v) (x : Nat) :
    Triple (satCells (v "dim") (loopOutList v x ++ (zeroBandCells (mzBase v) (v "D") ++ relC v 0)))
      (MzOutcomes.mzChain (v "dim") (v "dlogBase" + 1) 3 (mzBase v) (v "D"))
      (satCells (v "dim") (tailState v (v "y") 0)) := by
  have hg := mz_geometry v h
  obtain ⟨g1, g2, g3, g4, -, -, -, -, -, -, g11, g12, -, -, g15, g16, -⟩ :=
    window_geometry v h 0 h.windows_pos
  have hw1 : v "w1" < 2 ^ v "w1" := Nat.lt_two_pow_self
  have hmz : mzBase v + v "D" ≤ v "dim" := by
    have := Nat.zero_le ((v "W1" - 0) * relStride v)
    omega
  have hac : ∀ p, p ∈ addrC v 0 ↔ p ∈ zeroBandCells (v "addrBase") (v "w1") := by
    intro p
    simp only [addrC, mem_wordCells, mem_zeroBandCells, Nat.one_mul, Nat.zero_testBit]
  refine HoareMzFramedRow.chain_lists (mzVal v) hg x (expC v (v "y") ++
    wordCells (v "dlogBase" + 0) 3 (v "D") 0 ++ zeroBandCells (v "addrBase") (v "w1") ++
    HoareLoop1Frame.products v ++ relC v 0) _ _ ?_ ?_ ?_ ?_ ?_
  · intro p hp
    show p.1 < v "dim"
    simp only [List.mem_append] at hp
    rcases hp with (((hp | hp) | hp) | hp) | hp
    · exact expC_fit v h _ p hp
    · obtain ⟨k, hk, rfl⟩ := (mem_wordCells _ _ _ _ _).mp hp; dsimp only; omega
    · obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp; dsimp only; omega
    · exact ppBand_fit v h p hp
    · exact relC_fit v h 0 (Nat.zero_le _) p hp
  · intro p hp
    show ∀ k < v "D", p.1 ≠ v "dlogBase" + 1 + 3 * k ∧ p.1 ≠ mzBase v + k
    intro k hk
    simp only [List.mem_append, expC, mem_wordCells, mem_zeroBandCells,
      HoareLoop1Frame.products, relC] at hp
    rcases hp with ((((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) |
      ⟨i, hi, rfl⟩) <;> dsimp only <;> constructor <;> omega
  · intro p hp
    show p.1 < v "dim"
    simp only [List.mem_append] at hp
    rcases hp with hp | hp | hp
    · exact loopOut_fit v h x p hp
    · obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp; dsimp only; omega
    · exact relC_fit v h 0 (Nat.zero_le _) p hp
  · intro p hp
    change p ∈ (zeroBandCells (mzBase v) (v "D") ++ wordCells (v "dlogBase" + 1) 3 (v "D") x) ++
      (expC v (v "y") ++ wordCells (v "dlogBase" + 0) 3 (v "D") 0 ++
        zeroBandCells (v "addrBase") (v "w1") ++ HoareLoop1Frame.products v ++ relC v 0) at hp
    simp only [expC, loopOutList, List.mem_append] at hp ⊢
    tauto
  · intro p hp
    show p ∈ (rail1C v ++ wordBandCells (mzBase v) (v "D") x) ++
      (expC v (v "y") ++ wordCells (v "dlogBase" + 0) 3 (v "D") 0 ++
        zeroBandCells (v "addrBase") (v "w1") ++ HoareLoop1Frame.products v ++ relC v 0)
    simp only [tailState, HoareLoop1Frame.products, List.mem_append, hac] at hp ⊢
    tauto


/-! ## §15 ONE WINDOW: SEVEN STATEMENTS, SEVEN CELL LISTS -/

theorem fit_app {dim : Nat} {A B : List (Nat × Bool)} (hA : ∀ p ∈ A, p.1 < dim)
    (hB : ∀ p ∈ B, p.1 < dim) : ∀ p ∈ A ++ B, p.1 < dim := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · exact hA p hp
  · exact hB p hp

/-- after the copy: the window's address is loaded -/
def st1 (v : String → Nat) (y j a : Nat) : List (Nat × Bool) :=
  expC v y ++ rail1C v ++ addrC v a ++ zeroBandCells (v "ppBase") (2 ^ v "w1") ++ relC v j
/-- after the low power product -/
def st2 (v : String → Nat) (y j a : Nat) : List (Nat × Bool) :=
  expC v y ++ rail1C v ++ addrLoC v a ++ addrHiC v a ++ ppLowP v a ++ ppHighZ v ++ ppRestZ v ++
    relC v j
/-- after the high power product (and after the diagonal phase flips) -/
def st3 (v : String → Nat) (y j a : Nat) : List (Nat × Bool) :=
  expC v y ++ rail1C v ++ addrLoC v a ++ addrHiC v a ++ ppLowP v a ++ ppHighP v a ++ ppRestZ v ++
    relC v j
/-- after the low release: its record slots are consumed -/
def st5 (v : String → Nat) (y j a : Nat) : List (Nat × Bool) :=
  expC v y ++ rail1C v ++ addrLoC v a ++ addrHiC v a ++ ppLowZ v ++ ppHighP v a ++ ppRestZ v ++
    relC' v j
/-- after the high release -/
def st6 (v : String → Nat) (y j a : Nat) : List (Nat × Bool) :=
  expC v y ++ rail1C v ++ addrLoC v a ++ addrHiC v a ++ ppLowZ v ++ ppHighZ v ++ ppRestZ v ++
    relC v (j + 1)

theorem st0_fit (v : String → Nat) (h : Layout v) (y j : Nat) (hj : j ≤ v "W1") :
    ∀ p ∈ tailState v y j, p.1 < v "dim" :=
  fit_app (fit_app (fit_app (fit_app (expC_fit v h y) (rail1C_fit v h)) (addrC_fit v h 0))
    (ppBand_fit v h)) (relC_fit v h j hj)

theorem st1_fit (v : String → Nat) (h : Layout v) (y j a : Nat) (hj : j ≤ v "W1") :
    ∀ p ∈ st1 v y j a, p.1 < v "dim" :=
  fit_app (fit_app (fit_app (fit_app (expC_fit v h y) (rail1C_fit v h)) (addrC_fit v h a))
    (ppBand_fit v h)) (relC_fit v h j hj)

theorem st2_fit (v : String → Nat) (h : Layout v) (y j a : Nat) (hj : j ≤ v "W1") :
    ∀ p ∈ st2 v y j a, p.1 < v "dim" :=
  fit_app (fit_app (fit_app (fit_app (fit_app (fit_app (fit_app (expC_fit v h y)
    (rail1C_fit v h)) (addrLo_fit v h a)) (addrHi_fit v h a)) (ppLowP_fit v h a))
    (ppHighZ_fit v h)) (ppRestZ_fit v h)) (relC_fit v h j hj)

theorem st3_fit (v : String → Nat) (h : Layout v) (y j a : Nat) (hj : j ≤ v "W1") :
    ∀ p ∈ st3 v y j a, p.1 < v "dim" :=
  fit_app (fit_app (fit_app (fit_app (fit_app (fit_app (fit_app (expC_fit v h y)
    (rail1C_fit v h)) (addrLo_fit v h a)) (addrHi_fit v h a)) (ppLowP_fit v h a))
    (ppHighP_fit v h a)) (ppRestZ_fit v h)) (relC_fit v h j hj)

theorem st5_fit (v : String → Nat) (h : Layout v) (y j a : Nat) (hj : j < v "W1") :
    ∀ p ∈ st5 v y j a, p.1 < v "dim" :=
  fit_app (fit_app (fit_app (fit_app (fit_app (fit_app (fit_app (expC_fit v h y)
    (rail1C_fit v h)) (addrLo_fit v h a)) (addrHi_fit v h a)) (ppLowZ_fit v h))
    (ppHighP_fit v h a)) (ppRestZ_fit v h)) (relC'_fit v h j hj)

theorem st6_fit (v : String → Nat) (h : Layout v) (y j a : Nat) (hj : j < v "W1") :
    ∀ p ∈ st6 v y j a, p.1 < v "dim" :=
  fit_app (fit_app (fit_app (fit_app (fit_app (fit_app (fit_app (expC_fit v h y)
    (rail1C_fit v h)) (addrLo_fit v h a)) (addrHi_fit v h a)) (ppLowZ_fit v h))
    (ppHighZ_fit v h)) (ppRestZ_fit v h)) (relC_fit v h (j + 1) hj)

theorem relHigh_eq (v : String → Nat) (h : Layout v) (j : Nat) :
    relHigh v j = PPRelease.ppReleaseCom (v "dim") (kH v) (v "addrBase" + kL v)
      (v "ppBase" + 2 ^ kL v) (relBase v j + wL v) PPRelease.lamCZ := by
  have hL : kL v < 2 ^ kL v := Nat.lt_two_pow_self
  have hcb : relBase v j + 2 ^ (v "w1" / 2) - v "w1" / 2 - 1 = relBase v j + wL v := by
    unfold wL kL at *; omega
  unfold relHigh
  rw [hcb]
  rfl

/-- the window's cell geometry, collected once -/
theorem step_geometry (v : String → Nat) (h : Layout v) (j : Nat) (hj : j < v "W1") :
    v "expBase" + v "m" ≤ v "dlogBase" ∧ v "dlogBase" + 3 * v "D" ≤ v "addrBase" ∧
    v "addrBase" + v "w1" ≤ v "ppBase" ∧ v "ppBase" + 2 ^ v "w1" ≤ v "dim" ∧
    kL v + kH v = v "w1" ∧ 2 ^ kL v + 2 ^ kH v ≤ 2 ^ v "w1" ∧ kL v < 2 ^ kL v ∧
    kH v < 2 ^ kH v ∧ v "ppBase" + 2 ^ v "w1" ≤ relBase v j ∧
    relBase v j + relStride v ≤ relBase v (j + 1) ∧ relStride v = wL v + wH v ∧
    relBase v j + relStride v ≤ v "dim" := by
  obtain ⟨g1, g2, g3, -, g5, g6, -, -, -, -, -, -, -, g14, g15, g16, g17⟩ :=
    window_geometry v h j hj
  obtain ⟨-, -, -, g4', g5', g6'⟩ := avoid_geometry v h j
  have hmul : relStride v ≤ (v "W1" - j) * relStride v :=
    Nat.le_mul_of_pos_left _ (by omega)
  exact ⟨g1, g2, g3, h.pp_dim, g5, g6, g4', g5', g6', g14, g17, by omega⟩


/-! ## §16 THE PARSED ROW: WRITERS, THE WHOLE TRIPLE, THE BLOCK -/

/-- the parsed `assumes` of `tailAfterPrimes`: the first loop's seven factors, the record band
now the unit's whole declared width -/
def tailInput : Writer :=
  (((((HoareLoop1Contract.addressW.tensor HoareLoop1Contract.productW).tensor
    HoareLoop1Contract.exponentW).tensor (.ketE (.var "x0") (HoareLoop1Contract.dataBand 1))).tensor
    HoareLoop1Contract.operandW).tensor HoareLoop1Contract.carryW).tensor
    (.ketConst false (.range .q (.var "cb") widthE))

/-- the parsed `ensures`: the exponent kept, rail 1 of the dlog band cleared, the address and
power-product bands clean -/
def tailOutput : Writer :=
  ((HoareLoop1Contract.exponentW.tensor (.ketConst false (HoareLoop1Contract.dataBand 1))).tensor
    HoareLoop1Contract.addressW).tensor HoareLoop1Contract.productW

/-- 2026-09-30: the parsed row is now the spectator-framed coherent family (`∀α`, `Σ z`); its
row is proved in `TailFramedRow`. The writers above describe one basis member and are kept for
the cell lemmas; the earlier basis-level `assumes`/`ensures` pins were removed. -/
theorem binders_shape : tailReq.binders = [("α", none)] := rfl

theorem input_cells (f : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (hD : 2 ≤ v "D") :
    writerCells gDefs f c tailInput =
      zeroBandCells (v "addrBase") (v "w1") ++ HoareLoop1Frame.products v ++
        wordCells (v "expBase") 1 (v "m") (v "y") ++
        wordCells (v "dlogBase" + 1) 3 (v "D") (v "x0") ++
        wordCells (v "dlogBase" + 0) 3 (v "D") 0 ++ wordCells (v "dlogBase" + 2) 3 (v "D") 0 ++
        zeroBandCells (v "cb") (tailWidth v) := by
  obtain ⟨ha, hp, he⟩ := HoareLoop1Contract.band_cells f c v hv
  simp only [tailInput, writerCells_tensor, HoareLoop1Contract.operandW,
    HoareLoop1Contract.carryW]
  rw [ha, hp, he, HoareLoop1Contract.data_word f c v hv 1 (v "x0") _ (valN_var _ _ _ _ _ (hv "x0")),
    HoareLoop1Contract.data_zero f c v hv 0, HoareLoop1Contract.data_zero f c v hv 2,
    HoareLoop1Contract.range_zero f c _ _ (v "cb") (v "cb" + tailWidth v)
      (valN_var _ _ _ _ _ (hv "cb")) (width_value f c v hv hD), Nat.add_sub_cancel_left]

theorem output_cells (f : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) :
    writerCells gDefs f c tailOutput =
      wordCells (v "expBase") 1 (v "m") (v "y") ++ wordCells (v "dlogBase" + 1) 3 (v "D") 0 ++
        zeroBandCells (v "addrBase") (v "w1") ++ HoareLoop1Frame.products v := by
  obtain ⟨ha, hp, he⟩ := HoareLoop1Contract.band_cells f c v hv
  simp only [tailOutput, writerCells_tensor]
  rw [he, HoareLoop1Contract.data_zero f c v hv 1, ha, hp]

theorem addrC_zero (v : String → Nat) (p : Nat × Bool) :
    p ∈ addrC v 0 ↔ p ∈ zeroBandCells (v "addrBase") (v "w1") := by
  simp only [addrC, mem_wordCells, mem_zeroBandCells, Nat.one_mul, Nat.zero_testBit]

/-- the unit's record band, split into the first loop's records, the readout band and the
release records -/
theorem record_pieces (v : String → Nat) (p : Nat × Bool) :
    (p ∈ HoareLoop1Frame.futureRecords v 0 → p ∈ zeroBandCells (v "cb") (tailWidth v)) ∧
    (p ∈ zeroBandCells (mzBase v) (v "D") → p ∈ zeroBandCells (v "cb") (tailWidth v)) ∧
    (p ∈ relC v 0 → p ∈ zeroBandCells (v "cb") (tailWidth v)) := by
  simp only [HoareLoop1Frame.futureRecords, HoareLoop1Frame.recordStart, relC, relBase, mzBase,
    tailWidth, mem_zeroBandCells, Nat.sub_zero, Nat.zero_mul, Nat.add_zero]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, by omega, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    refine ⟨v "W1" * recordStride v + k, by omega, ?_⟩
    simp only [Prod.mk.injEq, and_true]; omega
  · rintro ⟨k, hk, rfl⟩
    refine ⟨v "W1" * recordStride v + v "D" + k, by omega, ?_⟩
    simp only [Prod.mk.injEq, and_true]; omega


def withInputs (v : String → Nat) (y x : Nat) : String → Nat
  | "y" => y
  | "x0" => x
  | s => v s

theorem input_values (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (y x : Nat) :
    ∀ s, ((c.withVar "y" (y : ℂ)).withVar "x0" (x : ℂ)).lookupVar s = (withInputs v y x s : ℂ) := by
  intro s
  by_cases hy : s = "y"
  · subst s; simp [Ctx.withVar, Ctx.lookupVar, withInputs]
  by_cases hx : s = "x0"
  · subst s; simp [Ctx.withVar, Ctx.lookupVar, withInputs]
  simpa [Ctx.withVar, Ctx.lookupVar, withInputs, hy, hx, Ne.symm hy, Ne.symm hx] using hv s


#verify_clean input_cells
#verify_clean output_cells
#verify_clean loop1_requires
#verify_clean mz_step
#verify_clean copy_core
#verify_clean call_lower

end FormalRV.Audit.Gidney2025.HoareTailRow
