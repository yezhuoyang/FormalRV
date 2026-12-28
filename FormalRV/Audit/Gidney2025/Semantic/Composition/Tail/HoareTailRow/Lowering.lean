import FormalRV.Audit.Gidney2025.Semantic.Composition.Tail.HoareTailWindow
import FormalRV.Shor.ProgramAdapters.Semantics.Pair.ParityGridPair
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareAddNoCarryAvoids
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop1.Composition.HoareLoop1Contract
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop1.Composition.HoareLoop1LookupAgreement
import FormalRV.Audit.Gidney2025.Semantic.Readout.Outcomes.HoareReadoutContracts
import FormalRV.Audit.Gidney2025.Semantic.Readout.Outcomes.HoareReadoutFrame
import FormalRV.Audit.Gidney2025.Semantic.Readout.Outcomes.HoareMzCells
import FormalRV.Audit.Gidney2025.Semantic.Contracts.HoareLeafContracts
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.PhaseProducts.HoarePowerProductRelease
import FormalRV.Audit.SharedGadgets.Semantic.Arithmetic.PhaseProducts.HoarePowerProductSupport
import FormalRV.Audit.SharedGadgets.Semantic.Lookup.ChainUnlookup
import FormalRV.QParamSpec.Hoare.Basis.BasisSupport
import FormalRV.QParamSpec.Hoare.PairSupport

/-!
# The dlog tail, lowered

The parsed body of the dlog tail and the circuits it lowers to: the first loop at its substituted
body, the readout loop, one window, and the whole call. `HoareTailRow` proves the tail's row over
these circuits.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HoareTailRow

open FormalRV.Audit.SharedGadgets
open FormalRV.Core FormalRV.Core.BaseCom FormalRV.QParam
open FormalRV.QParam.GateLang
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.Examples.Lookup.SegCohLowering (arrAt toBaseCom_seq_some toBaseCom_X
  toBaseCom_measure toBaseCom_cif)
open ResourceProof (gDefs gGadgets gL1Req)
open HoareTailWindow (tailReq copyCall uncopyCall windowBody)
open ResourceProof (tailCopyWidth)
open HoareLoop1LookupContract (recordStride LoopLayout)
open HoareLoop1CopyCells (wordCells window registers)
open HoareAddNoCarry (dataCellsAt)
open HoareDlogTables (Tables)

/-! ## §1 The values -/

/-- the first loop is called at `tOff = P * primeStride`; every other name is the unit's own -/
def loopValues (v : String → Nat) : String → Nat
  | "tOff" => v "P" * v "primeStride"
  | s => v s

theorem loopValues_tOff (v : String → Nat) : loopValues v "tOff" = v "P" * v "primeStride" := rfl

theorem loopValues_ne (v : String → Nat) (s : String) (h : s ≠ "tOff") :
    loopValues v s = v s := by
  simp [loopValues]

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

/-! ## §2 The first loop's command avoids every wire above its own record band -/

/-! ## §3 The parsed body, pinned -/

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
/-- the window's phaseup: one grid of `CZ(pp + mL, ppHigh + mH)`, each under the parity of the
    readout records `mzBase + i` whose table bit `Tbar[j·2^w1·4096 + i·2^kL + mL] >> mH` is set -/
def phaseLoopAt (cbv : Nat) : Circ :=
  .forRange "mL" (.lit 0) (.pow (.lit 2) kLE) (.forRange "mH" (.lit 0) (.pow (.lit 2) kHE)
    (.cifPar "i" (.var "D") (.add (mzBaseE cbv) (.var "i"))
      (.testBit (.idx "Tbar" (.add (.add
          (.mul (.mul (.var "j") (.pow (.lit 2) (.var "w1"))) (.lit 4096))
          (.mul (.var "i") (.pow (.lit 2) kLE))) (.var "mL"))) (.var "mH"))
      (.ctrl (.add (.var "ppBase") (.var "mL")) (.Rz (.add ppHighE (.var "mH")) (.lit 0)))))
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

/-! ## §4 The first loop, lowered at its substituted body -/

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
  simp [HoareLoop1CopyContract.args, tailCopyWidth, FormalRV.Core.Symbolic.NExpr.subst, nexpr_eval,
    loopSubst, loopParams, HoareLoop1CopyContract.values, HoareLoop1CopyContract.width]
  split <;> omega

/-- the loop's substitution has no entry for a loop variable, so the body filters are inert -/
theorem loopSubst_filter_b (v : String → Nat) :
    (loopSubst v).filter (fun p ↦ p.1 != "b") = loopSubst v := by
  rfl
theorem loopSubst_filter_S (v : String → Nat) :
    (loopSubst v).filter (fun p ↦ p.1 != "S") = loopSubst v := by
  rfl
theorem loopSubst_filter_jOut (v : String → Nat) :
    (loopSubst v).filter (fun p ↦ p.1 != "jOut") = loopSubst v := by
  rfl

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
  · rw [ite_eq_left h, ite_eq_left h, elab_Rz]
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
  · rw [ite_eq_right h, ite_eq_right h]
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
    simp [FormalRV.Core.Symbolic.NExpr.subst, nexpr_eval, loopSubst, loopParams]
  rw [hcnt, HoareLoop1Lowering.ventCommand, ← FormalRV.QParamSpec.BasisMxLCFold.comAsc_eq_foldl]
  refine ExE.toBaseCom_unrollAsc_lt aenv (("j", j) :: env) 0 _ _ (v "D") (fun b _ ↦ ?_)
  have hrec : ((GExpr.add HoareLoop1Lowering.mxRecE (.var "b")).subst (loopSubst v)).eval
      (("b", (GExpr.lit 0).eval (("j", j) :: env) aenv + b) :: ("j", j) :: env) aenv
      = HoareLoop1Lowering.mxBase v j + b := by
    simp [HoareLoop1Lowering.mxRecE, HoareLoop1Lowering.recE, HoareLoop1Lowering.strideE,
      Symbolic.NExpr.subst, nexpr_eval, loopSubst, loopParams, HoareLoop1Lowering.mxBase,
      HoareLoop1AdderContract.recordBase, recordStride]
    omega
  rw [elab_cif, hrec, show (GExpr.lit 0).eval (("j", j) :: env) aenv + b = b by simp [nexpr_eval]]
  refine toBaseCom_cif aenv (v "dim") _ _ _ _ ?_
  rw [elab_forRange]
  have hcnt2 : ((GExpr.pow (.lit 2) (.var "w1")).subst (loopSubst v)).eval
      (("b", b) :: ("j", j) :: env) aenv
      - (GExpr.lit 0).eval (("b", b) :: ("j", j) :: env) aenv = 2 ^ v "w1" := by
    simp [FormalRV.Core.Symbolic.NExpr.subst, nexpr_eval, loopSubst, loopParams]
  rw [hcnt2, HoareLoop1Lowering.zRow, ← FormalRV.QParamSpec.BasisMxLCFold.comAsc_eq_foldl]
  refine ExE.toBaseCom_unrollAsc_lt aenv (("j", j) :: env) 0 _ _ (2 ^ v "w1") (fun S _ ↦ ?_)
  exact zcell_substE_lower G v j aenv _ _ b S
    (by simp [FormalRV.Core.Symbolic.NExpr.subst, nexpr_eval, loopSubst,
    loopParams]) (by simp [FormalRV.Core.Symbolic.NExpr.subst, nexpr_eval, loopSubst, loopParams])
    (by simp [HoareLoop1Lowering.cubeE, FormalRV.Core.Symbolic.NExpr.subst, nexpr_eval, loopSubst,
      loopParams])
    (by simp [FormalRV.Core.Symbolic.NExpr.subst, nexpr_eval, loopSubst, loopParams])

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
      (v "addrBase") (v "ppBase")
      (by simp [FormalRV.Core.Symbolic.NExpr.subst, nexpr_eval, loopSubst, loopParams])
      (by simp [FormalRV.Core.Symbolic.NExpr.subst, nexpr_eval, loopSubst, loopParams])
      (by simp [FormalRV.Core.Symbolic.NExpr.subst, nexpr_eval, loopSubst, loopParams])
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
      (by simp [FormalRV.Core.Symbolic.NExpr.subst, nexpr_eval, loopSubst, loopParams])
      (fun x ↦ by simp [FormalRV.Core.Symbolic.NExpr.subst, nexpr_eval, loopSubst, loopParams])
      (fun x y ↦ by simp [HoareLoop1Lowering.cubeE, FormalRV.Core.Symbolic.NExpr.subst, nexpr_eval,
        loopSubst, loopParams])
      (fun x y ↦ by simp [FormalRV.Core.Symbolic.NExpr.subst, nexpr_eval, loopSubst, loopParams])
      (fun x y ↦ by simp [FormalRV.Core.Symbolic.NExpr.subst, nexpr_eval, loopSubst, loopParams])
      (fun x y ↦ by simp [FormalRV.Core.Symbolic.NExpr.subst, nexpr_eval])
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") _ 0 _ _ _ _ ?_ ?_
  · -- the placed adder
    rw [HoareLoop1AdderContract.parsed_adder]
    show (elabAt gGadgets aenv ((G + 21) + 1) _ (.embed _ _)).toBaseCom _ _ _ _ = _
    rw [elab_embed]
    have hoff : ((GExpr.var "dlogBase").subst (loopSubst v)).eval (("j", j) :: env) aenv
        = v "dlogBase" := by simp [Symbolic.NExpr.subst, nexpr_eval, loopSubst, loopParams]
    rw [hoff, Circ.toBaseCom, FormalRV.Core.Symbolic.NExpr.eval, Nat.zero_add]
    show (elabAt gGadgets aenv ((G + 1) + 20) _ _).toBaseCom _ _ _ _ = _
    apply HoareAddNoCarryPlacement.call_lower _ _ _ _ (G + 1) _ aenv _
    simp [HoareLoop1AdderContract.adderArgs, Symbolic.NExpr.subst, nexpr_eval, loopSubst,
      loopParams, HoareLoop1AdderContract.recordBase, recordStride]
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") _ 0 _ _ _ _ ?_ ?_
  · -- the X-readout
    rw [HoareLoop1ReadoutContract.parsed_readout]
    show (elabAt gGadgets aenv ((G + 15) + 6) _ _).toBaseCom _ _ _ _ =
      some (HoareReadoutContracts.mxChain (v "dim") (v "dlogBase") 3
        (HoareLoop1Lowering.mxBase v j) (v "D"))
    apply HoareLoop1ReadoutContract.call_lower _ _ _ _ _ (G + 15) _ aenv _
    simp [HoareLoop1ReadoutContract.readoutArgs, HoareLoop1AdderContract.adderArgs,
      Symbolic.NExpr.subst, nexpr_eval, loopSubst, loopParams, HoareLoop1Lowering.mxBase,
      HoareLoop1AdderContract.recordBase, recordStride]
    generalize (2 : Nat) ^ v "w1" = P2 at hp ⊢
    generalize j * (P2 - v "w1" + 2 * v "D" - 2) = B
    omega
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
      (by simp [FormalRV.Core.Symbolic.NExpr.subst, nexpr_eval, loopSubst, loopParams])
      (by simp [FormalRV.Core.Symbolic.NExpr.subst, nexpr_eval, loopSubst, loopParams])
      (by simp [FormalRV.Core.Symbolic.NExpr.subst, nexpr_eval, loopSubst, loopParams]) ?_
    simp [HoareLoop1Lowering.relRecE, HoareLoop1Lowering.recE, HoareLoop1Lowering.strideE,
      Symbolic.NExpr.subst, nexpr_eval, loopSubst, loopParams, HoareLoop1Lowering.relBase,
      HoareLoop1AdderContract.recordBase, recordStride]
    omega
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

/-- the `gLoop1` call, at the tail's actual arguments, is the first-loop command at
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
  rw [HoareLoop1Lowering.command, ← FormalRV.QParamSpec.BasisMxLCFold.comAsc_eq_foldl]
  exact ExE.toBaseCom_unrollAsc_lt aenv env 0 _ _ (v "W1")
    (fun j _ ↦ iteration_instantiated_lower_parent G (loopValues v) j aenv env hD)


/-! ## §5 The dlog readout loop, lowered -/

theorem eval_var_cons_ne (env : VarEnv) (aenv : ArrEnv) (name s : String) (x : Nat)
    (h : name ≠ s) :
    (GExpr.var name).eval ((s, x) :: env) aenv = (GExpr.var name).eval env aenv := by
  simp [nexpr_eval, Ne.symm h]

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

/-! ## §6 One window, lowered -/

/-- the phase table offset of window `j`, record `b` -/
def phaseOff (v : String → Nat) (j b : Nat) : Nat := j * 2 ^ v "w1" * 4096 + b * 2 ^ (v "w1" / 2)

/-- the mask of window `j`'s grid: record `b` selects cell `(lo, hi)` when bit `hi` of
    `Tbar[phaseOff j b + lo]` is set -/
def phaseMask (v : String → Nat) (tb : Nat → Nat) (j : Nat) : Nat → Nat → Nat → Bool :=
  fun b lo hi ↦ (tb (phaseOff v j b + lo)).testBit hi

/-- window `j`'s phaseup grid over the `D` readout records -/
noncomputable def phaseCom (v : String → Nat) (tb : Nat → Nat) (j : Nat) : BaseCom (v "dim") :=
  FormalRV.Shor.ProgramAdapters.ParityGridPair.mppCom (v "dim") (phaseMask v tb j) (v "ppBase")
    (v "ppBase" + 2 ^ (v "w1" / 2))
    (mzBase v) (v "D") (2 ^ (v "w1" / 2)) (2 ^ (v "w1" - v "w1" / 2))

noncomputable def ppLow (v : String → Nat) : BaseCom (v "dim") :=
  SharedGadgets.HoarePowerProductCoh.command (v "dim") (v "addrBase") (v "ppBase") (v "w1" / 2)

noncomputable def ppHigh (v : String → Nat) : BaseCom (v "dim") :=
  SharedGadgets.HoarePowerProductCoh.command (v "dim") (v "addrBase" + v "w1" / 2)
    (v "ppBase" + 2 ^ (v "w1" / 2)) (v "w1" - v "w1" / 2)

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

/-- the power-product call at general argument expressions -/
theorem pp_call_lower (G : Nat) (v : String → Nat) (aenv : ArrEnv) (env : VarEnv)
    (kE abE pbE : GExpr) (k ab pb : Nat) (hk : kE.eval env aenv = k)
    (hab : abE.eval env aenv = ab) (hpb : pbE.eval env aenv = pb) :
    (elabAt gGadgets aenv (G + 7) env (.call "powerProduct" [kE, abE, pbE] .idM)).toBaseCom
      aenv (v "dim") env 0
        = some (SharedGadgets.HoarePowerProductCoh.command (v "dim") ab pb k) := by
  obtain ⟨d, hd⟩ := FormalRV.Audit.Gidney2025.HoareLoop1Lowering.pp_defines
  have hc : elabAt gGadgets aenv (G + 7) env (.call "powerProduct" [kE, abE, pbE] .idM)
      = elabAt gGadgets aenv (G + 7) env (.call "powerProduct" [.lit k, .lit ab, .lit pb]
          .idM) := by
    rw [elab_call_idM gGadgets aenv (G + 6) env hd _ rfl,
      elab_call_idM gGadgets aenv (G + 6) env hd _ rfl]
    simp only [List.map_cons, List.map_nil, hk, hab, hpb, nexpr_eval]
  rw [hc]
  change (elabAt gGadgets aenv (G + 6) env
    (SharedGadgets.SemanticProof.ppLoopE (.lit k) (.lit ab) (.lit pb))).toBaseCom aenv (v "dim") env
      0 = _
  exact SharedGadgets.SemanticProof.pp_lower (v "dim") ab pb k G (.lit k) (.lit ab) (.lit pb)
    aenv env rfl rfl rfl (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- the release call at general argument expressions -/
theorem release_call_lower (G : Nat) (v : String → Nat) (aenv : ArrEnv) (env : VarEnv)
    (kE abE pbE cbE : GExpr) (k ab pb cbv : Nat) (hk : kE.eval env aenv = k)
    (hab : abE.eval env aenv = ab) (hpb : pbE.eval env aenv = pb) (hcb : cbE.eval env aenv = cbv) :
    (elabAt gGadgets aenv (G + 10) env
      (.call "powerProductRelease" [kE, abE, pbE, cbE] .idM)).toBaseCom aenv (v "dim") env 0
      = some (PPRelease.ppReleaseCom (v "dim") k ab pb cbv PPRelease.lamCZ) := by
  obtain ⟨d, hd⟩ := FormalRV.Audit.Gidney2025.HoareLoop1Lowering.release_defines
  have hc : elabAt gGadgets aenv (G + 10) env (.call "powerProductRelease" [kE, abE, pbE, cbE] .idM)
      = elabAt gGadgets aenv (G + 10) env
        (.call "powerProductRelease" [.lit k, .lit ab, .lit pb, .lit cbv] .idM) := by
    rw [elab_call_idM gGadgets aenv (G + 9) env hd _ rfl,
      elab_call_idM gGadgets aenv (G + 9) env hd _ rfl]
    simp only [List.map_cons, List.map_nil, hk, hab, hpb, hcb, nexpr_eval]
  rw [hc]
  exact HoarePowerProductRelease.parsed_call_lower G (v "dim") k ab pb cbv aenv env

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
    simp [tailCopyWidth, nexpr_eval, hw, hm, hexp, hab, hvj,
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
  · -- the phaseup grid
    unfold phaseLoopAt
    rw [show G + 13 = (G + 8) + 5 from rfl]
    refine FormalRV.Shor.ProgramAdapters.ParityGridPair.mppCom_lower gGadgets (v "dim") (G + 8) aenv
      env env _ _ _ _ _ _ _
      (phaseMask v tb j) (v "ppBase") (v "ppBase" + 2 ^ (v "w1" / 2)) (mzBase v) (v "D")
      (2 ^ (v "w1" / 2)) (2 ^ (v "w1" - v "w1" / 2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ rfl <;>
      intros <;>
      simp [GPred.eval, hT, phaseMask, phaseOff, mzBaseE, strideE, kLE, kHE, ppHighE, nexpr_eval,
        hW1, hw, hD, hvj, hpb, mzBase, recordStride, Nat.add_assoc]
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

/-! ## §7 The whole parsed call -/

noncomputable def command (v : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat) : BaseCom (v "dim") :=
  .useq (HoareLoop1Lowering.command (loopValues v) aenv)
    (.useq (MzOutcomes.mzChain (v "dim") (v "dlogBase" + 1) 3 (mzBase v) (v "D"))
      ((List.range (v "W1")).foldl (fun acc j ↦ Com.useq acc (windowCom v tb j)) Com.cskip))

theorem tail_defines : ∃ d : GadgetDef, GadgetEnv.find gGadgets "tailAfterPrimes" = some d ∧
    d.params = ["cb"] ∧ d.body = body := ⟨_, rfl, rfl, rfl⟩

/-- the parsed call `tailAfterPrimes(cb)` lowers to the command above. -/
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
  rw [← FormalRV.QParamSpec.BasisMxLCFold.comAsc_eq_foldl]
  exact ExE.toBaseCom_unrollAsc_lt aenv env 0 _ (windowCom v tb) (v "W1")
    (fun j _ ↦ window_lower_parent (G + 9) v aenv env j tb hT hv)

end FormalRV.Audit.Gidney2025.HoareTailRow
