import FormalRV.Audit.Gidney2025.Semantic.Composition.HoareTailRow
import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Tail
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Locality.HoareLoop3CopyGeometry
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.State.HoareLoop3StepValue
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.HoareCompareContract

/-!
# `gUnloop3Step`, lowered

The parsed 23-statement body of `gUnloop3Step` (`ResourceProof.u3StepBody`, pinned to the gadget
by `gUnloop3Step_defines`) lowers, at any caller environment and array environment, to one
explicit `BaseCom` built from the maintained per-callee lowerings: the cascade, lookup,
shifted subtract, readout, conditional adder, comparator, power product, phase-flip and release
call lowerings, and the statement lowerings of `CX`/`H`/`measure`/`when`. No circuit semantics
is introduced here; the cells proof of the row lives in `HoareUnloop3StepCells`.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareUnloop3StepLowering

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.Examples.Lookup.SegCohLowering (arrAt toBaseCom_seq_some toBaseCom_X toBaseCom_H
  toBaseCom_CX toBaseCom_measure toBaseCom_cif)
open ResourceProof (gGadgets u3StepBody gUnloop3Step_defines)

/-! ## §1 THE PARSED BODY, STATEMENT BY STATEMENT -/

def wE : GExpr := .var "w3"
def eE : GExpr := .var "ell"
def hbE : GExpr := .var "helpBase"
def abE : GExpr := .var "addrBase"
def pbE : GExpr := .var "ppBase"
def cbE : GExpr := .var "cb"
def toffE : GExpr := .var "tOff"
def widthE : GExpr := eE.add (.lit 1)
def powwE : GExpr := (GExpr.lit 2).pow wE
def pow2wE : GExpr := (GExpr.lit 2).pow ((GExpr.lit 2).mul wE)
def releaseE : GExpr := ((cbE.add pow2wE).sub ((GExpr.lit 2).mul wE)).sub (.lit 1)
def recordsE : GExpr :=
  cbE.add ((GExpr.lit 2).mul ((pow2wE.sub ((GExpr.lit 2).mul wE)).sub (.lit 1)))
def fixupE : GExpr := ((releaseE.add ((GExpr.lit 2).mul eE)).add (.lit 1)).add eE
def flagE : GExpr := (hbE.add ((GExpr.lit 3).mul widthE)).add (.lit 2)

def cxD : Circ := .call "cxCascade" [wE, .lit 3,
  ((GExpr.var "dlogBase").add ((GExpr.lit 3).mul ((GExpr.var "j").mul wE))).add (.lit 1),
  .lit 1, abE.add wE] .idM
def cxR : Circ := .call "cxCascade" [wE, .lit 3,
  ((GExpr.var "resBase").add ((GExpr.lit 3).mul ((GExpr.var "k").mul wE))).add (.lit 1),
  .lit 1, abE] .idM
def lookup1 : Circ :=
  .call "lookupPP" [(GExpr.lit 2).mul wE, widthE, abE, pbE, hbE, .lit 3, toffE, cbE] .idM
def subS : Circ := .embed hbE (.call "gidneyModAddSub" [eE, releaseE] .idM)
def mx1 : Circ := .call "mxDescending" [widthE, hbE, .lit 3, releaseE.add eE] .idM
def cxS : Circ := .CX ((hbE.add ((GExpr.lit 3).mul eE)).add (.lit 1)) flagE
def condAddArgs : List GExpr := [widthE, ((GExpr.lit 3).mul widthE).add (.lit 2), .var "modulus",
  (releaseE.add ((GExpr.lit 2).mul eE)).add (.lit 1)]
def condAddS : Circ := .embed hbE (.call "conditionalAddPNC" condAddArgs .idM)
def hS : Circ := .H flagE
def meas1S : Circ := .measure flagE fixupE
def fix1S : Circ := .cif fixupE (.X flagE)
def fixPS : Circ := .cif (cbE.add (.var "rOff")) (.X flagE)
def meas2S : Circ := .measure flagE (fixupE.add (.lit 1))
def fix2S : Circ := .cif (fixupE.add (.lit 1)) (.X flagE)
def lookup2 : Circ := .call "lookupPP" [(GExpr.lit 2).mul wE, widthE, abE, pbE, hbE, .lit 3,
  toffE.add pow2wE, (releaseE.add ((GExpr.lit 3).mul eE)).add (.lit 3)] .idM
def cmpS : Circ := .embed hbE (.call "gidneyCompare" [widthE,
  (recordsE.add ((GExpr.lit 3).mul eE)).add (.lit 3)] .idM)
def mx2 : Circ := .call "mxDescending" [widthE, hbE, .lit 3,
  (recordsE.add ((GExpr.lit 4).mul eE)).add (.lit 4)] .idM
/-- one flip loop of the strict arm: `X` on the second helper rail -/
def flipS : Circ := .forRange "b" (.lit 0) widthE
  (.X ((hbE.add ((GExpr.lit 3).mul (.var "b"))).add (.lit 1)))
def condS : Circ := .cif (fixupE.add (.lit 1)) (lookup2 ⨾ flipS ⨾ cmpS ⨾ flipS ⨾ mx2)
def ppL : Circ := .call "powerProduct" [wE, abE, pbE] .idM
def ppH : Circ := .call "powerProduct" [wE, abE.add wE, pbE.add powwE] .idM
def phaseA : Circ := .forRange "b" (.lit 0) widthE
  (.cif ((releaseE.add eE).add (.var "b"))
    (.call "maskedPhaseFlips" [wE, wE, pbE, pbE.add powwE,
      (toffE.mul (.lit 4096)).add ((GExpr.var "b").mul powwE)] .idM))
def phaseB : Circ := .forRange "b" (.lit 0) widthE
  (.cif (((recordsE.add ((GExpr.lit 4).mul eE)).add (.lit 4)).add (.var "b"))
    (.call "maskedPhaseFlips" [wE, wE, pbE, pbE.add powwE,
      ((toffE.add pow2wE).mul (.lit 4096)).add ((GExpr.var "b").mul powwE)] .idM))
def relL : Circ := .call "powerProductRelease" [wE, abE, pbE,
  (recordsE.add ((GExpr.lit 5).mul eE)).add (.lit 5)] .idM
def relH : Circ := .call "powerProductRelease" [wE, abE.add wE, pbE.add powwE,
  ((((recordsE.add ((GExpr.lit 5).mul eE)).add (.lit 5)).add powwE).sub wE).sub (.lit 1)] .idM

/-- the parsed body is exactly these twenty-three statements, right-nested; the conditional
arm flips the second helper rail around the comparator -/
theorem body_shape : u3StepBody = (cxD ⨾ cxR ⨾ lookup1 ⨾ subS ⨾ mx1 ⨾ cxS ⨾ condAddS ⨾ hS ⨾
    meas1S ⨾ fix1S ⨾ fix1S ⨾ fixPS ⨾ meas2S ⨾ fix2S ⨾ condS ⨾ ppL ⨾ ppH ⨾ phaseA ⨾ phaseB ⨾
    relL ⨾ relH ⨾ cxR ⨾ cxD) := rfl

def params : List String := ["w3", "ell", "modulus", "dlogBase", "resBase", "addrBase",
  "ppBase", "helpBase", "j", "k", "tOff", "rOff", "cb"]

theorem params_shape : ∃ d : GadgetDef, GadgetEnv.find gGadgets "gUnloop3Step" = some d ∧
    d.params = params ∧ d.body = u3StepBody := ⟨_, rfl, rfl, rfl⟩

def substitution (v : String → Nat) : List (String × GExpr) :=
  params.zip (params.map (fun s ↦ .lit (v s)))

/-! ## §2 THE LOWERED COMMAND -/

/-- the release band start: the lookup's own records end here -/
def release (v : String → Nat) : Nat := v "cb" + 2 ^ (2 * v "w3") - 2 * v "w3" - 1
/-- both lookups' records end here -/
def records (v : String → Nat) : Nat := v "cb" + 2 * (2 ^ (2 * v "w3") - 2 * v "w3" - 1)
/-- the add-back's fixup slot -/
def fixup (v : String → Nat) : Nat := release v + 2 * v "ell" + 1 + v "ell"
/-- the helper's flag wire (rail 2, position `ell + 1`) -/
def flag (v : String → Nat) : Nat := v "helpBase" + 3 * (v "ell" + 1) + 2

def lookupValues (v : String → Nat) (tOff cb : Nat) : String → Nat
  | "a" => 2 * v "w3"
  | "W" => v "ell" + 1
  | "posBase" => v "helpBase"
  | "posStride" => 3
  | "tOff" => tOff
  | "cb" => cb
  | s => v s

noncomputable def copyCmd (v : String → Nat) (high : Bool) : BaseCom (v "dim") :=
  HoareCascadeContract.command (HoareLoop3CopyContract.values v high)
noncomputable def lookupCmd (v : String → Nat) (aenv : ArrEnv) (tOff cb : Nat) :
    BaseCom (v "dim") :=
  HoareLookupContract.command (lookupValues v tOff cb) (arrAt aenv "Tanf")
noncomputable def subCmd (v : String → Nat) : BaseCom (v "dim") :=
  ConstAdders.addNoCarryComAt (v "dim") (v "helpBase") (v "ell" + 1) (release v)
noncomputable def mx1Cmd (v : String → Nat) : BaseCom (v "dim") :=
  HoareReadoutContracts.mxChain (v "dim") (v "helpBase") 3 (release v + v "ell") (v "ell" + 1)
noncomputable def cxCmd (v : String → Nat) : BaseCom (v "dim") :=
  Com.embedU (BaseUCom.CNOT (v "helpBase" + 3 * v "ell" + 1) (flag v))
noncomputable def condAddCmd (v : String → Nat) : BaseCom (v "dim") :=
  HoareConditionalAddPlacement.command (v "dim") (v "helpBase") (v "ell" + 1)
    (release v + 2 * v "ell" + 1) (v "modulus") (3 * (v "ell" + 1) + 2)
noncomputable def hCmd (v : String → Nat) : BaseCom (v "dim") :=
  Com.embedU (BaseUCom.H (flag v))
noncomputable def meas1Cmd (v : String → Nat) : BaseCom (v "dim") :=
  Com.meas (flag v) (Com.embedU (BaseUCom.X (fixup v))) Com.cskip
noncomputable def fix1Cmd (v : String → Nat) : BaseCom (v "dim") :=
  Com.meas (fixup v) (Com.embedU (BaseUCom.X (flag v))) Com.cskip
noncomputable def fixPCmd (v : String → Nat) : BaseCom (v "dim") :=
  Com.meas (v "cb" + v "rOff") (Com.embedU (BaseUCom.X (flag v))) Com.cskip
noncomputable def meas2Cmd (v : String → Nat) : BaseCom (v "dim") :=
  Com.meas (flag v) (Com.embedU (BaseUCom.X (fixup v + 1))) Com.cskip
noncomputable def fix2Cmd (v : String → Nat) : BaseCom (v "dim") :=
  Com.meas (fixup v + 1) (Com.embedU (BaseUCom.X (flag v))) Com.cskip
noncomputable def cmpCmd (v : String → Nat) : BaseCom (v "dim") :=
  HoareCompareSource.sourceCommand (v "dim") (v "helpBase") (v "ell" + 1)
    (records v + 3 * v "ell" + 3)
noncomputable def mx2Cmd (v : String → Nat) : BaseCom (v "dim") :=
  HoareReadoutContracts.mxChain (v "dim") (v "helpBase") 3 (records v + 4 * v "ell" + 4)
    (v "ell" + 1)
/-- the strict arm's X level on the second helper rail -/
noncomputable def flipCmd (v : String → Nat) : BaseCom (v "dim") :=
  FormalRV.QParamSpec.BasisRail.gateCom (v "dim")
    (FormalRV.QParamSpec.BasisCcxLevel.xLevel (v "helpBase" + 1) 3 (v "ell" + 1))
noncomputable def condCmd (v : String → Nat) (aenv : ArrEnv) : BaseCom (v "dim") :=
  Com.meas (fixup v + 1)
    (.useq (lookupCmd v aenv (v "tOff" + 2 ^ (2 * v "w3")) (release v + 3 * v "ell" + 3))
      (.useq (flipCmd v) (.useq (cmpCmd v) (.useq (flipCmd v) (mx2Cmd v))))) Com.cskip
noncomputable def ppLCmd (v : String → Nat) : BaseCom (v "dim") :=
  LookupPP.ppCom (v "dim") (v "addrBase") (v "ppBase") (v "w3")
noncomputable def ppHCmd (v : String → Nat) : BaseCom (v "dim") :=
  LookupPP.ppCom (v "dim") (v "addrBase" + v "w3") (v "ppBase" + 2 ^ v "w3") (v "w3")
/-- one record-conditioned phase flip of a vent loop: record `rec + b`, table offset `base` -/
noncomputable def phaseCell (v : String → Nat) (tb : Nat → Nat) (rec base b : Nat) :
    BaseCom (v "dim") :=
  Com.meas (rec + b)
    (FormalRV.Audit.GidneyEkera2021.SemanticProof.mpfCom (v "dim")
      (fun i k ↦ Nat.testBit (tb (base + b * 2 ^ v "w3" + i)) k) (v "ppBase")
      (v "ppBase" + 2 ^ v "w3") (2 ^ v "w3") (2 ^ v "w3"))
    Com.cskip
noncomputable def phaseCom (v : String → Nat) (tb : Nat → Nat) (rec base : Nat) :
    BaseCom (v "dim") :=
  (List.range (v "ell" + 1)).foldl (fun acc b ↦ Com.useq acc (phaseCell v tb rec base b))
    Com.cskip
noncomputable def phaseACmd (v : String → Nat) (tb : Nat → Nat) : BaseCom (v "dim") :=
  phaseCom v tb (release v + v "ell") (v "tOff" * 4096)
noncomputable def phaseBCmd (v : String → Nat) (tb : Nat → Nat) : BaseCom (v "dim") :=
  phaseCom v tb (records v + 4 * v "ell" + 4) ((v "tOff" + 2 ^ (2 * v "w3")) * 4096)
noncomputable def relLCmd (v : String → Nat) : BaseCom (v "dim") :=
  PPRelease.ppReleaseCom (v "dim") (v "w3") (v "addrBase") (v "ppBase")
    (records v + 5 * v "ell" + 5) PPRelease.lamCZ
noncomputable def relHCmd (v : String → Nat) : BaseCom (v "dim") :=
  PPRelease.ppReleaseCom (v "dim") (v "w3") (v "addrBase" + v "w3") (v "ppBase" + 2 ^ v "w3")
    (records v + 5 * v "ell" + 5 + 2 ^ v "w3" - v "w3" - 1) PPRelease.lamCZ

/-- the whole lowered step, in the source's own right-nested order -/
noncomputable def command (v : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat) :
    BaseCom (v "dim") :=
  .useq (copyCmd v true) (.useq (copyCmd v false)
    (.useq (lookupCmd v aenv (v "tOff") (v "cb")) (.useq (subCmd v) (.useq (mx1Cmd v)
    (.useq (cxCmd v) (.useq (condAddCmd v) (.useq (hCmd v) (.useq (meas1Cmd v)
    (.useq (fix1Cmd v) (.useq (fix1Cmd v) (.useq (fixPCmd v) (.useq (meas2Cmd v)
    (.useq (fix2Cmd v) (.useq (condCmd v aenv) (.useq (ppLCmd v) (.useq (ppHCmd v)
    (.useq (phaseACmd v tb) (.useq (phaseBCmd v tb) (.useq (relLCmd v) (.useq (relHCmd v)
    (.useq (copyCmd v false) (copyCmd v true))))))))))))))))))))))

/-! ## §3 EVALUATION OF THE SUBSTITUTED EXPRESSIONS -/

section eval
variable (v : String → Nat) (aenv : ArrEnv) (env : VarEnv)

theorem ev_release : (releaseE.subst (substitution v)).eval env aenv = release v := by
  simp [releaseE, cbE, pow2wE, wE, release, substitution, params, FormalRV.Symbolic.NExpr.subst, nexpr_eval]
theorem ev_records : (recordsE.subst (substitution v)).eval env aenv = records v := by
  simp [recordsE, cbE, pow2wE, wE, records, substitution, params, FormalRV.Symbolic.NExpr.subst, nexpr_eval]
theorem ev_fixup : (fixupE.subst (substitution v)).eval env aenv = fixup v := by
  simp [fixupE, releaseE, cbE, pow2wE, wE, eE, fixup, release, substitution, params,
    FormalRV.Symbolic.NExpr.subst, nexpr_eval]
theorem ev_flag : (flagE.subst (substitution v)).eval env aenv = flag v := by
  simp [flagE, hbE, widthE, eE, flag, substitution, params, FormalRV.Symbolic.NExpr.subst, nexpr_eval]
theorem ev_hb : (hbE.subst (substitution v)).eval env aenv = v "helpBase" := by
  simp [hbE, substitution, params, FormalRV.Symbolic.NExpr.subst, nexpr_eval]
theorem ev_width : (widthE.subst (substitution v)).eval env aenv = v "ell" + 1 := by
  simp [widthE, eE, substitution, params, FormalRV.Symbolic.NExpr.subst, nexpr_eval]

end eval

/-! ## §4 THE LOWERING -/

open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.BasisCcxLevel in
/-- One parsed flip loop at a literal helper base lowers to the X level on that rail. -/
theorem flip_lower (dim off n F : Nat) (env venv : VarEnv) (aenv : ArrEnv) (hiE : GExpr)
    (hn : hiE.eval env aenv = n) :
    (elabAt gGadgets aenv (F + 2) env
      (.forRange "b" (.lit 0) hiE
        (.X (((GExpr.lit off).add ((GExpr.lit 3).mul (.var "b"))).add (.lit 1))))).toBaseCom
      aenv dim venv 0 = some (gateCom dim (xLevel (off + 1) 3 n)) := by
  change (unrollAsc (fun k ↦ Circ.X (.lit (off + 3 * (0 + k) + 1)))
    (hiE.eval env aenv - 0)).toBaseCom aenv dim venv 0 = _
  rw [hn, Nat.sub_zero]
  refine toBaseCom_xLevel aenv venv 0 _ (off + 1) 3 (fun k ↦ ?_) n
  change some (Com.embedU (BaseUCom.X (dim := dim) (0 + (off + 3 * (0 + k) + 1)))) = _
  simp only [Nat.zero_add, xCell, gateCom]
  congr 3
  omega

/-- ★ the literal instantiation of all thirteen formals lowers to `command`, at any caller
environment: every callee through its own maintained lowering. The strict arm is one statement
deeper than the rest of the spine allows at `G = 0`, hence `1 ≤ G`. -/
theorem instantiated_lower (G : Nat) (v : String → Nat) (aenv : ArrEnv) (env : VarEnv)
    (tb : Nat → Nat) (hT : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
    (hell : 1 ≤ v "ell") (hG : 1 ≤ G) :
    (elabAt gGadgets aenv (G + 35) env (u3StepBody.substE (substitution v))).toBaseCom
      aenv (v "dim") env 0 = some (command v aenv tb) := by
  have copyD (H : Nat) :
      (elabAt gGadgets aenv (H + 3) env (cxD.substE (substitution v))).toBaseCom
        aenv (v "dim") env 0 = some (copyCmd v true) := by
    simp only [cxD, Circ.substE]
    apply HoareCascadeContract.call_lower H (HoareLoop3CopyContract.values v true)
    simp [wE, abE, HoareLoop3CopyContract.values, substitution, params, FormalRV.Symbolic.NExpr.subst, nexpr_eval]
  have copyR (H : Nat) :
      (elabAt gGadgets aenv (H + 3) env (cxR.substE (substitution v))).toBaseCom
        aenv (v "dim") env 0 = some (copyCmd v false) := by
    simp only [cxR, Circ.substE]
    apply HoareCascadeContract.call_lower H (HoareLoop3CopyContract.values v false)
    simp [wE, abE, HoareLoop3CopyContract.values, substitution, params, FormalRV.Symbolic.NExpr.subst, nexpr_eval]
  have lookupA (H : Nat) :
      (elabAt gGadgets aenv (H + 13) env (lookup1.substE (substitution v))).toBaseCom
        aenv (v "dim") env 0 = some (lookupCmd v aenv (v "tOff") (v "cb")) := by
    simp only [lookup1, Circ.substE]
    apply LookupPP.lookupPP_call_lower _ _ _ _ _ _ _ _ _ H
    simp [wE, widthE, eE, abE, pbE, hbE, toffE, cbE, lookupValues, substitution, params,
      FormalRV.Symbolic.NExpr.subst, nexpr_eval]
  have lookupB (H : Nat) :
      (elabAt gGadgets aenv (H + 13) env (lookup2.substE (substitution v))).toBaseCom
        aenv (v "dim") env 0 = some (lookupCmd v aenv (v "tOff" + 2 ^ (2 * v "w3"))
          (release v + 3 * v "ell" + 3)) := by
    simp only [lookup2, Circ.substE]
    apply LookupPP.lookupPP_call_lower _ _ _ _ _ _ _ _ _ H
    simp [wE, widthE, eE, abE, pbE, hbE, toffE, cbE, pow2wE, releaseE, release, lookupValues,
      substitution, params, FormalRV.Symbolic.NExpr.subst, nexpr_eval]
  have hoff := ev_hb v aenv env
  have hflag := ev_flag v aenv env
  have hfix := ev_fixup v aenv env
  have hfix1 : ((fixupE.add (.lit 1)).subst (substitution v)).eval env aenv = fixup v + 1 := by
    simp only [FormalRV.Symbolic.NExpr.subst, nexpr_eval, hfix]
  have hsubArgs : ([eE, releaseE].map (GExpr.subst (substitution v))).map
      (fun e ↦ e.eval env aenv) = [v "ell", release v] := by
    simp [eE, releaseE, cbE, pow2wE, wE, release, substitution, params, FormalRV.Symbolic.NExpr.subst, nexpr_eval]
  have hmx1Args : ([widthE, hbE, .lit 3, releaseE.add eE].map (GExpr.subst (substitution v))).map
      (fun e ↦ e.eval env aenv) = [v "ell" + 1, v "helpBase", 3, release v + v "ell"] := by
    simp [widthE, eE, hbE, releaseE, cbE, pow2wE, wE, release, substitution, params, FormalRV.Symbolic.NExpr.subst,
      nexpr_eval]
  have hmx2Args : ([widthE, hbE, .lit 3, (recordsE.add ((GExpr.lit 4).mul eE)).add (.lit 4)].map
      (GExpr.subst (substitution v))).map (fun e ↦ e.eval env aenv) =
      [v "ell" + 1, v "helpBase", 3, records v + 4 * v "ell" + 4] := by
    simp [widthE, eE, hbE, recordsE, cbE, pow2wE, wE, records, substitution, params, FormalRV.Symbolic.NExpr.subst,
      nexpr_eval]
  have hcmpArgs : ([widthE, (recordsE.add ((GExpr.lit 3).mul eE)).add (.lit 3)].map
      (GExpr.subst (substitution v))).map (fun e ↦ e.eval env aenv) =
      [v "ell" + 1, records v + 3 * v "ell" + 3] := by
    simp [widthE, eE, recordsE, cbE, pow2wE, wE, records, substitution, params, FormalRV.Symbolic.NExpr.subst,
      nexpr_eval]
  have hcx : (((hbE.add ((GExpr.lit 3).mul eE)).add (.lit 1)).subst (substitution v)).eval env aenv
      = v "helpBase" + 3 * v "ell" + 1 := by
    simp [hbE, eE, substitution, params, FormalRV.Symbolic.NExpr.subst, nexpr_eval]
  have hslot : ((cbE.add (.var "rOff")).subst (substitution v)).eval env aenv =
      v "cb" + v "rOff" := by
    simp [cbE, substitution, params, FormalRV.Symbolic.NExpr.subst, nexpr_eval]
  have hcond : (condAddArgs.map (GExpr.subst (substitution v))).map
      (fun e ↦ GExpr.lit (e.eval env aenv)) =
      [.lit (v "ell" + 1), .lit (3 * (v "ell" + 1) + 2), .lit (v "modulus"),
        .lit (release v + 2 * v "ell" + 1)] := by
    simp [condAddArgs, widthE, eE, releaseE, cbE, pow2wE, wE, release, substitution, params,
      FormalRV.Symbolic.NExpr.subst, nexpr_eval]
  have condAdd (H : Nat) :
      (elabAt gGadgets aenv (H + 24) env (condAddS.substE (substitution v))).toBaseCom
        aenv (v "dim") env 0 = some (condAddCmd v) := by
    simp only [condAddS, Circ.substE]
    rw [elab_embed, hoff, Circ.toBaseCom, FormalRV.Symbolic.NExpr.eval, Nat.zero_add]
    obtain ⟨d, hd⟩ : ∃ d, GadgetEnv.find gGadgets "conditionalAddPNC" = some d := ⟨_, rfl⟩
    rw [ResourceProof.elab_call_lit_args hd _ rfl, hcond]
    exact ConstAdders.g_conditionalAddPNC_lowerAt (v "dim") (v "helpBase") (v "ell" + 1)
      (3 * (v "ell" + 1) + 2) (v "modulus") (release v + 2 * v "ell" + 1) H env env aenv
  have ppLow (H : Nat) :
      (elabAt gGadgets aenv (H + 7) env (ppL.substE (substitution v))).toBaseCom
        aenv (v "dim") env 0 = some (ppLCmd v) := by
    simp only [ppL, Circ.substE]
    exact HoareTailRow.pp_call_lower H v aenv env _ _ _ (v "w3") (v "addrBase") (v "ppBase")
      (by simp [wE, substitution, params, FormalRV.Symbolic.NExpr.subst, nexpr_eval])
      (by simp [abE, substitution, params, FormalRV.Symbolic.NExpr.subst, nexpr_eval])
      (by simp [pbE, substitution, params, FormalRV.Symbolic.NExpr.subst, nexpr_eval])
  have ppHigh (H : Nat) :
      (elabAt gGadgets aenv (H + 7) env (ppH.substE (substitution v))).toBaseCom
        aenv (v "dim") env 0 = some (ppHCmd v) := by
    simp only [ppH, Circ.substE]
    exact HoareTailRow.pp_call_lower H v aenv env _ _ _ (v "w3") (v "addrBase" + v "w3")
      (v "ppBase" + 2 ^ v "w3")
      (by simp [wE, substitution, params, FormalRV.Symbolic.NExpr.subst, nexpr_eval])
      (by simp [abE, wE, substitution, params, FormalRV.Symbolic.NExpr.subst, nexpr_eval])
      (by simp [pbE, powwE, wE, substitution, params, FormalRV.Symbolic.NExpr.subst, nexpr_eval])
  have relLow (H : Nat) :
      (elabAt gGadgets aenv (H + 10) env (relL.substE (substitution v))).toBaseCom
        aenv (v "dim") env 0 = some (relLCmd v) := by
    simp only [relL, Circ.substE]
    exact HoareTailRow.release_call_lower H v aenv env _ _ _ _ (v "w3") (v "addrBase")
      (v "ppBase") (records v + 5 * v "ell" + 5)
      (by simp [wE, substitution, params, FormalRV.Symbolic.NExpr.subst, nexpr_eval])
      (by simp [abE, substitution, params, FormalRV.Symbolic.NExpr.subst, nexpr_eval])
      (by simp [pbE, substitution, params, FormalRV.Symbolic.NExpr.subst, nexpr_eval])
      (by simp [recordsE, cbE, pow2wE, wE, eE, records, substitution, params, FormalRV.Symbolic.NExpr.subst,
        nexpr_eval])
  have relHigh (H : Nat) :
      (elabAt gGadgets aenv (H + 10) env (relH.substE (substitution v))).toBaseCom
        aenv (v "dim") env 0 = some (relHCmd v) := by
    simp only [relH, Circ.substE]
    exact HoareTailRow.release_call_lower H v aenv env _ _ _ _ (v "w3") (v "addrBase" + v "w3")
      (v "ppBase" + 2 ^ v "w3") (records v + 5 * v "ell" + 5 + 2 ^ v "w3" - v "w3" - 1)
      (by simp [wE, substitution, params, FormalRV.Symbolic.NExpr.subst, nexpr_eval])
      (by simp [abE, wE, substitution, params, FormalRV.Symbolic.NExpr.subst, nexpr_eval])
      (by simp [pbE, powwE, wE, substitution, params, FormalRV.Symbolic.NExpr.subst, nexpr_eval])
      (by simp [recordsE, cbE, pow2wE, powwE, wE, eE, records, substitution, params,
        FormalRV.Symbolic.NExpr.subst, nexpr_eval])
  have phaseLoopA (H : Nat) :
      (elabAt gGadgets aenv (H + 8) env (phaseA.substE (substitution v))).toBaseCom
        aenv (v "dim") env 0 = some (phaseACmd v tb) := by
    simp only [phaseA, Circ.substE, phaseACmd]
    rw [elab_forRange]
    have hlo : ((GExpr.lit 0).subst (substitution v)).eval env aenv = 0 := by
      simp [FormalRV.Symbolic.NExpr.subst, nexpr_eval]
    simp only [nexpr_eval, ev_width, hlo, Nat.sub_zero]
    rw [phaseCom, ← HoarePrimeLoopLowering.comAsc_eq_fold]
    apply ExE.toBaseCom_unrollAsc_lt aenv env 0 _ (phaseCell v tb (release v + v "ell")
      (v "tOff" * 4096)) (v "ell" + 1)
    intro b _
    have hrec : (((releaseE.add eE).add (.var "b")).subst
        ((substitution v).filter (fun p ↦ p.1 != "b"))).eval (("b", 0 + b) :: env) aenv =
        release v + v "ell" + b := by
      simp [releaseE, eE, cbE, pow2wE, wE, release, substitution, params, FormalRV.Symbolic.NExpr.subst,
        nexpr_eval]
    rw [elab_cif, hrec]
    apply toBaseCom_cif aenv (v "dim") env _ _ _
    apply HoareTailRow.mpf_call_lower H v aenv _ env tb hT _ _ _ _ _ (v "w3") (v "w3")
      (v "ppBase") (v "ppBase" + 2 ^ v "w3") (v "tOff" * 4096 + b * 2 ^ v "w3") <;>
      simp [wE, pbE, powwE, toffE, substitution, params, FormalRV.Symbolic.NExpr.subst, nexpr_eval]
  have phaseLoopB (H : Nat) :
      (elabAt gGadgets aenv (H + 8) env (phaseB.substE (substitution v))).toBaseCom
        aenv (v "dim") env 0 = some (phaseBCmd v tb) := by
    simp only [phaseB, Circ.substE, phaseBCmd]
    rw [elab_forRange]
    have hlo : ((GExpr.lit 0).subst (substitution v)).eval env aenv = 0 := by
      simp [FormalRV.Symbolic.NExpr.subst, nexpr_eval]
    simp only [nexpr_eval, ev_width, hlo, Nat.sub_zero]
    rw [phaseCom, ← HoarePrimeLoopLowering.comAsc_eq_fold]
    apply ExE.toBaseCom_unrollAsc_lt aenv env 0 _ (phaseCell v tb (records v + 4 * v "ell" + 4)
      ((v "tOff" + 2 ^ (2 * v "w3")) * 4096)) (v "ell" + 1)
    intro b _
    have hrec : ((((recordsE.add ((GExpr.lit 4).mul eE)).add (.lit 4)).add (.var "b")).subst
        ((substitution v).filter (fun p ↦ p.1 != "b"))).eval (("b", 0 + b) :: env) aenv =
        records v + 4 * v "ell" + 4 + b := by
      simp [recordsE, eE, cbE, pow2wE, wE, records, substitution, params, FormalRV.Symbolic.NExpr.subst,
        nexpr_eval]
    rw [elab_cif, hrec]
    apply toBaseCom_cif aenv (v "dim") env _ _ _
    apply HoareTailRow.mpf_call_lower H v aenv _ env tb hT _ _ _ _ _ (v "w3") (v "w3")
      (v "ppBase") (v "ppBase" + 2 ^ v "w3") ((v "tOff" + 2 ^ (2 * v "w3")) * 4096 +
        b * 2 ^ v "w3") <;>
      simp [wE, pbE, powwE, toffE, pow2wE, substitution, params, FormalRV.Symbolic.NExpr.subst, nexpr_eval]
  have flip (H : Nat) :
      (elabAt gGadgets aenv (H + 2) env (flipS.substE (substitution v))).toBaseCom
        aenv (v "dim") env 0 = some (flipCmd v) := by
    show (elabAt gGadgets aenv (H + 2) env (.forRange "b" (.lit 0)
      ((GExpr.lit (v "ell")).add (.lit 1))
      (.X (((GExpr.lit (v "helpBase")).add ((GExpr.lit 3).mul (.var "b"))).add
        (.lit 1))))).toBaseCom aenv (v "dim") env 0 = _
    exact flip_lower (v "dim") (v "helpBase") (v "ell" + 1) H env env aenv _ rfl
  have cond (H : Nat) (hH : 1 ≤ H) :
      (elabAt gGadgets aenv (H + 20) env (condS.substE (substitution v))).toBaseCom
        aenv (v "dim") env 0 = some (condCmd v aenv) := by
    obtain ⟨K, rfl⟩ : ∃ K, H = K + 1 := ⟨H - 1, by omega⟩
    simp only [condS, Circ.substE]
    rw [elab_cif, hfix1]
    apply toBaseCom_cif aenv (v "dim") env _ _ _
    rw [elab_seq]
    refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _ (lookupB (K + 6)) ?_
    rw [elab_seq]
    refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _ (flip (K + 16)) ?_
    rw [elab_seq]
    refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _ ?_ ?_
    · simp only [cmpS, Circ.substE]
      rw [elab_embed, hoff, Circ.toBaseCom, FormalRV.Symbolic.NExpr.eval, Nat.zero_add]
      exact HoareCompareSource.call_lower K (v "dim") (v "helpBase") (v "ell" + 1)
        (records v + 3 * v "ell" + 3) (by omega) env env aenv _ hcmpArgs
    rw [elab_seq]
    exact toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _ (flip (K + 14))
      (HoareLoop1ReadoutContract.call_lower _ _ _ _ _ (K + 10) _ _ _ hmx2Args)
  rw [body_shape]
  simp only [Circ.substE]
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _ (copyD (G + 31)) ?_
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _ (copyR (G + 30)) ?_
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _ (lookupA (G + 19)) ?_
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _ ?_ ?_
  · simp only [subS, Circ.substE]
    rw [elab_embed, hoff, Circ.toBaseCom, FormalRV.Symbolic.NExpr.eval, Nat.zero_add]
    exact HoareModAddSubPlacement.call_lower _ _ _ _ (G + 9) _ _ _ hsubArgs
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _
    (HoareLoop1ReadoutContract.call_lower _ _ _ _ _ (G + 24) _ _ _ hmx1Args) ?_
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _ ?_ ?_
  · simp only [cxS, Circ.substE]
    rw [elab_CX, hcx, hflag]
    exact toBaseCom_CX aenv (v "dim") env _ _
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _ (condAdd (G + 4)) ?_
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _ ?_ ?_
  · simp only [hS, Circ.substE]
    rw [elab_H, hflag]
    exact toBaseCom_H aenv (v "dim") env _
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _ ?_ ?_
  · simp only [meas1S, Circ.substE]
    rw [elab_measure, hflag, hfix]
    exact toBaseCom_measure aenv (v "dim") env _ _
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _ ?_ ?_
  · simp only [fix1S, Circ.substE]
    rw [elab_cif, elab_X, hflag, hfix]
    exact toBaseCom_cif aenv (v "dim") env _ _ _ (toBaseCom_X aenv (v "dim") env _)
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _ ?_ ?_
  · simp only [fix1S, Circ.substE]
    rw [elab_cif, elab_X, hflag, hfix]
    exact toBaseCom_cif aenv (v "dim") env _ _ _ (toBaseCom_X aenv (v "dim") env _)
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _ ?_ ?_
  · simp only [fixPS, Circ.substE]
    rw [elab_cif, elab_X, hflag, hslot]
    exact toBaseCom_cif aenv (v "dim") env _ _ _ (toBaseCom_X aenv (v "dim") env _)
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _ ?_ ?_
  · simp only [meas2S, Circ.substE]
    rw [elab_measure, hflag, hfix1]
    exact toBaseCom_measure aenv (v "dim") env _ _
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _ ?_ ?_
  · simp only [fix2S, Circ.substE]
    rw [elab_cif, elab_X, hflag, hfix1]
    exact toBaseCom_cif aenv (v "dim") env _ _ _ (toBaseCom_X aenv (v "dim") env _)
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _ (cond G hG) ?_
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _ (ppLow (G + 12)) ?_
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _ (ppHigh (G + 11)) ?_
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _ (phaseLoopA (G + 9)) ?_
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _ (phaseLoopB (G + 8)) ?_
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _ (relLow (G + 5)) ?_
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _ (relHigh (G + 4)) ?_
  rw [elab_seq]
  exact toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _ (copyR (G + 10)) (copyD (G + 10))

/-- ★ the actual parsed call, arguments evaluated once by QParam's call-by-value rule -/
theorem call_lower (G : Nat) (v : String → Nat) (aenv : ArrEnv) (env : VarEnv)
    (tb : Nat → Nat) (hT : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
    (hell : 1 ≤ v "ell") (args : List GExpr)
    (he : args.map (fun e ↦ e.eval env aenv) = params.map v) (hG : 1 ≤ G) :
    (elabAt gGadgets aenv (G + 36) env (.call "gUnloop3Step" args .idM)).toBaseCom
      aenv (v "dim") env 0 = some (command v aenv tb) := by
  obtain ⟨d, hd, hp, hb⟩ := params_shape
  have hl : args.map (fun e ↦ GExpr.lit (e.eval env aenv)) =
      params.map (fun s ↦ .lit (v s)) := by
    simpa only [List.map_map] using congrArg (List.map GExpr.lit) he
  rw [elab_call_idM gGadgets aenv (G + 35) env hd args rfl, hp, hb, hl]
  exact instantiated_lower G v aenv env tb hT hell hG

#verify_clean flip_lower
#verify_clean body_shape
#verify_clean instantiated_lower
#verify_clean call_lower

end FormalRV.Audit.Gidney2025.HoareUnloop3StepLowering
