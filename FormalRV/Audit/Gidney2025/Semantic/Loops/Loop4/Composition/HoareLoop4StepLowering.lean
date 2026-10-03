import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.HoareLoop4LookupPrefix
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.HoareLoop4LookupCompare
import FormalRV.Audit.Gidney2025.Semantic.Composition.HoareTailRow

/-!
# `gLoop4Step`, lowered

The parsed 17-statement body of `gLoop4Step` (`HoareLoop4Window.body`) lowers, at any caller
environment and array environment, to one explicit `BaseCom` built from the maintained per-callee
lowerings: the cascade, lookup, shifted subtract, readout, conditional adder, comparator, power
product, phase-flip and release call lowerings, and the statement lowerings of
`CX`/`H`/`measure`/`when`. The nine-statement prefix is spelled with the fourth-loop modules' own
commands, so `HoareLoop4LookupPrefix.parsed_prefix_with_frame` pins to it; the cells proof of the
row lives in `HoareLoop4StepCells`.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareLoop4StepLowering

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.Examples.Lookup.SegCohLowering (arrAt toBaseCom_seq_some toBaseCom_X toBaseCom_H
  toBaseCom_CX toBaseCom_measure toBaseCom_cif)
open ResourceProof (gGadgets)
open HoareLoop4Admission (stepParameters stepSize)
open HoareLoop4Window (body callEnv)
open HoareLoop4AdderReadout (recordBase nextBase next_base_value)

/-! ## §1 THE PARSED BODY, STATEMENT BY STATEMENT -/

def wE : GExpr := .var "w4"
def fE : GExpr := .var "f"
def abE : GExpr := .var "accBase"
def adE : GExpr := .var "addrBase"
def pbE : GExpr := .var "ppBase"
def cbE : GExpr := .var "cb"
def toffE : GExpr := .var "tOff"
def widthE : GExpr := fE.add (.lit 1)
def pow2wE : GExpr := (GExpr.lit 2).pow wE
def halfE : GExpr := wE.div (.lit 2)
def restE : GExpr := wE.sub halfE
def powHalfE : GExpr := (GExpr.lit 2).pow halfE
/-- `cb + 2^w4 - w4 - 1`: the opening lookup's records end here -/
def recordE : GExpr := ((cbE.add pow2wE).sub wE).sub (.lit 1)
/-- `cb + 2^w4 - w4 + 2*f`: the inline add-back's record base -/
def nextE : GExpr := ((cbE.add pow2wE).sub wE).add ((GExpr.lit 2).mul fE)
/-- the fixup slot -/
def fixE : GExpr := nextE.add fE
def flagE : GExpr := (abE.add ((GExpr.lit 3).mul widthE)).add (.lit 2)
/-- `cb + 2*(2^w4 - w4)`: both lookups' records end here -/
def twoLkE : GExpr := cbE.add ((GExpr.lit 2).mul (pow2wE.sub wE))
def relBaseE : GExpr := (twoLkE.add ((GExpr.lit 5).mul fE)).add (.lit 2)

def cxS : Circ := .call "cxCascade" [wE, .lit 3,
  ((GExpr.var "resBase").add ((GExpr.lit 3).mul ((GExpr.var "j").mul wE))).add (.lit 1),
  .lit 1, adE] .idM
def lookup1 : Circ := .call "lookupPP" [wE, widthE, adE, pbE, abE, .lit 3, toffE, cbE] .idM
def subS : Circ := .embed abE (.call "gidneyModAddSub" [fE, recordE] .idM)
def mx1 : Circ := .call "mxDescending" [widthE, abE, .lit 3, recordE.add fE] .idM
def cxF : Circ := .CX ((abE.add ((GExpr.lit 3).mul fE)).add (.lit 1)) flagE
def condAddArgs : List GExpr := [widthE, ((GExpr.lit 3).mul widthE).add (.lit 2), .var "trunc",
  nextE]
def condAddS : Circ := .embed abE (.call "conditionalAddPNC" condAddArgs .idM)
def hS : Circ := .H flagE
def measS : Circ := .measure flagE fixE
def fixS : Circ := .cif fixE (.X flagE)
def lookup2 : Circ := .call "lookupPP" [wE, widthE, adE, pbE, abE, .lit 3, toffE.add pow2wE,
  (((cbE.add pow2wE).sub wE).add ((GExpr.lit 3).mul fE)).add (.lit 1)] .idM
def cmpS : Circ := .embed abE (.call "gidneyCompare" [widthE, twoLkE.add ((GExpr.lit 3).mul fE)]
  .idM)
def mx2 : Circ := .call "mxDescending" [widthE, abE, .lit 3,
  (twoLkE.add ((GExpr.lit 4).mul fE)).add (.lit 1)] .idM
def condS : Circ := .cif fixE (lookup2 ⨾ cmpS ⨾ mx2)
def ppL : Circ := .call "powerProduct" [halfE, adE, pbE] .idM
def ppH : Circ := .call "powerProduct" [restE, adE.add halfE, pbE.add powHalfE] .idM
def phaseA : Circ := .forRange "b" (.lit 0) widthE
  (.cif ((recordE.add fE).add (.var "b"))
    (.call "maskedPhaseFlips" [halfE, restE, pbE, pbE.add powHalfE,
      (toffE.mul (.lit 4096)).add ((GExpr.var "b").mul powHalfE)] .idM))
def phaseB : Circ := .forRange "b" (.lit 0) widthE
  (.cif (((twoLkE.add ((GExpr.lit 4).mul fE)).add (.lit 1)).add (.var "b"))
    (.call "maskedPhaseFlips" [halfE, restE, pbE, pbE.add powHalfE,
      ((toffE.add pow2wE).mul (.lit 4096)).add ((GExpr.var "b").mul powHalfE)] .idM))
def relL : Circ := .call "powerProductRelease" [halfE, adE, pbE, relBaseE] .idM
def relH : Circ := .call "powerProductRelease" [restE, adE.add halfE, pbE.add powHalfE,
  ((relBaseE.add powHalfE).sub halfE).sub (.lit 1)] .idM

/-- the parsed body is exactly these seventeen statements, right-nested -/
theorem body_shape : body = (cxS ⨾ lookup1 ⨾ subS ⨾ mx1 ⨾ cxF ⨾ condAddS ⨾ hS ⨾ measS ⨾ fixS ⨾
    condS ⨾ ppL ⨾ ppH ⨾ phaseA ⨾ phaseB ⨾ relL ⨾ relH ⨾ cxS) := rfl

def params : List String := stepParameters

theorem params_shape : ∃ d : GadgetDef, GadgetEnv.find gGadgets "gLoop4Step" = some d ∧
    d.params = params ∧ d.body = body := ⟨_, rfl, rfl, rfl⟩

def substitution (v : String → Nat) : List (String × GExpr) :=
  params.zip (params.map (fun s ↦ .lit (v s)))

/-! ## §2 THE LOWERED COMMAND -/

/-- the low half of the address -/
def half (v : String → Nat) : Nat := v "w4" / 2
/-- the high half of the address -/
def rest (v : String → Nat) : Nat := v "w4" - v "w4" / 2
/-- the fixup slot: the inline add-back's next free record -/
def fixSlot (v : String → Nat) : Nat := nextBase v + v "f"
/-- the accumulator's flag wire -/
def flag (v : String → Nat) : Nat := v "accBase" + ModAddBackRow.flagW (v "f")
/-- both lookups' records end here -/
def twoLk (v : String → Nat) : Nat := v "cb" + 2 * (2 ^ v "w4" - v "w4")
def cmpBase (v : String → Nat) : Nat := twoLk v + 3 * v "f"
def mx2Base (v : String → Nat) : Nat := twoLk v + 4 * v "f" + 1
def relBase (v : String → Nat) : Nat := twoLk v + 5 * v "f" + 2

noncomputable def copyCmd (v : String → Nat) : BaseCom (v "dim") :=
  HoareCascadeContract.command (HoareLoop4Window.values v)
noncomputable def lookup1Cmd (v : String → Nat) (aenv : ArrEnv) : BaseCom (v "dim") :=
  HoareLookupContract.command (HoareLoop4LookupContract.values v) (arrAt aenv "Tanf")
noncomputable def lookup2Cmd (v : String → Nat) (aenv : ArrEnv) : BaseCom (v "dim") :=
  HoareLookupContract.command (HoareLoop4ComparisonLookup.values v) (arrAt aenv "Tanf")
noncomputable def subCmd (v : String → Nat) : BaseCom (v "dim") :=
  ConstAdders.addNoCarryComAt (v "dim") (v "accBase") (v "f" + 1) (recordBase v)
noncomputable def mx1Cmd (v : String → Nat) : BaseCom (v "dim") :=
  HoareReadoutContracts.mxChain (v "dim") (v "accBase") 3 (recordBase v + v "f") (v "f" + 1)
noncomputable def cxFCmd (v : String → Nat) : BaseCom (v "dim") :=
  Com.embedU (BaseUCom.CNOT (v "accBase" + (3 * v "f" + 1)) (flag v))
noncomputable def condAddCmd (v : String → Nat) : BaseCom (v "dim") :=
  HoareConditionalAddPlacement.command (v "dim") (v "accBase") (v "f" + 1) (nextBase v)
    (v "trunc") (ModAddBackRow.flagW (v "f"))
noncomputable def hCmd (v : String → Nat) : BaseCom (v "dim") :=
  Com.embedU (BaseUCom.H (flag v))
noncomputable def measCmd (v : String → Nat) : BaseCom (v "dim") :=
  Com.meas (flag v) (Com.embedU (BaseUCom.X (fixSlot v))) Com.cskip
noncomputable def fixCmd (v : String → Nat) : BaseCom (v "dim") :=
  Com.meas (fixSlot v) (Com.embedU (BaseUCom.X (flag v))) Com.cskip
noncomputable def cmpCmd (v : String → Nat) : BaseCom (v "dim") :=
  HoareCompareSource.sourceCommand (v "dim") (v "accBase") (v "f" + 1) (cmpBase v)
noncomputable def mx2Cmd (v : String → Nat) : BaseCom (v "dim") :=
  HoareReadoutContracts.mxChain (v "dim") (v "accBase") 3 (mx2Base v) (v "f" + 1)
noncomputable def condCmd (v : String → Nat) (aenv : ArrEnv) : BaseCom (v "dim") :=
  Com.meas (fixSlot v) (.useq (lookup2Cmd v aenv) (.useq (cmpCmd v) (mx2Cmd v))) Com.cskip
noncomputable def ppLCmd (v : String → Nat) : BaseCom (v "dim") :=
  LookupPP.ppCom (v "dim") (v "addrBase") (v "ppBase") (half v)
noncomputable def ppHCmd (v : String → Nat) : BaseCom (v "dim") :=
  LookupPP.ppCom (v "dim") (v "addrBase" + half v) (v "ppBase" + 2 ^ half v) (rest v)
/-- one record-conditioned phase flip of a vent loop: record `rec + b`, table offset `base` -/
noncomputable def phaseCell (v : String → Nat) (tb : Nat → Nat) (rec base b : Nat) :
    BaseCom (v "dim") :=
  Com.meas (rec + b)
    (FormalRV.Audit.GidneyEkera2021.SemanticProof.mpfCom (v "dim")
      (fun i k ↦ Nat.testBit (tb (base + b * 2 ^ half v + i)) k) (v "ppBase")
      (v "ppBase" + 2 ^ half v) (2 ^ half v) (2 ^ rest v))
    Com.cskip
noncomputable def phaseCom (v : String → Nat) (tb : Nat → Nat) (rec base : Nat) :
    BaseCom (v "dim") :=
  (List.range (v "f" + 1)).foldl (fun acc b ↦ Com.useq acc (phaseCell v tb rec base b))
    Com.cskip
noncomputable def phaseACmd (v : String → Nat) (tb : Nat → Nat) : BaseCom (v "dim") :=
  phaseCom v tb (recordBase v + v "f") (v "tOff" * 4096)
noncomputable def phaseBCmd (v : String → Nat) (tb : Nat → Nat) : BaseCom (v "dim") :=
  phaseCom v tb (mx2Base v) ((v "tOff" + 2 ^ v "w4") * 4096)
noncomputable def relLCmd (v : String → Nat) : BaseCom (v "dim") :=
  PPRelease.ppReleaseCom (v "dim") (half v) (v "addrBase") (v "ppBase") (relBase v)
    PPRelease.lamCZ
noncomputable def relHCmd (v : String → Nat) : BaseCom (v "dim") :=
  PPRelease.ppReleaseCom (v "dim") (rest v) (v "addrBase" + half v) (v "ppBase" + 2 ^ half v)
    (relBase v + 2 ^ half v - half v - 1) PPRelease.lamCZ

/-- the whole lowered step, in the source's own right-nested order -/
noncomputable def command (v : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat) :
    BaseCom (v "dim") :=
  .useq (copyCmd v) (.useq (lookup1Cmd v aenv) (.useq (subCmd v) (.useq (mx1Cmd v)
    (.useq (cxFCmd v) (.useq (condAddCmd v) (.useq (hCmd v) (.useq (measCmd v)
    (.useq (fixCmd v) (.useq (condCmd v aenv) (.useq (ppLCmd v) (.useq (ppHCmd v)
    (.useq (phaseACmd v tb) (.useq (phaseBCmd v tb) (.useq (relLCmd v) (.useq (relHCmd v)
    (copyCmd v))))))))))))))))

/-- the five inline add-back statements are `HoareModAddBackPlacement.command` -/
theorem addback_eq (v : String → Nat) :
    Com.useq (cxFCmd v) (.useq (condAddCmd v) (.useq (hCmd v) (.useq (measCmd v) (fixCmd v)))) =
      HoareModAddBackPlacement.command (v "dim") (v "accBase") (v "f") (v "trunc") (nextBase v)
        (v "f") := rfl

/-- the prefix the fourth-loop modules speak about, and the arithmetic frame's command -/
theorem prefix_eq (v : String → Nat) :
    Com.useq (subCmd v) (.useq (mx1Cmd v) (.useq (cxFCmd v) (.useq (condAddCmd v) (.useq (hCmd v)
      (.useq (measCmd v) (fixCmd v)))))) =
      Com.useq (subCmd v) (.useq (mx1Cmd v) (HoareModAddBackPlacement.command (v "dim")
        (v "accBase") (v "f") (v "trunc") (nextBase v) (v "f"))) := rfl

/-! ## §3 EVALUATION OF THE SUBSTITUTED EXPRESSIONS -/

section eval
variable (v : String → Nat) (aenv : ArrEnv) (env : VarEnv)

theorem ev_record : (recordE.subst (substitution v)).eval env aenv = recordBase v := by
  simp [recordE, cbE, pow2wE, wE, recordBase, substitution, params, stepParameters, FormalRV.Symbolic.NExpr.subst,
    nexpr_eval]
theorem ev_next : (nextE.subst (substitution v)).eval env aenv = nextBase v := by
  rw [next_base_value]
  simp [nextE, cbE, pow2wE, wE, fE, substitution, params, stepParameters, FormalRV.Symbolic.NExpr.subst, nexpr_eval]
theorem ev_fix : (fixE.subst (substitution v)).eval env aenv = fixSlot v := by
  simp only [fixE, FormalRV.Symbolic.NExpr.subst, nexpr_eval, ev_next, fixSlot]
  simp [fE, substitution, params, stepParameters, FormalRV.Symbolic.NExpr.subst, nexpr_eval]
theorem ev_flag : (flagE.subst (substitution v)).eval env aenv = flag v := by
  simp [flagE, abE, widthE, fE, flag, ModAddBackRow.flagW, substitution, params, stepParameters,
    FormalRV.Symbolic.NExpr.subst, nexpr_eval]
  omega
theorem ev_ab : (abE.subst (substitution v)).eval env aenv = v "accBase" := by
  simp [abE, substitution, params, stepParameters, FormalRV.Symbolic.NExpr.subst, nexpr_eval]
theorem ev_width : (widthE.subst (substitution v)).eval env aenv = v "f" + 1 := by
  simp [widthE, fE, substitution, params, stepParameters, FormalRV.Symbolic.NExpr.subst, nexpr_eval]
theorem ev_twoLk : (twoLkE.subst (substitution v)).eval env aenv = twoLk v := by
  simp [twoLkE, cbE, pow2wE, wE, twoLk, substitution, params, stepParameters, FormalRV.Symbolic.NExpr.subst,
    nexpr_eval]
theorem ev_half : (halfE.subst (substitution v)).eval env aenv = half v := by
  simp [halfE, wE, half, substitution, params, stepParameters, FormalRV.Symbolic.NExpr.subst, nexpr_eval]
theorem ev_rest : (restE.subst (substitution v)).eval env aenv = rest v := by
  simp [restE, halfE, wE, rest, substitution, params, stepParameters, FormalRV.Symbolic.NExpr.subst, nexpr_eval]
theorem ev_powHalf : (powHalfE.subst (substitution v)).eval env aenv = 2 ^ half v := by
  simp [powHalfE, halfE, wE, half, substitution, params, stepParameters, FormalRV.Symbolic.NExpr.subst, nexpr_eval]
theorem ev_relBase : (relBaseE.subst (substitution v)).eval env aenv = relBase v := by
  simp only [relBaseE, FormalRV.Symbolic.NExpr.subst, nexpr_eval, ev_twoLk, relBase]
  simp [fE, substitution, params, stepParameters, FormalRV.Symbolic.NExpr.subst, nexpr_eval]

end eval

/-! ## §4 THE LOWERING -/

/-- ★ the literal instantiation of all ten formals lowers to `command`, at any caller
environment: every callee through its own maintained lowering. -/
theorem instantiated_lower (G : Nat) (v : String → Nat) (aenv : ArrEnv) (env : VarEnv)
    (tb : Nat → Nat) (hT : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
    (hf : 1 ≤ v "f") :
    (elabAt gGadgets aenv (G + 33) env (body.substE (substitution v))).toBaseCom
      aenv (v "dim") env 0 = some (command v aenv tb) := by
  have hp := Nat.lt_two_pow_self (n := v "w4")
  have copy (H : Nat) :
      (elabAt gGadgets aenv (H + 3) env (cxS.substE (substitution v))).toBaseCom
        aenv (v "dim") env 0 = some (copyCmd v) := by
    simp only [cxS, Circ.substE]
    apply HoareCascadeContract.call_lower H (HoareLoop4Window.values v)
    simp +decide [wE, adE, HoareLoop4Window.values, substitution, params, stepParameters,
      FormalRV.Symbolic.NExpr.subst, nexpr_eval]
  have lookupA (H : Nat) :
      (elabAt gGadgets aenv (H + 13) env (lookup1.substE (substitution v))).toBaseCom
        aenv (v "dim") env 0 = some (lookup1Cmd v aenv) := by
    simp only [lookup1, Circ.substE]
    apply LookupPP.lookupPP_call_lower _ _ _ _ _ _ _ _ _ H
    simp +decide [wE, widthE, fE, adE, pbE, abE, toffE, cbE, HoareLoop4LookupContract.values,
      substitution, params, stepParameters, FormalRV.Symbolic.NExpr.subst, nexpr_eval]
  have lookupB (H : Nat) :
      (elabAt gGadgets aenv (H + 13) env (lookup2.substE (substitution v))).toBaseCom
        aenv (v "dim") env 0 = some (lookup2Cmd v aenv) := by
    simp only [lookup2, Circ.substE]
    apply LookupPP.lookupPP_call_lower _ _ _ _ _ _ _ _ _ H
    simp +decide [wE, widthE, fE, adE, pbE, abE, toffE, cbE, pow2wE,
      HoareLoop4ComparisonLookup.values, HoareLoop4LookupPrefix.tailBase, nextBase, recordBase,
      substitution, params, stepParameters, FormalRV.Symbolic.NExpr.subst, nexpr_eval]
    omega
  have hoff := ev_ab v aenv env
  have hflag := ev_flag v aenv env
  have hfix := ev_fix v aenv env
  have hsubArgs : ([fE, recordE].map (GExpr.subst (substitution v))).map
      (fun e ↦ e.eval env aenv) = [v "f", recordBase v] := by
    simp only [List.map_cons, List.map_nil, ev_record]
    simp [fE, substitution, params, stepParameters, FormalRV.Symbolic.NExpr.subst, nexpr_eval]
  have hmx1Args : ([widthE, abE, .lit 3, recordE.add fE].map (GExpr.subst (substitution v))).map
      (fun e ↦ e.eval env aenv) = [v "f" + 1, v "accBase", 3, recordBase v + v "f"] := by
    simp only [List.map_cons, List.map_nil, ev_width, ev_ab, FormalRV.Symbolic.NExpr.subst, nexpr_eval, ev_record]
    simp [fE, substitution, params, stepParameters, FormalRV.Symbolic.NExpr.subst, nexpr_eval]
  have hmx2Args : ([widthE, abE, .lit 3, (twoLkE.add ((GExpr.lit 4).mul fE)).add (.lit 1)].map
      (GExpr.subst (substitution v))).map (fun e ↦ e.eval env aenv) =
      [v "f" + 1, v "accBase", 3, mx2Base v] := by
    simp only [List.map_cons, List.map_nil, ev_width, ev_ab, FormalRV.Symbolic.NExpr.subst, nexpr_eval, ev_twoLk,
      mx2Base]
    simp [fE, substitution, params, stepParameters, FormalRV.Symbolic.NExpr.subst, nexpr_eval]
  have hcmpArgs : ([widthE, twoLkE.add ((GExpr.lit 3).mul fE)].map
      (GExpr.subst (substitution v))).map (fun e ↦ e.eval env aenv) =
      [v "f" + 1, cmpBase v] := by
    simp only [List.map_cons, List.map_nil, ev_width, FormalRV.Symbolic.NExpr.subst, nexpr_eval, ev_twoLk, cmpBase]
    simp [fE, substitution, params, stepParameters, FormalRV.Symbolic.NExpr.subst, nexpr_eval]
  have hcx : (((abE.add ((GExpr.lit 3).mul fE)).add (.lit 1)).subst (substitution v)).eval env
      aenv = v "accBase" + (3 * v "f" + 1) := by
    simp [abE, fE, substitution, params, stepParameters, FormalRV.Symbolic.NExpr.subst, nexpr_eval, Nat.add_assoc]
  have hcond : (condAddArgs.map (GExpr.subst (substitution v))).map
      (fun e ↦ GExpr.lit (e.eval env aenv)) =
      [.lit (v "f" + 1), .lit (ModAddBackRow.flagW (v "f")), .lit (v "trunc"),
        .lit (nextBase v)] := by
    simp only [condAddArgs, List.map_cons, List.map_nil, ev_width, ev_next, FormalRV.Symbolic.NExpr.subst,
      nexpr_eval, ModAddBackRow.flagW]
    simp [widthE, fE, substitution, params, stepParameters, FormalRV.Symbolic.NExpr.subst, nexpr_eval]
  have condAdd (H : Nat) :
      (elabAt gGadgets aenv (H + 24) env (condAddS.substE (substitution v))).toBaseCom
        aenv (v "dim") env 0 = some (condAddCmd v) := by
    simp only [condAddS, Circ.substE]
    rw [elab_embed, hoff, Circ.toBaseCom, FormalRV.Symbolic.NExpr.eval, Nat.zero_add]
    obtain ⟨d, hd⟩ : ∃ d, GadgetEnv.find gGadgets "conditionalAddPNC" = some d := ⟨_, rfl⟩
    rw [ResourceProof.elab_call_lit_args hd _ rfl, hcond]
    exact ConstAdders.g_conditionalAddPNC_lowerAt (v "dim") (v "accBase") (v "f" + 1)
      (ModAddBackRow.flagW (v "f")) (v "trunc") (nextBase v) H env env aenv
  have ppLow (H : Nat) :
      (elabAt gGadgets aenv (H + 7) env (ppL.substE (substitution v))).toBaseCom
        aenv (v "dim") env 0 = some (ppLCmd v) := by
    simp only [ppL, Circ.substE]
    exact HoareTailRow.pp_call_lower H v aenv env _ _ _ (half v) (v "addrBase") (v "ppBase")
      (ev_half v aenv env)
      (by simp [adE, substitution, params, stepParameters, FormalRV.Symbolic.NExpr.subst, nexpr_eval])
      (by simp [pbE, substitution, params, stepParameters, FormalRV.Symbolic.NExpr.subst, nexpr_eval])
  have ppHigh (H : Nat) :
      (elabAt gGadgets aenv (H + 7) env (ppH.substE (substitution v))).toBaseCom
        aenv (v "dim") env 0 = some (ppHCmd v) := by
    simp only [ppH, Circ.substE]
    exact HoareTailRow.pp_call_lower H v aenv env _ _ _ (rest v) (v "addrBase" + half v)
      (v "ppBase" + 2 ^ half v) (ev_rest v aenv env)
      (by simp only [FormalRV.Symbolic.NExpr.subst, nexpr_eval, ev_half]
          simp [adE, substitution, params, stepParameters, FormalRV.Symbolic.NExpr.subst, nexpr_eval])
      (by simp only [FormalRV.Symbolic.NExpr.subst, nexpr_eval, ev_powHalf]
          simp [pbE, substitution, params, stepParameters, FormalRV.Symbolic.NExpr.subst, nexpr_eval])
  have relLow (H : Nat) :
      (elabAt gGadgets aenv (H + 10) env (relL.substE (substitution v))).toBaseCom
        aenv (v "dim") env 0 = some (relLCmd v) := by
    simp only [relL, Circ.substE]
    exact HoareTailRow.release_call_lower H v aenv env _ _ _ _ (half v) (v "addrBase")
      (v "ppBase") (relBase v) (ev_half v aenv env)
      (by simp [adE, substitution, params, stepParameters, FormalRV.Symbolic.NExpr.subst, nexpr_eval])
      (by simp [pbE, substitution, params, stepParameters, FormalRV.Symbolic.NExpr.subst, nexpr_eval])
      (ev_relBase v aenv env)
  have relHigh (H : Nat) :
      (elabAt gGadgets aenv (H + 10) env (relH.substE (substitution v))).toBaseCom
        aenv (v "dim") env 0 = some (relHCmd v) := by
    simp only [relH, Circ.substE]
    exact HoareTailRow.release_call_lower H v aenv env _ _ _ _ (rest v) (v "addrBase" + half v)
      (v "ppBase" + 2 ^ half v) (relBase v + 2 ^ half v - half v - 1) (ev_rest v aenv env)
      (by simp only [FormalRV.Symbolic.NExpr.subst, nexpr_eval, ev_half]
          simp [adE, substitution, params, stepParameters, FormalRV.Symbolic.NExpr.subst, nexpr_eval])
      (by simp only [FormalRV.Symbolic.NExpr.subst, nexpr_eval, ev_powHalf]
          simp [pbE, substitution, params, stepParameters, FormalRV.Symbolic.NExpr.subst, nexpr_eval])
      (by simp only [FormalRV.Symbolic.NExpr.subst, nexpr_eval, ev_relBase, ev_powHalf, ev_half])
  have phaseLoopA (H : Nat) :
      (elabAt gGadgets aenv (H + 8) env (phaseA.substE (substitution v))).toBaseCom
        aenv (v "dim") env 0 = some (phaseACmd v tb) := by
    simp only [phaseA, Circ.substE, phaseACmd]
    rw [elab_forRange]
    have hlo : ((GExpr.lit 0).subst (substitution v)).eval env aenv = 0 := by
      simp [FormalRV.Symbolic.NExpr.subst, nexpr_eval]
    simp only [nexpr_eval, ev_width, hlo, Nat.sub_zero]
    rw [phaseCom, ← HoarePrimeLoopLowering.comAsc_eq_fold]
    apply ExE.toBaseCom_unrollAsc_lt aenv env 0 _ (phaseCell v tb (recordBase v + v "f")
      (v "tOff" * 4096)) (v "f" + 1)
    intro b _
    have hrec : (((recordE.add fE).add (.var "b")).subst
        ((substitution v).filter (fun p ↦ p.1 != "b"))).eval (("b", 0 + b) :: env) aenv =
        recordBase v + v "f" + b := by
      simp [recordE, fE, cbE, pow2wE, wE, recordBase, substitution, params, stepParameters,
        FormalRV.Symbolic.NExpr.subst, nexpr_eval]
    rw [elab_cif, hrec]
    apply toBaseCom_cif aenv (v "dim") env _ _ _
    apply HoareTailRow.mpf_call_lower H v aenv _ env tb hT _ _ _ _ _ (half v) (rest v)
      (v "ppBase") (v "ppBase" + 2 ^ half v) (v "tOff" * 4096 + b * 2 ^ half v) <;>
      simp [halfE, restE, wE, pbE, powHalfE, toffE, half, rest, substitution, params,
        stepParameters, FormalRV.Symbolic.NExpr.subst, nexpr_eval]
  have phaseLoopB (H : Nat) :
      (elabAt gGadgets aenv (H + 8) env (phaseB.substE (substitution v))).toBaseCom
        aenv (v "dim") env 0 = some (phaseBCmd v tb) := by
    simp only [phaseB, Circ.substE, phaseBCmd]
    rw [elab_forRange]
    have hlo : ((GExpr.lit 0).subst (substitution v)).eval env aenv = 0 := by
      simp [FormalRV.Symbolic.NExpr.subst, nexpr_eval]
    simp only [nexpr_eval, ev_width, hlo, Nat.sub_zero]
    rw [phaseCom, ← HoarePrimeLoopLowering.comAsc_eq_fold]
    apply ExE.toBaseCom_unrollAsc_lt aenv env 0 _ (phaseCell v tb (mx2Base v)
      ((v "tOff" + 2 ^ v "w4") * 4096)) (v "f" + 1)
    intro b _
    have hrec : ((((twoLkE.add ((GExpr.lit 4).mul fE)).add (.lit 1)).add (.var "b")).subst
        ((substitution v).filter (fun p ↦ p.1 != "b"))).eval (("b", 0 + b) :: env) aenv =
        mx2Base v + b := by
      simp [twoLkE, fE, cbE, pow2wE, wE, mx2Base, twoLk, substitution, params, stepParameters,
        FormalRV.Symbolic.NExpr.subst, nexpr_eval]
    rw [elab_cif, hrec]
    apply toBaseCom_cif aenv (v "dim") env _ _ _
    apply HoareTailRow.mpf_call_lower H v aenv _ env tb hT _ _ _ _ _ (half v) (rest v)
      (v "ppBase") (v "ppBase" + 2 ^ half v) ((v "tOff" + 2 ^ v "w4") * 4096 +
        b * 2 ^ half v) <;>
      simp [halfE, restE, wE, pbE, powHalfE, toffE, pow2wE, half, rest, substitution, params,
        stepParameters, FormalRV.Symbolic.NExpr.subst, nexpr_eval]
  have cond (H : Nat) :
      (elabAt gGadgets aenv (H + 20) env (condS.substE (substitution v))).toBaseCom
        aenv (v "dim") env 0 = some (condCmd v aenv) := by
    simp only [condS, Circ.substE]
    rw [elab_cif, hfix]
    apply toBaseCom_cif aenv (v "dim") env _ _ _
    rw [elab_seq]
    refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _ (lookupB (H + 5)) ?_
    rw [elab_seq]
    refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _ ?_
      (HoareLoop1ReadoutContract.call_lower _ _ _ _ _ (H + 11) _ _ _ hmx2Args)
    simp only [cmpS, Circ.substE]
    rw [elab_embed, hoff, Circ.toBaseCom, FormalRV.Symbolic.NExpr.eval, Nat.zero_add]
    exact HoareCompareSource.call_lower H (v "dim") (v "accBase") (v "f" + 1) (cmpBase v)
      (by omega) env env aenv _ hcmpArgs
  rw [body_shape]
  simp only [Circ.substE]
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _ (copy (G + 29)) ?_
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _ (lookupA (G + 18)) ?_
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _ ?_ ?_
  · simp only [subS, Circ.substE]
    rw [elab_embed, hoff, Circ.toBaseCom, FormalRV.Symbolic.NExpr.eval, Nat.zero_add]
    exact HoareModAddSubPlacement.call_lower _ _ _ _ (G + 9) _ _ _ hsubArgs
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _
    (HoareLoop1ReadoutContract.call_lower _ _ _ _ _ (G + 23) _ _ _ hmx1Args) ?_
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _ ?_ ?_
  · simp only [cxF, Circ.substE]
    rw [elab_CX, hcx, hflag]
    exact toBaseCom_CX aenv (v "dim") env _ _
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _ (condAdd (G + 3)) ?_
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _ ?_ ?_
  · simp only [hS, Circ.substE]
    rw [elab_H, hflag]
    exact toBaseCom_H aenv (v "dim") env _
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _ ?_ ?_
  · simp only [measS, Circ.substE]
    rw [elab_measure, hflag, hfix]
    exact toBaseCom_measure aenv (v "dim") env _ _
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _ ?_ ?_
  · simp only [fixS, Circ.substE]
    rw [elab_cif, elab_X, hflag, hfix]
    exact toBaseCom_cif aenv (v "dim") env _ _ _ (toBaseCom_X aenv (v "dim") env _)
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _ (cond (G + 3)) ?_
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _ (ppLow (G + 15)) ?_
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _ (ppHigh (G + 14)) ?_
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _ (phaseLoopA (G + 12)) ?_
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _ (phaseLoopB (G + 11)) ?_
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _ (relLow (G + 8)) ?_
  rw [elab_seq]
  exact toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _ (relHigh (G + 7)) (copy (G + 14))

/-- ★ the actual parsed call, arguments evaluated once by QParam's call-by-value rule -/
theorem call_lower (G : Nat) (v : String → Nat) (aenv : ArrEnv) (env : VarEnv)
    (tb : Nat → Nat) (hT : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
    (hf : 1 ≤ v "f") (args : List GExpr)
    (he : args.map (fun e ↦ e.eval env aenv) = params.map v) :
    (elabAt gGadgets aenv (G + 34) env (.call "gLoop4Step" args .idM)).toBaseCom
      aenv (v "dim") env 0 = some (command v aenv tb) := by
  obtain ⟨d, hd, hp, hb⟩ := params_shape
  have hl : args.map (fun e ↦ GExpr.lit (e.eval env aenv)) =
      params.map (fun s ↦ .lit (v s)) := by
    simpa only [List.map_map] using congrArg (List.map GExpr.lit) he
  rw [elab_call_idM gGadgets aenv (G + 33) env hd args rfl, hp, hb, hl]
  exact instantiated_lower G v aenv env tb hT hf

/-! ## §5 THE PREFIX, AT THE CALLEE ENVIRONMENT (what `parsed_prefix_with_frame` pins to) -/

/-- the nine-statement prefix's lowering at the callee environment: the fourth-loop modules'
own commands, in their own grouping -/
theorem prefix_lower (G : Nat) (v : String → Nat) (aenv : ArrEnv) :
    (elabAt gGadgets aenv (G + 30) (callEnv v) HoareLoop4LookupPrefix.statement).toBaseCom
      aenv (v "dim") (callEnv v) 0 = some (.useq (copyCmd v) (.useq (lookup1Cmd v aenv)
        (HoareLoop4ArithmeticFrame.command v))) := by
  rw [HoareLoop4LookupPrefix.statement, elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") (callEnv v) 0 _ _ _ _
    (HoareLoop4Window.lower (G + 26) v aenv).1 ?_
  rw [HoareLoop4LookupArithmetic.statement, elab_seq]
  exact toBaseCom_seq_some aenv (v "dim") (callEnv v) 0 _ _ _ _
    (HoareLoop4LookupContract.lower (G + 15) v aenv) (HoareLoop4ArithmeticFrame.lower G v aenv)

#verify_clean body_shape
#verify_clean instantiated_lower
#verify_clean call_lower
#verify_clean prefix_lower

end FormalRV.Audit.Gidney2025.HoareLoop4StepLowering
