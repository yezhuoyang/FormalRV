import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Composition.HoareUnloop3RoundsCells
import FormalRV.Audit.Gidney2025.Semantic.Readout.Outcomes.HoareOutcomes

/-! # `gUnloop3`, LOWERED

The reverse third loop's top unit: the rounds, then a ten-statement tail — the helper's Z
readout (`mzDescending`), the residue rail's inlined X readout, a copy of the dlog word into the
address, two power products, the closing vent, two releases and the uncopy.  Every statement
lowers through its own maintained lowering; the body is pinned to the parsed gadget by `rfl`. -/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareUnloop3TopLowering

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.Hoare
open FormalRV.Examples.Lookup.SegCohLowering (toBaseCom_seq_some toBaseCom_X toBaseCom_H
  toBaseCom_measure toBaseCom_cif)
open ResourceProof (gGadgets)
open HoareUnloop3StepCells (bandWidth)
open HoareUnloop3HalfLowering (widthG)
open HoareUnloop3RoundsLowering (roundG)

/-! ## §1 THE PARSED BODY -/

/-- the rounds' whole record band -/
def baseG : GExpr := .add (.var "cb") (.mul (.sub (.var "W3a") (.lit 2)) roundG)
/-- the residue wire of trip `b` -/
def qbG : GExpr := .add (.add (.var "resBase") (.lit 1)) (.mul (.lit 3) (.var "b"))
/-- the X-readout record of trip `b` -/
def rbG : GExpr := .add (.add (.add baseG (.var "ell")) (.lit 1)) (.var "b")
def pow2wG : GExpr := .pow (.lit 2) (.var "w3")

def roundsArgs : List GExpr := [.var "w3", .var "W3a", .var "W3b", .var "ell", .var "modulus",
  .var "dlogBase", .var "resBase", .var "addrBase", .var "ppBase", .var "helpBase", .var "tOff",
  .var "ventA", .var "recBase", .var "cb"]
def roundsCall : Circ := .call "gUnloop3Rounds" roundsArgs .idM
def mzArgs : List GExpr := [.add (.var "ell") (.lit 1), .add (.var "helpBase") (.lit 1), .lit 3,
  baseG]
def mzCall : Circ := .call "mzDescending" mzArgs .idM
def mxLoop : Circ := .forRange "b" (.lit 0) (.add (.var "ell") (.lit 1))
  (.seq (.H qbG) (.seq (.measure qbG rbG) (.cif rbG (.X qbG))))
def cxArgs : List GExpr := [.mul (.lit 2) (.var "w3"), .lit 3, .add (.var "dlogBase") (.lit 1),
  .lit 1, .var "addrBase"]
def cxCall : Circ := .call "cxCascade" cxArgs .idM
def ppLCall : Circ := .call "powerProduct" [.var "w3", .var "addrBase", .var "ppBase"] .idM
def ppHCall : Circ := .call "powerProduct" [.var "w3", .add (.var "addrBase") (.var "w3"),
  .add (.var "ppBase") pow2wG] .idM
def ventLoop : Circ := .forRange "b" (.lit 0) (.add (.var "ell") (.lit 1))
  (.cif rbG (.call "maskedPhaseFlips" [.var "w3", .var "w3", .var "ppBase",
    .add (.var "ppBase") pow2wG, .add (.mul (.var "ventC") (.lit 4096)) (.mul (.var "b") pow2wG)]
    .idM))
def relBaseG : GExpr := .add (.add baseG (.mul (.lit 2) (.var "ell"))) (.lit 2)
def relLCall : Circ := .call "powerProductRelease" [.var "w3", .var "addrBase", .var "ppBase",
  relBaseG] .idM
def relHCall : Circ := .call "powerProductRelease" [.var "w3", .add (.var "addrBase") (.var "w3"),
  .add (.var "ppBase") pow2wG, .sub (.sub (.add relBaseG pow2wG) (.var "w3")) (.lit 1)] .idM

def body : Circ := .seq roundsCall (.seq mzCall (.seq mxLoop (.seq cxCall (.seq ppLCall
  (.seq ppHCall (.seq ventLoop (.seq relLCall (.seq relHCall cxCall))))))))

def params : List String := ["w3", "W3a", "W3b", "ell", "modulus", "dlogBase", "resBase",
  "addrBase", "ppBase", "helpBase", "tOff", "ventC", "ventA", "recBase", "cb"]

theorem shape : ∃ d : GadgetDef, GadgetEnv.find gGadgets "gUnloop3" = some d ∧
    d.params = params ∧ d.body = body := ⟨_, rfl, rfl, rfl⟩

def substitution (v : String → Nat) : List (String × GExpr) :=
  params.zip (params.map (fun s ↦ .lit (v s)))

theorem filter_b (v : String → Nat) :
    (substitution v).filter (fun p ↦ p.1 != "b") = substitution v := rfl

/-! ## §2 THE VALUES AND THE LOWERED COMMAND -/

/-- the rounds' record band ends here: the tail's records start -/
def base (v : String → Nat) : Nat := v "cb" + (v "W3a" - 2) * (2 * v "W3b" * bandWidth v)
/-- the copy of the dlog word into the address -/
def copyValues (v : String → Nat) : String → Nat
  | "n" => 2 * v "w3"
  | "cStride" => 3
  | "cBase" => v "dlogBase" + 1
  | "tStride" => 1
  | "tBase" => v "addrBase"
  | s => v s

noncomputable def roundsCmd (v : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat) :
    BaseCom (v "dim") :=
  HoareUnloop3RoundsLowering.command v aenv tb
noncomputable def mzCmd (v : String → Nat) : BaseCom (v "dim") :=
  MzOutcomes.mzChain (v "dim") (v "helpBase" + 1) 3 (base v) (v "ell" + 1)
noncomputable def mxCmd (v : String → Nat) : BaseCom (v "dim") :=
  HoareReadoutContracts.mxChain (v "dim") (v "resBase" + 1) 3 (base v + v "ell" + 1) (v "ell" + 1)
noncomputable def cxCmd (v : String → Nat) : BaseCom (v "dim") :=
  HoareCascadeContract.command (copyValues v)
noncomputable def ppLCmd (v : String → Nat) : BaseCom (v "dim") :=
  LookupPP.ppCom (v "dim") (v "addrBase") (v "ppBase") (v "w3")
noncomputable def ppHCmd (v : String → Nat) : BaseCom (v "dim") :=
  LookupPP.ppCom (v "dim") (v "addrBase" + v "w3") (v "ppBase" + 2 ^ v "w3") (v "w3")
noncomputable def ventCmd (v : String → Nat) (tb : Nat → Nat) : BaseCom (v "dim") :=
  HoareUnloop3StepLowering.phaseCom v tb (base v + v "ell" + 1) (v "ventC" * 4096)
noncomputable def relLCmd (v : String → Nat) : BaseCom (v "dim") :=
  PPRelease.ppReleaseCom (v "dim") (v "w3") (v "addrBase") (v "ppBase") (base v + 2 * v "ell" + 2)
    PPRelease.lamCZ
noncomputable def relHCmd (v : String → Nat) : BaseCom (v "dim") :=
  PPRelease.ppReleaseCom (v "dim") (v "w3") (v "addrBase" + v "w3") (v "ppBase" + 2 ^ v "w3")
    (base v + 2 * v "ell" + 2 + 2 ^ v "w3" - v "w3" - 1) PPRelease.lamCZ

/-- the whole lowered unit -/
noncomputable def command (v : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat) :
    BaseCom (v "dim") :=
  .useq (roundsCmd v aenv tb) (.useq (mzCmd v) (.useq (mxCmd v) (.useq (cxCmd v)
    (.useq (ppLCmd v) (.useq (ppHCmd v) (.useq (ventCmd v tb) (.useq (relLCmd v)
      (.useq (relHCmd v) (cxCmd v)))))))))

/-! ## §3 THE LOWERING -/

section lower
variable (G : Nat) (v : String → Nat) (aenv : ArrEnv) (env : VarEnv) (tb : Nat → Nat)
  (hT : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb)) (hell : 1 ≤ v "ell")
  (hg : HoareUnloop3RoundLowering.Globals env aenv v) (hG : 1 ≤ G)

theorem ev_base : (baseG.subst (substitution v)).eval env aenv = base v := by
  simp [baseG, roundG, widthG, HoareUnloop3HalfLowering.lkG, HoareUnloop3HalfLowering.relG,
    substitution, params, FormalRV.Symbolic.NExpr.subst, nexpr_eval, base, bandWidth]

include hT hell hg hG in
theorem rounds_lower :
    (elabAt gGadgets aenv (G + 44) env (roundsCall.substE (substitution v))).toBaseCom
      aenv (v "dim") env 0 = some (roundsCmd v aenv tb) := by
  refine HoareUnloop3RoundsLowering.call_lower G v aenv env tb hT (fun _ ↦ hell) hg _ ?_ hG
  simp [roundsArgs, HoareUnloop3RoundsLowering.params, substitution, params, FormalRV.Symbolic.NExpr.subst,
    nexpr_eval]

/-- the Z readout call, at any arguments evaluating to its formals -/
theorem mz_call_lower (H : Nat) (W b st cb' : Nat) (args : List GExpr)
    (he : args.map (fun e ↦ e.eval env aenv) = [W, b, st, cb']) :
    (elabAt gGadgets aenv (H + 6) env (.call "mzDescending" args .idM)).toBaseCom
      aenv (v "dim") env 0 = some (MzOutcomes.mzChain (v "dim") b st cb' W) := by
  have hlit : args.map (fun e ↦ GExpr.lit (e.eval env aenv)) =
      [.lit W, .lit b, .lit st, .lit cb'] := by
    simpa only [List.map_map, List.map_cons, List.map_nil] using congrArg (List.map GExpr.lit) he
  obtain ⟨d, hd⟩ : ∃ d, GadgetEnv.find gGadgets "mzDescending" = some d := ⟨_, rfl⟩
  have heq : elabAt gGadgets aenv (H + 6) env (.call "mzDescending" args .idM) =
      elabAt gGadgets aenv (H + 6) env (.call "mzDescending" [.lit W, .lit b, .lit st, .lit cb']
        .idM) := by
    rw [elab_call_idM gGadgets aenv (H + 5) env hd args rfl,
      elab_call_idM gGadgets aenv (H + 5) env hd _ rfl, hlit]
    rfl
  rw [heq]
  exact HoareOutcomes.mzDescending_lower (v "dim") W b st cb' H env aenv

theorem mz_lower :
    (elabAt gGadgets aenv (G + 6) env (mzCall.substE (substitution v))).toBaseCom
      aenv (v "dim") env 0 = some (mzCmd v) := by
  apply mz_call_lower v aenv env G
  simp [mzArgs, baseG, roundG, widthG, HoareUnloop3HalfLowering.lkG,
    HoareUnloop3HalfLowering.relG, substitution, params, FormalRV.Symbolic.NExpr.subst, nexpr_eval, base, bandWidth]

theorem mx_lower :
    (elabAt gGadgets aenv (G + 5) env (mxLoop.substE (substitution v))).toBaseCom
      aenv (v "dim") env 0 = some (mxCmd v) := by
  show (elabAt gGadgets aenv ((G + 4) + 1) env (.forRange "b" (.lit 0)
    (.add (.lit (v "ell")) (.lit 1)) ((Circ.seq (.H qbG) (.seq (.measure qbG rbG)
      (.cif rbG (.X qbG)))).substE ((substitution v).filter (fun p ↦ p.1 != "b"))))).toBaseCom
      aenv (v "dim") env 0 = _
  rw [elab_forRange, filter_b]
  simp only [nexpr_eval, Nat.sub_zero, Nat.zero_add]
  unfold mxCmd HoareReadoutContracts.mxChain
  apply ExE.toBaseCom_unrollAsc_lt aenv env 0 _ _ (v "ell" + 1)
  intro b _
  have hq : (qbG.subst (substitution v)).eval (("b", b) :: env) aenv = v "resBase" + 1 + 3 * b := by
    simp [qbG, substitution, params, FormalRV.Symbolic.NExpr.subst, nexpr_eval]
  have hr : (rbG.subst (substitution v)).eval (("b", b) :: env) aenv =
      base v + v "ell" + 1 + b := by
    simp [rbG, baseG, roundG, widthG, HoareUnloop3HalfLowering.lkG, HoareUnloop3HalfLowering.relG,
      substitution, params, FormalRV.Symbolic.NExpr.subst, nexpr_eval, base, bandWidth]
  show (elabAt gGadgets aenv ((G + 3) + 1) (("b", b) :: env) (Circ.seq _ _)).toBaseCom
    _ _ _ _ = _
  rw [elab_seq]
  simp only [Circ.substE]
  rw [elab_H, hq]
  show (Circ.seq _ (elabAt gGadgets aenv ((G + 2) + 1) (("b", b) :: env) (.seq _ _))).toBaseCom
    _ _ _ _ = _
  rw [elab_seq, elab_measure, elab_cif, elab_X, hq, hr]
  exact toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _ (toBaseCom_H aenv (v "dim") env _)
    (toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _ (toBaseCom_measure aenv (v "dim") env _ _)
      (toBaseCom_cif aenv (v "dim") env _ _ _ (toBaseCom_X aenv (v "dim") env _)))

theorem cx_lower :
    (elabAt gGadgets aenv (G + 3) env (cxCall.substE (substitution v))).toBaseCom
      aenv (v "dim") env 0 = some (cxCmd v) := by
  apply HoareCascadeContract.call_lower G (copyValues v) aenv env
  simp [cxArgs, substitution, params, FormalRV.Symbolic.NExpr.subst, nexpr_eval, copyValues]

theorem ppL_lower :
    (elabAt gGadgets aenv (G + 7) env (ppLCall.substE (substitution v))).toBaseCom
      aenv (v "dim") env 0 = some (ppLCmd v) := by
  apply HoareTailRow.pp_call_lower G v aenv env _ _ _ (v "w3") (v "addrBase") (v "ppBase") <;>
    simp [substitution, params, FormalRV.Symbolic.NExpr.subst, nexpr_eval]

theorem ppH_lower :
    (elabAt gGadgets aenv (G + 7) env (ppHCall.substE (substitution v))).toBaseCom
      aenv (v "dim") env 0 = some (ppHCmd v) := by
  apply HoareTailRow.pp_call_lower G v aenv env _ _ _ (v "w3") (v "addrBase" + v "w3")
    (v "ppBase" + 2 ^ v "w3") <;> simp [pow2wG, substitution, params, FormalRV.Symbolic.NExpr.subst, nexpr_eval]

include hT in
theorem vent_lower :
    (elabAt gGadgets aenv (G + 8) env (ventLoop.substE (substitution v))).toBaseCom
      aenv (v "dim") env 0 = some (ventCmd v tb) := by
  show (elabAt gGadgets aenv ((G + 7) + 1) env (.forRange "b" (.lit 0)
    (.add (.lit (v "ell")) (.lit 1)) ((Circ.cif rbG (.call "maskedPhaseFlips" [.var "w3", .var "w3",
      .var "ppBase", .add (.var "ppBase") pow2wG, .add (.mul (.var "ventC") (.lit 4096))
        (.mul (.var "b") pow2wG)] .idM)).substE
      ((substitution v).filter (fun p ↦ p.1 != "b"))))).toBaseCom aenv (v "dim") env 0 = _
  rw [elab_forRange, filter_b]
  simp only [nexpr_eval, Nat.sub_zero, Nat.zero_add]
  unfold ventCmd HoareUnloop3StepLowering.phaseCom
  rw [← HoarePrimeLoopLowering.comAsc_eq_fold]
  apply ExE.toBaseCom_unrollAsc_lt aenv env 0 _ _ (v "ell" + 1)
  intro b _
  have hr : (rbG.subst (substitution v)).eval (("b", b) :: env) aenv =
      base v + v "ell" + 1 + b := by
    simp [rbG, baseG, roundG, widthG, HoareUnloop3HalfLowering.lkG, HoareUnloop3HalfLowering.relG,
      substitution, params, FormalRV.Symbolic.NExpr.subst, nexpr_eval, base, bandWidth]
  show (elabAt gGadgets aenv ((G + 6) + 1) (("b", b) :: env) (Circ.cif _ _)).toBaseCom
    _ _ _ _ = _
  rw [elab_cif, hr]
  apply toBaseCom_cif aenv (v "dim") env _ _ _
  apply HoareTailRow.mpf_call_lower G v aenv _ env tb hT _ _ _ _ _ (v "w3") (v "w3")
    (v "ppBase") (v "ppBase" + 2 ^ v "w3") (v "ventC" * 4096 + b * 2 ^ v "w3") <;>
    simp [pow2wG, substitution, params, FormalRV.Symbolic.NExpr.subst, nexpr_eval]

theorem relL_lower :
    (elabAt gGadgets aenv (G + 10) env (relLCall.substE (substitution v))).toBaseCom
      aenv (v "dim") env 0 = some (relLCmd v) := by
  apply HoareTailRow.release_call_lower G v aenv env _ _ _ _ (v "w3") (v "addrBase") (v "ppBase")
    (base v + 2 * v "ell" + 2) <;>
    simp [relBaseG, baseG, roundG, widthG, HoareUnloop3HalfLowering.lkG,
      HoareUnloop3HalfLowering.relG, substitution, params, FormalRV.Symbolic.NExpr.subst, nexpr_eval, base, bandWidth]

theorem relH_lower :
    (elabAt gGadgets aenv (G + 10) env (relHCall.substE (substitution v))).toBaseCom
      aenv (v "dim") env 0 = some (relHCmd v) := by
  apply HoareTailRow.release_call_lower G v aenv env _ _ _ _ (v "w3") (v "addrBase" + v "w3")
    (v "ppBase" + 2 ^ v "w3") (base v + 2 * v "ell" + 2 + 2 ^ v "w3" - v "w3" - 1) <;>
    simp [relBaseG, baseG, roundG, widthG, pow2wG, HoareUnloop3HalfLowering.lkG,
      HoareUnloop3HalfLowering.relG, substitution, params, FormalRV.Symbolic.NExpr.subst, nexpr_eval, base, bandWidth]

include hT hell hg hG in
theorem instantiated_lower :
    (elabAt gGadgets aenv (G + 45) env (body.substE (substitution v))).toBaseCom
      aenv (v "dim") env 0 = some (command v aenv tb) := by
  show (elabAt gGadgets aenv ((G + 44) + 1) env (.seq (roundsCall.substE (substitution v))
    (.seq (mzCall.substE (substitution v)) (.seq (mxLoop.substE (substitution v))
    (.seq (cxCall.substE (substitution v)) (.seq (ppLCall.substE (substitution v))
    (.seq (ppHCall.substE (substitution v)) (.seq (ventLoop.substE (substitution v))
    (.seq (relLCall.substE (substitution v)) (.seq (relHCall.substE (substitution v))
    (cxCall.substE (substitution v)))))))))))).toBaseCom aenv (v "dim") env 0 = _
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _
    (rounds_lower G v aenv env tb hT hell hg hG) ?_
  show (elabAt gGadgets aenv ((G + 43) + 1) env _).toBaseCom aenv (v "dim") env 0 = _
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _ (mz_lower (G + 37) v aenv env) ?_
  show (elabAt gGadgets aenv ((G + 42) + 1) env _).toBaseCom aenv (v "dim") env 0 = _
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _ (mx_lower (G + 37) v aenv env) ?_
  show (elabAt gGadgets aenv ((G + 41) + 1) env _).toBaseCom aenv (v "dim") env 0 = _
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _ (cx_lower (G + 38) v aenv env) ?_
  show (elabAt gGadgets aenv ((G + 40) + 1) env _).toBaseCom aenv (v "dim") env 0 = _
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _ (ppL_lower (G + 33) v aenv env) ?_
  show (elabAt gGadgets aenv ((G + 39) + 1) env _).toBaseCom aenv (v "dim") env 0 = _
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _ (ppH_lower (G + 32) v aenv env) ?_
  show (elabAt gGadgets aenv ((G + 38) + 1) env _).toBaseCom aenv (v "dim") env 0 = _
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _ (vent_lower (G + 30) v aenv env tb hT) ?_
  show (elabAt gGadgets aenv ((G + 37) + 1) env _).toBaseCom aenv (v "dim") env 0 = _
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _ (relL_lower (G + 27) v aenv env) ?_
  show (elabAt gGadgets aenv ((G + 36) + 1) env _).toBaseCom aenv (v "dim") env 0 = _
  rw [elab_seq]
  exact toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _ (relH_lower (G + 26) v aenv env)
    (cx_lower (G + 33) v aenv env)

include hT hell hg hG in
/-- ★ the parsed `gUnloop3` call, at any caller arguments evaluating to its formals -/
theorem call_lower (args : List GExpr)
    (he : args.map (fun e ↦ e.eval env aenv) = params.map v) :
    (elabAt gGadgets aenv (G + 46) env (.call "gUnloop3" args .idM)).toBaseCom
      aenv (v "dim") env 0 = some (command v aenv tb) := by
  obtain ⟨d, hd, hp, hb⟩ := shape
  have hl : args.map (fun e ↦ GExpr.lit (e.eval env aenv)) =
      params.map (fun s ↦ .lit (v s)) := by
    simpa only [List.map_map] using congrArg (List.map GExpr.lit) he
  rw [elab_call_idM gGadgets aenv (G + 45) env hd args rfl, hp, hb, hl]
  exact instantiated_lower G v aenv env tb hT hell hg hG

end lower

#verify_clean shape
#verify_clean call_lower

end FormalRV.Audit.Gidney2025.HoareUnloop3TopLowering
