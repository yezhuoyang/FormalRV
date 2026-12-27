import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.Calls.HoareLoop4StepCells

/-! # `gLoop4`, lowered

`for 0 ≤ j < W4` over `gLoop4Step` at the trip's table offset `tOff + j*2*2^w4` and record base
`cb + j*S`: the loop lowers to the fold of the step's lowered command at the trip values (§2),
every trip `HoareLoop4StepLowering.call_lower` at its environment moved to the parent's by the
groundness certificate of the step call (§3).  The accumulator binder `acc` is not a formal of the
step, so the trip command does not depend on it: `step_cmd_irrelevant`, from the uniqueness of the
lowering. -/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareLoop4LoopLowering

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.Hoare
open ResourceProof (gGadgets)
open HoareLoop4Admission (stepValues stepSize stepArguments stepParameters loopParameters)

/-! ## §1 The parsed body -/

/-- one step's record consumption `2*(2^w4 - w4) + 5*f + 2^(w4 // 2) + 2^(w4 - w4 // 2) - w4` -/
def sizeG : GExpr :=
  (((((GExpr.lit 2).mul (((GExpr.lit 2).pow (.var "w4")).sub (.var "w4"))).add
    ((GExpr.lit 5).mul (.var "f"))).add ((GExpr.lit 2).pow ((GExpr.var "w4").div (.lit 2)))).add
    ((GExpr.lit 2).pow ((GExpr.var "w4").sub ((GExpr.var "w4").div (.lit 2))))).sub (.var "w4")
def stepArgs : List GExpr := [.var "w4", .var "f", .var "trunc", .var "resBase", .var "accBase",
  .var "addrBase", .var "ppBase", .var "j",
  (GExpr.var "tOff").add (((GExpr.var "j").mul (.lit 2)).mul ((GExpr.lit 2).pow (.var "w4"))),
  (GExpr.var "cb").add ((GExpr.var "j").mul sizeG)]
def stepCallC : Circ := .call "gLoop4Step" stepArgs .idM
def body : Circ := .forRange "j" (.lit 0) (.var "W4") stepCallC

theorem args_shape : stepArguments = stepArgs := rfl

def params : List String := loopParameters

theorem shape : ∃ d : GadgetDef, GadgetEnv.find gGadgets "gLoop4" = some d ∧
    d.params = params ∧ d.body = body := ⟨_, rfl, rfl, rfl⟩

def substitution (v : String → Nat) : List (String × GExpr) :=
  params.zip (params.map (fun s ↦ .lit (v s)))

theorem filter_j (v : String → Nat) :
    (substitution v).filter (fun p ↦ p.1 != "j") = substitution v := rfl

/-! ## §2 The trip command and the lowered unit -/

/-- the step's lowered command at trip `j` with accumulator binder `a` -/
noncomputable def stepCmd (v : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat) (j a : Nat) :
    BaseCom (v "dim") :=
  HoareLoop4StepLowering.command (stepValues v j a) aenv tb

/-- the whole lowered unit: the steps in loop order -/
noncomputable def command (v : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat) :
    BaseCom (v "dim") :=
  (List.range (v "W4")).foldl (fun acc j ↦ Com.useq acc (stepCmd v aenv tb j 0)) Com.cskip

/-! ## §3 The lowering -/

theorem trip_args (v : String → Nat) (j a : Nat) (env : VarEnv) (aenv : ArrEnv) :
    (stepArgs.map (fun e ↦ e.subst (substitution v))).map
      (fun e ↦ e.eval (("j", j) :: env) aenv) =
      HoareLoop4StepLowering.params.map (stepValues v j a) := by
  simp [stepArgs, sizeG, substitution, params, loopParameters, HoareLoop4StepLowering.params,
    stepParameters, FormalRV.Symbolic.NExpr.subst, nexpr_eval, stepValues, stepSize]

theorem step_ground : groundAfter gGadgets 34 stepCallC = true := by decide

theorem trip_lower (G : Nat) (v : String → Nat) (j a : Nat) (aenv : ArrEnv) (env : VarEnv)
    (tb : Nat → Nat) (hT : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
    (hf : 1 ≤ v "f") :
    (elabAt gGadgets aenv (G + 34) (("j", j) :: env)
      (stepCallC.substE ((substitution v).filter (fun p ↦ p.1 != "j")))).toBaseCom
        aenv (v "dim") env 0 = some (stepCmd v aenv tb j a) := by
  have hc := groundAfter_substE gGadgets 34 stepCallC
    ((substitution v).filter (fun p ↦ p.1 != "j")) step_ground
  have hgr : isGround (elabAt gGadgets aenv (G + 34) (("j", j) :: env)
      (stepCallC.substE ((substitution v).filter (fun p ↦ p.1 != "j")))) = true := by
    rw [elab_ge_of_groundAfter gGadgets aenv 34 _ _ hc (by omega)]
    exact isGround_of_groundAfter gGadgets aenv 34 _ hc _
  rw [toBaseCom_env_congr _ hgr (v "dim") aenv env (("j", j) :: env) 0, filter_j]
  show (elabAt gGadgets aenv (G + 34) (("j", j) :: env) (.call "gLoop4Step"
    (stepArgs.map (fun e ↦ e.subst (substitution v))) .idM)).toBaseCom
      aenv (v "dim") (("j", j) :: env) 0 = _
  exact HoareLoop4StepLowering.call_lower G (stepValues v j a) aenv _ tb hT hf _
    (trip_args v j a env aenv)

/-- the accumulator binder is not a formal of the step: the trip command is the same at every
value of it (both lower the same parsed call) -/
theorem step_cmd_irrelevant (v : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat)
    (hT : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb)) (hf : 1 ≤ v "f") (j a : Nat) :
    stepCmd v aenv tb j a = stepCmd v aenv tb j 0 :=
  Option.some.inj ((trip_lower 0 v j a aenv [] tb hT hf).symm.trans
    (trip_lower 0 v j 0 aenv [] tb hT hf))

theorem instantiated_lower (G : Nat) (v : String → Nat) (aenv : ArrEnv) (env : VarEnv)
    (tb : Nat → Nat) (hT : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
    (hf : 1 ≤ v "f") :
    (elabAt gGadgets aenv (G + 35) env (body.substE (substitution v))).toBaseCom
      aenv (v "dim") env 0 = some (command v aenv tb) := by
  show (elabAt gGadgets aenv ((G + 34) + 1) env (.forRange "j" (.lit 0) (.lit (v "W4"))
    (stepCallC.substE ((substitution v).filter (fun p ↦ p.1 != "j"))))).toBaseCom
      aenv (v "dim") env 0 = _
  rw [elab_forRange]
  simp only [nexpr_eval, Nat.sub_zero, Nat.zero_add]
  rw [command, ← FormalRV.QParamSpec.BasisMxLCFold.comAsc_eq_foldl]
  exact ExE.toBaseCom_unrollAsc_lt aenv env 0 _ _ (v "W4")
    (fun j _ ↦ trip_lower G v j 0 aenv env tb hT hf)

/-- the parsed call, at any caller arguments evaluating to its formals -/
theorem call_lower (G : Nat) (v : String → Nat) (aenv : ArrEnv) (env : VarEnv)
    (tb : Nat → Nat) (hT : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
    (hf : 1 ≤ v "f") (args : List GExpr)
    (he : args.map (fun e ↦ e.eval env aenv) = params.map v) :
    (elabAt gGadgets aenv (G + 36) env (.call "gLoop4" args .idM)).toBaseCom
      aenv (v "dim") env 0 = some (command v aenv tb) := by
  obtain ⟨d, hd, hp, hb⟩ := shape
  have hl : args.map (fun e ↦ GExpr.lit (e.eval env aenv)) =
      params.map (fun s ↦ .lit (v s)) := by
    simpa only [List.map_map] using! congrArg (List.map GExpr.lit) he
  rw [elab_call_idM gGadgets aenv (G + 35) env hd args rfl, hp, hb, hl]
  exact instantiated_lower G v aenv env tb hT hf

#verify_clean shape
#verify_clean args_shape
#verify_clean step_ground
#verify_clean step_cmd_irrelevant
#verify_clean call_lower

end FormalRV.Audit.Gidney2025.HoareLoop4LoopLowering
