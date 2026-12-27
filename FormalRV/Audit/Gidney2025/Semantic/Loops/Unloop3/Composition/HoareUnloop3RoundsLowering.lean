import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Composition.HoareUnloop3RoundCells

/-! # `gUnloop3Rounds`, lowered

`for 0 ≤ u2 < W3a - 2` over `gUnloop3Round` at the round's record base `cb + u2*(2*W3b*S)`: the
loop lowers to the fold of the round's lowered command at the trip values (§2), every trip
`HoareUnloop3RoundLowering.call_lower` at its environment moved to the parent's by the groundness
certificate of the round call (§3). -/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareUnloop3RoundsLowering

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.Hoare
open ResourceProof (gGadgets)
open HoareUnloop3StepCells (bandWidth)
open HoareUnloop3HalfLowering (widthG)

/-! ## §1 The parsed body -/

/-- one round's record consumption `2*W3b*S` -/
def roundG : GExpr := .mul (.mul (.lit 2) (.var "W3b")) widthG
def roundArgs : List GExpr := [.var "w3", .var "W3a", .var "W3b", .var "ell", .var "modulus",
  .var "dlogBase", .var "resBase", .var "addrBase", .var "ppBase", .var "helpBase", .var "u2",
  .var "tOff", .var "ventA", .var "recBase", .add (.var "cb") (.mul (.var "u2") roundG)]
def roundCall : Circ := .call "gUnloop3Round" roundArgs .idM
def body : Circ := .forRange "u2" (.lit 0) (.sub (.var "W3a") (.lit 2)) roundCall

def params : List String := ["w3", "W3a", "W3b", "ell", "modulus", "dlogBase", "resBase",
  "addrBase", "ppBase", "helpBase", "tOff", "ventA", "recBase", "cb"]

theorem shape : ∃ d : GadgetDef, GadgetEnv.find gGadgets "gUnloop3Rounds" = some d ∧
    d.params = params ∧ d.body = body := ⟨_, rfl, rfl, rfl⟩

def substitution (v : String → Nat) : List (String × GExpr) :=
  params.zip (params.map (fun s ↦ .lit (v s)))

theorem filter_u2 (v : String → Nat) :
    (substitution v).filter (fun p ↦ p.1 != "u2") = substitution v := rfl

/-! ## §2 The trip values and the lowered command -/

/-- the round's formals at trip `u2` -/
def trip (v : String → Nat) (u2 : Nat) : String → Nat
  | "u2" => u2
  | "cb" => v "cb" + u2 * (2 * v "W3b" * bandWidth v)
  | s => v s

theorem trip_u2 (v : String → Nat) (u2 : Nat) : trip v u2 "u2" = u2 := rfl
theorem trip_cb (v : String → Nat) (u2 : Nat) :
    trip v u2 "cb" = v "cb" + u2 * (2 * v "W3b" * bandWidth v) := rfl
theorem trip_ne (v : String → Nat) (u2 : Nat) (s : String) (h1 : s ≠ "u2") (h2 : s ≠ "cb") :
    trip v u2 s = v s := by
  simp [trip, h1, h2]

noncomputable def roundCmd (v : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat) (u2 : Nat) :
    BaseCom (v "dim") :=
  HoareUnloop3RoundLowering.command (trip v u2) aenv tb

/-- the whole lowered unit: the rounds in loop order -/
noncomputable def command (v : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat) :
    BaseCom (v "dim") :=
  (List.range (v "W3a" - 2)).foldl (fun acc u2 ↦ Com.useq acc (roundCmd v aenv tb u2)) Com.cskip

/-! ## §3 The lowering -/

theorem trip_args (v : String → Nat) (u2 : Nat) (env : VarEnv) (aenv : ArrEnv) :
    (roundArgs.map (fun e ↦ e.subst (substitution v))).map
      (fun e ↦ e.eval (("u2", u2) :: env) aenv) =
      HoareUnloop3HalfLowering.paramsB.map (trip v u2) := by
  simp [roundArgs, roundG, widthG, HoareUnloop3HalfLowering.lkG, HoareUnloop3HalfLowering.relG,
    substitution, params, HoareUnloop3HalfLowering.paramsB, FormalRV.Symbolic.NExpr.subst, nexpr_eval, trip,
    bandWidth]

theorem round_ground : groundAfter gGadgets 43 roundCall = true := by decide

/-- the globals read through the loop binder are the caller's -/
theorem globals_trip (v : String → Nat) (aenv : ArrEnv) (env : VarEnv) (u2 : Nat)
    (hg : HoareUnloop3RoundLowering.Globals env aenv v) :
    HoareUnloop3RoundLowering.Globals (("u2", u2) :: env) aenv (trip v u2) := by
  obtain ⟨h1, h2, h3⟩ := hg
  refine ⟨?_, ?_, ?_⟩
  · rw [HoareTailRow.eval_var_cons_ne env aenv "W4" "u2" u2 (by decide), h1]; rfl
  · rw [HoareTailRow.eval_var_cons_ne env aenv "w4" "u2" u2 (by decide), h2]; rfl
  · rw [HoareTailRow.eval_var_cons_ne env aenv "f" "u2" u2 (by decide), h3]; rfl

theorem trip_lower (G : Nat) (v : String → Nat) (u2 : Nat) (aenv : ArrEnv) (env : VarEnv)
    (tb : Nat → Nat) (hT : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
    (hell : 1 ≤ v "ell") (hg : HoareUnloop3RoundLowering.Globals env aenv v) (hG : 1 ≤ G) :
    (elabAt gGadgets aenv (G + 42) (("u2", u2) :: env)
      (roundCall.substE ((substitution v).filter (fun p ↦ p.1 != "u2")))).toBaseCom
        aenv (v "dim") env 0 = some (roundCmd v aenv tb u2) := by
  have hc := groundAfter_substE gGadgets 43 roundCall
    ((substitution v).filter (fun p ↦ p.1 != "u2")) round_ground
  have hgr : isGround (elabAt gGadgets aenv (G + 42) (("u2", u2) :: env)
      (roundCall.substE ((substitution v).filter (fun p ↦ p.1 != "u2")))) = true := by
    rw [elab_ge_of_groundAfter gGadgets aenv 43 _ _ hc (by omega)]
    exact isGround_of_groundAfter gGadgets aenv 43 _ hc _
  rw [toBaseCom_env_congr _ hgr (v "dim") aenv env (("u2", u2) :: env) 0, filter_u2]
  show (elabAt gGadgets aenv (G + 42) (("u2", u2) :: env) (.call "gUnloop3Round"
    (roundArgs.map (fun e ↦ e.subst (substitution v))) .idM)).toBaseCom
      aenv (v "dim") (("u2", u2) :: env) 0 = _
  exact HoareUnloop3RoundLowering.call_lower G (trip v u2) aenv _ tb hT hell
    (globals_trip v aenv env u2 hg) _ (trip_args v u2 env aenv) hG

theorem instantiated_lower (G : Nat) (v : String → Nat) (aenv : ArrEnv) (env : VarEnv)
    (tb : Nat → Nat) (hT : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
    (hell : 0 < v "W3a" - 2 → 1 ≤ v "ell") (hg : HoareUnloop3RoundLowering.Globals env aenv v)
    (hG : 1 ≤ G) :
    (elabAt gGadgets aenv (G + 43) env (body.substE (substitution v))).toBaseCom
      aenv (v "dim") env 0 = some (command v aenv tb) := by
  show (elabAt gGadgets aenv ((G + 42) + 1) env (.forRange "u2" (.lit 0)
    (.sub (.lit (v "W3a")) (.lit 2))
    (roundCall.substE ((substitution v).filter (fun p ↦ p.1 != "u2"))))).toBaseCom
      aenv (v "dim") env 0 = _
  rw [elab_forRange]
  simp only [nexpr_eval, Nat.sub_zero, Nat.zero_add]
  rw [command, ← FormalRV.QParamSpec.BasisMxLCFold.comAsc_eq_foldl]
  exact ExE.toBaseCom_unrollAsc_lt aenv env 0 _ _ (v "W3a" - 2)
    (fun u2 hu2 ↦ trip_lower G v u2 aenv env tb hT (hell (by omega)) hg hG)

/-- the parsed call, at any caller arguments evaluating to its formals (`1 ≤ ell` is only
needed when a round actually runs: with `W3a = 2` the loop is empty) -/
theorem call_lower (G : Nat) (v : String → Nat) (aenv : ArrEnv) (env : VarEnv)
    (tb : Nat → Nat) (hT : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
    (hell : 0 < v "W3a" - 2 → 1 ≤ v "ell") (hg : HoareUnloop3RoundLowering.Globals env aenv v)
    (args : List GExpr)
    (he : args.map (fun e ↦ e.eval env aenv) = params.map v) (hG : 1 ≤ G) :
    (elabAt gGadgets aenv (G + 44) env (.call "gUnloop3Rounds" args .idM)).toBaseCom
      aenv (v "dim") env 0 = some (command v aenv tb) := by
  obtain ⟨d, hd, hp, hb⟩ := shape
  have hl : args.map (fun e ↦ GExpr.lit (e.eval env aenv)) =
      params.map (fun s ↦ .lit (v s)) := by
    simpa only [List.map_map] using! congrArg (List.map GExpr.lit) he
  rw [elab_call_idM gGadgets aenv (G + 43) env hd args rfl, hp, hb, hl]
  exact instantiated_lower G v aenv env tb hT hell hg hG

#verify_clean shape
#verify_clean round_ground
#verify_clean call_lower

end FormalRV.Audit.Gidney2025.HoareUnloop3RoundsLowering
