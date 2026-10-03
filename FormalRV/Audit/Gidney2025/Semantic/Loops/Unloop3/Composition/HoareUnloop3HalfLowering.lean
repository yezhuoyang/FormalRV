import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Composition.HoareUnloop3StepCells

/-! # `gUnloop3HalfA` / `gUnloop3HalfB`, LOWERED

Each half is one `for 0 ≤ k2 < W3b` over a `gUnloop3Step` call whose thirteen arguments are the
half's own expressions in `k2` (§1, pinned to the parsed bodies by `rfl`).  The loop lowers to a
left fold of the step's lowered command at the trip values (§2, §3): every trip is
`HoareUnloop3StepLowering.call_lower` at the trip's environment, moved to the parent environment
by the groundness certificate of the step call (§3).

★ THE FIXUP SLOT (2026-09-14).  The step reads `c[cb + rOff]` with ITS OWN `cb`; the halves pass
`rOff := slot - (cb + k2*S)`, so the trip's `cb + rOff` is the absolute slot: the spare record
`recBase + (W3a-2)*W3b` for HalfA and the forward trip's `recBase + (j-2)*W3b + k` for HalfB. -/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareUnloop3HalfLowering

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.Hoare
open ResourceProof (gGadgets)
open HoareUnloop3StepCells (bandWidth)

/-! ## §1 THE PARSED BODIES -/

/-- one lookup's record count, as the source spells it -/
def lkG : GExpr :=
  .mul (.lit 2) (.sub (.sub (.pow (.lit 2) (.mul (.lit 2) (.var "w3"))) (.mul (.lit 2) (.var "w3")))
    (.lit 1))
/-- one release's record count -/
def relG : GExpr := .mul (.lit 2) (.sub (.sub (.pow (.lit 2) (.var "w3")) (.var "w3")) (.lit 1))
/-- the step's record consumption `S` -/
def widthG : GExpr := .add (.add (.add lkG (.mul (.lit 5) (.var "ell"))) (.lit 5)) relG
/-- the trip's record base `cb + k2*S` -/
def cbG : GExpr := .add (.var "cb") (.mul (.var "k2") widthG)
/-- the outer window `j = W3a - 1 - u2` -/
def jG : GExpr := .sub (.sub (.var "W3a") (.lit 1)) (.var "u2")
/-- the inner window `k = W3b - 1 - k2` -/
def kG : GExpr := .sub (.sub (.var "W3b") (.lit 1)) (.var "k2")
def pow2wG : GExpr := .pow (.lit 2) (.mul (.lit 2) (.var "w3"))
/-- HalfA's table offset -/
def tOffA : GExpr :=
  .add (.var "tOff") (.mul (.mul (.lit 2) (.sub (.sub (.add (.mul jG (.mul (.lit 2) (.var "W3b")))
    (.var "W3b")) (.lit 1)) (.var "k2"))) pow2wG)
/-- HalfB's table offset -/
def tOffB : GExpr :=
  .add (.var "tOff") (.mul (.mul (.lit 2) (.sub (.sub (.add (.add (.mul jG (.mul (.lit 2)
    (.var "W3b"))) (.var "W3b")) (.var "W3b")) (.lit 1)) (.var "k2"))) pow2wG)
/-- HalfA's slot offset: the spare record above the forward slots -/
def rOffA : GExpr :=
  .sub (.add (.var "recBase") (.mul (.sub (.var "W3a") (.lit 2)) (.var "W3b"))) cbG
/-- HalfB's slot offset: the forward trip's own slot -/
def rOffB : GExpr :=
  .sub (.sub (.sub (.add (.add (.var "recBase") (.mul (.sub (.sub (.var "W3a") (.lit 3))
    (.var "u2")) (.var "W3b"))) (.var "W3b")) (.lit 1)) (.var "k2")) cbG

def stepArgs (high : Bool) : List GExpr :=
  [.var "w3", .var "ell", .var "modulus", .var "dlogBase", .var "resBase", .var "addrBase",
    .var "ppBase", .var "helpBase", jG, kG, if high then tOffB else tOffA,
    if high then rOffB else rOffA, cbG]
def stepCall (high : Bool) : Circ := .call "gUnloop3Step" (stepArgs high) .idM
def body (high : Bool) : Circ := .forRange "k2" (.lit 0) (.var "W3b") (stepCall high)

def paramsA : List String := ["w3", "W3a", "W3b", "ell", "modulus", "dlogBase", "resBase",
  "addrBase", "ppBase", "helpBase", "u2", "tOff", "recBase", "cb"]
def paramsB : List String := ["w3", "W3a", "W3b", "ell", "modulus", "dlogBase", "resBase",
  "addrBase", "ppBase", "helpBase", "u2", "tOff", "ventA", "recBase", "cb"]
def params (high : Bool) : List String := if high then paramsB else paramsA
def name (high : Bool) : String := if high then "gUnloop3HalfB" else "gUnloop3HalfA"

theorem shapeA : ∃ d : GadgetDef, GadgetEnv.find gGadgets "gUnloop3HalfA" = some d ∧
    d.params = paramsA ∧ d.body = body false := ⟨_, rfl, rfl, rfl⟩
theorem shapeB : ∃ d : GadgetDef, GadgetEnv.find gGadgets "gUnloop3HalfB" = some d ∧
    d.params = paramsB ∧ d.body = body true := ⟨_, rfl, rfl, rfl⟩
theorem shape (high : Bool) : ∃ d : GadgetDef, GadgetEnv.find gGadgets (name high) = some d ∧
    d.params = params high ∧ d.body = body high := by
  cases high
  · exact shapeA
  · exact shapeB

def substitution (v : String → Nat) (high : Bool) : List (String × GExpr) :=
  (params high).zip ((params high).map (fun s ↦ .lit (v s)))

theorem filter_k2 (v : String → Nat) (high : Bool) :
    (substitution v high).filter (fun p ↦ p.1 != "k2") = substitution v high := by
  cases high <;> rfl
theorem idM_subst (v : String → Nat) (high : Bool) :
    MapExpr.subst (substitution v high) MapExpr.idM = MapExpr.idM := by
  cases high <;> rfl
theorem subst_W3b (v : String → Nat) (high : Bool) :
    GExpr.subst (substitution v high) (.var "W3b") = .lit (v "W3b") := by
  cases high <;> rfl
theorem subst_lit (v : String → Nat) (high : Bool) (n : Nat) :
    GExpr.subst (substitution v high) (.lit n) = .lit n := by
  cases high <;> rfl
theorem isRev_name (high : Bool) : isRev (name high) = false := by
  cases high <;> rfl

/-! ## §2 THE TRIP VALUES AND THE LOWERED COMMAND -/

/-- the step's formals at trip `k2` of a half -/
def trip (v : String → Nat) (high : Bool) (k2 : Nat) : String → Nat
  | "j" => v "W3a" - 1 - v "u2"
  | "k" => v "W3b" - 1 - k2
  | "tOff" =>
      if high then
        v "tOff" + 2 * ((v "W3a" - 1 - v "u2") * (2 * v "W3b") + v "W3b" + v "W3b" - 1 - k2) *
          2 ^ (2 * v "w3")
      else
        v "tOff" + 2 * ((v "W3a" - 1 - v "u2") * (2 * v "W3b") + v "W3b" - 1 - k2) *
          2 ^ (2 * v "w3")
  | "rOff" =>
      if high then
        v "recBase" + (v "W3a" - 3 - v "u2") * v "W3b" + v "W3b" - 1 - k2 -
          (v "cb" + k2 * bandWidth v)
      else v "recBase" + (v "W3a" - 2) * v "W3b" - (v "cb" + k2 * bandWidth v)
  | "cb" => v "cb" + k2 * bandWidth v
  | s => v s

theorem trip_j (v : String → Nat) (high : Bool) (k2 : Nat) :
    trip v high k2 "j" = v "W3a" - 1 - v "u2" := rfl
theorem trip_k (v : String → Nat) (high : Bool) (k2 : Nat) :
    trip v high k2 "k" = v "W3b" - 1 - k2 := rfl
theorem trip_cb (v : String → Nat) (high : Bool) (k2 : Nat) :
    trip v high k2 "cb" = v "cb" + k2 * bandWidth v := rfl
theorem trip_rOff_false (v : String → Nat) (k2 : Nat) :
    trip v false k2 "rOff" = v "recBase" + (v "W3a" - 2) * v "W3b" -
      (v "cb" + k2 * bandWidth v) := rfl
theorem trip_rOff_true (v : String → Nat) (k2 : Nat) :
    trip v true k2 "rOff" = v "recBase" + (v "W3a" - 3 - v "u2") * v "W3b" + v "W3b" - 1 - k2 -
      (v "cb" + k2 * bandWidth v) := rfl
theorem trip_ne (v : String → Nat) (high : Bool) (k2 : Nat) (s : String) (h1 : s ≠ "j")
    (h2 : s ≠ "k") (h3 : s ≠ "tOff") (h4 : s ≠ "rOff") (h5 : s ≠ "cb") :
    trip v high k2 s = v s := by
  simp [trip, h1, h2, h3, h4, h5]

/-- the trip's step command -/
noncomputable def stepCmd (v : String → Nat) (high : Bool) (aenv : ArrEnv) (tb : Nat → Nat)
    (k2 : Nat) : BaseCom (v "dim") :=
  HoareUnloop3StepLowering.command (trip v high k2) aenv tb

/-- the whole lowered half: the trips in loop order -/
noncomputable def command (v : String → Nat) (high : Bool) (aenv : ArrEnv) (tb : Nat → Nat) :
    BaseCom (v "dim") :=
  (List.range (v "W3b")).foldl (fun acc k2 ↦ Com.useq acc (stepCmd v high aenv tb k2)) Com.cskip

/-! ## §3 THE LOWERING -/

theorem trip_args (v : String → Nat) (high : Bool) (k2 : Nat) (env : VarEnv) (aenv : ArrEnv) :
    ((stepArgs high).map (fun e ↦ e.subst (substitution v high))).map
      (fun e ↦ e.eval (("k2", k2) :: env) aenv) =
      HoareUnloop3StepLowering.params.map (trip v high k2) := by
  cases high <;>
    simp [stepArgs, jG, kG, tOffA, tOffB, rOffA, rOffB, cbG, widthG, lkG, relG, pow2wG,
      substitution, params, paramsA, paramsB, HoareUnloop3StepLowering.params, FormalRV.Symbolic.NExpr.subst,
      nexpr_eval, trip, bandWidth]

/-- the step call is ground once elaborated: the certificate the environment move needs -/
theorem step_ground (high : Bool) : groundAfter gGadgets 37 (stepCall high) = true := by
  cases high <;> decide

theorem trip_lower (G : Nat) (v : String → Nat) (high : Bool) (k2 : Nat) (aenv : ArrEnv)
    (env : VarEnv) (tb : Nat → Nat)
    (hT : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb)) (hell : 1 ≤ v "ell")
    (hG : 1 ≤ G) :
    (elabAt gGadgets aenv (G + 36) (("k2", k2) :: env)
      ((stepCall high).substE ((substitution v high).filter (fun p ↦ p.1 != "k2")))).toBaseCom
        aenv (v "dim") env 0 = some (stepCmd v high aenv tb k2) := by
  have hc := groundAfter_substE gGadgets 37 (stepCall high)
    ((substitution v high).filter (fun p ↦ p.1 != "k2")) (step_ground high)
  have hg : isGround (elabAt gGadgets aenv (G + 36) (("k2", k2) :: env)
      ((stepCall high).substE ((substitution v high).filter (fun p ↦ p.1 != "k2")))) = true := by
    rw [elab_ge_of_groundAfter gGadgets aenv 37 _ _ hc (by omega)]
    exact isGround_of_groundAfter gGadgets aenv 37 _ hc _
  rw [toBaseCom_env_congr _ hg (v "dim") aenv env (("k2", k2) :: env) 0, filter_k2]
  simp only [stepCall, Circ.substE, idM_subst]
  exact HoareUnloop3StepLowering.call_lower G (trip v high k2) aenv _ tb hT hell _
    (trip_args v high k2 env aenv) hG

theorem instantiated_lower (G : Nat) (v : String → Nat) (high : Bool) (aenv : ArrEnv)
    (env : VarEnv) (tb : Nat → Nat)
    (hT : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb)) (hell : 1 ≤ v "ell")
    (hG : 1 ≤ G) :
    (elabAt gGadgets aenv (G + 37) env ((body high).substE (substitution v high))).toBaseCom
      aenv (v "dim") env 0 = some (command v high aenv tb) := by
  simp only [body, Circ.substE, subst_lit, subst_W3b]
  show (elabAt gGadgets aenv ((G + 36) + 1) env (.forRange "k2" (.lit 0) (.lit (v "W3b"))
    ((stepCall high).substE ((substitution v high).filter (fun p ↦ p.1 != "k2"))))).toBaseCom
      aenv (v "dim") env 0 = _
  rw [elab_forRange]
  simp only [nexpr_eval, Nat.sub_zero, Nat.zero_add]
  rw [command, ← HoarePrimeLoopLowering.comAsc_eq_fold]
  exact ExE.toBaseCom_unrollAsc_lt aenv env 0 _ _ (v "W3b")
    (fun k2 _ ↦ trip_lower G v high k2 aenv env tb hT hell hG)

/-- ★ the parsed call of either half, at any caller arguments evaluating to its formals -/
theorem call_lower (G : Nat) (v : String → Nat) (high : Bool) (aenv : ArrEnv) (env : VarEnv)
    (tb : Nat → Nat) (hT : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
    (hell : 1 ≤ v "ell") (args : List GExpr)
    (he : args.map (fun e ↦ e.eval env aenv) = (params high).map v) (hG : 1 ≤ G) :
    (elabAt gGadgets aenv (G + 38) env (.call (name high) args .idM)).toBaseCom
      aenv (v "dim") env 0 = some (command v high aenv tb) := by
  obtain ⟨d, hd, hp, hb⟩ := shape high
  have hl : args.map (fun e ↦ GExpr.lit (e.eval env aenv)) =
      (params high).map (fun s ↦ .lit (v s)) := by
    simpa only [List.map_map] using congrArg (List.map GExpr.lit) he
  rw [elab_call_idM gGadgets aenv (G + 37) env hd args rfl (isRev_name high), hp, hb, hl]
  exact instantiated_lower G v high aenv env tb hT hell hG

#verify_clean shapeA
#verify_clean shapeB
#verify_clean step_ground
#verify_clean call_lower

end FormalRV.Audit.Gidney2025.HoareUnloop3HalfLowering
